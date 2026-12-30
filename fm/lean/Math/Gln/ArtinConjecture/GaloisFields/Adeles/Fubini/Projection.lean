import Gln.ArtinConjecture.GaloisFields.Adeles.Fubini.FiniteComponents
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
open NumberField MeasureTheory IsDedekindDomain Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdelicFubiniFiniteComponents
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

abbrev PartialAdelicVectors (K : Type) [Field K] [NumberField K] (ι : Type) (T : Finset (RamanujanSelberg.Pl K)) : Type :=
  (ι → InfiniteAdeleRing K) × ∀ w : T, ι → w.1.adicCompletion K

def pr (T : Finset (RamanujanSelberg.Pl K)) (x : ι → RamanujanSelberg.Ad K) : PartialAdelicVectors K ι T :=
  (fun a => (x a).1, fun (w : T) a => (x a).2 w.1)

def IntegralOffFinset (T : Finset (RamanujanSelberg.Pl K)) : Set (ι → RamanujanSelberg.Ad K) := {x | ∀ w ∉ T, ∀ a, Valued.v ((x a).2 w) ≤ 1}

def E0 (K0 : Set (ι → InfiniteAdeleRing K)) : Set (ι → RamanujanSelberg.Ad K) :=
  {x | (fun a => (x a).1) ∈ K0 ∧ ∀ w a, Valued.v ((x a).2 w) ≤ 1}

def IntegralVectorsAt (ι : Type) (w : RamanujanSelberg.Pl K) : Set (ι → w.adicCompletion K) := {z | ∀ a, Valued.v (z a) ≤ 1}

theorem partialProjection_add (T : Finset (RamanujanSelberg.Pl K)) (x y : ι → RamanujanSelberg.Ad K) : pr T (x + y) = pr T x + pr T y := rfl

theorem continuous_pr₅ (T : Finset (RamanujanSelberg.Pl K)) : Continuous (pr T : (ι → RamanujanSelberg.Ad K) → PartialAdelicVectors K ι T) :=
  Continuous.prodMk (continuous_pi fun a => continuous_fst.comp (continuous_apply a))
    (continuous_pi fun w => continuous_pi fun a => (continuous_finiteAdele_eval w.1).comp (continuous_snd.comp (continuous_apply a)))

theorem At_open (T : Finset (RamanujanSelberg.Pl K)) : IsOpen (IntegralOffFinset T : Set (ι → RamanujanSelberg.Ad K)) := by
  have e : (IntegralOffFinset T : Set (ι → RamanujanSelberg.Ad K)) =
      ⋂ a, (fun x : ι → RamanujanSelberg.Ad K => (x a).2) ⁻¹' {f | ∀ v ∉ T, Valued.v (f v) ≤ 1} := by
    ext x; simp only [IntegralOffFinset, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h a w hw => h w hw a, fun h w hw a => h a w hw⟩
  rw [e]
  exact isOpen_iInter_of_finite fun a => (isOpen_finiteAdeles_integral_outside T).preimage (continuous_snd.comp (continuous_apply a))

theorem At_add (T : Finset (RamanujanSelberg.Pl K)) {x0 x : ι → RamanujanSelberg.Ad K} (h0 : x0 ∈ IntegralOffFinset T) : x0 + x ∈ IntegralOffFinset T ↔ x ∈ IntegralOffFinset T := by
  constructor
  · intro h w hw a
    exact (add_mem_cancel_left (show (x0 a).2 w ∈ w.adicCompletionIntegers K from h0 w hw a)).1
      (h w hw a : (x0 a).2 w + (x a).2 w ∈ w.adicCompletionIntegers K)
  · intro h w hw a
    exact (add_mem (show (x0 a).2 w ∈ w.adicCompletionIntegers K from h0 w hw a)
      (show (x a).2 w ∈ w.adicCompletionIntegers K from h w hw a) :
      (x0 a).2 w + (x a).2 w ∈ w.adicCompletionIntegers K)

def lift (T : Finset (RamanujanSelberg.Pl K)) (y : PartialAdelicVectors K ι T) : ι → RamanujanSelberg.Ad K := fun a => (y.1 a, finOf T fun w => y.2 w a)

theorem lift_mem (T : Finset (RamanujanSelberg.Pl K)) (y : PartialAdelicVectors K ι T) : lift T y ∈ IntegralOffFinset T := by
  intro w hw a
  exact finOf_int T (fun w => y.2 w a) w hw

theorem partialProjection_lift (T : Finset (RamanujanSelberg.Pl K)) (y : PartialAdelicVectors K ι T) : pr T (lift T y) = y := by
  refine Prod.ext rfl ?_
  funext w a
  exact finOf_apply T (fun w => y.2 w a) w

theorem isOpen_Ob (w : RamanujanSelberg.Pl K) : IsOpen (IntegralVectorsAt ι w) := by
  have e : IntegralVectorsAt ι w = ⋂ a, (fun z : ι → w.adicCompletion K => z a) ⁻¹' {x | Valued.v x ≤ 1} := by
    ext z; simp [IntegralVectorsAt]
  rw [e]; exact isOpen_iInter_of_finite fun a => (int_open w).preimage (continuous_apply a)

theorem isClosed_Ob (w : RamanujanSelberg.Pl K) : IsClosed (IntegralVectorsAt ι w) := by
  have e : IntegralVectorsAt ι w = ⋂ a, (fun z : ι → w.adicCompletion K => z a) ⁻¹' {x | Valued.v x ≤ 1} := by
    ext z; simp [IntegralVectorsAt]
  rw [e]; exact isClosed_iInter fun a => (int_closed w).preimage (continuous_apply a)

theorem E0_subset_pi (K0 : Set (ι → InfiniteAdeleRing K)) :
    (E0 K0 : Set (ι → RamanujanSelberg.Ad K)) ⊆ Set.univ.pi fun a => ((fun z => z a) '' K0) ×ˢ
      {f : FiniteAdeleRing (𝓞 K) K | ∀ v, Valued.v (f v) ≤ 1} :=
  fun x hx a _ => ⟨⟨_, hx.1, rfl⟩, fun v => hx.2 v a⟩

theorem isCompact_pi_image_prod_integral (K0 : Set (ι → InfiniteAdeleRing K)) (hK : IsCompact K0) :
    IsCompact (Set.univ.pi fun a => ((fun z : ι → InfiniteAdeleRing K => z a) '' K0) ×ˢ
      {f : FiniteAdeleRing (𝓞 K) K | ∀ v, Valued.v (f v) ≤ 1}) :=
  isCompact_univ_pi fun a => (hK.image (continuous_apply a)).prod isOpen_isCompact_integral_finiteAdeles.2

theorem isOpen_interior_integral_subset_E0 (K0 : Set (ι → InfiniteAdeleRing K)) :
    IsOpen {x : ι → RamanujanSelberg.Ad K | (fun a => (x a).1) ∈ interior K0 ∧ ∀ a, ∀ w, Valued.v ((x a).2 w) ≤ 1} ∧
    {x : ι → RamanujanSelberg.Ad K | (fun a => (x a).1) ∈ interior K0 ∧ ∀ a, ∀ w, Valued.v ((x a).2 w) ≤ 1} ⊆ E0 K0 := by
  constructor
  · have e : {x : ι → RamanujanSelberg.Ad K | (fun a => (x a).1) ∈ interior K0 ∧ ∀ a, ∀ w, Valued.v ((x a).2 w) ≤ 1} =
        (fun x : ι → RamanujanSelberg.Ad K => fun a => (x a).1) ⁻¹' interior K0 ∩
          ⋂ a, (fun x : ι → RamanujanSelberg.Ad K => (x a).2) ⁻¹' {f | ∀ v, Valued.v (f v) ≤ 1} := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    rw [e]
    exact (isOpen_interior.preimage (continuous_pi fun a => continuous_fst.comp (continuous_apply a))).inter
      (isOpen_iInter_of_finite fun a => isOpen_isCompact_integral_finiteAdeles.1.preimage (continuous_snd.comp (continuous_apply a)))
  · exact fun x hx => ⟨interior_subset hx.1, fun w a => hx.2 a w⟩

end ArtinGaloisProofs.AdelicFubiniFiniteComponents
