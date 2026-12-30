import Gln.ArtinConjecture.GaloisFields.Adeles.FourierUniqueness.Characters
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.AdelicFourierUniqueness
variable {K : Type} [Field K] [NumberField K] {χ : AddChar (RamanujanSelberg.Ad K) ℂ} {κ : Type} [Fintype κ]

set_option maxHeartbeats 800000 in
theorem IsNondegenerateAdeleClassChar.complete (h : IsNondegenerateAdeleClassChar χ) {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {p : X → κ → RamanujanSelberg.Ad K} (hp : ∀ g : (κ → RamanujanSelberg.Ad K) → ℂ, Continuous g → AEStronglyMeasurable (fun u => g (p u)) μ)
    {f : (κ → RamanujanSelberg.Ad K) → ℂ} (fc : Continuous f)
    (fp : ∀ (q : κ → K) x, f ((fun i => algebraMap K (RamanujanSelberg.Ad K) (q i)) + x) = f x)
    (h0 : ∀ ξ, ∫ u, f (p u) * ch χ ξ (p u) ∂μ = 0) : ∫ u, f (p u) * conj (f (p u)) ∂μ = 0 := by
  classical
  let L : AddSubgroup (κ → RamanujanSelberg.Ad K) :=
    { carrier := {x | ∀ ξ, ch χ ξ x = 1}
      zero_mem' := fun ξ => by simp [ch]
      add_mem' := fun a b ξ => by rw [ch_add_right₂, a ξ, b ξ, one_mul]
      neg_mem' := fun {x} a ξ => by simpa [ch] using a (-ξ) }
  have Lr : ∀ x ∈ L, ∃ q : κ → K, x = fun i => algebraMap K (RamanujanSelberg.Ad K) (q i) := fun x hx => by
    choose q hq using fun i => h.perp (x := x i) fun a => by
      have := hx (Pi.single i a)
      rwa [ch, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
        Pi.single_eq_same] at this
    exact ⟨q, funext hq⟩
  have : IsClosed (L : Set (κ → RamanujanSelberg.Ad K)) := by
    show IsClosed {x | ∀ ξ, ch χ ξ x = 1}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ξ => isClosed_eq (h.continuous_ch₅ ξ) continuous_const
  let Q := (κ → RamanujanSelberg.Ad K) ⧸ L
  have : CompactSpace Q := by
    obtain ⟨C, c1, c3⟩ := cocpt (K := K)
    choose r hr using c3
    refine ⟨((isCompact_univ_pi fun _ : κ => c1).image QuotientAddGroup.continuous_mk).of_isClosed_subset
      isClosed_univ fun y _ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨x + fun i => algebraMap K (RamanujanSelberg.Ad K) (r (x i)), fun i _ => hr _,
      QuotientAddGroup.mk_add_of_mem _ fun ξ => h.ch_algebraMap_eq_one _ _⟩
  have lift : ∀ g : (κ → RamanujanSelberg.Ad K) → ℂ, Continuous g →
      (∀ (q : κ → K) x, g ((fun i => algebraMap K (RamanujanSelberg.Ad K) (q i)) + x) = g x) →
      ∃ G : C(Q, ℂ), ∀ x, G (QuotientAddGroup.mk x) = g x := fun g gc gp =>
    ⟨⟨Quotient.lift g fun a b e => by
      obtain ⟨q, hq⟩ := Lr _ (QuotientAddGroup.leftRel_apply.1 e)
      rw [← gp q a, ← hq]; congr 1; abel, gc.quotient_lift _⟩, fun _ => rfl⟩
  choose e he using fun ξ : κ → K => lift (ch χ ξ) (h.continuous_ch₅ ξ) fun q x => by rw [ch_add_right₂, h.ch_algebraMap_eq_one, one_mul]
  obtain ⟨G, hG⟩ := lift f fc fp
  have ext : ∀ a b : C(Q, ℂ), (∀ x, a (QuotientAddGroup.mk x) = b (QuotientAddGroup.mk x)) → a = b := fun a b k =>
    ContinuousMap.ext fun y => by obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y; exact k x
  have em : ∀ a b, e a * e b = e (a + b) := fun a b => ext _ _ fun x => by simp [he, ch_add_left₂]
  have es : ∀ a, star (e a) = e (-a) := fun a => ext _ _ fun x => by simp [he, h.ch_neg_eq_conj₂]
  let A : StarSubalgebra ℂ C(Q, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (Set.range e)
      star_mem' := by
        show Algebra.adjoin ℂ (Set.range e) ≤ star (Algebra.adjoin ℂ (Set.range e))
        refine Algebra.adjoin_le ?_
        rintro - ⟨a, rfl⟩
        exact Algebra.subset_adjoin ⟨-a, (es a).symm⟩ }
  have sp : Subalgebra.toSubmodule A.toSubalgebra = Submodule.span ℂ (Set.range e) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨0, ext _ _ fun x => by simp [he, ch_zero_left₂]⟩ ?_ hx
    rintro - - - - ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (em a b).symm⟩
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun x y hxy => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    by_contra! k
    refine hxy (QuotientAddGroup.eq.2 fun ξ => ?_)
    have := k _ ⟨e ξ, Algebra.subset_adjoin ⟨ξ, rfl⟩, rfl⟩
    simp only [he] at this
    have h2 := ch_add_right₂ (χ := χ) ξ x (-x + y)
    rw [add_neg_cancel_left, ← this] at h2
    exact (mul_left_cancel₀ (h.ne _) (h2.symm.trans (mul_one _).symm))
  have ig : ∀ a : C(Q, ℂ), Integrable (fun u => a (QuotientAddGroup.mk (p u))) μ := fun a =>
    Integrable.of_bound (hp _ (a.continuous.comp QuotientAddGroup.continuous_mk)) ‖a‖
      (.of_forall fun _ => a.norm_coe_le_norm _)
  let T : C(Q, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun a => ∫ u, (G * a) (QuotientAddGroup.mk (p u)) ∂μ
      map_add' := fun a b => by rw [← integral_add (ig _) (ig _)]; simp [mul_add]
      map_smul' := fun c a => by
        rw [mul_smul_comm, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]; rfl }
  have Tc : Continuous T := (T.mkContinuous (‖G‖ * μ.real Set.univ) fun a =>
    (norm_integral_le_of_norm_le_const (.of_forall fun u => ((G * a).norm_coe_le_norm _).trans
      (norm_mul_le _ _))).trans_eq (by ring)).continuous
  have z : ∀ a ∈ closure (A : Set C(Q, ℂ)), T a = 0 := fun a ha =>
    closure_minimal (t := {a | T a = 0}) (fun a ha => by
      have : a ∈ Submodule.span ℂ (Set.range e) := sp ▸ ha
      exact Submodule.span_le (p := LinearMap.ker T) |>.2 (by
        rintro - ⟨ξ, rfl⟩; simpa [T, hG, he] using h0 ξ) this) (isClosed_eq Tc continuous_const) ha
  simpa [T, hG] using z (star G) (show star G ∈ A.topologicalClosure by rw [top]; trivial)
end ArtinGaloisProofs.AdelicFourierUniqueness
