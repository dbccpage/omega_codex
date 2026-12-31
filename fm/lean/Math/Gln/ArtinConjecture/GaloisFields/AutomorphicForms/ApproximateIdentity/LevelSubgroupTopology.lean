import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.LevelSubgroup
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdelicApproximationCoords
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey ArtinGalois.AutomorphicAnalyticInputs

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem cpt_cont (v : RamanujanSelberg.Pl k) : Continuous (cpt (N := r) v) := by
  have : Continuous (fun a : RamanujanSelberg.Ad k => a.2 v) :=
    (RestrictedProduct.continuous_eval v).comp continuous_snd
  exact Continuous.units_map _ (Continuous.matrix_map continuous_id this)

theorem isOpen_O (v : RamanujanSelberg.Pl k) : IsOpen ((v.adicCompletionIntegers k : Set (v.adicCompletion k))) :=
  Valued.isOpen_valuationSubring _

theorem isOpen_integralFiniteAdeles₂ :
    IsOpen {a : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k | ∀ v, a v ∈ v.adicCompletionIntegers k} :=
  RestrictedProduct.isOpen_forall_mem (fun v => isOpen_O v)

theorem one_snd_mem (i j : Fin r) (v : RamanujanSelberg.Pl k) :
    (((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).2 v) ∈ v.adicCompletionIntegers k := by
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq]; exact one_mem _
  · rw [Matrix.one_apply_ne h]; exact zero_mem _

theorem cong_of {v : RamanujanSelberg.Pl k} {L : ℕ} (hL : 0 < L) {a : v.adicCompletion k}
    (h : a * ((L : ℕ) : v.adicCompletion k)⁻¹ ∈ v.adicCompletionIntegers k) :
    Valued.v a ≤ Valued.v ((L : ℕ) : v.adicCompletion k) := by
  have hL0 : ((L : ℕ) : v.adicCompletion k) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have h1 := (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 h
  rw [map_mul, map_inv₀] at h1
  have hv0 : Valued.v ((L : ℕ) : v.adicCompletion k) ≠ 0 := (Valuation.ne_zero_iff _).2 hL0
  calc Valued.v a = Valued.v a * (Valued.v ((L : ℕ) : v.adicCompletion k))⁻¹ * Valued.v ((L : ℕ) : v.adicCompletion k) := by
        rw [inv_mul_cancel_right₀ hv0]
    _ ≤ 1 * Valued.v ((L : ℕ) : v.adicCompletion k) := mul_le_mul' h1 le_rfl
    _ = _ := one_mul _

theorem cont_snd : Continuous (fun a : RamanujanSelberg.Ad k => a.2) := continuous_snd

theorem isOpen_adelicLevelSubgroup₂ (Sg : Finset (RamanujanSelberg.Pl k)) {L : ℕ} (hL : 0 < L) : IsOpen (AdelicLevelSubgroup r Sg L : Set (RamanujanSelberg.G k r)) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  let Oh : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) := {a | ∀ v, a v ∈ v.adicCompletionIntegers k}
  let S1 : Set (RamanujanSelberg.G k r) := ⋂ i, ⋂ j, (fun y : RamanujanSelberg.G k r => (y.val i j).2) ⁻¹' Oh
  let S2 : Set (RamanujanSelberg.G k r) := ⋂ i, ⋂ j, (fun y : RamanujanSelberg.G k r => ((y⁻¹).val i j).2) ⁻¹' Oh
  let S3 : Set (RamanujanSelberg.G k r) := ⋂ v ∈ Sg, ⋂ i, ⋂ j,
    (fun y : RamanujanSelberg.G k r => ((cpt v y).val - 1) i j * ((L : ℕ) : v.adicCompletion k)⁻¹) ⁻¹'
      (v.adicCompletionIntegers k : Set (v.adicCompletion k))
  have hN : IsOpen (S1 ∩ S2 ∩ S3) := by
    refine (IsOpen.inter ?_ ?_).inter ?_
    · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_integralFiniteAdeles₂.preimage (cont_snd.comp (Units.continuous_val.matrix_elem i j))
    · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_integralFiniteAdeles₂.preimage (cont_snd.comp (Units.continuous_coe_inv.matrix_elem i j))
    · refine isOpen_biInter_finset fun v _ => isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      refine (isOpen_O v).preimage ?_
      exact ((((Units.continuous_val.comp (cpt_cont v)).sub continuous_const).matrix_elem i j).mul continuous_const)
  have h1 : (1 : RamanujanSelberg.G k r) ∈ S1 ∩ S2 ∩ S3 := by
    simp only [S1, S2, S3, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    refine ⟨⟨fun i j v => one_snd_mem i j v, fun i j v => ?_⟩, fun v _ i j => ?_⟩
    · rw [inv_one]; exact one_snd_mem i j v
    · simp
  refine Filter.mem_of_superset (hN.mem_nhds h1) ?_
  intro y hy
  simp only [S1, S2, S3, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage] at hy
  obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
  have hko : ∀ v, cpt v y ∈ RamanujanSelberg.KO v r := fun v =>
    (ArtinGaloisProofs.HeckeLevelConjugation.mem_integralGL_iff_entries₂ v r).2 ⟨fun i j => hy1 i j v, fun i j => by rw [← map_inv]; exact hy2 i j v⟩
  rw [SetLike.mem_coe, mem_adelicLevelSubgroup₂]
  intro v
  unfold LocalLevelSubgroup₅
  split_ifs with hv
  · exact ⟨hko v, fun i j => cong_of hL (hy3 v hv i j)⟩
  · exact hko v

theorem isClosed_UU (Sg : Finset (RamanujanSelberg.Pl k)) {L : ℕ} (hL : 0 < L) : IsClosed (AdelicLevelSubgroup r Sg L : Set (RamanujanSelberg.G k r)) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_adelicLevelSubgroup₂ Sg hL)

theorem isCompact_integralFiniteAdeles₂ :
    IsCompact {a : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k | ∀ v, a v ∈ v.adicCompletionIntegers k} := by
  have : ∀ v : RamanujanSelberg.Pl k, CompactSpace (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
    fun v => isCompact_iff_compactSpace.1 (ArtinGaloisProofs.LevelSubgroupCompactOpen.int_compact v)
  have h := RestrictedProduct.range_structureMap (fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
    (fun v : RamanujanSelberg.Pl k => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) (𝓕 := Filter.cofinite)
  have hc := isCompact_range (RestrictedProduct.isEmbedding_structureMap (R := fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
    (A := fun v : RamanujanSelberg.Pl k => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) (𝓕 := Filter.cofinite)).continuous
  rw [h] at hc
  exact hc

section arch
variable [IsTotallyComplex k]

theorem prod_ite {M : Type} [Monoid M] (q : InfinitePlace k) (f : InfinitePlace k → M) :
    ∀ l : List (InfinitePlace k), l.Nodup → (l.map fun p => if q = p then f p else 1).prod = if q ∈ l then f q else 1 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro hl
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2]
    by_cases h : q = a
    · subst h; simp [hl.1]
    · simp [h]

def arch (A : InfinitePlace k → GL (Fin r) ℂ) : RamanujanSelberg.G k r :=
  ((Finset.univ : Finset (InfinitePlace k)).toList.map fun p => complexPlaceInclusion₂ p (A p)).prod

theorem complexComponentGL_arch (A : InfinitePlace k → GL (Fin r) ℂ) (q : InfinitePlace k) : complexComponentGL r q (arch A) = A q := by
  unfold arch
  rw [map_list_prod, List.map_map]
  have : (complexComponentGL r q ∘ fun p => complexPlaceInclusion₂ p (A p)) = fun p => if q = p then A p else 1 := by
    funext p; simp [complexComponentGL_complexEmbedding]
  rw [this, prod_ite q A _ (Finset.nodup_toList _)]
  simp

theorem component_complexEmbedding (v : RamanujanSelberg.Pl k) (p : InfinitePlace k) (A : GL (Fin r) ℂ) : cpt v (complexPlaceInclusion₂ p A) = 1 := by
  ext i j
  rw [cpt_val, jC_val_apply, ad_snd_add,
    show (ιp p (A.val i j - (1 : Matrix (Fin r) (Fin r) ℂ) i j)).2 v = 0 from rfl, add_zero]
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply, ad_snd_one]
  · simp [Matrix.one_apply, hij, ad_snd_zero]

theorem cpt_arch (v : RamanujanSelberg.Pl k) (A : InfinitePlace k → GL (Fin r) ℂ) : cpt v (arch A) = 1 := by
  unfold arch
  rw [map_list_prod, List.map_map]
  have : (cpt v ∘ fun p => complexPlaceInclusion₂ p (A p)) = fun _ => 1 := by funext p; simp [component_complexEmbedding]
  rw [this]
  simp

theorem arch_cont : Continuous (arch : (InfinitePlace k → GL (Fin r) ℂ) → RamanujanSelberg.G k r) := by
  unfold arch
  exact continuous_list_prod _ fun p _ => (continuous_complexPlaceEmbedding₄ p).comp (continuous_apply p)

theorem arch_one : arch (1 : InfinitePlace k → GL (Fin r) ℂ) = 1 := by
  unfold arch
  simp

theorem infinitePart_eq_one_of_complexComponentGL {u : RamanujanSelberg.G k r} (h : ∀ q, complexComponentGL r q u = 1) : pI r u = 1 := by
  rw [infinitePart_eq_one_iff]
  intro i j
  funext q
  have e : (u.val i j).1 q = (ec q).symm ((complexComponentGL r q u).val i j) := by
    rw [show (complexComponentGL r q u).val i j = ec q ((u.val i j).1 q) from rfl, RingEquiv.symm_apply_apply]
  rw [e, h q]
  by_cases hij : i = j
  · subst hij; simp; rfl
  · simp [hij]; rfl

theorem decomp (y : RamanujanSelberg.G k r) :
    pI r ((arch fun p => complexComponentGL r p y)⁻¹ * y) = 1 ∧ ∀ v, cpt v ((arch fun p => complexComponentGL r p y)⁻¹ * y) = cpt v y := by
  refine ⟨infinitePart_eq_one_of_complexComponentGL fun q => ?_, fun v => ?_⟩
  · rw [map_mul, map_inv, complexComponentGL_arch, inv_mul_cancel]
  · rw [map_mul, map_inv, cpt_arch, inv_one, one_mul]

end arch

end ArtinGaloisProofs.AdelicApproximationCoords
