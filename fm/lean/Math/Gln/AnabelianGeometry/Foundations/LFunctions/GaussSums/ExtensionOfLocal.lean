import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.ExtensionStatement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem isHecke_inv_char {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type}
    [CommMonoid R] {M : Finset (B.HPlace ka K)} {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) :
    IsHecke M ch⁻¹ := by
  obtain ⟨⟨n, hn, hpow⟩, hc, hu⟩ := hch
  refine ⟨⟨n, hn, fun x => ?_⟩, fun x hx => ?_, fun x hx hM => ?_⟩
  · rw [MonoidHom.inv_apply, inv_pow, hpow, inv_one]
  · rw [MonoidHom.inv_apply, hc x hx, inv_one]
  · rw [MonoidHom.inv_apply, hu x hx hM, inv_one]

theorem epsilonRatioRootOfUnityLocal_of (hOv : EveryPlaceLiesOverPlace) (hLoc : LocalSumRatioRootOfUnity) : EpsilonRatioRootOfUnityLocal := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv N _ hNo hNi _ hlN C hC η M ch hH ka' _ hK' r
    hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' hg hcnt M' ch' hOK
  have hOv' := hOv l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH ka' hK' r
    hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' hg hcnt M' ch' hOK
  have hLoc' := hLoc l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH ka' hK' r
    hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' hg hcnt M' ch' hOK
  have hfK := finite_resP_of_isFunField hEnv.1
  have hfK' := finite_resP_of_isFunField hEnv'.1
  have hcond := hOK.1.2.2.1
  set f := HeckeConductorPlaces M ch with hf
  set f' := HeckeConductorPlaces M' ch' with hf'
  set n := C.index with hn
  set q : PadicAlgCl l := (Nat.card ka : PadicAlgCl l) with hq
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  set S : B.HPlace ka K → PadicAlgCl l := fun x => localResidueGaussSum ψ om pi K0 ch⁻¹ x with hS
  set S' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → PadicAlgCl l :=
    fun y => localResidueGaussSum ψ' om' pi' K0' ch'⁻¹ y with hS'
  have hS0 : ∀ x ∈ f, S x ≠ 0 := by
    intro x hx
    have := hfK x
    let _ : Fintype (PlaceResidueField ka K x) := Fintype.ofFinite _
    refine localResidueGaussSum_ne_zero hEnv.2.1 hEnv.2.2.2 hEnv.2.2.1 (isHecke_inv_char hH) x ?_
    rw [nCond_inv]; exact hx
  let Y : B.HPlace ka K → Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) := fun x => (hcnt x).1.toFinset
  have hY : ∀ x y, y ∈ Y x ↔ placeLiesOver₃ x y := fun x y => Set.Finite.mem_toFinset _
  have hbi : f' = f.biUnion Y := by
    ext y
    rw [Finset.mem_biUnion]
    constructor
    · intro hy
      obtain ⟨x, hxy⟩ := hOv' y
      exact ⟨x, (hcond x y hxy).1 hy, (hY x y).2 hxy⟩
    · rintro ⟨x, hx, hxy⟩
      exact (hcond x y ((hY x y).1 hxy)).2 hx
  have hdisj : (f : Set (B.HPlace ka K)).PairwiseDisjoint Y := by
    intro x1 _ x2 _ hne
    refine Finset.disjoint_left.2 fun y h1 h2 => hne ?_
    have e1 := (hY x1 y).1 h1
    have e2 := (hY x2 y).1 h2
    exact Subtype.ext (e1.symm.trans e2)
  have hsum : ∀ x, ∑ y ∈ Y x, r * y.deg / x.deg = n := by
    intro x
    have h := finsum_mem_eq_finite_toFinset_sum (fun y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) =>
      r * y.deg / x.deg) (hcnt x).1
    exact h.symm.trans (hcnt x).2
  have hprod : ∏ y ∈ f', S' y =
      (∏ x ∈ f, ∏ y ∈ Y x, (S' y / S x ^ (r * y.deg / x.deg))) * ∏ x ∈ f, S x ^ n := by
    rw [hbi, Finset.prod_biUnion hdisj, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [← hsum x, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (hS0 x hx))]
  have hP : ∃ k : ℕ, 0 < k ∧ (∏ x ∈ f, ∏ y ∈ Y x, (S' y / S x ^ (r * y.deg / x.deg))) ^ k = 1 :=
    exists_prod_pow_eq_one_of_exists_pow_eq_one _ _ fun x hx => exists_prod_pow_eq_one_of_exists_pow_eq_one _ _ fun y hy => hLoc' x y ((hY x y).1 hy) hx
  obtain ⟨n1, hn1, hpow1⟩ := hH.1
  obtain ⟨n2, hn2, hpow2⟩ := hOK.1.1.1
  have hc : ∃ k : ℕ, 0 < k ∧ ((ch⁻¹ (piE pi (-K0 - fD f)) : (PadicAlgCl l)ˣ) : PadicAlgCl l) ^ k = 1 :=
    exists_coe_unit_pow_eq_one _ n1 hn1 (by rw [MonoidHom.inv_apply, inv_pow, hpow1, inv_one])
  have hc' : ∃ k : ℕ, 0 < k ∧
      ((ch'⁻¹ (piE pi' (-K0' - fD f')) : (PadicAlgCl l)ˣ) : PadicAlgCl l) ^ k = 1 :=
    exists_coe_unit_pow_eq_one _ n2 hn2 (by rw [MonoidHom.inv_apply, inv_pow, hpow2, inv_one])
  have hA : epC g K0 om ψ pi M ch = q ^ (g - 1) *
      ((ch⁻¹ (piE pi (-K0 - fD f)) : (PadicAlgCl l)ˣ) : PadicAlgCl l) * ∏ x ∈ f, S x := by
    unfold epC; rw [heckeGaussSum_eq_prod_localResidueGaussSum ψ om pi K0 hfK ch⁻¹ (HeckeConductorPlaces M ch)]; ring
  have hA' : epC g' K0' om' ψ' pi' M' ch' = (q ^ (g - 1)) ^ n *
      ((ch'⁻¹ (piE pi' (-K0' - fD f')) : (PadicAlgCl l)ˣ) : PadicAlgCl l) * ∏ y ∈ f', S' y := by
    unfold epC; rw [heckeGaussSum_eq_prod_localResidueGaussSum ψ' om' pi' K0' hfK' ch'⁻¹ (HeckeConductorPlaces M' ch')]
    have hq' : ((Nat.card ka' : ℕ) : PadicAlgCl l) ^ (g' - 1) = (q ^ (g - 1)) ^ n := by
      rw [hcard, Nat.cast_pow, ← zpow_natCast, ← zpow_mul, hg, zpow_mul, ← zpow_natCast]
      rw [← zpow_mul, ← zpow_mul, mul_comm]
    rw [hq']; ring
  have hAne : ∏ x ∈ f, S x ≠ 0 := Finset.prod_ne_zero_iff.2 hS0
  have hcne : ((ch⁻¹ (piE pi (-K0 - fD f)) : (PadicAlgCl l)ˣ) : PadicAlgCl l) ≠ 0 := Units.ne_zero _
  have hQ : q ^ (g - 1) ≠ 0 := zpow_ne_zero _ hq0
  have key : epC g' K0' om' ψ' pi' M' ch' / epC g K0 om ψ pi M ch ^ n =
      ((ch'⁻¹ (piE pi' (-K0' - fD f')) : (PadicAlgCl l)ˣ) : PadicAlgCl l) *
        (∏ x ∈ f, ∏ y ∈ Y x, (S' y / S x ^ (r * y.deg / x.deg))) /
        ((ch⁻¹ (piE pi (-K0 - fD f)) : (PadicAlgCl l)ˣ) : PadicAlgCl l) ^ n := by
    rw [hA', hA, hprod, Finset.prod_pow]
    field_simp
    ring
  rw [key]
  exact exists_div_pow_eq_one_of_exists_pow_eq_one (exists_mul_pow_eq_one_of_exists_pow_eq_one hc' hP) (exists_pow_pow_eq_one_of_exists_pow_eq_one hc n)

end FunctionFieldLFunctionRoots
end G
end PadicSections
