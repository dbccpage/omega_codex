import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TameRamificationKilling.TameField
noncomputable section
namespace ArtinAllFieldsProofs.TameRamificationKillingField
open Polynomial ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
open scoped IntermediateField

variable {p : ℕ} [hp : Fact p.Prime]


theorem deg_le_of_fixed (𝒦 : IntermediateField ℚ_[p] (PadicAlgCl p)) {Q : Type} [Group Q] [Finite Q]
    (f : 𝒦.fixingSubgroup →* Q) {x : (PadicAlgCl p)} (hx : ∀ g ∈ f.ker, (g : Gal((PadicAlgCl p)/ℚ_[p])) x = x) :
    (minpoly 𝒦 x).natDegree ≤ Nat.card Q := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  have hint : IsIntegral 𝒦 x := Algebra.IsIntegral.isIntegral x
  set P := (minpoly 𝒦 x).map (algebraMap 𝒦 (PadicAlgCl p)) with hP
  have hPm : P.Monic := (minpoly.monic hint).map _
  have hs : P.Splits := IsAlgClosed.splits P
  have hsep : P.Separable := Polynomial.Separable.map (Algebra.IsSeparable.isSeparable 𝒦 x)
  have hnd : P.roots.Nodup := nodup_roots hsep
  have hdeg : (minpoly 𝒦 x).natDegree = P.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← Splits.natDegree_eq_card_roots hs, hP,
      (minpoly.monic hint).natDegree_map]
  have hconj : ∀ y ∈ P.roots.toFinset, ∃ g : 𝒦.fixingSubgroup, (g : Gal((PadicAlgCl p)/ℚ_[p])) x = y := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hPm.ne_zero, IsRoot, hP, eval_map_algebraMap] at hy
    have h1 : minpoly 𝒦 y = minpoly 𝒦 x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hy (minpoly.monic hint)).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := 𝒦) (PadicAlgCl p)).1 h1
    refine ⟨(IntermediateField.fixingSubgroupEquiv 𝒦).symm σ, ?_⟩
    rw [← hσ]
    rfl
  choose! c hc using hconj
  rw [hdeg, Nat.card_eq_fintype_card]
  refine Finset.card_le_card_of_injOn (fun y => f (c y)) (fun y _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  intro y hy y' hy' hyy
  have hk : (c y')⁻¹ * c y ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    simp only at hyy
    rw [hyy, inv_mul_cancel]
  have h2 := hx _ hk
  rw [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply, AlgEquiv.aut_inv] at h2
  have h3 := congrArg (fun z => (c y' : Gal((PadicAlgCl p)/ℚ_[p])) z) h2
  simp only [AlgEquiv.apply_symm_apply] at h3
  rw [← hc y hy, ← hc y' hy', h3]

theorem natDegree_minpoly_le_of_fixed_by_ker (𝒦 : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] 𝒦] {Q : Type} [Group Q]
    [Finite Q] (f : 𝒦.fixingSubgroup →* Q) {x : (PadicAlgCl p)} (hx : ∀ g ∈ f.ker, (g : Gal((PadicAlgCl p)/ℚ_[p])) x = x) :
    (minpoly ℚ_[p] x).natDegree ≤ Module.finrank ℚ_[p] 𝒦 * Nat.card Q :=
  (deg_tower 𝒦 x x (IntermediateField.mem_adjoin_simple_self _ _)).trans
    (Nat.mul_le_mul_left _ (deg_le_of_fixed 𝒦 f hx))

end ArtinAllFieldsProofs.TameRamificationKillingField
