import Gln.AnabelianGeometry.Foundations.GroupTheory.OrbitSums.Stabilizers
noncomputable section
open Classical MulAction
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

theorem orbit_smul_eq_image {Z X : Type} [CommGroup Z] [MulAction Z X] (U : Subgroup Z) (z : Z) (x : X) :
    orbit U (z • x) = (fun y => z • y) '' orbit U x := by
  ext y
  simp only [mem_orbit_iff, Set.mem_image]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u • x, ⟨u, rfl⟩, by rw [Subgroup.smul_def, Subgroup.smul_def, smul_smul, smul_smul, mul_comm]⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, by rw [Subgroup.smul_def, Subgroup.smul_def, smul_smul, smul_smul, mul_comm]⟩

theorem ncard_orbit_smul {Z X : Type} [CommGroup Z] [MulAction Z X] (U : Subgroup Z) (z : Z) (x : X) :
    (orbit U (z • x)).ncard = (orbit U x).ncard := by
  rw [orbit_smul_eq_image, Set.ncard_image_of_injective _ (MulAction.injective z)]

theorem orbitSumFreeComplement_holds : OrbitSumFreeComplement := by
  intro Z X D Om _ _ _ _ q v f hq hf hv
  obtain ⟨⟨hinv, T, hT⟩, hst⟩ := hf
  obtain ⟨R0, hR1, hR2⟩ := exists_finset_orbit_representatives (G := Z) f T hT
  set R := R0.filter (fun r => f r ≠ 0) with hRd
  have hR1' : ∀ r1 ∈ R, ∀ r2 ∈ R, ∀ g : Z, g • r1 = r2 → r1 = r2 := fun r1 h1 r2 h2 =>
    hR1 r1 (Finset.mem_filter.1 h1).1 r2 (Finset.mem_filter.1 h2).1
  have hR2' : ∀ x, f x ≠ 0 → ∃ g : Z, g • x ∈ R := fun x hx => by
    obtain ⟨g, hg⟩ := hR2 x hx
    exact ⟨g, Finset.mem_filter.2 ⟨hg, by rw [hinv]; exact hx⟩⟩
  have hos : os q.ker f = ∑ r ∈ R, f r * ((orbit q.ker r).ncard : Om) := by
    unfold os
    refine finsum_orbit_eq_sum_representatives (G := Z) (fun x => f x * ((orbit q.ker x).ncard : Om)) ?_ R hR1' ?_
    · intro g x
      rw [hinv, ncard_orbit_smul]
    · intro x hx
      exact hR2' x (fun h => hx (by simp [h]))
  choose cz hcz using fun r : X => hq (v r)⁻¹
  have hvx : ∀ r, v (cz r • r) = 1 := fun r => by rw [hv, hcz, inv_mul_cancel]
  have hfx : ∀ r, f (cz r • r) = f r := fun r => hinv _ _
  have hfin : ∀ r ∈ R, (orbit q.ker (cz r • r)).Finite := fun r hr =>
    (hst _ (by rw [hfx]; exact (Finset.mem_filter.1 hr).2)).2
  let ofin : X → Finset X := fun r =>
    if h : (orbit q.ker (cz r • r)).Finite then h.toFinset else ∅
  have hofin : ∀ r ∈ R, ∀ x, x ∈ ofin r ↔ x ∈ orbit q.ker (cz r • r) := by
    intro r hr x
    simp [ofin, dif_pos (hfin r hr)]
  have hon : ∀ r, ∀ y ∈ orbit q.ker (cz r • r), v y = 1 ∧ f y = f r := by
    intro r y hy
    obtain ⟨u, rfl⟩ := mem_orbit_iff.1 hy
    rw [Subgroup.smul_def, hv, hvx, hinv, hfx, MonoidHom.mem_ker.1 u.2, one_mul]
    exact ⟨rfl, rfl⟩
  have hsub : ∀ x, v x = 1 → f x ≠ 0 → ∃ r ∈ R, x ∈ orbit q.ker (cz r • r) := by
    intro x hx1 hx0
    obtain ⟨g, hg⟩ := hR2' x hx0
    refine ⟨g • x, hg, ?_⟩
    have hu : q (g⁻¹ * (cz (g • x))⁻¹) = 1 := by
      rw [map_mul, map_inv, map_inv, hcz, hv, hx1, mul_one, inv_inv, inv_mul_cancel]
    refine mem_orbit_iff.2 ⟨⟨g⁻¹ * (cz (g • x))⁻¹, MonoidHom.mem_ker.2 hu⟩, ?_⟩
    rw [Subgroup.smul_def, smul_smul, smul_smul]
    simp
  let s : Finset X := R.biUnion ofin
  have hs1 : {x | v x = 1} ∩ Function.support f = ↑s ∩ Function.support f := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.mem_coe, s,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨h1, h0⟩
      obtain ⟨r, hr, hx⟩ := hsub x h1 h0
      exact ⟨⟨r, hr, (hofin r hr x).2 hx⟩, h0⟩
    · rintro ⟨⟨r, hr, hx⟩, h0⟩
      exact ⟨(hon r x ((hofin r hr x).1 hx)).1, h0⟩
  refine ⟨Set.Finite.subset s.finite_toSet fun x hx => ?_, ?_⟩
  · have : x ∈ {x | v x = 1} ∩ Function.support f := ⟨hx.1, hx.2⟩
    rw [hs1] at this
    exact this.1
  · have e0 : (∑ᶠ (x) (_ : v x = 1), f x) = ∑ᶠ x ∈ {x | v x = 1}, f x := rfl
    rw [e0, finsum_mem_eq_sum_of_inter_support_eq f hs1, hos, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.sum_congr rfl fun x hx => (hon r x ((hofin r hr x).1 hx)).2, Finset.sum_const,
        nsmul_eq_mul, mul_comm]
      congr 2
      simp only [ofin, dif_pos (hfin r hr)]
      rw [← Set.ncard_eq_toFinset_card _ (hfin r hr), ncard_orbit_smul]
    · intro r1 h1 r2 h2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨u1, hu1⟩ := mem_orbit_iff.1 ((hofin r1 h1 y).1 hy1)
      obtain ⟨u2, hu2⟩ := mem_orbit_iff.1 ((hofin r2 h2 y).1 hy2)
      rw [Subgroup.smul_def, smul_smul] at hu1 hu2
      have e : ((u1 : Z) * cz r1) • r1 = ((u2 : Z) * cz r2) • r2 := hu1.trans hu2.symm
      exact hne (hR1' r1 h1 r2 h2 (((u2 : Z) * cz r2)⁻¹ * ((u1 : Z) * cz r1))
        (by rw [mul_smul, e, inv_smul_smul]))
