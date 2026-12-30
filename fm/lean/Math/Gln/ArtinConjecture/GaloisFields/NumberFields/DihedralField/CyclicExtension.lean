import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.Cosets
set_option autoImplicit false
set_option maxHeartbeats 800000
open DworkFamily.St ArtinGalois.Data
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff mem_gal_sqrtField_iff₃ cc_inv cc_pos cc_neg complexConjugation_mem_gal_plusField gal_open gal_sup sq_sq conj_k)
noncomputable section
namespace ArtinGaloisProofs.DihedralCocycleKernel
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem mem_iff_fix (L : Fld) (x : Qb) : x ∈ L ↔ ∀ h ∈ Gal L, h x = x := by
  conv_lhs => rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact IntermediateField.mem_fixedField_iff _ _

section cyc
variable {c : AbsGaloisRat → ZMod p} (h : Coc d2 c)
  (hcont : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal d2.kp, ∀ g ∈ Gal d2.kp ⊓ Gal F1, c (a * g) = c a)
  {σ : AbsGaloisRat} (hσ : σ ∈ Gal d2.k') (hc : c σ = 1)
include hcont hσ hc

def cHom : Gal d2.k' →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd (c x)
  map_one' := by simp [dihedralCocycle_one h]
  map_mul' x y := by
    simp only [Subgroup.coe_mul]
    rw [dihedralCocycle_mul h (mem_gal_kp_of_mem_gal_kPrime x.2) (gal_k'_l1 x.2) (mem_gal_kp_of_mem_gal_kPrime y.2)]; rfl

theorem relIndex_p : (Gal (d2.k' ⊔ M0 d2 c h)).relIndex (Gal d2.k') = p := by
  have e : (Gal (d2.k' ⊔ M0 d2 c h)).subgroupOf (Gal d2.k') = (cHom h).ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, mem_sup_M0 h hcont, MonoidHom.mem_ker]
    change _ ↔ Multiplicative.ofAdd (c x) = 1
    rw [ofAdd_eq_one]
    exact ⟨fun hx => hx.2.2, fun hx => ⟨x.2, mem_gal_kp_of_mem_gal_kPrime x.2, hx⟩⟩
  unfold Subgroup.relIndex
  rw [e, Subgroup.index_ker]
  have : (cHom h).range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro y
    refine ⟨⟨σ ^ (Multiplicative.toAdd y).val, (Gal d2.k').pow_mem hσ _⟩, ?_⟩
    change Multiplicative.ofAdd (c (σ ^ (Multiplicative.toAdd y).val)) = y
    rw [dihedralCocycle_pow h (mem_gal_kp_of_mem_gal_kPrime hσ) (gal_k'_l1 hσ), hc, mul_one, ZMod.natCast_zmod_val]; rfl
  rw [this, Subgroup.card_top]
  change Nat.card (ZMod p) = p
  rw [Nat.card_zmod]

theorem finrank_kPrime_sup_M0 : Module.finrank ℚ ↥(d2.k' ⊔ M0 d2 c h : Fld) = p * Module.finrank ℚ d2.k' := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.finrank_eq_fixingSubgroup_index]
  change (Gal (d2.k' ⊔ M0 d2 c h)).index = p * (Gal d2.k').index
  rw [← Subgroup.relIndex_mul_index (gal_mono le_sup_left), relIndex_p h hcont hσ hc]

theorem cycExt : CycExt p d2.k' (d2.k' ⊔ M0 d2 c h) := by
  have := fd_M0 h hcont
  refine ⟨le_sup_left, inferInstance, finrank_kPrime_sup_M0 h hcont hσ hc, fun g hg x hx => ?_, σ, hσ, fun g hg => ?_⟩
  · rw [mem_iff_fix] at hx ⊢
    intro t ht
    have htk : t ∈ Gal d2.k' := gal_mono le_sup_left ht
    have hm : g⁻¹ * t * g ∈ Gal (d2.k' ⊔ M0 d2 c h) := by
      rw [mem_sup_M0 h hcont] at ht ⊢
      have hgi := (Gal d2.k').inv_mem hg
      have h1 : g⁻¹ * t ∈ Gal d2.k' := (Gal d2.k').mul_mem hgi htk
      refine ⟨(Gal d2.k').mul_mem h1 hg, mem_gal_kp_of_mem_gal_kPrime ((Gal d2.k').mul_mem h1 hg), ?_⟩
      rw [dihedralCocycle_mul h (mem_gal_kp_of_mem_gal_kPrime h1) (gal_k'_l1 h1) (mem_gal_kp_of_mem_gal_kPrime hg), dihedralCocycle_mul h (mem_gal_kp_of_mem_gal_kPrime hgi) (gal_k'_l1 hgi) (mem_gal_kp_of_mem_gal_kPrime htk),
        dihedralCocycle_inv h (mem_gal_kp_of_mem_gal_kPrime hg) (gal_k'_l1 hg), ht.2.2]
      ring
    have e := hx _ hm
    simp only [AlgEquiv.mul_apply] at e
    have e2 := congrArg g e
    simpa using e2
  · refine ⟨(c g).val, fun x hx => ?_⟩
    have hm : (σ ^ (c g).val)⁻¹ * g ∈ Gal (d2.k' ⊔ M0 d2 c h) := by
      rw [mem_sup_M0 h hcont]
      have hi : (σ ^ (c g).val)⁻¹ ∈ Gal d2.k' := (Gal d2.k').inv_mem ((Gal d2.k').pow_mem hσ _)
      refine ⟨(Gal d2.k').mul_mem hi hg, mem_gal_kp_of_mem_gal_kPrime ((Gal d2.k').mul_mem hi hg), ?_⟩
      rw [c_inv_pow_mul h hσ hc _ (mem_gal_kp_of_mem_gal_kPrime hg)]; simp
    have e := gal_iff.1 hm x hx
    simp only [AlgEquiv.mul_apply] at e
    have e2 := congrArg (σ ^ (c g).val) e
    simpa using e2
end cyc

theorem q_pos {q : ℕ} (hq : q.Prime) : (0 : ℚ) < q := by exact_mod_cast hq.pos

theorem cc_same {cc cc' : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement cc) (hc' : RegularReciprocity.St.IsComplexConjugationElement cc') {a : ℚ} (ha : a ≠ 0) :
    (cc'⁻¹ * cc) ∈ Gal (sqrtF a) := by
  rw [mem_gal_sqrtField_iff₃, AlgEquiv.mul_apply, cc_inv hc']
  rcases lt_or_gt_of_ne ha with ha | ha
  · rw [cc_neg hc ha, map_neg, cc_neg hc' ha, neg_neg]
  · rw [cc_pos hc ha, cc_pos hc' ha]

section cm
variable {c : AbsGaloisRat → ZMod p} (h : Coc d2 c)
  (hcont : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal d2.kp, ∀ g ∈ Gal d2.kp ⊓ Gal F1, c (a * g) = c a)
  (h7 : 7 ≤ p)
include hcont h7

theorem cc_M0 {cc : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement cc) : cc ∈ Gal (M0 d2 c h) := by
  rw [gal_M0 h hcont]; exact cc_ker h h7 hc

theorem totReal_M0 : TotReal (M0 d2 c h) := fun cc hc x hx => gal_iff.1 (cc_M0 h hcont h7 hc) x hx


theorem cmGal : IsCMSubfield (d2.k ⊔ M0 d2 c h) := by
  have hq1 : (-(d2.q1 : ℚ)) < 0 := by have := q_pos d2.prime.1; linarith
  refine ⟨fun cc hc => ⟨ArtinGalois.Data.sq (-(d2.q1 : ℚ)), ?_, ?_⟩, fun cc hc x hx => ?_, fun cc cc' hc hc' x hx => ?_⟩
  · refine le_sup_left (a := d2.k) ?_
    unfold I2.k
    exact le_sup_left (a := d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) (le_sup_left (a := d2.E) (by unfold I2.E; exact sq_mem))
  · rw [cc_neg hc hq1]
    intro e
    have e2 : (2 : Qb) * ArtinGalois.Data.sq (-(d2.q1 : ℚ)) = 0 := by linear_combination -e
    have hsq := sq_sq (-(d2.q1 : ℚ))
    rcases mul_eq_zero.1 e2 with h2 | h2
    · norm_num at h2
    · rw [h2] at hsq
      have : (algebraMap ℚ Qb) (-(d2.q1 : ℚ)) ≠ 0 := by
        rw [map_ne_zero]; linarith
      exact this (by rw [← hsq]; ring)
  · rw [mem_iff_fix] at hx ⊢
    intro t ht
    have hm : cc⁻¹ * t * cc ∈ Gal (d2.k ⊔ M0 d2 c h) := by
      rw [gal_sup] at ht ⊢
      refine ⟨conj_k ht.1, ?_⟩
      have hcm := cc_M0 h hcont h7 hc
      exact (Gal _).mul_mem ((Gal _).mul_mem ((Gal _).inv_mem hcm) ht.2) hcm
    have e := hx _ hm
    simp only [AlgEquiv.mul_apply] at e
    have e2 := congrArg cc e
    simpa using e2
  · have hm : cc'⁻¹ * cc ∈ Gal (d2.k ⊔ M0 d2 c h) := by
      rw [gal_sup]
      refine ⟨?_, (Gal _).mul_mem ((Gal _).inv_mem (cc_M0 h hcont h7 hc')) (cc_M0 h hcont h7 hc)⟩
      unfold I2.k I2.E
      rw [gal_sup, gal_sup]
      have hq2 : (-(d2.q2 : ℚ)) ≠ 0 := by have := q_pos d2.prime.2.1; linarith
      have hl : ((d2.l1 : ℚ) * d2.l2) ≠ 0 := by
        have := q_pos d2.prime.2.2.1; have := q_pos d2.prime.2.2.2; positivity
      exact ⟨⟨cc_same hc hc' hq1.ne, cc_same hc hc' hq2⟩, cc_same hc hc' hl⟩
    have e := gal_iff.1 hm x hx
    simp only [AlgEquiv.mul_apply] at e
    have e2 := congrArg cc' e
    simpa using e2
end cm

open scoped Pointwise in
theorem max_smul {P : Ideal Zb} (hP : P.IsMaximal) (a : AbsGaloisRat) : (a • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

open scoped Pointwise in
theorem conj_mem_inertia_inv_smul₄ {P : Ideal Zb} {g : AbsGaloisRat} (hg : g ∈ Ine P) (σ : AbsGaloisRat) : σ⁻¹ * g * σ ∈ Ine (σ⁻¹ • P) := by
  intro x
  change (σ⁻¹ * g * σ) • x - x ∈ σ⁻¹ • P
  rw [Ideal.mem_inv_pointwise_smul_iff, smul_sub, ← mul_smul]
  have e : σ * (σ⁻¹ * g * σ) = g * σ := by group
  rw [e, mul_smul]
  exact hg (σ • x)

open scoped Pointwise in
theorem unrIn {c : AbsGaloisRat → ZMod p} (h : Coc d2 c)
    (hcont : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal d2.kp, ∀ g ∈ Gal d2.kp ⊓ Gal F1, c (a * g) = c a)
    (hunr : UnrIn (d1.L ⊔ d2.k') p)
    (hatp : ∀ P, ArtinGalois.Data.Over p P → ∃ m : ZMod p, ∀ g ∈ DecompositionGroupAt P ⊓ Gal d2.kp, c g = (d2.ω g : ZMod p) * m - m) :
    UnrIn (d2.k ⊔ M0 d2 c h) p := by
  intro P hP hpP g hg σ x hx
  have ht : σ⁻¹ * g * σ ∈ Gal (d1.L ⊔ d2.k') := gal_iff.2 fun y hy => by
    simp only [AlgEquiv.mul_apply]
    rw [hunr P hP hpP g hg σ y hy]; simp
  have htk : σ⁻¹ * g * σ ∈ Gal d2.k' := gal_mono le_sup_right ht
  have hm : σ⁻¹ * g * σ ∈ Gal (d2.k ⊔ M0 d2 c h) := by
    rw [mem_sup_M0 h hcont]
    refine ⟨gal_mono k_le_k' htk, mem_gal_kp_of_mem_gal_kPrime htk, ?_⟩
    have hQ : ArtinGalois.Data.Over p (σ⁻¹ • P) := ⟨max_smul hP _, by
      rw [Ideal.mem_inv_pointwise_smul_iff]
      have e : σ • ((p : ℕ) : Zb) = ((p : ℕ) : Zb) := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb σ) p
      rw [e]; exact hpP⟩
    obtain ⟨m, hm⟩ := hatp _ hQ
    rw [hm _ ⟨Ideal.inertia_le_stabilizer _ (conj_mem_inertia_inv_smul₄ hg σ), mem_gal_kp_of_mem_gal_kPrime htk⟩, omega_fix (gal_k'_l1 htk)]
    simp
  have e := gal_iff.1 hm x hx
  simp only [AlgEquiv.mul_apply] at e
  have e2 := congrArg σ e
  simpa using e2

end ArtinGaloisProofs.DihedralCocycleKernel
