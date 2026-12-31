import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.DetectingForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.InvariantLift02


namespace AbsoluteGrothendieck.LevelTower.Fi
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Xx AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem finiteCentre_lev_atEveryPrime (M : L0.ModAtEveryPrime X) {k : ℕ} {V' St : Subgroup X.F} (hk : M.IsModPowerKernel k V') (hV' : IsOpen (V' : Set X.F))
    (h2 : V' ≤ St) (𝒴 : ContinuousPadicComplexHoms p V' →ₗ[ℂ_[p]] ℂ_[p]) (hI : ∀ g ∈ St, isConjInvariantFunctionalAtEveryPrime V' 𝒴 g) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ m : ContinuousPadicComplexHoms p V', (∀ v, ‖(m : V' → ℂ_[p]) v‖ ≤ 1) → ‖𝒴 m‖ ≤ C) {s : X.F} (hs : s ∈ M.V) (hs' : s ∈ St)
    {δ : ℝ} (hδ : 0 < δ) {i0 : Fin M.h} (hi : δ ≤ ‖M.ab s i0‖) {c : Fin M.h → ℂ_[p]} {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hc : ∀ i, ‖c i‖ ≤ C0) (h0 : form c (M.ab s) = 0) (φ : ContinuousPadicComplexHoms p V')
    (hφ : ∀ v : V', (φ : V' → ℂ_[p]) v = form c (M.ab v)) :
    ‖𝒴 φ‖ ≤ C0 * (‖(p : ℤ_[p]) ^ k‖ * (‖(p : ℤ_[p]) ^ k‖ / δ * C)) := by
  obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image Finset.univ (fun i => ‖M.ab s i‖) ⟨i0, Finset.mem_univ _⟩
  have hδ1 : δ ≤ ‖M.ab s i1‖ := hi.trans (hi1 i0 (Finset.mem_univ _))
  have hx : M.ab s i1 ≠ 0 := norm_pos_iff.1 (hδ.trans_le hδ1)
  choose r hr using fun i => finiteCentre_dvd hx (hi1 i (Finset.mem_univ i))
  have h1 : V' ≤ M.V := fun v hv => ((hk v).1 hv).1
  have hl : ∀ i, IsHom p M.V fun v => M.ab v i - r i * M.ab v i1 := fun i =>
    ⟨(genusZero_isHom_ab_coord_atEveryPrime M i).1.sub (continuousOn_const.mul (genusZero_isHom_ab_coord_atEveryPrime M i1).1), fun x hx y hy => by
      simp only [mod_ab_mul_of_mem_atEveryPrime M hx hy, Pi.add_apply]
      ring⟩
  have hl' : ∀ i, IsHom p V' fun v => M.ab v i - r i * M.ab v i1 := fun i =>
    ⟨(hl i).1.mono h1, fun x hx y hy => (hl i).2 x (h1 hx) y (h1 hy)⟩
  have hz : ∑ i, GaussFieldAbelConverse.zc p (r i) * c i = 0 := by
    have hx' : GaussFieldAbelConverse.zc p (M.ab s i1) ≠ 0 := by rwa [← norm_ne_zero_iff, norm_zc₂, norm_ne_zero_iff]
    refine (mul_eq_zero.1 ?_).resolve_left hx'
    rw [← h0, form, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← map_mul, ← hr]
  have e : φ = ∑ i, c i • (⟨_, zc_comp_isHom_mem_HC_atEveryPrime (hl' i)⟩ : ContinuousPadicComplexHoms p V') := by
    refine Subtype.ext (funext fun v => ?_)
    rw [hφ, Submodule.coe_sum, Finset.sum_apply, form, ← sub_zero (∑ _, _), ← mul_zero (GaussFieldAbelConverse.zc p (M.ab v i1)), ← hz,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = c i * GaussFieldAbelConverse.zc p (M.ab v i - r i * M.ab v i1)
    rw [map_sub, map_mul]
    ring
  rw [e, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  obtain ⟨n, hn1, hn2⟩ := finiteCentre_est_atEveryPrime (V := M.V) hV' h1 h2
    (fun g hg v hv => (hk _).2 ⟨mul_mem (mul_mem hg (h1 hv)) (inv_mem hg), by
      rw [mod_ab_conj_of_mem_atEveryPrime M hg (h1 hv)]
      exact ((hk v).1 hv).2⟩)
    (fun a ha b hb => (hk _).2 ⟨mul_mem (inv_mem (mul_mem ha hb)) (mul_mem hb ha), fun j => by
      rw [mod_ab_mul_of_mem_atEveryPrime M (inv_mem (mul_mem ha hb)) (mul_mem hb ha), Pi.add_apply,
        show M.ab (a * b)⁻¹ j = _ from AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_inv₃ p (genusZero_isHom_ab_coord_atEveryPrime M j) (mul_mem ha hb), mod_ab_mul_of_mem_atEveryPrime M ha hb,
        mod_ab_mul_of_mem_atEveryPrime M hb ha, add_comm (M.ab a), neg_add_cancel]
      exact dvd_zero _⟩) 𝒴 hI hb (hl i) (q := (p : ℤ_[p]) ^ k)
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    (fun v hv => (((hk v).1 hv).2 i).sub ((((hk v).1 hv).2 i1).mul_left _)) hs hs' (by rw [hr i]; ring)
  have hn : ‖(n : ℂ_[p])‖ ≤ ‖(p : ℤ_[p]) ^ k‖ / δ := by
    obtain ⟨w, hw⟩ := ((hk _).1 hn1).2 i1
    rw [show M.ab (s ^ n) i1 = _ from AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_pow₂ p (genusZero_isHom_ab_coord_atEveryPrime M i1) hs n] at hw
    rw [← map_natCast (GaussFieldAbelConverse.zc p), norm_zc₂, le_div_iff₀ hδ]
    refine (mul_le_mul_of_nonneg_left hδ1 (norm_nonneg _)).trans ?_
    rw [← norm_mul, hw, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) w.norm_le_one
  rw [map_smul, norm_smul]
  refine mul_le_mul (hc i) ((hn2 _ fun _ => rfl).trans ?_) (norm_nonneg _) hC0
  gcongr

theorem chain_form_base_index_eq_atEveryPrime (S : ScAtEveryPrime A) (l : ℕ) (j : S.J 0) {v : X.F} (hv : v ∈ S.V l) :
    form ((S.z l).c (S.ι0 l j)) ((S.M l).ab v) = form ((S.z 0).c j) ((S.M 0).ab v) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← ih (levelSubgroup_succ_le₄_atEveryPrime S l hv), (S.s l).hπ v hv, ← (S.s l).hc]; rfl

theorem base_ab_eq_zero_of_level_ab_eq_zero_atEveryPrime (S : ScAtEveryPrime A) (l : ℕ) {v : X.F} (hv : v ∈ S.V l) (h : (S.M l).ab v = 0) : (S.M 0).ab v = 0 := by
  induction l with
  | zero => exact h
  | succ l ih => exact ih (levelSubgroup_succ_le₄_atEveryPrime S l hv) (by rw [(S.s l).hπ v hv, h, map_zero])

theorem exists_form_ne_zero_of_ab_ne_zero_atEveryPrime (hI : InAtEveryPrime p) {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (hM : M.IsFull) {v : X.F} (hv : v ∈ M.V) (h : M.ab v ≠ 0) :
    ∃ j, form (z.c j) (M.ab v) ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h ((hM ⟨v, hv⟩).2 fun φ hφ => ?_)
  obtain ⟨la, rfl⟩ := exists_eq_sum_forms_of_weight_one_atEveryPrime hI X M z hM φ (Submodule.subset_span hφ)
  simp [hn]

end

end AbsoluteGrothendieck.LevelTower.Fi
