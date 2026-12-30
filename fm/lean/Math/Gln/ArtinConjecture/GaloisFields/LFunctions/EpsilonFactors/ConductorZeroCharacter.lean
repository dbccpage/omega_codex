import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.EpsilonShape
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.epsShape
open LocalCorrespondence (WD)

theorem isCond_unique {x : LocalCorrespondence.LF} {n : ℕ} {V : WD x n} {f f' : ℕ} (h : WeilDeligneDictionary.IsCond V f) (h' : WeilDeligneDictionary.IsCond V f') :
    f = f' := by
  obtain ⟨L, hL⟩ := h.1
  have := (h.2 L hL).symm.trans (h'.2 L hL)
  exact_mod_cast this

theorem deg_zpow {x : LocalCorrespondence.LF} (w : x.W) (k : ℤ) : LocalCorrespondence.LF.deg (w ^ k) = k * LocalCorrespondence.LF.deg w := by
  unfold LocalCorrespondence.LF.deg
  simp [toAdd_zpow]

theorem q_gt_one (x : LocalCorrespondence.LF) : 1 < x.q := by
  unfold LocalCorrespondence.LF.q
  have h1 : Ideal.absNorm x.v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  have h0 : Ideal.absNorm x.v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  omega

theorem q_gt (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := by exact_mod_cast q_gt_one x

theorem cpow_int_inj (x : LocalCorrespondence.LF) {A B : ℤ} (h : (x.q : ℂ) ^ (-(A : ℂ)) = (x.q : ℂ) ^ (-(B : ℂ))) : A = B := by
  have hq := q_gt x
  rw [show (-(A : ℂ)) = ((-A : ℤ) : ℂ) by push_cast; ring, show (-(B : ℂ)) = ((-B : ℤ) : ℂ) by push_cast; ring,
    Complex.cpow_intCast, Complex.cpow_intCast] at h
  have h' : ((x.q : ℝ) ^ (-A) : ℝ) = (x.q : ℝ) ^ (-B) := by
    apply Complex.ofReal_injective; push_cast; exact h
  have := zpow_right_injective₀ (by linarith : (0 : ℝ) < x.q) (ne_of_gt hq) h'
  omega

theorem mono_uniq (x : LocalCorrespondence.LF) {b b' : ℂ} {A B : ℤ} (hb' : b' ≠ 0)
    (h : ∀ s : ℂ, b * (x.q : ℂ) ^ (-((A : ℂ) * s)) = b' * (x.q : ℂ) ^ (-((B : ℂ) * s))) : A = B := by
  have h0 := h 0
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at h0
  subst h0
  have h1 := mul_left_cancel₀ hb' (h 1)
  simp only [mul_one] at h1
  exact cpow_int_inj x h1

theorem isGreatest_of {x : LocalCorrespondence.LF} {ψ : AddChar x.K Circle} {c : ℤ}
    (hc : ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → ψ y = 1) ↔ m ≤ c) :
    IsGreatest {d : ℤ | ∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ d → ψ y = 1} c :=
  ⟨(hc c).2 le_rfl, fun d hd => (hc d).1 hd⟩

theorem iff_of_isGreatest {x : LocalCorrespondence.LF} {ψ : AddChar x.K Circle} {c : ℤ}
    (hc : IsGreatest {d : ℤ | ∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ d → ψ y = 1} c) :
    ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → ψ y = 1) ↔ m ≤ c := by
  intro m
  refine ⟨fun h => hc.2 h, fun hm y hy => hc.1 y (le_trans hy ?_)⟩
  exact zpow_le_zpow_right₀ (q_gt x).le hm

theorem exists_level0 (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) {c : ℤ}
    (hc : ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ c) :
    ∃ D' : LocalCorrespondence.Ms x, ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D'.ψ y = 1) ↔ m ≤ 0 := by
  obtain ⟨Φ, hΦ⟩ := (hT.llc.2.1.1 x).2.2
  set t : x.K := (a x (Φ ^ (-c)) : x.K) with ht
  have hnt : ‖t‖ = (x.q : ℝ) ^ c := by
    rw [ht, (ha x).2.1, deg_zpow, hΦ]; congr 1; ring
  have hq := q_gt x
  have hq0 : (0 : ℝ) < x.q := by linarith
  have hqc : (0 : ℝ) < (x.q : ℝ) ^ c := zpow_pos hq0 c
  have ht0 : t ≠ 0 := by
    intro h; rw [h, norm_zero] at hnt; exact hqc.ne' hnt.symm
  have hcont : Continuous (D.ψ.mulShift t) := by
    have : (fun y => D.ψ.mulShift t y) = fun y => D.ψ (t * y) := funext fun y => AddChar.mulShift_apply
    show Continuous (fun y => D.ψ.mulShift t y)
    rw [this]; exact D.cont.comp (continuous_const.mul continuous_id)
  have hne : D.ψ.mulShift t ≠ 1 := by
    intro h; apply D.ne; ext y
    have := congrArg (fun χ : AddChar x.K Circle => χ (t⁻¹ * y)) h
    simp only [AddChar.mulShift_apply, AddChar.one_apply] at this
    rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul] at this
    simp [this]
  obtain ⟨D', hD'⟩ := (hT.llc.2.1.1 x).2.1 _ hcont hne
  refine ⟨D', fun m => ?_⟩
  rw [hD']
  have key : (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ.mulShift t y = 1) ↔
      (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ (m + c) → D.ψ y = 1) := by
    constructor
    · intro h y hy
      have := h (t⁻¹ * y) (by
        rw [norm_mul, norm_inv, hnt, zpow_add₀ (by positivity)] at *
        rw [inv_mul_le_iff₀ hqc]; linarith [hy, mul_comm ((x.q:ℝ)^m) ((x.q:ℝ)^c)])
      rwa [AddChar.mulShift_apply, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul] at this
    · intro h y hy
      rw [AddChar.mulShift_apply]
      apply h
      rw [norm_mul, hnt, zpow_add₀ (by positivity)]
      rw [mul_comm ((x.q:ℝ)^m)]
      exact mul_le_mul_of_nonneg_left hy hqc.le
  rw [key, hc]; omega

theorem aW_eq_of_isCond (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hC : WeilDeligneDictionary.Conductors) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) {f : ℕ} (hf : WeilDeligneDictionary.IsCond V f) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = f := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  have hS : {c : ℕ | ∃ (D : LocalCorrespondence.Ms x) (Φ : x.W) (b : ℂ), LocalCorrespondence.LF.deg Φ = -1 ∧
      (∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) ∧
      ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(c * s))} = {f} := by
    ext c'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨D', Φ', b, hΦ', hc', e⟩
      obtain ⟨f', b', hf', hb', e'⟩ := (hC.2.2 a ε r hL).1 x D' n V Φ' 0 hΦ' (isGreatest_of hc')
      have hff := isCond_unique hf hf'
      subst hff
      have := mono_uniq x (A := (c' : ℤ)) (B := (f : ℤ)) hb' (fun s => by
        have h1 := e s; have h2 := e' s
        push_cast at h1 h2 ⊢
        rw [← h1, h2]; ring_nf)
      exact_mod_cast this
    · rintro rfl
      obtain ⟨D0⟩ := (hT.llc.2.1.1 x).1
      obtain ⟨d0, hd0⟩ := hC.2.1 x D0
      obtain ⟨D', hD'⟩ := exists_level0 hT hL.1 x D0 (iff_of_isGreatest hd0)
      obtain ⟨Φ, hΦ⟩ := (hT.llc.2.1.1 x).2.2
      obtain ⟨f', b', hf', hb', e'⟩ := (hC.2.2 a ε r hL).1 x D' n V Φ 0 hΦ (isGreatest_of hD')
      have hff := isCond_unique hf hf'
      subst hff
      refine ⟨D', Φ, b', hΦ, hD', fun s => ?_⟩
      rw [e' s]; push_cast; ring_nf
  rw [hS, csInf_singleton]

theorem epsShape_of (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hC : WeilDeligneDictionary.Conductors) : ArtinGalois.DualConjugateEpsilonShape.EpsShape := by
  unfold ArtinGalois.DualConjugateEpsilonShape.EpsShape ArtinGalois.Par.AllL
  intro a ε r hL x D n V Φ c hΦ hc
  obtain ⟨f, b, hf, hb, e⟩ := (hC.2.2 a ε r hL).1 x D n V Φ c hΦ (isGreatest_of hc)
  refine ⟨b, fun s => ?_⟩
  rw [e s, aW_eq_of_isCond hT hC hL V hf]
  push_cast; ring_nf

end ArtinGaloisProofs.epsShape
