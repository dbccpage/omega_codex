import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.DivisionTowerStatement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.CoordinateFrobenius
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.ParameterOfClass
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.LiftOnClasses
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.UltrametricSums
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.ClassToPoint
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem compatibleSystem_smul_succ {l : ℕ} {M : Type} [AddCommGroup M] {y : ℕ → M} (h : y ∈ CompatibleDivisionSequences l M) (n : ℕ) :
    l • y (n + 1) = y n := by
  have := congrFun (AddMonoidHom.mem_ker.1 h) n
  simpa [CompatibleDivisionSequences, sub_eq_zero] using this

theorem compatibleSystem_pow_smul_add {l : ℕ} {M : Type} [AddCommGroup M] {y : ℕ → M} (h : y ∈ CompatibleDivisionSequences l M) (n m : ℕ) :
    (l ^ m) • y (n + m) = y n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih, pow_succ, mul_smul, show n + (m + 1) = (n + m) + 1 by omega, compatibleSystem_smul_succ h]

theorem division_tower_eq_of_parameter_close (hG0 : G0) (hL0 : L0) (hL2 : L2) (hN1 : N1) {l : ℕ} {B : Type} [NormedField B]
    (hq : 2 ≤ l ^ 2) (c : ℤ) (hcc : c * c = ((l ^ 2 : ℕ) : ℤ)) (t : B) (hUl : IsCompleteUltrametricRing B) (hBac : IsAlgClosed B)
    (h2n : ‖(2 : B)‖ = 1) (ht1 : ‖t‖ = 1) (ht2 : ‖t - 1‖ = 1)
    (hFt : ∀ q : Pt t, tc (c • q) = tc q ^ l ^ 2) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (y y' : ℕ → Pt t) (hy : y ∈ CompatibleDivisionSequences l _) (hy' : y' ∈ CompatibleDivisionSequences l _) (hyE : ∀ n, y n ∈ NearOriginSubgroup _ 1) (hy'E : ∀ n, y' n ∈ NearOriginSubgroup _ 1)
    (hclose : ∀ n, ‖tc (y n) - tc (y' n)‖ ≤ ρ) : y = y' := by
  have _u : IsUltrametricDist B := hUl.1
  obtain ⟨D, hW⟩ := hG0 B t inferInstance (by simp) ht1.le
  obtain ⟨K, nK, ⟨L⟩⟩ := hL0 0 B hUl
  obtain ⟨C, -, hCι⟩ := hL2 0 B B K D L (RingHom.id B) (fun c => le_rfl)
  have hCt : C.ι t = t := by rw [hCι]; rfl
  have main : ∀ s : B, C.ι t = s → ‖s‖ = 1 → ‖s - 1‖ = 1 → (∃ γ, ReadsClassesAsPointsNearZero C s γ) ∧
      ∀ d : ℝ, 0 ≤ d → ∀ R ∈ NearOriginSubgroup s d, R ≠ 0 → ∃ X Y, HasAffineCoordinates₂ R X Y ∧ 1 < ‖X‖ ∧ ‖X‖ ≤ d * ‖Y‖ := by
    rintro s rfl h1 h1'; exact exists_classToPoint_and_nearOrigin_coords C t hW hBac h2n h1 h1'
  obtain ⟨⟨γ, hGa⟩, key⟩ := main t hCt ht1 ht2
  have hΓ : D.Γ = {(0, 0)} := hW.1
  have tcb : ∀ d : ℝ, 0 ≤ d → ∀ R ∈ NearOriginSubgroup t d, ‖tc R‖ ≤ d := by
    intro d hd R hR
    by_cases h0 : R = 0
    · rw [h0, local_parameter_zero, norm_zero]; exact hd
    obtain ⟨X, Y, hc, h1, h2⟩ := key d hd R hR h0
    have hY : 0 < ‖Y‖ := by
      by_contra hn
      have : ‖Y‖ = 0 := le_antisymm (not_lt.1 hn) (norm_nonneg _)
      rw [this, mul_zero] at h2; linarith
    rw [local_parameter_eq_neg_div hc, norm_div, norm_neg, div_le_iff₀ hY]; exact h2
  have hno : ∀ δ : ℝ, 0 ≤ δ → δ < 1 → ∀ T : Pt t, HasAffineCoordinates₂ T 0 0 → T ∉ NearOriginSubgroup t δ := by
    intro δ hδ _ T hT hm
    have hT0 : T ≠ 0 := by rintro rfl; obtain ⟨_, e⟩ := hT; cases e
    obtain ⟨X, Y, hc, h1, -⟩ := key δ hδ T hm hT0
    obtain ⟨h, e⟩ := hT; obtain ⟨h', e'⟩ := hc
    rw [e] at e'; simp only [WeierstrassCurve.Affine.Point.some.injEq] at e'
    rw [← e'.1, norm_zero] at h1; linarith
  have rd : ∀ p ∈ NearOriginSubgroup t 1, ∃ w : B, ‖w‖ < 1 ∧ p = γ (C.toCe.cl (C.pt 0 w)) ∧
      C.toCe.cl (C.pt 0 w) ∈ C.toCe.G 1 := by
    intro p hp
    have hp' : p ∈ (NearOriginSubgroup t 1 : Set (Pt t)) := hp
    rw [← hGa.2.2.1 1 zero_le_one] at hp'
    obtain ⟨g, hg, rfl⟩ := hp'
    obtain ⟨w, hw, rfl⟩ := exists_eq_class_pt_of_mem_filtration_one hN1 C hΓ hg
    exact ⟨w, hw, rfl, hg⟩
  have hd : ∀ n, y n - y' n ∈ NearOriginSubgroup t ρ := by
    intro n
    obtain ⟨w, hw, e, hg⟩ := rd _ (hyE n)
    obtain ⟨w', hw', e', hg'⟩ := rd _ (hy'E n)
    have hv := local_parameter_class_pt C γ hGa hno hw
    have hv' := local_parameter_class_pt C γ hGa hno hw'
    have hc := hclose n
    rw [e, e', hv, hv'] at hc
    have hG := (class_pt_sub_mem_filtration_iff hN1 C hΓ hw hw' hρ0.le).2 hc
    have hsum := hGa.2.1 _ (sub_mem hg hg') _ hg'
    rw [sub_add_cancel] at hsum
    show y n - y' n ∈ (NearOriginSubgroup t ρ : Set (Pt t))
    rw [← hGa.2.2.1 ρ hρ0.le, e, e', hsum, add_sub_cancel_right]
    exact ⟨_, hG, rfl⟩
  have hF2 : ∀ q : Pt t, c • c • q = (l ^ 2) • q := by
    intro q
    rw [smul_smul, hcc]
    exact natCast_zsmul _ _
  have hpow : ∀ k (q : Pt t), tc ((l ^ (2 * k)) • q) = tc q ^ (l ^ 2) ^ (2 * k) := by
    intro k; induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      have e : (l ^ (2 * (k + 1))) • q = c • c • ((l ^ (2 * k)) • q) := by
        rw [hF2, ← mul_smul, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by ring]
      rw [e, hFt, hFt, ih, ← pow_mul, ← pow_mul]
      congr 1; ring
  have hdS : y - y' ∈ CompatibleDivisionSequences l (Pt t) := sub_mem hy hy'
  have hz : ∀ n, y n - y' n = 0 := by
    intro n
    have bnd : ∀ k : ℕ, ‖tc (y n - y' n)‖ ≤ ρ ^ k := by
      intro k
      have e := compatibleSystem_pow_smul_add hdS n (2 * k)
      simp only [Pi.sub_apply] at e
      rw [← e, hpow, norm_pow]
      have hb := tcb ρ hρ0.le _ (hd (n + 2 * k))
      have hN : k ≤ (l ^ 2) ^ (2 * k) :=
        le_trans (by omega : k ≤ 2 * k) (le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hq _))
      calc ‖tc (y (n + 2 * k) - y' (n + 2 * k))‖ ^ (l ^ 2) ^ (2 * k) ≤ ρ ^ ((l ^ 2) ^ (2 * k)) :=
            pow_le_pow_left₀ (norm_nonneg _) hb _
        _ ≤ ρ ^ k := pow_le_pow_of_le_one hρ0.le hρ1.le hN
    have h0 : ‖tc (y n - y' n)‖ ≤ 0 :=
      ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1) bnd
    have htc0 : tc (y n - y' n) = 0 := norm_le_zero_iff.1 h0
    by_contra hne
    obtain ⟨X, Y, hc, h1, h2⟩ := key ρ hρ0.le _ (hd n) hne
    rw [local_parameter_eq_neg_div hc, neg_div, neg_eq_zero, div_eq_zero_iff] at htc0
    rcases htc0 with h | h
    · rw [h, norm_zero] at h1; linarith
    · rw [h, norm_zero, mul_zero] at h2; linarith
  funext n; exact sub_eq_zero.1 (hz n)

theorem divisionTowerUniqueness_holds (hG0 : G0) (hL0 : L0) (hL2 : L2) (hN1 : N1) : DivisionTowerUniqueness := by
  intro l _f κ B _ _ _ a ε ρ hl2 hch hUl hBac hS hρ0 hρ1 y y' hy hy' hyE hy'E hclose
  have _u : IsUltrametricDist B := hUl.1
  have _cB : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  have hq : 2 ≤ l ^ 2 := by have := (Fact.out : l.Prime).two_le; nlinarith
  have htq : (algebraMap κ B a) ^ l ^ 2 = algebraMap κ B a := by rw [← map_pow, hS.2.1]
  have ht0 : algebraMap κ B a ≠ 0 := fun h => hS.1.2.1 ((map_eq_zero_iff _ (algebraMap κ B).injective).1 h)
  have ht1n : algebraMap κ B a ≠ 1 := fun h => hS.1.2.2 ((algebraMap κ B).injective (by rw [h, map_one]))
  have ht1 : ‖algebraMap κ B a‖ = 1 := norm_eq_one_of_pow_eq_self _ ht0 _ hq htq
  have ht2 : ‖algebraMap κ B a - 1‖ = 1 :=
    norm_eq_one_of_pow_eq_self _ (sub_ne_zero.2 ht1n) _ hq (by rw [sub_pow_char_pow, one_pow, htq])
  have hε : (ε : ℤ) * ε = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hcc : ((ε : ℤ) * l) * ((ε : ℤ) * l) = ((l ^ 2 : ℕ) : ℤ) := by
    push_cast; linear_combination (l : ℤ) ^ 2 * hε
  exact division_tower_eq_of_parameter_close hG0 hL0 hL2 hN1 hq _ hcc _ hUl hBac (norm_two_eq_one_of_charP hl2) ht1 ht2
    (fun q => local_parameter_smul_eq_pow_sq hch hS q hl2) hρ0 hρ1 y y' hy hy' hyE hy'E hclose

end PadicSections.G.LocalCurveModels
