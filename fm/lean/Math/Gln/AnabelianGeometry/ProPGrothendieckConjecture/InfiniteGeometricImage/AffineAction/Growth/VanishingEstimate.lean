import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.LayerIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.P ProPGrothendieck.SurfaceGroupOuterActions.A Filter Topology
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
variable {V : Subgroup Y.Q}
theorem grT.zero {T : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} (a : grT T) : T 0 = 0 := by
  simpa using a.sm (U := ⊤) (l := 0) 0 isOpen_univ ⟨continuous_const, by simp, by simp⟩
theorem grT.sum {T : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} (a : grT T) {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) {ι : Type} (s : Finset ι) (g : ι → Y.Q → ℂ_[p]) (h : ∀ i ∈ s, IsZeroExtendedHom U (g i)) :
    IsZeroExtendedHom U (∑ i ∈ s, g i) ∧ T (∑ i ∈ s, g i) = ∑ i ∈ s, T (g i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⟨continuous_const, by simp, by simp⟩, by simpa using a.zero⟩
  | cons i s n ih =>
    obtain ⟨i1, i2⟩ := ih fun j m => h j (by simp [m])
    rw [Finset.sum_cons, Finset.sum_cons]
    exact ⟨hom_on_subgroup_add (h i (by simp)) i1, by rw [a.ad o (h i (by simp)) i1, i2]⟩
theorem le_inv_mul_of_pow_estimate {q P C a : ℝ} (q1 : 1 ≤ q) (P0 : 0 ≤ P) (C0 : 0 ≤ C) {h L d : ℕ} (e : q⁻¹ * (q⁻¹ * a) ≤ q⁻¹ ^ (2 * h + L + 3 + d) * q ^ (2 * h) * (C * (q * P) ^ L)) : a ≤ q⁻¹ * (C * P ^ L) := by
  have q0 : 0 < q := zero_lt_one.trans_le q1
  have h1 : q⁻¹ ^ (2 * h) * q ^ (2 * h) = 1 := by rw [← mul_pow, inv_mul_cancel₀ q0.ne', one_pow]
  have h2 : q⁻¹ ^ L * q ^ L = 1 := by rw [← mul_pow, inv_mul_cancel₀ q0.ne', one_pow]
  have e1 : q⁻¹ ^ (2 * h + L + 3 + d) * q ^ (2 * h) * (C * (q * P) ^ L) = q⁻¹ * (q⁻¹ * (q⁻¹ * (q⁻¹ ^ d * (C * P ^ L)))) := by
    calc _ = (q⁻¹ ^ (2 * h) * q ^ (2 * h)) * (q⁻¹ ^ L * q ^ L) * (q⁻¹ * (q⁻¹ * (q⁻¹ * (q⁻¹ ^ d * (C * P ^ L))))) := by rw [mul_pow, pow_add, pow_add, pow_add]; ring
      _ = _ := by rw [h1, h2, one_mul, one_mul]
  rw [e1] at e
  have i0 : 0 < q⁻¹ := inv_pos.2 q0
  refine (le_of_mul_le_mul_left (le_of_mul_le_mul_left e i0) i0).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) (pow_le_one₀ i0.le (inv_le_one_of_one_le₀ q1))) i0.le)
theorem gr_k {f : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} (T : grT f) (cr : IsOpenCharacteristicSubgroup V) (N P : Subgroup Y.Q) [nN : N.Normal] (hP : N ⊔ V = P) {I : Type} [Fintype I] [DecidableEq I] {m : I → Y.Q → ℤ_[p]} {z : I → Y.Q} (B : IsDualBasisOfForms V m z)
    {h : ℕ} {x : Fin h ⊕ Fin h → P} (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) {C : ℝ} (C0 : 0 ≤ C) {L c : ℕ} (hc : 2 * h + L + 3 ≤ Fintype.card I)
    (bd : ∀ n (l : Y.Q → ℂ_[p]), IsZeroExtendedHom (depthLayer V n) l → (∀ y, ‖l y‖ ≤ 1) → ∀ y, ‖f l y‖ ≤ C * ((p : ℝ) ^ (n + c)) ^ L)
    (iv : ∀ n (l : Y.Q → ℂ_[p]), IsZeroExtendedHom (depthLayer V n) l → ∀ g ∈ N, f l ∘ conj g = f l) {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom V l) : f l = 0 := by
  obtain ⟨J, hJ⟩ := intersection_numbers_exist p Y
  obtain ⟨K1, K2, -, K4, -⟩ := hJ V cr.1
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.1.pos
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.1.one_le
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
  have key : ∀ v ∈ V, f (zC p ∘ J V v) = 0 := fun v vV => funext fun z₀ => by
    have hφ : IsZeroExtendedHom V (zC p ∘ J V v) := isForm_padicComplex_comp ((K1 _).2 ⟨v, vV, rfl⟩)
    by_cases z0 : z₀ ∈ V
    swap
    · exact (T.ho cr.1 hφ).2.1 _ z0
    suffices est : ∀ n : ℕ, ‖f (zC p ∘ J V v) z₀‖ ≤ (p : ℝ)⁻¹ ^ n * (C * ((p : ℝ) ^ c) ^ L) from
      norm_le_zero_iff.1 (ge_of_tendsto' (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 p0).le (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt))).mul_const (C * ((p : ℝ) ^ c) ^ L)) est)
    intro n
    have co := characteristic_depthLayer cr n
    have nO := normal_of_Cr co
    have ri := norm_relIndex_depthLayer_le B cr n N P (by rw [← hP, sup_left_comm, sup_eq_left.2 gr_le]) sf
    have yO : v ^ p ^ n ∈ depthLayer V n := pow_prime_pow_mem_depthLayer vV
    have zO : z₀ ^ p ^ n ∈ depthLayer V n := pow_prime_pow_mem_depthLayer z0
    replace bd := bd n
    replace iv := iv n
    have OV : depthLayer V n ≤ V := gr_le
    generalize depthLayer V n = O at *
    obtain ⟨J1, -⟩ := hJ O co.1
    have hψ : IsZeroExtendedHom O (zC p ∘ J O (v ^ p ^ n)) := isForm_padicComplex_comp ((J1 _).2 ⟨_, yO, rfl⟩)
    have hF := T.ho co.1 hψ
    have bF := bd _ hψ fun y => gr_z1 _
    replace iv := iv _ hψ
    have := O.quotient_finite_of_isOpen co.1
    have := O.finiteIndex_of_finite_quotient
    have := Fintype.ofFinite (V ⧸ O.subgroupOf V)
    have hy : IsZeroExtendedHom V (zC p ∘ J V (v ^ p ^ n)) := isForm_padicComplex_comp ((K1 _).2 ⟨_, OV yO, rfl⟩)
    have E0 : zC p ∘ J V (v ^ p ^ n) = ((p ^ n : ℕ) : ℂ_[p]) • (zC p ∘ J V v) := funext fun y => by
      by_cases yV : y ∈ V
      · simp only [Function.comp, Pi.smul_apply, smul_eq_mul]
        rw [K2, Ho_apply_pow ((K1 _).2 ⟨y, yV, rfl⟩) vV, K2 y v]; simp
      · rw [hy.2.1 y yV, Pi.smul_apply, hφ.2.1 y yV, smul_zero]
    have E1 : Set.indicator O (zC p ∘ J V (v ^ p ^ n)) = ∑ q : V ⧸ O.subgroupOf V, (zC p ∘ J O (v ^ p ^ n)) ∘ conj q.out.1⁻¹ := funext fun y => by
      rw [Finset.sum_apply]
      by_cases yO' : y ∈ O
      · rw [Set.indicator_of_mem yO', Function.comp, (K4 O OV co.1 _ yO).2.2 y fun u _ => by simpa using nO.conj_mem y yO' u⁻¹, AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_sum_of_fintype, map_sum]
        exact Finset.sum_congr rfl fun q _ => by simp
      · rw [Set.indicator_of_notMem yO']
        exact (Finset.sum_eq_zero fun q _ => hψ.2.1 _ fun a => yO' (((conj_preserves_open_normal_subgroup co.1 nO _).2 y).1 a)).symm
    have E2 : Set.indicator O (f (zC p ∘ J V (v ^ p ^ n))) = ∑ q : V ⧸ O.subgroupOf V, f (zC p ∘ J O (v ^ p ^ n)) ∘ conj q.out.1⁻¹ := by
      rw [← T.rs co.1 OV hy, E1, (T.sum co.1 Finset.univ _ fun q _ => gr_hc co.1 nO hψ _).2]
      exact Finset.sum_congr rfl fun q _ => T.cj _ co.1 nO hψ
    generalize f (zC p ∘ J O (v ^ p ^ n)) = F at *
    have E3 := congrFun E2 (z₀ ^ p ^ n)
    rw [Set.indicator_of_mem zO, E0, T.sm _ cr.1 hφ, Pi.smul_apply, smul_eq_mul, hom_on_subgroup_map_pow (T.ho cr.1 hφ) z0, Finset.sum_apply] at E3
    have st : ∀ b ∈ N ⊔ O, F ∘ conj b = F := by
      let S : Subgroup Y.Q := { carrier := {b | F ∘ conj b = F}, mul_mem' := fun {a b} u w => by
                                  show F ∘ conj (a * b) = F
                                  rw [map_mul, MulAut.coe_mul, ← Function.comp_assoc, u, w]
                                one_mem' := by show F ∘ conj 1 = F; rw [map_one]; rfl
                                inv_mem' := fun {a} u => by
                                  show F ∘ conj a⁻¹ = F
                                  conv_lhs => rw [← u]
                                  exact funext fun y => by simp [mul_assoc] }
      exact fun b hb => (sup_le (fun g hg => iv g hg) (fun g hg => form_comp_conj hF hg) : N ⊔ O ≤ S) hb
    have su := norm_sum_quotient_le_norm_relIndex_mul (Subgroup.subgroupOf_mono V (le_sup_right : O ≤ N ⊔ O)) (fun u : V => F (u.1⁻¹ * z₀ ^ p ^ n * u.1)) (fun u b hb => by
      simpa [mul_assoc] using congrFun (st b.1⁻¹ (inv_mem (Subgroup.mem_subgroupOf.1 hb))) (u.1⁻¹ * z₀ ^ p ^ n * u.1)) ((norm_nonneg _).trans (bF 1)) fun u => bF _
    rw [show (∑ q : V ⧸ O.subgroupOf V, F (q.out.1⁻¹ * z₀ ^ p ^ n * q.out.1)) = ∑ q : V ⧸ O.subgroupOf V, (F ∘ conj q.out.1⁻¹) (z₀ ^ p ^ n) from Finset.sum_congr rfl fun q _ => by simp, ← E3] at su
    simp only [Nat.cast_pow, norm_mul, norm_pow, norm_prime_padicComplex₁₀] at su
    rw [inv_pow] at su ri ⊢
    refine le_inv_mul_of_pow_estimate (one_le_pow₀ p1) (by positivity) C0 (h := h) (d := d) (su.trans ?_)
    rw [← hd, ← pow_add]
    exact mul_le_mul_of_nonneg_right ri ((norm_nonneg _).trans (bF 1))
  have e : l = ∑ i, l (z i) • (zC p ∘ m i) := funext fun y => by
    rw [B.2 l hl y, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [e, (T.sum cr.1 _ _ fun i _ => gr_hs _ (isForm_padicComplex_comp (B.1 i).1)).2]
  exact Finset.sum_eq_zero fun i _ => by
    obtain ⟨v, vV, ev⟩ := (K1 _).1 (B.1 i).1
    rw [T.sm _ cr.1 (isForm_padicComplex_comp (B.1 i).1), ← ev, key v vV, smul_zero]
end ProPGrothendieck.SO.A
