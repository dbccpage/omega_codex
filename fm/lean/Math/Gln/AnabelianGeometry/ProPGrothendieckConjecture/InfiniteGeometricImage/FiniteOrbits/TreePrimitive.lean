import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.PrimitiveKillsPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.RightTranslationExtension

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup
theorem exists_character_span_over_normal {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] (N : Subgroup Q) [N.Normal] (hp : IsPGroup p (Q ⧸ N)) {x : Q} (hx : x ∉ N) :
    ∃ (U : Subgroup Q) (χ : Q → ZMod p), N ≤ U ∧ x ∈ U ∧ (∀ u ∈ U, ∀ v ∈ U, χ (u * v) = χ u + χ v) ∧ (∀ n ∈ N, χ n = 0) ∧ χ x = 1 ∧ ∀ u ∈ U, χ u ≠ 0 → ∃ z : ℤ, (u ^ z)⁻¹ * x ∈ N := by
  classical
  let π := QuotientGroup.mk' N
  have x1 : π x ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff x).1 h)
  obtain ⟨j, hj⟩ := hp (π x)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Fact.out).1 (orderOf_dvd_of_pow_eq_one hj)
  have i0 : i ≠ 0 := fun h => x1 (orderOf_eq_one_iff.1 (by rw [hi, h, pow_zero]))
  have dv : (p : ℤ) ∣ orderOf (π x) := by rw [hi]; exact_mod_cast dvd_pow_self p i0
  have wd : ∀ a b : ℤ, π x ^ a = π x ^ b → (a : ZMod p) = b := fun a b h => (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).2 (dv.trans (zpow_eq_zpow_iff_modEq.1 h).dvd)
  let χ : Q → ZMod p := fun u => if h : ∃ a : ℤ, π x ^ a = π u then (h.choose : ZMod p) else 0
  have hχ : ∀ u (a : ℤ), π x ^ a = π u → χ u = a := fun u a h => by
    have H : ∃ a : ℤ, π x ^ a = π u := ⟨a, h⟩
    simp only [χ, dif_pos H]
    exact wd _ _ (H.choose_spec.trans h.symm)
  have n1 : ∀ n ∈ N, π x ^ (0 : ℤ) = π n := fun n h => by rw [zpow_zero]; exact ((QuotientGroup.eq_one_iff n).2 h).symm
  refine ⟨(Subgroup.zpowers (π x)).comap π, χ, fun n h => Subgroup.mem_zpowers_iff.2 ⟨0, n1 n h⟩, Subgroup.mem_zpowers_iff.2 ⟨1, zpow_one _⟩, fun u hu v hv => ?_, fun n h => by simpa using hχ n 0 (n1 n h),
    by simpa using hχ x 1 (zpow_one _), fun u hu c => ?_⟩
  · obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 hu
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.1 hv
    rw [hχ _ _ ha, hχ _ _ hb, hχ (u * v) (a + b) (by rw [zpow_add, ha, hb, map_mul]), Int.cast_add]
  · obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 hu
    rw [hχ _ _ ha, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at c
    obtain ⟨s, t, st⟩ := (((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 c).pow_left (m := i)).symm
    have o : π x ^ ((p : ℤ) ^ i) = 1 := by rw [← Nat.cast_pow, zpow_natCast, ← hi, pow_orderOf_eq_one]
    refine ⟨s, (QuotientGroup.eq_one_iff _).1 (show π _ = 1 from ?_)⟩
    rw [map_mul, map_inv, map_zpow, ← ha, inv_mul_eq_one, ← zpow_mul', ← zpow_one (π x), ← zpow_mul, one_mul, ← st, zpow_add, zpow_mul' _ t, o, one_zpow, mul_one]
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem exists_primitive_mul_forms_on_tree {k} (G : CuspidalGraphOfGroups Y.Q k 0) (hG : G.Good p (nl _) Y.g) (U : Subgroup Y.Q) (χ m : Y.Q → ZMod p) (am : ∀ u ∈ U, ∀ v ∈ U, m (u * v) = m u + m v)
    (F : Fin (G.r + 1) → Y.Q → ZMod p) (F1 : ∀ v, IsLocallyConstant (F v)) (F2 : ∀ v, ∀ u ∈ U, ∀ f, ∀ d ∈ G.D v, F v (u * f * d) = χ u + F v f)
    (μ : Fin k → Y.Q → ZMod p) (μ1 : ∀ e, IsLocallyConstant (μ e)) (μ2 : ∀ e, ∀ u ∈ U, ∀ f, ∀ c ∈ Cyc (G.c e), μ e (u * f * c) = m u + μ e f) :
    ∃ κ : Y.Q → ZMod p, ∀ u ∈ U, ∀ v ∈ U, κ (u * v) = κ u + κ v + m u * χ v := by
  have χ1 : χ 1 = 0 := by simpa using F2 0 1 U.one_mem 1 1 (one_mem _)
  have m1 : m 1 = 0 := by simpa using am 1 U.one_mem 1 U.one_mem
  have Fr : ∀ v f, ∀ d ∈ G.D v, F v (f * d) = F v f := fun v f d h => by simpa [χ1] using F2 v 1 U.one_mem f d h
  have Fl : ∀ v, ∀ u ∈ U, ∀ f, F v (u * f) = χ u + F v f := fun v u h f => by simpa using F2 v u h f 1 (one_mem _)
  have c1 : ∀ e, G.c e ∈ G.D (G.vt e) := fun e => G.hy _
  have c0 : ∀ e, (G.t e)⁻¹ * G.c e * G.t e ∈ G.D (G.vo e) := fun e => by
    rw [show G.c e = _ from eq_inv_of_mul_eq_one_right (hG.1.2.1 e)]
    simpa [mul_assoc, CuspidalGraphOfGroups.vo] using G.hy (.inl (e, false))
  let h : Fin k → Y.Q → ZMod p := fun e f => F (G.vo e) (f * G.t e) - F (G.vt e) f
  have hl : ∀ e, IsLocallyConstant (h e) := fun e => ((F1 _).comp_continuous (continuous_mul_const _)).sub (F1 _)
  have hr : ∀ e f, h e (f * G.c e) = h e f := fun e f => by
    simp only [h]
    rw [Fr _ f _ (c1 e), show f * G.c e * G.t e = f * G.t e * ((G.t e)⁻¹ * G.c e * G.t e) by group, Fr _ _ _ (c0 e)]
  have hu : ∀ e, ∀ u ∈ U, ∀ f, h e (u * f) = h e f := fun e u a f => by
    simp only [h]
    rw [mul_assoc, Fl _ u a, Fl _ u a]; ring
  obtain ⟨Φ, Φ1, Φ2, Φ3⟩ := SurfaceActionWeightCriterion.su_holds₃ p Y.Q k G (C.proP_surfaceGroup Y) hG.1 hG.2.2.2.2.1 (fun e f => μ e f * h e f) (fun e => (μ1 e).mul (hl e)) fun e f => by
    rw [hr, show μ e (f * G.c e) = μ e f by simpa [m1] using μ2 e 1 U.one_mem f _ (UniformWeights₂.self_mem_cyc₃ _)]
  have K : ∀ u ∈ U, ∀ f, Φ 0 (u * f) - Φ 0 f - m u * F 0 f = Φ 0 u - Φ 0 1 - m u * F 0 1 := fun u a f => by
    have := hG.2.2.1 (fun v f => Φ v (u * f) - Φ v f - m u * F v f) (fun v => (((Φ1 v).comp_continuous (continuous_const_mul u)).sub (Φ1 v)).sub ((IsLocallyConstant.const (m u)).mul (F1 v)))
      (fun v f d o => by simp only [← mul_assoc, Φ2 v _ d o, Fr v f d o]) (fun e f => by
        have a1 := Φ3 e (u * f)
        have a2 := Φ3 e f
        simp only [hu e u a f, show μ e (u * f) = m u + μ e f by simpa using μ2 e u a f 1 (one_mem _)] at a1
        simp only [← mul_assoc]
        simp only [h] at a1 a2
        linear_combination a1 - a2) 0 0 f 1
    simpa using this
  refine ⟨fun u => Φ 0 u - Φ 0 1 - m u * F 0 1, fun u a v b => ?_⟩
  have := K u a v
  have e := Fl 0 v b 1
  rw [mul_one] at e
  simp only [am u a v b]
  rw [e] at this
  linear_combination this
end ProPGrothendieck.SO.FiniteOrbits₃
