import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.SecondKindRelation.StableRanges

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology Multiplicative ProPGrothendieck.SO.C ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (PreservesSubgroupFamily PowerHasSingleRoot FrattiniTowerStep FrattiniTowerIntersection Kb)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
open Subgroup (zpowers)
open MulAut (conj)
open ProPGrothendieck.VirtuallySolubleAction (AdK IsPolynomialAlongLayer)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} (H : AdK p G) {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q))
theorem j2_inv {A : Type} [AddCommGroup A] [TopologicalSpace A] {l : Y.Q → A} (h : IsZeroExtendedHom O l) {y : Y.Q} (m : y ∈ O) : l y⁻¹ = -l y := by
  have a := h.2.2 _ m _ (inv_mem m)
  rw [mul_inv_cancel, SO.U.t0_one h] at a
  exact (neg_eq_of_add_eq_zero_right a.symm).symm
theorem form_eq_zero_of_mem_imageRootWeightZeroSubgroup {t s : MulAut Y.Q} {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom O l) (n : lg t l = 0) (r : ∀ z, IsRootDifference (zpowers t) O z → l z = 0) (w : ∀ m, ∃ l', IsZeroExtendedHom O l' ∧ l = (lg s)^[m] l') {y : Y.Q} (hy : y ∈ ImageRootWeightZeroSubgroup t s O) : l y = 0 := by
  have k : y ∈ O ∧ l y = 0 := by
    induction hy using Subgroup.closure_induction with
    | mem y h => exact ⟨h.1, h.2 l n r w⟩
    | one => exact ⟨one_mem _, SO.U.t0_one hl⟩
    | mul a b _ _ c d => exact ⟨mul_mem c.1 d.1, by rw [hl.2.2 _ c.1 _ d.1, c.2, d.2, add_zero]⟩
    | inv a _ c => exact ⟨inv_mem c.1, by rw [j2_inv hl c.1, c.2, neg_zero]⟩
  exact k.2
include H o
theorem j2_c3 {t s : MulAut Y.Q} (mt : t ∈ G) (ms : s ∈ G) {L : ℂ_[p]} (L0 : L ≠ 0) {k : ℕ} (k0 : k ≠ 0)
    (fr : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg t (lg s l) - lg s (lg t l) = L • lg t l ∧ ∀ y, IsRootDifference (zpowers t) O y → lg t l = 0 → lg s l y = L * l y) {μ : Y.Q} (hμ : μ ∈ ImageRootWeightZeroSubgroup t s O)
    (ev : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg s l μ = ((k : ℂ_[p]) + 1) * L * l μ) {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom O l) (n : lg t l = 0) : l μ = 0 := by
  obtain ⟨d, hd⟩ := range_iterate_lg_stable H o ms
  have S := natural_operator_log H ms
  have T := natural_operator_log H mt
  have k1 : ∀ f : Y.Q → ℂ_[p], IsZeroExtendedHom O f → lg t f = 0 → lg t (lg s f) = 0 := fun f hf e => by
    have a := (fr f hf).1
    rwa [e, j2_z H o ms, smul_zero, sub_zero] at a
  have kn : ∀ j, lg t ((lg s)^[j] l) = 0 := fun j => by
    induction j with
    | zero => exact n
    | succ j ih => rw [Function.iterate_succ_apply']; exact k1 _ (form_iterate_log H o ms hl j) ih
  have cm : ∀ (j : ℕ) (f : Y.Q → ℂ_[p]), IsZeroExtendedHom O f → (lg s)^[j] (lg s f - L • f) = lg s ((lg s)^[j] f) - L • (lg s)^[j] f := fun j => by
    induction j with
    | zero => intro f _; rfl
    | succ j ih =>
      intro f hf
      rw [Function.iterate_succ_apply, log_form_sub H o ms (S.ho o hf) (gr_hs L hf), S.sm L o hf, ih _ (S.ho o hf), ← Function.iterate_succ_apply]
  have h1 := form_iterate_log H o ms hl d
  have z : (lg s ((lg s)^[d] l) - L • (lg s)^[d] l) μ = 0 := form_eq_zero_of_mem_imageRootWeightZeroSubgroup (form_sub₂ (S.ho o h1) (gr_hs L h1))
    (by rw [log_form_sub H o mt (S.ho o h1) (gr_hs L h1), T.sm L o h1, k1 _ h1 (kn d), kn d, smul_zero, sub_zero])
    (fun y hy => by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (fr _ h1).2 y hy (kn d), sub_self])
    (fun j => by
      obtain ⟨l', h', e'⟩ := hd l hl j
      exact ⟨_, form_sub₂ (S.ho o h') (gr_hs L h'), by rw [cm j l' h', ← e']⟩) hμ
  have pw : ∀ j, (lg s)^[j] l μ = (((k : ℂ_[p]) + 1) * L) ^ j * l μ := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ev _ (form_iterate_log H o ms hl j), ih, pow_succ]; ring
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ev _ h1, pw d] at z
  have c0 : ((k : ℂ_[p]) + 1) * L ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) L0
  have e : (k : ℂ_[p]) * L * (((k : ℂ_[p]) + 1) * L) ^ d * l μ = 0 := by linear_combination z
  exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 k0) L0) (pow_ne_zero _ c0))
theorem j2_wt {s : MulAut Y.Q} (ms : s ∈ G) (cs : Continuous s) (pws : ∀ (φ : Y.Q → ℂ_[p]) (m : ℕ), IsPolynomialAlongLayer φ → lg (s ^ m) φ = (m : ℂ_[p]) • lg s φ) {q : ℤ_[p]ˣ} {c₀ : ℚ_[p]} (la : MarkedExtensions₂.B.laL p ((q : ℤ_[p]) : ℚ_[p]) c₀)
    {a J : ℕ} (ks : IsOpenInvariant (s ^ a) O) {ω : Y.Q} (hω : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ((s ^ a) ω) = zC p ((q : ℤ_[p]) ^ J) * l ω) {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom O l) :
    (a : ℂ_[p]) * lg s l ω = (J : ℂ_[p]) * algebraMap ℚ_[p] ℂ_[p] c₀ * l ω := by
  have it : ∀ (j : ℕ) (f : Y.Q → ℂ_[p]), IsZeroExtendedHom O f → f (((s ^ a) ^ j) ω) = zC p ((q : ℤ_[p]) ^ J) ^ j * f ω := fun j => by
    induction j with
    | zero => intro f _; simp
    | succ j ih =>
      intro f hf
      rw [pow_succ, MulAut.mul_apply]
      have := hω _ (isForm_comp_of_isOpenInvariant hf (continuous_coe_pow (continuous_coe_pow cs a) j) (ks.pow j))
      rw [Function.comp_apply, Function.comp_apply, ih f hf] at this
      rw [this]
      ring
  have t1 := VirtuallySolubleAction.ad_tend H (pow_mem ms a) (growth_property_of_homomorphism H o hl) ω
  have t2 := ((((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto _).comp (MarkedExtensions₂.B.isLog_pow la J)).mul_const (l ω))
  have e := tendsto_nhds_unique t1 (t2.congr fun n => by
    rw [it _ l hl]
    simp only [Function.comp_apply, Algebra.smul_def, map_mul, map_sub, map_pow, map_one, map_inv₀, map_natCast, Algebra.algebraMap_self]
    have : zC p (q : ℤ_[p]) = algebraMap ℚ_[p] ℂ_[p] ((q : ℤ_[p]) : ℚ_[p]) := rfl
    rw [this]
    ring)
  rw [pws l a (growth_property_of_homomorphism H o hl), Pi.smul_apply, smul_eq_mul] at e
  rw [e, nsmul_eq_mul, map_mul, map_natCast]
end ProPGrothendieck.SO.A.B
