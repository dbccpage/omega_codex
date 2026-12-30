import Gln.AutomorphicForms.GeneralLinear.Group01.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.Weak

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleCharacterConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Rq

variable {k : Type} [Field k] [NumberField k]

theorem sq_near (z : EE k) (h : ‖z - 1‖ ≤ 1 / 2) : IsSquare z := by
  have h1 : ∀ w, 0 ≤ z.1 w := fun w => by
    have h2 : ‖(z - 1).1 w‖ ≤ 1 / 2 := ((norm_le_pi_norm _ w).trans (norm_fst_le _)).trans h
    have h3 : (z - 1).1 w = z.1 w - 1 := rfl
    rw [h3, Real.norm_eq_abs] at h2
    linarith [(abs_le.1 h2).1]
  have h2 : ∀ w, ∃ r : ℂ, r ^ 2 = z.2 w := fun w => IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose r hr using h2
  exact ⟨(fun w => √(z.1 w), r), Prod.ext (funext fun w => (Real.mul_self_sqrt (h1 w)).symm)
    (funext fun w => by rw [← hr w, sq]; rfl)⟩

def e1 (S : Finset (Pl k)) (e : Pl k → ℂ) (v : Pl k) : ℂ := if v ∈ S then 1 else e v
def F (S : Finset (Pl k)) (e : Pl k → ℂ) (x : (Ad k)ˣ) : ℂ := ∏ᶠ v, e1 S e v ^ ordv v (pv v x.val)

theorem e1_norm {S : Finset (Pl k)} {e : Pl k → ℂ} (he : ∀ v ∉ S, ‖e v‖ = 1) (v : Pl k) : ‖e1 S e v‖ = 1 := by
  unfold e1; split_ifs with h
  · simp
  · exact he v h

theorem e1_ne {S : Finset (Pl k)} {e : Pl k → ℂ} (he : ∀ v ∉ S, ‖e v‖ = 1) (v : Pl k) : e1 S e v ≠ 0 := by
  intro h; have := e1_norm he v; rw [h, norm_zero] at this; exact zero_ne_one this

theorem F_eq (S : Finset (Pl k)) (e : Pl k → ℂ) (j : Pl k → ℤ) : ∏ᶠ v ∉ S, e v ^ j v = ∏ᶠ v, e1 S e v ^ j v := by
  refine finprod_congr fun v => ?_
  rw [finprod_eq_if]
  by_cases h : v ∈ S <;> simp [e1, h]

theorem ord_one (hb : AdeleComponentProperties k) (v : Pl k) (y : v.adicCompletion k) (h : ‖y‖ = 1) : ordv v y = 0 := by
  have := ((hb.nrm v y).2.1 0).2 (by simpa using h)
  simp [ordv, this]

theorem ord_mul (v : Pl k) (x y : v.adicCompletion k) (hx : x ≠ 0) (hy : y ≠ 0) : ordv v (x * y) = ordv v x + ordv v y := by
  have h1 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h2 : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  simp only [ordv, map_mul, WithZero.log_mul h1 h2]; ring

theorem idele_localComponent_ne_zero (v : Pl k) (x : (Ad k)ˣ) : pv v x.val ≠ 0 := by
  intro h
  have : pv v x.val * pv v (x⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [h, zero_mul] at this; exact zero_ne_one this

theorem supp (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (e : Pl k → ℂ) (x : (Ad k)ˣ) :
    (Function.mulSupport fun v => e1 S e v ^ ordv v (pv v x.val)).Finite := by
  refine (Filter.eventually_cofinite.1 (GeneralLinearForms.Proofs₂.AdelicWeakApproximation.unit_ae hb x)).subset fun v hv h => hv ?_
  show e1 S e v ^ ordv v (pv v x.val) = 1
  rw [ord_one hb v _ h, zpow_zero]

theorem F_mul (hb : AdeleComponentProperties k) {S : Finset (Pl k)} {e : Pl k → ℂ} (he : ∀ v ∉ S, ‖e v‖ = 1) (x y : (Ad k)ˣ) :
    F S e (x * y) = F S e x * F S e y := by
  unfold F
  rw [← finprod_mul_distrib (supp hb S e x) (supp hb S e y)]
  refine finprod_congr fun v => ?_
  rw [Units.val_mul, map_mul, ord_mul v _ _ (idele_localComponent_ne_zero v x) (idele_localComponent_ne_zero v y), zpow_add₀ (e1_ne he v)]

theorem F_norm {S : Finset (Pl k)} {e : Pl k → ℂ} (he : ∀ v ∉ S, ‖e v‖ = 1) (x : (Ad k)ˣ) : ‖F S e x‖ = 1 := by
  unfold F
  refine finprod_induction (fun z : ℂ => ‖z‖ = 1) (by simp) (fun a b ha hb => by rw [norm_mul, ha, hb, one_mul]) fun v => ?_
  rw [norm_zpow, e1_norm he, _root_.one_zpow]

theorem F_unit (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (e : Pl k → ℂ) (x : (Ad k)ˣ) (h : ∀ v ∉ S, ‖pv v x.val‖ = 1) : F S e x = 1 := by
  unfold F
  refine finprod_eq_one_of_forall_eq_one fun v => ?_
  by_cases hv : v ∈ S
  · simp [e1, hv]
  · rw [ord_one hb v _ (h v hv), zpow_zero]

theorem F_single (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (e : Pl k → ℂ) (x : (Ad k)ˣ) (v : Pl k) (hv : v ∉ S)
    (h : ∀ w ≠ v, pv w x.val = 1) : F S e x = e v ^ ordv v (pv v x.val) := by
  unfold F
  rw [finprod_eq_single _ v fun w hw => by rw [h w hw, ord_one hb w _ norm_one, zpow_zero]]
  simp [e1, hv]

def IsSquareAtInfinityCongruentOne (S : Finset (Pl k)) (M x : (Ad k)ˣ) : Prop := IsSquare (pinf x.val) ∧ ∀ v ∈ S, ‖pv v x.val - 1‖ ≤ ‖pv v M.val‖

theorem nu (hb : AdeleComponentProperties k) (v : Pl k) (y : v.adicCompletion k) (h : ‖y - 1‖ < 1) : ‖y‖ = 1 := by
  apply le_antisymm
  · have := ((hb.nrm v (y - 1)).2.2 1).2
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  · have := ((hb.nrm v y).2.2 (-(y - 1))).2
    rw [norm_neg, show y + -(y - 1) = 1 by ring, norm_one] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (not_le.2 h)

theorem isSquareAtInfinityCongruentOne_one (S : Finset (Pl k)) (M : (Ad k)ˣ) : IsSquareAtInfinityCongruentOne S M 1 :=
  ⟨by rw [Units.val_one, map_one]; exact IsSquare.one, fun v _ => by simp⟩

theorem isSquareAtInfinityCongruentOne_mul (hb : AdeleComponentProperties k) {S : Finset (Pl k)} {M : (Ad k)ˣ} (hM : ∀ v ∈ S, ‖pv v M.val‖ < 1) {x y : (Ad k)ˣ}
    (hx : IsSquareAtInfinityCongruentOne S M x) (hy : IsSquareAtInfinityCongruentOne S M y) : IsSquareAtInfinityCongruentOne S M (x * y) := by
  refine ⟨by rw [Units.val_mul, map_mul]; exact hx.1.mul hy.1, fun v hv => ?_⟩
  have h1 := nu hb v _ ((hy.2 v hv).trans_lt (hM v hv))
  have h2 := ((hb.nrm v ((pv v x.val - 1) * pv v y.val)).2.2 (pv v y.val - 1)).2
  rw [norm_mul, h1, mul_one] at h2
  rw [Units.val_mul, map_mul, show pv v x.val * pv v y.val - 1 = (pv v x.val - 1) * pv v y.val + (pv v y.val - 1) by ring]
  exact h2.trans (max_le (hx.2 v hv) (hy.2 v hv))

theorem isSquareAtInfinityCongruentOne_inv (hb : AdeleComponentProperties k) {S : Finset (Pl k)} {M : (Ad k)ˣ} (hM : ∀ v ∈ S, ‖pv v M.val‖ < 1) {x : (Ad k)ˣ}
    (hx : IsSquareAtInfinityCongruentOne S M x) : IsSquareAtInfinityCongruentOne S M x⁻¹ := by
  constructor
  · have h : pinf (x⁻¹).val * pinf x.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h2 : pinf (x⁻¹).val = pinf (x⁻¹).val * pinf (x⁻¹).val * pinf x.val := by rw [mul_assoc, h, mul_one]
    rw [h2]; exact (IsSquare.mul_self _).mul hx.1
  · intro v hv
    have h : pv v (x⁻¹).val * pv v x.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h1 := nu hb v _ ((hx.2 v hv).trans_lt (hM v hv))
    have h3 : ‖pv v (x⁻¹).val‖ = 1 := by
      have := congrArg norm h; rwa [norm_mul, h1, mul_one, norm_one] at this
    have h4 : pv v (x⁻¹).val - 1 = -((pv v x.val - 1) * pv v (x⁻¹).val) := by
      rw [sub_mul, mul_comm (pv v x.val), h]; ring
    rw [h4, norm_neg, norm_mul, h3, mul_one]; exact hx.2 v hv

theorem principalIdele_mul (a b : kˣ) : ru (a * b) = ru a * ru b := map_mul _ a b
theorem ru_map_inv (a : kˣ) : ru a⁻¹ = (ru a)⁻¹ := map_inv _ a
theorem principalIdele_one : ru (1 : kˣ) = 1 := map_one _

theorem exU (hb : AdeleComponentProperties k) (hs : St_sa) (S : Finset (Pl k)) (M x : (Ad k)ˣ) : ∃ ξ : kˣ, IsSquareAtInfinityCongruentOne S M (x * ru ξ) := by
  obtain ⟨ξ, h1, h2⟩ := GeneralLinearForms.Proofs₂.AdelicWeakApproximation.approx hb hs S x M (1 / 2) (by norm_num)
  exact ⟨ξ, sq_near _ h1, fun v hv => (h2 v hv).le⟩

def chi (S : Finset (Pl k)) (M : (Ad k)ˣ) (e : Pl k → ℂ) (x : (Ad k)ˣ) : ℂ :=
  if h : ∃ ξ : kˣ, IsSquareAtInfinityCongruentOne S M (x * ru ξ) then F S e (x * ru h.choose) else 1

theorem product_principalIdele_eq_one (hb : AdeleComponentProperties k) {S : Finset (Pl k)} {M : (Ad k)ˣ} {e : Pl k → ℂ}
    (H : ∀ ξ, One S M ξ → ∏ᶠ v ∉ S, e v ^ ordv v (algebraMap k _ ξ) = 1) (η : kˣ) (h : IsSquareAtInfinityCongruentOne S M (ru η)) : F S e (ru η) = 1 := by
  have ha := hb.alg (η : k)
  have h1 : One S M (η : k) := ⟨η.ne_zero, by rw [← ha.1]; exact h.1, fun v hv => by rw [← ha.2.1 v]; exact h.2 v hv⟩
  have h2 := H _ h1
  rw [F_eq] at h2
  rw [← h2]; unfold F
  refine finprod_congr fun v => ?_
  rw [← ha.2.1 v]; rfl

theorem wd (hb : AdeleComponentProperties k) {S : Finset (Pl k)} {M : (Ad k)ˣ} {e : Pl k → ℂ} (he : ∀ v ∉ S, ‖e v‖ = 1)
    (hM : ∀ v ∈ S, ‖pv v M.val‖ < 1) (H : ∀ ξ, One S M ξ → ∏ᶠ v ∉ S, e v ^ ordv v (algebraMap k _ ξ) = 1)
    (x : (Ad k)ˣ) (ξ : kˣ) (h : IsSquareAtInfinityCongruentOne S M (x * ru ξ)) : chi S M e x = F S e (x * ru ξ) := by
  have hex : ∃ ξ : kˣ, IsSquareAtInfinityCongruentOne S M (x * ru ξ) := ⟨ξ, h⟩
  rw [chi, dif_pos hex]
  have h0 := hex.choose_spec
  set ξ0 := hex.choose
  have e1 : ru (ξ0⁻¹ * ξ) = (x * ru ξ0)⁻¹ * (x * ru ξ) := by
    rw [principalIdele_mul, ru_map_inv, mul_inv, mul_mul_mul_comm, inv_mul_cancel, one_mul]
  have e2 : x * ru ξ = x * ru ξ0 * ru (ξ0⁻¹ * ξ) := by rw [e1, mul_inv_cancel_left]
  have e3 : F S e (ru (ξ0⁻¹ * ξ)) = 1 := product_principalIdele_eq_one hb H _ (by rw [e1]; exact isSquareAtInfinityCongruentOne_mul hb hM (isSquareAtInfinityCongruentOne_inv hb hM h0) h)
  rw [e2, F_mul hb he (x * ru ξ0), e3, mul_one]

end GeneralLinearForms.Proofs₂.IdeleCharacterConstruction
