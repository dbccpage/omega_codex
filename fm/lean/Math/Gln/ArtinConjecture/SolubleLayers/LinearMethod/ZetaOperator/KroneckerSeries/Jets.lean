import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.HondaDisc
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
open Filter Topology PowerSeries
namespace ArtinSoluble.L.Op.Kron
open Loc EllipticFunctions
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {s : Bool} {ι : ℂ →+* ℂ_[p]} {c : ℂ_[p]} {z : ℂ} {a : Q2 p} {f f' : ℂ → ℂ} {g g' : ℂ_[p]⟦X⟧}

theorem d_add : der 𝔈 s (g + g') = der 𝔈 s g + der 𝔈 s g' := by simp [der, add_mul]
theorem d_smul : der 𝔈 s (c • g) = c • der 𝔈 s g := by simp [der, smul_comm c]
theorem d_mul : der 𝔈 s (g * g') = der 𝔈 s g * g' + g * der 𝔈 s g' := by simp [der, smul_eq_C_mul]; ring

variable (𝔈 s) in
theorem d_eq (g : ℂ_[p]⟦X⟧) : 𝔈.per s s • (der 𝔈 s g * CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0)) = CompatibilityTheory.PowerSeries.derivative ℂ_[p] g := by
  have ne : 𝔈.per s s ≠ 0 := by apply Curve.per_ne_zero
  have : CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0) * _ = 1 := smul_right_injective _ (inv_ne_zero ne) (derivation_hondaLog 𝔈 s)
  rw [der, smul_mul_assoc, smul_inv_smul₀ ne, mul_right_comm, mul_assoc, this, mul_one]

theorem tor_lt : ‖tor 𝔈 s a‖ < 1 := (range_lev 𝔈 s).le ⟨_, rfl⟩

theorem j_succ (r) : jet 𝔈 s g (r + 1) a = jet 𝔈 s (der 𝔈 s g) r a := rfl

theorem j_smul (r) : jet 𝔈 s (c • g) r a = c * jet 𝔈 s g r a := by
  induction r generalizing g with
  | zero => exact ev_smul ..
  | succ r ih => simp only [j_succ, d_smul, ih]

theorem j_add (h : Conv g) (h' : Conv g') (r) : jet 𝔈 s (g + g') r a = jet 𝔈 s g r a + jet 𝔈 s g' r a := by
  induction r generalizing g g' with
  | zero => exact ev_add h h' tor_lt
  | succ r ih => simp only [j_succ, d_add, ih (h.der 𝔈 s) (h'.der 𝔈 s)]

theorem j_zero : jet 𝔈 s g 0 0 = constantCoeff g := by
  rw [jet, tor, zero_smul, lev_zero, ev, tsum_eq_single 0 fun n h => by simp [h]]; simp

theorem eq_of_jets (h : ∀ r, jet 𝔈 s g r 0 = jet 𝔈 s g' r 0) : g = g' := by
  ext n
  induction n using Nat.case_strong_induction_on generalizing g g' with
  | hz => simpa [j_zero] using h 0
  | hi n ih =>
    refine mul_right_cancel₀ n.cast_add_one_ne_zero ?_
    rw [← coeff_derivative, ← coeff_derivative, ← d_eq 𝔈 s g, ← d_eq 𝔈 s g', coeff_smul, coeff_smul, coeff_mul, coeff_mul]
    exact congrArg _ (Finset.sum_congr rfl fun x hx => by
      rw [ih x.1 (Nat.le.intro (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)) (g := der 𝔈 s g) (g' := der 𝔈 s g') fun r => h (r + 1)])

variable (𝔈 s ι c z a f g) in
def Jet : Prop := AnalyticAt ℂ f z ∧ ∀ r, ι (iteratedDeriv r f z) = c ^ r * jet 𝔈 s g r a

theorem Jet.const (x : ℂ) : Jet 𝔈 s ι c z a (fun _ => x) (ι x • 1) := ⟨analyticAt_const, fun r => by
  rw [j_smul, iteratedDeriv_const]
  cases r
  · simp [jet, ev, coeff_one]
  · rw [j_succ, show der 𝔈 s 1 = (0 : ℂ_[p]) • 1 by simp [der], j_smul]; simp⟩

theorem Jet.add (v : Conv g) (v' : Conv g') (h : Jet 𝔈 s ι c z a f g) (h' : Jet 𝔈 s ι c z a f' g') : Jet 𝔈 s ι c z a (f + f') (g + g') :=
  ⟨h.1.add h'.1, fun r => by rw [iteratedDeriv_add h.1.contDiffAt h'.1.contDiffAt, map_add, h.2, h'.2, j_add v v', mul_add]⟩

theorem Jet.diff (h : Jet 𝔈 s ι c z a f g) : Jet 𝔈 s ι c z a (deriv f) (c • der 𝔈 s g) :=
  ⟨h.1.deriv, fun r => by rw [← iteratedDeriv_succ', h.2, j_smul, j_succ]; ring⟩

theorem Jet.mul (v : Conv g) (v' : Conv g') (h : Jet 𝔈 s ι c z a f g) (h' : Jet 𝔈 s ι c z a f' g') : Jet 𝔈 s ι c z a (f * f') (g * g') := by
  refine ⟨h.1.mul h'.1, fun r => ?_⟩
  induction r generalizing f f' g g' with
  | zero => simpa [jet, ev_mul v v' tor_lt] using congrArg₂ (· * ·) (h.2 0) (h'.2 0)
  | succ r ih =>
    have e : deriv (f * f') =ᶠ[𝓝 z] deriv f * f' + f * deriv f' :=
      (h.1.eventually_analyticAt.and h'.1.eventually_analyticAt).mono fun _ e => deriv_mul e.1.differentiableAt e.2.differentiableAt
    rw [iteratedDeriv_succ', e.iteratedDeriv_eq, iteratedDeriv_add (h.1.deriv.mul h'.1).contDiffAt (h.1.mul h'.1.deriv).contDiffAt, map_add,
      ih ((v.der 𝔈 s).smul c) v' h.diff h', ih v ((v'.der 𝔈 s).smul c) h h'.diff, j_succ, d_mul, j_add ((v.der 𝔈 s).mul v') (v.mul (v'.der 𝔈 s)),
      smul_mul_assoc, mul_smul_comm, j_smul, j_smul]
    ring

end ArtinSoluble.L.Op.Kron
