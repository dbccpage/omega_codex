import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages

noncomputable section
namespace ProPGrothendieck.SO.A
open Multiplicative Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open MulAut (conj)

theorem exists_exact_weight_bottom {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (T N : Module.End k V) (κ β : k)
    (e : T * N + κ • N = N * T) (l : V) (m : ℕ) (n0 : N l ≠ 0) (n2 : N (N l) = 0) (g : ((T - β • 1) ^ m) (N l) = 0) :
    ∃ (u : V) (i : ℕ), ((T - (β + κ) • 1) ^ i) u = 0 ∧ N u ≠ 0 ∧ N (N u) = 0 ∧ T (N u) = β • N u := by
  classical
  have sc : SemiconjBy N T (T + κ • 1) := by
    show N * T = (T + κ • 1) * N
    rw [← e, add_mul, smul_mul_assoc, one_mul]
  have cm : ∀ f : k[X], N * aeval T f = aeval (T + κ • 1) f * N := by
    intro f
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, mul_add, add_mul, ha, hb]
    | monomial n a =>
      rw [aeval_monomial, aeval_monomial, ← mul_assoc, ← Algebra.commutes, mul_assoc, (sc.pow_right n).eq, mul_assoc]
  have cm' : ∀ (f : k[X]) v, N (aeval T f v) = aeval (T + κ • 1) f (N v) := fun f v => LinearMap.congr_fun (cm f) v
  have ex : ∃ j : ℕ, ((T - β • 1) ^ j) (N l) = 0 := ⟨m, g⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find ex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h => n0 (by
    have := Nat.find_spec ex
    rwa [h, pow_zero] at this)
  have j1 : ((T - β • 1) ^ (j + 1)) (N l) = 0 := hj ▸ Nat.find_spec ex
  have j0 : ((T - β • 1) ^ j) (N l) ≠ 0 := Nat.find_min ex (by omega)
  obtain ⟨x, hx⟩ : ∃ x, x = ((T - β • 1) ^ j) (N l) := ⟨_, rfl⟩
  rw [← hx] at j0
  have tx : T x = β • x := by
    rw [pow_succ', Module.End.mul_apply, ← hx] at j1
    simpa [sub_eq_zero] using j1
  have a1 : ∀ c : k, aeval T ((X - C c) ^ j) = (T - c • 1) ^ j := fun c => by
    simp only [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have a2 : aeval (T + κ • 1) ((X - C (β + κ)) ^ j) = (T - β • 1) ^ j := by
    simp only [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    congr 1; rw [add_smul]; abel
  have nx : N x = 0 := by rw [hx, ← a1, cm', n2, map_zero]
  obtain ⟨h, hm, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly k T)
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)) (β + κ)
  have h0 : h.eval (β + κ) ≠ 0 := fun z => hd (dvd_iff_isRoot.2 z)
  have nu : N (aeval T (h * (X - C (β + κ)) ^ j) l) = h.eval (β + κ) • x := by
    rw [cm', map_mul, Module.End.mul_apply, a2, ← hx]
    exact Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (by simp [tx, add_smul]), j0⟩
  refine ⟨aeval T (h * (X - C (β + κ)) ^ j) l, rootMultiplicity (β + κ) (minpoly k T), ?_, ?_, ?_, ?_⟩
  · have a3 : (T - (β + κ) • 1) ^ rootMultiplicity (β + κ) (minpoly k T) = aeval T ((X - C (β + κ)) ^ rootMultiplicity (β + κ) (minpoly k T)) := by
      simp only [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [a3, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← hm, map_mul, minpoly.aeval, zero_mul]; rfl
  · rw [nu]; exact smul_ne_zero h0 j0
  · rw [nu, map_smul, nx, smul_zero]
  · rw [nu, map_smul, tx, smul_comm]

variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (τ : Multiplicative ℤ_[p] →* MulAut Y.Q)
  (c : Continuous fun z : Multiplicative ℤ_[p] × Y.Q => τ z.1 z.2) {l : Y.Q → ℂ_[p]} (cl : Continuous l)
include c cl

theorem log_eq_zero_of_fixed_by_line_point {w : ℤ_[p]} (w0 : w ≠ 0) (h : l ∘ τ (ofAdd w) = l) : lg (τ (ofAdd 1)) l = 0 := by
  have a : ∀ v : ℤ_[p], ∀ x, l (τ (ofAdd (v * w)) x) = l x := fun v =>
    PadicInt.denseRange_natCast.induction_on (p := fun v : ℤ_[p] => ∀ x, l (τ (ofAdd (v * w)) x) = l x) v
      (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_eq
          (cl.comp (c.comp ((continuous_ofAdd.comp (continuous_mul_const w)).prodMk continuous_const))) continuous_const)
      (fun n x => by
        rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]
        exact congrFun (C.comp_pow_eq_of_comp_eq h n) x)
  have b : ∀ (j : ℕ) x, l ((τ (ofAdd 1) ^ p ^ (j + w.valuation)) x) = l x := fun j x => by
    have s := PadicInt.unitCoeff_spec w0
    have e : (p : ℤ_[p]) ^ j * ((PadicInt.unitCoeff w0)⁻¹ : ℤ_[p]ˣ) * w = ((p ^ (j + w.valuation) : ℕ) : ℤ_[p]) := by
      calc (p : ℤ_[p]) ^ j * ((PadicInt.unitCoeff w0)⁻¹ : ℤ_[p]ˣ) * w
          = (p : ℤ_[p]) ^ j * ((PadicInt.unitCoeff w0)⁻¹ : ℤ_[p]ˣ) * ((PadicInt.unitCoeff w0 : ℤ_[p]) * (p : ℤ_[p]) ^ w.valuation) := by rw [← s]
        _ = ((p ^ (j + w.valuation) : ℕ) : ℤ_[p]) := by rw [mul_assoc, Units.inv_mul_cancel_left, ← pow_add]; push_cast; rfl
    have := a ((p : ℤ_[p]) ^ j * ((PadicInt.unitCoeff w0)⁻¹ : ℤ_[p]ˣ)) x
    rwa [e, ← nsmul_one, ofAdd_nsmul, map_pow] at this
  funext x
  refine Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop w.valuation] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [b j, sub_self, mul_zero]; rfl

theorem continuous_pb_sub_one_pow (m : ℕ) {X : Type} [TopologicalSpace X] {f : X → Multiplicative ℤ_[p]} {g : X → Y.Q} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => ((pb (τ (f a)) - 1) ^ m) l (g a) := by
  induction m generalizing g with
  | zero => exact cl.comp hg
  | succ m ih =>
    have e : (fun a => ((pb (τ (f a)) - 1) ^ (m + 1)) l (g a))
        = fun a => ((pb (τ (f a)) - 1) ^ m) l (τ (f a) (g a)) - ((pb (τ (f a)) - 1) ^ m) l (g a) := by
      funext a; rw [pow_succ']; rfl
    rw [e]
    exact (ih (c.comp (hf.prodMk hg))).sub (ih hg)

theorem unipotent_closure_powers (n m : ℕ) (h : ((pb (τ (ofAdd 1) ^ n) - 1) ^ m) l = 0) (z : ℤ_[p]) : ((pb (τ (ofAdd (z * n))) - 1) ^ m) l = 0 := by
  have key : ∀ j : ℕ, ((pb (τ (ofAdd ((j : ℤ_[p]) * n))) - 1) ^ m) l = 0 := by
    intro j
    have e : τ (ofAdd ((j : ℤ_[p]) * n)) = (τ (ofAdd 1) ^ n) ^ j := by
      rw [← Nat.cast_mul, ← nsmul_one, ofAdd_nsmul, map_pow, mul_comm, pow_mul]
    have f : pb ((τ (ofAdd 1) ^ n) ^ j) - 1 = (∑ i ∈ Finset.range j, pb (τ (ofAdd 1) ^ n) ^ i) * (pb (τ (ofAdd 1) ^ n) - 1) := by
      rw [geom_sum_mul, C.pb_pow₂]
    have g : Commute (∑ i ∈ Finset.range j, pb (τ (ofAdd 1) ^ n) ^ i) (pb (τ (ofAdd 1) ^ n) - 1) :=
      Commute.sum_left _ _ _ fun i _ => ((Commute.refl _).sub_right (Commute.one_right _)).pow_left i
    rw [e, f, g.mul_pow, Module.End.mul_apply, h, map_zero]
  have ct : ∀ x, Continuous fun z : ℤ_[p] => ((pb (τ (ofAdd (z * n))) - 1) ^ m) l x := fun x =>
    continuous_pb_sub_one_pow τ c cl m (f := fun z : ℤ_[p] => ofAdd (z * n)) (g := fun _ => x) (continuous_ofAdd.comp (continuous_mul_const (n : ℤ_[p]))) continuous_const
  obtain ⟨F, hF⟩ : ∃ F : ℤ_[p] → Y.Q → ℂ_[p], F = fun z => ((pb (τ (ofAdd (z * n))) - 1) ^ m) l := ⟨_, rfl⟩
  replace key : ∀ j : ℕ, F j = 0 := fun j => by rw [hF]; exact key j
  replace ct : ∀ x, Continuous fun z => F z x := fun x => by rw [hF]; exact ct x
  have gl : F z = 0 := by
    funext x
    have cls : IsClosed ((fun z => F z x) ⁻¹' {0}) := isClosed_singleton.preimage (ct x)
    exact closure_minimal (by rintro _ ⟨j, rfl⟩; exact congrFun (key j) x) cls (PadicInt.denseRange_natCast z)
  rw [hF] at gl
  exact gl

end ProPGrothendieck.SO.A
