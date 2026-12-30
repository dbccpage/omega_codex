import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FiniteOrderCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.A AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B Filter
  Topology Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def matrixCongrOneModPow {d : ℕ} (n : ℕ) (M : Matrix (Fin d) (Fin d) ℤ_[p]) : Prop :=
  ∀ i j, (p : ℤ_[p]) ^ n ∣ M i j - (1 : Matrix (Fin d) (Fin d) ℤ_[p]) i j

theorem matrixCongrOneModPow_mul {d n : ℕ} {M N : Matrix (Fin d) (Fin d) ℤ_[p]}
    (hM : matrixCongrOneModPow p n M) (hN : matrixCongrOneModPow p n N) : matrixCongrOneModPow p n (M * N) := by
  intro i j
  have e : (M * N) i j - (1 : Matrix (Fin d) (Fin d) ℤ_[p]) i j =
      ((M - 1) * N) i j + (N i j - (1 : Matrix (Fin d) (Fin d) ℤ_[p]) i j) := by
    have : M * N - 1 = (M - 1) * N + (N - 1) := by rw [sub_mul, one_mul]; abel
    have h2 := congrFun (congrFun this i) j
    simpa only [Matrix.sub_apply, Matrix.add_apply] using h2
  have e2 : ((M - 1) * N) i j = ∑ k, (M - 1) i k * N k j := Matrix.mul_apply
  rw [e, e2]
  exact dvd_add (Finset.dvd_sum fun k _ => by
    rw [Matrix.sub_apply]; exact Dvd.dvd.mul_right (hM i k) _) (hN i j)

theorem matrixCongrOneModPow_of_mul_right {d n : ℕ} {X N : Matrix (Fin d) (Fin d) ℤ_[p]}
    (hN : matrixCongrOneModPow p n N) (hXN : matrixCongrOneModPow p n (X * N)) : matrixCongrOneModPow p n X := by
  intro i j
  have e : X i j - (1 : Matrix (Fin d) (Fin d) ℤ_[p]) i j =
      ((X * N) i j - (1 : Matrix (Fin d) (Fin d) ℤ_[p]) i j) - (X * (N - 1)) i j := by
    have : X - 1 = (X * N - 1) - X * (N - 1) := by rw [mul_sub, mul_one]; abel
    have h2 := congrFun (congrFun this i) j
    simpa only [Matrix.sub_apply] using h2
  have e2 : (X * (N - 1)) i j = ∑ k, X i k * (N - 1) k j := Matrix.mul_apply
  rw [e, e2]
  exact dvd_sub (hXN i j) (Finset.dvd_sum fun k _ => by
    rw [Matrix.sub_apply]; exact Dvd.dvd.mul_left (hN k j) _)

theorem cyclotomicChar_inertia_mul₂ (σ τ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p (σ * τ) = inertiaCyclotomicCharVal p σ * inertiaCyclotomicCharVal p τ := by
  simp [inertiaCyclotomicCharVal, map_mul]

def torsionPointFixingSubgroup {d : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p])
    (n : ℕ) (ha1 : matrixCongrOneModPow p n (a 1)) (hmul : ∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ) :
    Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | σ ∈ H ∧ isTrivialModPow p a n σ}
  one_mem' := ⟨H.one_mem, by simp [inertiaCyclotomicCharVal], ha1⟩
  mul_mem' := by
    rintro σ τ ⟨hσH, hσc, hσa⟩ ⟨hτH, hτc, hτa⟩
    refine ⟨H.mul_mem hσH hτH, ?_, ?_⟩
    · rw [cyclotomicChar_inertia_mul₂]
      have : inertiaCyclotomicCharVal p σ * inertiaCyclotomicCharVal p τ - 1 =
          inertiaCyclotomicCharVal p σ * (inertiaCyclotomicCharVal p τ - 1) + (inertiaCyclotomicCharVal p σ - 1) := by ring
      rw [this]
      exact dvd_add (Dvd.dvd.mul_left hτc _) hσc
    · rw [hmul σ hσH τ hτH]
      exact matrixCongrOneModPow_mul p hτa hσa
  inv_mem' := by
    rintro σ ⟨hσH, hσc, hσa⟩
    refine ⟨H.inv_mem hσH, ?_, ?_⟩
    · have h1 : inertiaCyclotomicCharVal p σ⁻¹ * inertiaCyclotomicCharVal p σ = 1 := by
        rw [← cyclotomicChar_inertia_mul₂, inv_mul_cancel]; simp [inertiaCyclotomicCharVal]
      have : inertiaCyclotomicCharVal p σ⁻¹ - 1 = -(inertiaCyclotomicCharVal p σ⁻¹ * (inertiaCyclotomicCharVal p σ - 1)) := by
        linear_combination h1
      rw [this]
      exact (Dvd.dvd.mul_left hσc _).neg_right
    · have h1 : a 1 = a σ⁻¹ * a σ := by
        rw [← hmul σ hσH σ⁻¹ (H.inv_mem hσH), mul_inv_cancel]
      exact matrixCongrOneModPow_of_mul_right p hσa (h1 ▸ ha1)

theorem torsionPointFixingSubgroup_le {d : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p])
    (n : ℕ) (ha1 hmul) : torsionPointFixingSubgroup p H a n ha1 hmul ≤ H := fun _ h => h.1

theorem torsionPointFixingSubgroup_fixes {d : ℕ} (H : Subgroup (padicInertiaSubgroup p))
    (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]) (n : ℕ) (ha1 hmul) :
    ∀ σ ∈ torsionPointFixingSubgroup p H a n ha1 hmul, isTrivialModPow p a n σ := fun _ h => h.2

theorem torsionPointFixingSubgroup_open {d : ℕ} {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    {a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]} (n : ℕ) (ha1 hmul)
    (hcont : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H → matrixCongrOneModPow p n (a σ)) :
    IsOpen (torsionPointFixingSubgroup p H a n ha1 hmul : Set (padicInertiaSubgroup p)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h1 : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H := hH.mem_nhds H.one_mem
  have h2 : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), isOneModPow p n (cyclotomicCharPadicInt p σ) :=
    (gam_open p n).mem_nhds (by
      show (p : ℤ_[p]) ^ n ∣ cyclotomicCharPadicInt p 1 - 1
      rw [show cyclotomicCharPadicInt p 1 = inertiaCyclotomicCharVal p 1 from rfl]
      simp [inertiaCyclotomicCharVal])
  filter_upwards [h1, h2, hcont] with σ hσ1 hσ2 hσ3
  exact ⟨hσ1, hσ2, hσ3 hσ1⟩

theorem mod_cong {d R : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p d)} (hM : isSemilinearModuleData p H a U)
    (n : ℕ) : matrixCongrOneModPow p n (a 1) ∧ ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H → matrixCongrOneModPow p n (a σ) :=
  ⟨(hM.2.2.1 n).self_of_nhds H.one_mem, hM.2.2.1 n⟩

theorem toZModPow_isLocallyConstant (n : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [(IsUltrametricDist.isOpen_closedBall x (zpow_pos hp (-(n : ℤ))).ne').mem_nhds
    (Metric.mem_closedBall_self (zpow_pos hp (-(n : ℤ))).le)] with y hy
  rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hy
  exact hy

theorem smul_root_eq_of_dvd_cyclotomicChar_sub_one {n : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ (p ^ n) = 1) (σ : padicInertiaSubgroup p)
    (h : (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p σ - 1) : σ • ζ = ζ := by
  have hz : PadicInt.toZModPow n (inertiaCyclotomicCharVal p σ) = 1 := by
    have : PadicInt.toZModPow n (inertiaCyclotomicCharVal p σ - 1) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact Ideal.mem_span_singleton.2 h
    rwa [map_sub, map_one, sub_eq_zero] at this
  show (σ : padicAbsGaloisGroup p) • ζ = ζ
  rw [padicCyclotomicChar_cyc n ζ hζ]
  have e : (padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]) = inertiaCyclotomicCharVal p σ := rfl
  rw [e, hz, ZMod.val_one_eq_one_mod, pow_mod_prime_pow_eq_of_pow_eq_one p hζ, pow_one]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
