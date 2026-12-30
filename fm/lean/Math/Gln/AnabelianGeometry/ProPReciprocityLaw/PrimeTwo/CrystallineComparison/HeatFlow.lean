import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.AbelianIntegrals

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open MvPowerSeries ProP.Comparison Analytic
open scoped Matrix WithPiTopology

variable {I J κ σ K : Type} [Fintype J] [NormedField K] {E : Matrix J J K}

def laplacian {K : Type} [Field K] (E S : Matrix J J K) : Module.End K (MvPowerSeries J K) :=
  ∑ i, ∑ j, S i j • (weyl E i * weyl E j)

theorem continuous_weyl (j : J) : Continuous (weyl E j) :=
  .add (f := fun f : MvPowerSeries J K => pderiv j f) (continuous_pi fun d =>
    ((WithPiTopology.continuous_coeff K _).mul continuous_const).congr fun f => (coeff_pderiv f d).symm)
    (continuous_const.mul continuous_id)

theorem norm_factorial_inv_le_prime_pow (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K] (n : ℕ) :
    ‖(n.factorial : K)⁻¹‖ ≤ p ^ n := by
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (mod_cast n.factorial_ne_zero), Padic.valuation_natCast, zpow_neg,
    inv_inv, zpow_natCast]
  exact pow_le_pow_right₀ (mod_cast hp.out.one_le) (padicValNat_factorial_le p n)

namespace HasWeylDerivativeBound
variable {φ : MvPowerSeries J K →ₗ[K] MvPowerSeries σ K} {C m m' ε : ℝ} {f f' : MvPowerSeries J K}

theorem boundedBy (h : HasWeylDerivativeBound E φ C m f) : BoundedBy m (φ f) := by simpa using h []

theorem mono (h : HasWeylDerivativeBound E φ C m f) (hC : 0 ≤ C) (hm : m ≤ m') : HasWeylDerivativeBound E φ C m' f :=
  fun l => boundedBy_mono (h l) (by gcongr)

theorem smul (h : HasWeylDerivativeBound E φ C m f) {c : K} (hc : ‖c‖ ≤ ε) : HasWeylDerivativeBound E φ C (ε * m) (c • f) :=
  fun l => by simpa [mul_assoc] using boundedBy_smul hc (h l)

theorem weyl (h : HasWeylDerivativeBound E φ C m f) (j : J) : HasWeylDerivativeBound E φ C (m * C) (weyl E j f) :=
  fun l => by simpa [mul_assoc, pow_succ'] using h (l ++ [j])

variable [IsUltrametricDist K]

theorem add (h : HasWeylDerivativeBound E φ C m f) (h' : HasWeylDerivativeBound E φ C m f') : HasWeylDerivativeBound E φ C m (f + f') :=
  fun l => by simpa using (h l).add (h' l)

theorem sum (hC : 0 ≤ C) (hm : 0 ≤ m) {s : Finset I} {f : I → MvPowerSeries J K}
    (h : ∀ i, HasWeylDerivativeBound E φ C m (f i)) : HasWeylDerivativeBound E φ C m (∑ i ∈ s, f i) := fun l => by
  rw [map_sum, map_sum]
  exact boundedBy_sum (by positivity) fun i _ => h i l

theorem laplacian_pow (h : HasWeylDerivativeBound E φ C m f) (hC : 0 ≤ C) (hε : 0 ≤ ε) {S : Matrix J J K}
    (hS : ∀ i j, ‖S i j‖ ≤ ε) (n : ℕ) : HasWeylDerivativeBound E φ C ((ε * C ^ 2) ^ n * m) ((laplacian E S ^ n) f) := by
  have hm := nonneg_of_boundedBy h.boundedBy
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ' (laplacian E S), Module.End.mul_apply]
    generalize (laplacian E S ^ n) f = k at ih
    simp only [laplacian, LinearMap.sum_apply]
    exact sum hC (by positivity) fun i => sum hC (by positivity) fun j =>
      (((ih.weyl j).weyl i).smul (hS i j)).mono hC (le_of_eq (by ring))

theorem exp (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (h : HasWeylDerivativeBound E φ C m f) (hφ : Continuous φ)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) {S : Matrix J J K} (hS : ∀ i j, ‖S i j‖ ≤ ε) (small : p * (ε * C ^ 2) ≤ 1)
    (flow : HasSum (fun n => (n.factorial : K)⁻¹ • (laplacian E S ^ n) f) f') :
    HasWeylDerivativeBound E φ C (p * (ε * C ^ 2) * m) (f' - f) := by
  have hm := nonneg_of_boundedBy h.boundedBy
  have tail := (hasSum_nat_add_iff' 1).2 flow
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
    Module.End.one_apply] at tail
  intro l d
  have word : Continuous (l.map (Comparison.weyl E)).prod := by
    induction l with
    | nil => exact continuous_id
    | cons j l ih => exact (continuous_weyl j).comp ih
  refine le_of_tendsto' ((((WithPiTopology.continuous_coeff K d).comp (hφ.comp word)).norm.tendsto _).comp
    tail.tendsto_sum_nat) fun N => sum hC (by positivity) (fun n => ?_) l d
  refine ((h.laplacian_pow hC hε hS _).smul (norm_factorial_inv_le_prime_pow p _)).mono hC ?_
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) small n.succ_ne_zero) hm

end HasWeylDerivativeBound

variable [Fintype σ] [IsUltrametricDist K]

def classes : (I → MvPowerSeries σ K) →ₗ[K] I → MvPowerSeries σ K ⧸ (boundedSeries σ K).toSubmodule :=
  LinearMap.compLeft (Submodule.mkQ _) I

theorem classes_eq {x y : I → MvPowerSeries σ K} : classes x = classes y ↔ ∀ i, IsBounded (x i - y i) :=
  funext_iff.trans (forall_congr' fun _ => Submodule.Quotient.eq _)

theorem classes_eq_zero {x : I → MvPowerSeries σ K} : classes x = 0 ↔ ∀ i, IsBounded (x i) := by
  simpa using classes_eq (x := x) (y := 0)

theorem classes_act (M : Matrix I J K) (x : J → MvPowerSeries σ K) :
    classes (act M x) = act M (classes x) := funext (map_act (Submodule.mkQ _) M x)

namespace AreIntegrals
variable {V V' : Matrix I J K} {s s' : Option σ → MvPowerSeries J K} {x x' : J → MvPowerSeries σ K}

omit [Fintype σ] [IsUltrametricDist K] in
theorem continuous_expand (h : AreIntegrals E V s x) : Continuous h.expand := by
  refine continuous_pi fun d => ?_
  change Continuous fun f => coeff d (h.expand f)
  simp only [expand_apply, Series.coeff_subst_eq_sum h.zero]
  exact continuous_finsetSum _ fun e _ =>
    ((WithPiTopology.continuous_coeff K e).comp (continuous_id.mul continuous_const)).mul continuous_const

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [CharZero K] [DecidableEq J]
include p

theorem classes_eq_of_hasWeylDerivativeBound (h : AreIntegrals E V s x) (h' : AreIntegrals E V' s' x')
    (hE : IsUnit (E - Eᵀ)) {T : Matrix J J K} (hT : Tᵀ * E * T = E) {c : K} {C ρ : ℝ} (hρ : ρ < 1)
    (near : ∀ a, HasWeylDerivativeBound E h.expand C ρ (c • subst (act T X) (s' a) - s a)) :
    classes x' = act T (classes x) := by
  have subT := hasSubst_of_constantCoeff_zero (constantCoeff_act_eq_zero T (constantCoeff_X (R := K)))
  have y0 := constantCoeff_act_eq_zero T h.zero
  have sub := hasSubst_of_constantCoeff_zero y0
  have value (a) := (near a).boundedBy
  simp only [map_sub] at value
  set u := h.expand (c • subst (act T X) (s' none)) with hu
  have one : BoundedBy ρ (u - 1) := h.expand_none ▸ value none
  have unit : ‖constantCoeff u‖ = 1 := by
    have lt : ‖constantCoeff u - 1‖ < ‖(1 : K)‖ := by simpa using (one 0).trans_lt hρ
    simpa using (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne).trans (max_eq_right lt.le)
  have u0 : constantCoeff u ≠ 0 := fun e => by simp [e] at unit
  have inv := boundedBy_inv (by simpa using (boundedBy_mono one hρ.le).add boundedBy_one) unit
  have div (f) : subst (act T x) (f * (s' none)⁻¹) = h.expand (c • subst (act T X) f) * u⁻¹ := by
    have e (f : MvPowerSeries J K) :
        h.expand (c • subst (act T X) f) = subst (act T x) f * c • subst x (s none)⁻¹ := by
      rw [map_smul, expand_apply, subst_mul h.hasSubst, subst_comp_subst_apply subT h.hasSubst]
      simp [subst_act h.hasSubst, subst_X h.hasSubst]
    rw [MvPowerSeries.eq_mul_inv_iff_mul_eq u0, hu, e, e, ← mul_assoc, ← subst_mul sub, mul_assoc f,
      MvPowerSeries.inv_mul_cancel _ h'.ne_zero, mul_one]
  set t := fun a => subst (act T x) (s' (some a) * (s' none)⁻¹) with ht
  have katz : classes x' = classes fun j => subst t (x' j) := classes_eq.2 fun j => by
    have := isBounded_subst_sub_subst p (h'.isBounded j) hρ (F' := t) constantCoeff_X
      (fun a => by simp [ht, constantCoeff_subst y0, h'.constantCoeff_some]) boundedBy_X fun a => by
        have := (((mul_one ρ ▸ one.mul (boundedBy_X a))).sub (value (some a))).mul inv
        rw [mul_one, h.expand_some] at this
        convert this using 1
        simp only [ht, div]
        linear_combination -X a * MvPowerSeries.mul_inv_cancel _ u0
    rwa [subst_self] at this
  have hodge : classes (act Tᵀ (act (E - Eᵀ) (act T x - fun j => subst t (x' j)))) = 0 := by
    refine classes_eq_zero.2 fun i => ?_
    have := ((near none).weyl i).boundedBy.mul inv
    have natural := weyl_subst E T i (s' none)
    rw [hT] at natural
    rw [map_sub, map_sub, h.expand_apply (weyl E i (s none)), subst_mul h.hasSubst, h.critical, zero_mul,
      sub_zero, map_smul, natural, ← Pi.smul_apply, ← map_smul, map_act, ← act_mul] at this
    simp only [Pi.smul_apply, ← div, h'.weyl_div sub] at this
    exact ⟨_, this⟩
  obtain ⟨N, hN⟩ : ∃ N, N * (Tᵀ * (E - Eᵀ)) = 1 := by
    refine (isUnit_of_mul_isUnit_left (y := T) ?_).exists_left_inv
    have := congrArg Matrix.transpose hT
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ← mul_assoc] at this
    rwa [mul_sub, sub_mul, hT, this]
  have := congrArg (act N) hodge
  rw [act_act, ← classes_act, act_act, hN, act_one, map_zero, map_sub, sub_eq_zero, classes_act] at this
  rw [katz, this]

open Filter Topology in
theorem horizontal [Finite I] [Fintype κ] {r : Matrix (Option σ) κ K} {Θ : κ → MvPowerSeries J K}
    (h : AreIntegrals E V (act r Θ) x) (hE : IsUnit (E - Eᵀ)) (mem : ∀ β, Θ β ∈ holomorphic E V)
    (bounded : ∀ β, IsBounded (h.expand (Θ β))) :
    ∃ ε > 0, ∀ (S T : Matrix J J K) (c : K) (V' : Matrix I J K) (r' : Matrix (Option σ) κ K) Θ' x',
      (∀ i j, ‖S i j‖ ≤ ε) → (∀ a β, ‖r' a β - r a β‖ ≤ ε) → Tᵀ * E * T = E →
      (∀ β, HasSum (fun n => (n.factorial : K)⁻¹ • (laplacian E S ^ n) (Θ β)) (c • subst (act T X) (Θ' β))) →
      AreIntegrals E V' (act r' Θ') x' → classes x' = act T (classes x) := by
  obtain ⟨C, one, jets⟩ := h.exists_hasWeylDerivativeBound
  have hC : 0 ≤ C := by positivity
  choose m hm using bounded
  obtain ⟨M, hM⟩ := Finite.exists_le m
  obtain ⟨R, hR⟩ := Finite.exists_le fun v : _ × _ => ‖r v.1 v.2‖
  replace jets (β) := jets _ (mem β) M (boundedBy_mono (hm β) (hM β))
  have small {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) : ∀ᶠ ε in 𝓝 0, f ε ≤ 1 / 2 :=
    (hf.tendsto' _ _ h0).eventually_le_const one_half_pos
  obtain ⟨ε, hε, h₁, h₂, h₃⟩ := ((small (f := fun ε => p * (ε * C ^ 2)) (by fun_prop) (by simp)).and
    ((small (f := fun ε => (R + ε) * (p * (ε * C ^ 2) * M)) (by fun_prop) (by simp)).and
      (small (f := fun ε => ε * M) (by fun_prop) (by simp)))).exists_gt
  refine ⟨ε, hε, fun S T c V' r' Θ' x' hS hr hT flow h' =>
    h.classes_eq_of_hasWeylDerivativeBound p h' hE hT (c := c) (C := C) one_half_lt_one fun a => ?_⟩
  rw [subst_act (hasSubst_of_constantCoeff_zero (constantCoeff_act_eq_zero T constantCoeff_X)), act_apply,
    act_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine .sum hC one_half_pos.le fun β => ?_
  have norm : ‖r' a β‖ ≤ R + ε := by simpa using norm_add_le_of_le (hR (a, β)) (hr a β)
  convert ((((jets β).exp p h.continuous_expand hC hε.le hS (by linarith) (flow β)).smul norm).mono hC
    h₂).add (((jets β).smul (hr a β)).mono hC h₃) using 1
  module

end AreIntegrals
end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
