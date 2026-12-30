import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.SemilinearAlgebra
section

open PadicHodge Finset
namespace PeriodModulesAndTowers.SenRamifiedTowerTraces
variable {p : ℕ} [Fact p.Prime]

theorem pow_le {δ : Module.End ℚ_[p] (Qp p)} {t : ℝ} (ht : 0 ≤ t) (P : Qp p → Prop)
    (h : ∀ w, P w → P (δ w) ∧ ‖δ w‖ ≤ t * ‖w‖) (k : ℕ) (w : Qp p) (hw : P w) :
    P ((δ ^ k) w) ∧ ‖(δ ^ k) w‖ ≤ t ^ k * ‖w‖ := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
    exact ⟨(h _ ih.1).1, (h _ ih.1).2.trans (mul_le_mul_of_nonneg_left ih.2 ht)⟩

theorem norm_p : ‖(p : Qp p)‖ = (p : ℝ)⁻¹ := by rw [norm_natCast_padicAlgClosure, Padic.norm_p]

theorem binom (δ : Module.End ℚ_[p] (Qp p)) (h : ∀ w, ‖δ w‖ ≤ ‖w‖) (m : ℕ) (z : Qp p) :
    ‖((δ + 1) ^ p ^ m) z - z - (δ ^ p ^ m) z‖ ≤ (p : ℝ)⁻¹ * ‖z‖ := by
  rw [(Commute.one_right δ).add_pow_prime_pow_eq' Fact.out m]
  simp only [one_pow, mul_one, LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply,
    Module.End.natCast_apply, LinearMap.sum_apply]
  rw [show ∀ a b c : Qp p, a + b + c - b - a = c from fun a b c => by ring, nsmul_eq_mul, norm_mul, norm_p]
  refine mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (norm_nonneg _) fun k _ => ?_) (by positivity)
  have := (pow_le zero_le_one (fun _ => True) (fun w _ => ⟨trivial, by simpa using h w⟩) k
    (((p ^ m).choose k / p) • z) trivial).2
  rw [one_pow, one_mul] at this
  exact this.trans (IsUltrametricDist.norm_nsmul_le _ _)

theorem sub_le (a b : Qp p) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

theorem wild {σ : Γ p} (hσ : Deg σ 0 0) {m : ℕ} {z : Qp p} (h0 : z ≠ 0) (hz : (σ ^ p ^ m) z = z) :
    ‖σ z / z - 1‖ < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn := norm_pos_iff.2 h0
  set c := σ z / z with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, norm_div, norm_gal, div_self hn.ne']
  have h1 : ∀ i, ‖(σ ^ i) z / z - c ^ i‖ < 1 := fun i => by
    induction i with
    | zero => simp [div_self h0]
    | succ i ih =>
      have hs : σ z ≠ 0 := (map_ne_zero σ).2 h0
      rw [show (σ ^ (i + 1)) z / z - c ^ (i + 1) = c * ((σ ((σ ^ i) z / z) - (σ ^ i) z / z) +
        ((σ ^ i) z / z - c ^ i)) by
          rw [pow_succ', AlgEquiv.mul_apply, map_div₀, pow_succ' c, hc]; field_simp; ring, norm_mul, hc1, one_mul]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ih)
      simpa using hσ ((σ ^ i) z / z) (by rw [norm_div, norm_gal, div_self hn.ne'])
  have h2 := h1 (p ^ m)
  rw [hz, div_self h0] at h2
  have h3 : ‖c - 1‖ ≤ 1 := (sub_le _ _).trans (by simp [hc1])
  have h4 := binom (Algebra.lmul ℚ_[p] (Qp p) (c - 1)) (fun w => by
    change ‖(c - 1) * w‖ ≤ _
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg w) h3) m 1
  rw [← map_one (Algebra.lmul ℚ_[p] (Qp p)), ← map_add, ← map_pow, ← map_pow, sub_add_cancel] at h4
  simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one, norm_one] at h4
  have h5 : ‖(c - 1) ^ p ^ m‖ < 1 := by
    rw [show (c - 1) ^ p ^ m = -((c ^ p ^ m - 1 - (c - 1) ^ p ^ m) + (1 - c ^ p ^ m)) by ring, norm_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h4.trans_lt (inv_lt_one_of_one_lt₀ hp1)) h2)
  rw [norm_pow] at h5
  exact lt_of_pow_lt_pow_left₀ (p ^ m) zero_le_one (by rwa [one_pow])

theorem exists_norm_gap_lt_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [IsUltrametricDist E]
    (M : Submodule ℚ_[p] E) (hM : FiniteDimensional ℚ_[p] M) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ z ∈ M, ‖z‖ < 1 → ‖z‖ ≤ θ := by
  have := FiniteDimensional.proper ℚ_[p] M
  have hc : IsCompact (Metric.ball (0 : M) 1) :=
    Metric.isCompact_of_isClosed_isBounded (IsUltrametricDist.isClosed_ball _ _) Metric.isBounded_ball
  obtain ⟨a, ha, hm⟩ := hc.exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  exact ⟨‖a‖, by simpa using ha, fun z hz h =>
    hm (show (⟨z, hz⟩ : M) ∈ Metric.ball (0 : M) 1 by simpa using h)⟩

theorem gap (L : IntermediateField ℚ_[p] (Qp p)) [hL : FiniteDimensional ℚ_[p] L] :
    ∃ θ : ℝ, (p : ℝ)⁻¹ ≤ θ ∧ θ < 1 ∧ ∀ z ∈ L, ‖z‖ < 1 → ‖z‖ ≤ θ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨θ, h1, h2⟩ := exists_norm_gap_lt_one (p := p) (Subalgebra.toSubmodule L.toSubalgebra) hL
  exact ⟨max θ (p : ℝ)⁻¹, le_max_right _ _, max_lt h1 (inv_lt_one_of_one_lt₀ hp1),
    fun z hz h => le_max_of_le_left (h2 z hz h)⟩

structure Tow (σ : Γ p) (L : ℕ → IntermediateField ℚ_[p] (Qp p)) : Prop where
  stab : ∀ n, ∀ z ∈ L n, σ z ∈ L n
  per : ∀ n, ∀ z ∈ L n, (σ ^ p ^ n) z = z
  desc : ∀ n, ∀ z ∈ L (n + 1), (σ ^ p ^ n) z = z → z ∈ L n
  fin : FiniteDimensional ℚ_[p] (L 1)
  deg : Deg σ 0 0

variable {σ : Γ p} {L : ℕ → IntermediateField ℚ_[p] (Qp p)}
theorem Tow.stab' (T : Tow σ L) (n i : ℕ) : ∀ z ∈ L n, (σ ^ i) z ∈ L n := fun z hz => by
  induction i with
  | zero => exact hz
  | succ i ih => rw [pow_succ']; exact T.stab n _ ih

theorem Tow.sum_mem (T : Tow σ L) (n : ℕ) (z) (hz : z ∈ L (n + 1)) :
    ∑ i ∈ range p, ((σ ^ p ^ n) ^ i) z ∈ L n := by
  refine T.desc n _ (_root_.sum_mem fun i _ => by rw [← pow_mul]; exact T.stab' _ _ _ hz) ?_
  have := (sum_range_succ' (fun j => ((σ ^ p ^ n) ^ j) z) p).symm.trans
      (sum_range_succ (fun j => ((σ ^ p ^ n) ^ j) z) p)
  rw [← pow_mul _ _ p, ← pow_succ, T.per _ _ hz] at this
  simp only [pow_zero, AlgEquiv.one_apply, add_left_inj, pow_succ', AlgEquiv.mul_apply] at this
  rw [map_sum, this]

theorem Tow.prod_mem (T : Tow σ L) (n : ℕ) (z) (hz : z ∈ L (n + 1)) :
    ∏ i ∈ range p, ((σ ^ p ^ n) ^ i) z ∈ L n := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp only [map_zero, prod_const, card_range, zero_pow (Fact.out : p.Prime).ne_zero, zero_mem]
  refine T.desc n _ (_root_.prod_mem fun i _ => by rw [← pow_mul]; exact T.stab' _ _ _ hz) ?_
  have := (prod_range_succ' (fun j => ((σ ^ p ^ n) ^ j) z) p).symm.trans
      (prod_range_succ (fun j => ((σ ^ p ^ n) ^ j) z) p)
  rw [← pow_mul _ _ p, ← pow_succ, T.per _ _ hz] at this
  simp only [pow_zero, AlgEquiv.one_apply, mul_left_inj' h0, pow_succ', AlgEquiv.mul_apply] at this
  rw [map_prod, this]

theorem Tow.trace (T : Tow σ L) : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ n, ∀ z ∈ L n,
    ‖∑ i ∈ range (p ^ n), (σ ^ i) z‖ ≤ θ ^ n * ‖z‖ := by
  have hp : p.Prime := Fact.out
  have := T.fin
  obtain ⟨θ, h1, h2, h3⟩ := gap (L 1)
  have h0 : 0 ≤ θ := le_trans (by positivity) h1
  have h4 : ∀ n, ∀ z ∈ L (n + 1), ‖z‖ < 1 → ‖z‖ ^ p ^ n ≤ θ := fun n => by
    induction n with
    | zero => simpa using h3
    | succ n ih =>
      intro z hz h
      have := ih _ (T.prod_mem _ z hz)
      simp only [norm_prod, norm_gal, prod_const, card_range] at this
      rw [pow_succ', pow_mul]
      exact this (pow_lt_one₀ (norm_nonneg _) h hp.ne_zero)
  have h5 : ∀ n, ∀ z ∈ L (n + 1), ‖(σ ^ p ^ n) z - z‖ ≤ θ * ‖z‖ := fun n z hz => by
    obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ p ^ n = θ :=
      ⟨_, Real.rpow_nonneg h0 _, Real.rpow_inv_natCast_pow h0 (pow_pos hp.pos n).ne'⟩
    let δ : Module.End ℚ_[p] (Qp p) := σ.toLinearMap - 1
    have hδ : ∀ w, δ w = σ w - w := fun w => rfl
    have e : ∀ k w, ((δ + 1) ^ k) w = (σ ^ k) w := fun k w => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; simp [δ]
    have a := binom δ (fun w => (sub_le _ _).trans (by simp [norm_gal])) n z
    have b := (pow_le (δ := δ) t0 (· ∈ L (n + 1)) (fun w hw => ⟨sub_mem (T.stab _ _ hw) hw, by
      rcases eq_or_ne w 0 with rfl | w0
      · simp
      have := h4 n _ (sub_mem (div_mem (T.stab _ _ hw) hw) (one_mem _)) (wild T.deg w0 (T.per _ _ hw))
      rw [← ht] at this
      have := le_of_pow_le_pow_left₀ (pow_pos hp.pos n).ne' t0 this
      rwa [div_sub_one w0, norm_div, div_le_iff₀ (norm_pos_iff.2 w0)] at this⟩) (p ^ n) z hz).2
    rw [e] at a
    rw [ht] at b
    rw [← sub_add_cancel ((σ ^ p ^ n) z - z) ((δ ^ p ^ n) z)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (a.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) b)
  have h6 : ∀ n, ∀ z ∈ L (n + 1), ∀ i, ‖((σ ^ p ^ n) ^ i) z - z‖ ≤ θ * ‖z‖ := fun n z hz i => by
    induction i with
    | zero => simp; positivity
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ← sub_add_sub_cancel _ ((σ ^ p ^ n) z), ← map_sub]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_gal]) (h5 n z hz))
  refine ⟨θ, h0, h2, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    intro z hz
    have e : ∀ k, ∑ i ∈ range (p ^ n * k), (σ ^ i) z =
        ∑ i ∈ range (p ^ n), (σ ^ i) (∑ j ∈ range k, ((σ ^ p ^ n) ^ j) z) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [mul_add_one, sum_range_add, ih, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_range_succ, map_add, add_comm _ i, pow_add, pow_mul, AlgEquiv.mul_apply]
    rw [pow_succ, e, pow_succ, mul_assoc]
    refine (ih _ (T.sum_mem n z hz)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show ∑ j ∈ range p, ((σ ^ p ^ n) ^ j) z = ∑ j ∈ range p, (((σ ^ p ^ n) ^ j) z - z) + p * z by simp]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => h6 n z hz i) ?_)
    rw [norm_mul, norm_p]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
end PeriodModulesAndTowers.SenRamifiedTowerTraces
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModulesAndTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
section
variable {B : Type} [CommRing B] [Algebra ℤ_[p] B]
def PeriodInvariants₃ (σ : Γ p → B →ₐ[ℤ_[p]] B) (H : Subgroup (Γ p)) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (ρ : Γ p → GL (Fin n) A) : Submodule A (Fin n → A ⊗[ℤ_[p]] B) where
  carrier := {x | ∀ g ∈ H, (ρ g).val.map (algebraMap _ _) *ᵥ (fun l => coeffTensorMap A (σ g) (x l)) = x}
  zero_mem' g _ := by
    rw [show (fun l => coeffTensorMap A (σ g) ((0 : Fin n → _) l)) = 0 from funext fun _ => map_zero _]
    simp
  add_mem' {x y} hx hy g hg := by
    rw [show (fun l => coeffTensorMap A (σ g) ((x + y) l)) =
      (fun l => coeffTensorMap A (σ g) (x l)) + fun l => coeffTensorMap A (σ g) (y l) from funext fun _ => map_add _ _ _,
      Matrix.mulVec_add, hx g hg, hy g hg]
  smul_mem' c x hx g hg := by
    rw [show (fun l => coeffTensorMap A (σ g) ((c • x) l)) =
      c • (fun l => coeffTensorMap A (σ g) (x l)) from funext fun l => map_smul _ c (x l),
      Matrix.mulVec_smul, hx g hg]
structure Regular (σ : Γ p → B →ₐ[ℤ_[p]] B) (H : Subgroup (Γ p)) (f : ℕ) : Prop where
  dom : IsDomain B
  unit : IsUnit (p : B)
  one : ∀ b, σ 1 b = b
  mul : ∀ g h b, σ (g * h) b = σ g (σ h b)
  frac : ∀ b c : B, c ≠ 0 → (∀ g ∈ H, σ g b * c = b * σ g c) → ∃ e, (∀ g ∈ H, σ g e = e) ∧ b = e * c
  line : ∀ (η : Γ p → ℤ_[p]ˣ) (b : B), (∀ g ∈ H, ∀ h ∈ H, η (g * h) = η g * η h) →
    ContinuousOn (fun g => (η g : ℤ_[p])) H → b ≠ 0 → (∀ g ∈ H, σ g b = (η g : ℤ_[p]) • b) → IsUnit b
  rank : ∃ e : Fin f → B, (∀ i, ∀ g ∈ H, σ g (e i) = e i) ∧ LinearIndependent ℤ_[p] e ∧
    ∀ b, (∀ g ∈ H, σ g b = b) → ∃ k : ℕ, (p : B) ^ k * b ∈ Submodule.span ℤ_[p] (Set.range e)
end
def MaximalUnramifiedSubfield (K : PadicCoeffField p) : PadicCoeffField p :=
  IntermediateField.adjoin ℚ_[p] {x | x ∈ K ∧ ∃ m : ℕ, 0 < m ∧ Nat.Coprime m p ∧ x ^ m = 1}

namespace T
variable (p)
def Sen : Prop := ∀ (H : Subgroup (Γ p)) (η : Γ p → ℤ_[p]ˣ) (x : ℂ_[p]), IsOpen (H : Set (Γ p)) →
  (∀ g ∈ H, ∀ h ∈ H, η (g * h) = η g * η h) → ContinuousOn (fun g => (η g : ℤ_[p])) H → x ≠ 0 →
  (∀ g ∈ H, σC g x = algebraMap ℚ_[p] ℂ_[p] (η g : ℤ_[p]) * x) →
  ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ ∀ g ∈ H', Deg g 0 0 → η g = 1
def Frac : Prop := ∀ (K : PadicCoeffField p) (a : Qp p) (b c : BmaxPlusWithCoefficients p ℤ_[p]), FiniteDimensional ℚ_[p] K → a ∈ K →
  c ≠ 0 → iota p _ b = jD p _ (algClosureToBdRPlus p a) * iota p _ c →
  ∃ w ∈ BreuilKisin.K0 ℤ_[p] K, iota p _ w = jD p _ (algClosureToBdRPlus p a)
def Inj : Prop := Function.Injective (cM p ℤ_[p])
def Font : Prop := ∀ (B : Type) [CommRing B] [Algebra ℤ_[p] B] (σ : Γ p → B →ₐ[ℤ_[p]] B)
  (H : Subgroup (Γ p)) (f n : ℕ) (ρ : LRep p n), Regular σ H f → IsRepL H ρ →
  Module.Finite (Qp p) (PeriodInvariants₃ σ H ρ) ∧ Module.finrank (Qp p) (PeriodInvariants₃ σ H ρ) ≤ n * f ∧
  (Adm σ H ρ ↔ Module.finrank (Qp p) (PeriodInvariants₃ σ H ρ) = n * f) ∧
  ∀ (E : PadicCoeffField p) (ρ' : Γ p → GL (Fin n) E), FiniteDimensional ℚ_[p] E →
    (∀ g ∈ H, Matrix.GeneralLinearGroup.map (algebraMap E (Qp p)) (ρ' g) = ρ g) →
    Module.finrank E (PeriodInvariants₃ σ H ρ') = Module.finrank (Qp p) (PeriodInvariants₃ σ H ρ) ∧
    (Adm σ H ρ ↔ ∃ W : GL (Fin n) (E ⊗[ℤ_[p]] B), ∀ g ∈ H,
      (ρ' g).val.map (algebraMap _ _) * W.val.map (coeffTensorMap E (σ g)) = W.val)
def RegCris : Prop := ∀ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K →
  Regular σB K.fixingSubgroup (Module.finrank ℚ_[p] (MaximalUnramifiedSubfield K))
def DeRhamPeriodRingRegular : Prop := ∀ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K →
  Regular σD K.fixingSubgroup (Module.finrank ℚ_[p] K)
end T
end
end PeriodModulesAndTowers
end
section

open PadicHodge

namespace PeriodModulesAndTowers
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev Bmax : Type := W.BmaxInvertT p ℤ_[p]
variable {p}
def σM (g : Γ p) : Bmax p →ₐ[ℤ_[p]] Bmax p := W.σT ℤ_[p] g
example : Bmax p = Localization.Away (tB p ℤ_[p]) := rfl
theorem σM_alg (g : Γ p) (y : BmaxPlusWithCoefficients p ℤ_[p]) :
    σM g (algebraMap _ _ y) = algebraMap _ _ ((mσ ℤ_[p] g).B y) := W.σT_b g y
end
end PeriodModulesAndTowers
end
section

open scoped TensorProduct Nat
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Ideal

namespace PeriodModulesAndTowers.PeriodRingRegularity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
abbrev aI : Ainf p →+* AinfP p := algebraMap _ _
variable (p) in
abbrev iD : AinfP p →+* BdRPlus p := algebraMap _ _
def gm (n : ℕ) : Acris0 p := (ex_γ (θ_xi (p := p)) n).choose
theorem gm_spec (n : ℕ) : (n ! : AinfP p) * (gm n).1 = aI p (xi p) ^ n := by
  have := congrArg Subtype.val (ex_γ (θ_xi (p := p)) n).choose_spec
  simp at this
  exact this
theorem gm_mul (n m : ℕ) : (gm n).1 * (gm m).1 = ((n + m).choose n : AinfP p) * (gm (n + m)).1 := by
  refine ((isUnit_factorial n).mul (isUnit_factorial m)).mul_left_cancel ?_
  have h := gm_spec (p := p) (n + m)
  rw [← Nat.add_choose_mul_factorial_mul_factorial, pow_add, ← gm_spec, ← gm_spec,
    ← Nat.choose_symm_add] at h
  push_cast at h
  linear_combination -h

theorem mem_span_gm {y : AinfP p} (hy : y ∈ Acris0 p) :
    y ∈ Submodule.span (Ainf p) (Set.range fun n => (gm (p := p) n).1) := by
  have one : (1 : AinfP p) ∈ Submodule.span (Ainf p) (Set.range fun n => (gm (p := p) n).1) :=
    Submodule.subset_span ⟨0, by simpa using gm_spec (p := p) 0⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, n, hn⟩ := hy
    obtain ⟨b, rfl⟩ := (PadicHodge.xi_dvd x).2 hx
    rw [show y = b ^ n • (gm n).1 from (isUnit_factorial n).mul_left_cancel (by
      rw [hn, Algebra.smul_def, mul_left_comm, gm_spec, map_mul, map_pow]; ring)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ one
  | add x y _ _ a b => exact add_mem a b
  | mul x y _ _ a b =>
    have := Submodule.mul_mem_mul a b
    rw [Submodule.span_mul_span] at this
    refine (Submodule.span_le.2 ?_) this
    rintro _ ⟨_, ⟨n, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
    simp only [gm_mul, ← nsmul_eq_mul]
    exact nsmul_mem (Submodule.subset_span (Set.mem_range_self (f := fun n => (gm (p := p) n).1) _)) _

theorem low (N : ℕ) {y : AinfP p} (hy : y ∈ Acris0 p) : ∃ (l : Acris0 p) (s : Ainf p) (w : AinfP p),
    (N ! : AinfP p) * l.1 = aI p s ∧ y = l.1 + aI p (xi p) ^ (N + 1) * w := by
  have := mem_span_gm hy
  clear hy
  induction this using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    rcases le_or_gt n N with h | h
    · obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
      exact ⟨gm n, c * xi p ^ n, 0, by
        rw [hc, map_mul, map_pow, ← gm_spec, map_natCast]; push_cast; ring, by simp⟩
    · obtain ⟨u, hu⟩ := isUnit_factorial (p := p) n
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      refine ⟨0, 0, u⁻¹ * aI p (xi p) ^ k, by simp, u.isUnit.mul_left_cancel ?_⟩
      rw [Subalgebra.coe_zero, zero_add, mul_left_comm, Units.mul_inv_cancel_left, hu, gm_spec]; ring
  | zero => exact ⟨0, 0, 0, by simp, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨l, s, w, h1, rfl⟩ := a
    obtain ⟨l', s', w', h1', rfl⟩ := b
    exact ⟨l + l', s + s', w + w', by rw [map_add, ← h1, ← h1']; push_cast; ring, by push_cast; ring⟩
  | smul a x _ b =>
    obtain ⟨l, s, w, h1, rfl⟩ := b
    exact ⟨ac p a * l, a * s, aI p a * w, by rw [map_mul, ← h1]; push_cast; ring,
      by rw [Algebra.smul_def]; push_cast; ring⟩

theorem xi_pow_dvd_of_dvd_image (n : ℕ) (x : Ainf p) (h : xiBdRPlus p ^ n ∣ aD p x) : xi p ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, rfl⟩ := xi_dvd_of_xi_dvd_ainfToBdRPlus (r := x) ((dvd_pow_self _ n.succ_ne_zero).trans h)
    rw [map_mul, pow_succ', mul_dvd_mul_iff_left xB_ne_zero] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y h)

variable (p) in
def lam : Acris p →+* BdRPlus p := ιp.comp ((mB p _).comp (cM p ℤ_[p]))
theorem lam_cc (y : Acris0 p) : lam p (cc p y) = iD p y.1 := jD_padicInt_bijective.1 (by
  simp only [lam, RingHom.comp_apply]
  rw [jD_iota_eq_io, cM_cc, io_mB_m0_eq_pD]
  exact (compMap_of _ _ _ _ _).symm)
theorem lam_bdd (κ : ℕ) (z : Acris p) : ∃ r d, (p : BdRPlus p) ^ κ * lam p z = aD p r + xiBdRPlus p ^ κ * d := by
  obtain ⟨r, d, h⟩ := (isIota_bmaxToDeRham (coef_padicInt₂ (p := p))).2 κ _ ⟨cM p _ z, rfl⟩
  obtain ⟨r, rfl⟩ := exists_eq_iR (BreuilKisin.fn p) r
  obtain ⟨d, rfl⟩ := jD_padicInt_bijective.2 d
  refine ⟨r, d, jD_padicInt_bijective.1 ?_⟩
  simp only [lam, RingHom.comp_apply, map_mul, map_pow, map_add, map_natCast, jD_iota_eq_io, jD_xB_eq_xiD] at h ⊢
  rw [jD_aD_eq_rD_iR]
  simpa using h

theorem C_dense (z : Acris p) (k : ℕ) : ∃ y w, z = cc p y + (p : Acris p) ^ k * w := by
  obtain ⟨y, w, h⟩ : ∃ y, (p : Acris p) ^ k ∣ z - cc p y := by simpa [mem_span_singleton_pow_iff_pow_dvd] using isCpl_cc_span_p.dense z k
  exact ⟨y, w, by linear_combination h⟩
theorem C_mem {y : Acris0 p} {k : ℕ} (h : (p : Acris p) ^ k ∣ cc p y) : (p : Acris0 p) ^ k ∣ y :=
  mem_span_singleton_pow_iff_pow_dvd.1 (isCpl_cc_span_p.mem y k (by simpa [mem_span_singleton_pow_iff_pow_dvd] using h))

theorem lam_inj : Function.Injective (lam p) := (injective_iff_map_eq_zero _).2 fun x hx =>
  C_haus fun m => by
  obtain ⟨y, z, h1⟩ := C_dense x m
  obtain ⟨e, s, hs⟩ := ainfP_exists_p_pow_mul_eq_algebraMap y.1
  obtain ⟨N, hN, hN'⟩ : ∃ N, N + 1 = p ^ m * (p ^ e + 1) ∧ p ^ e ≤ N :=
    ⟨p ^ m * (p ^ e + 1) - 1, by
      have := Nat.le_mul_of_pos_left (p ^ e + 1) (pow_pos (Fact.out : p.Prime).pos m)
      omega⟩
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (pow_pos (Fact.out : p.Prime).pos e) hN'
  obtain ⟨y', z', h2⟩ := C_dense x (m + (N + 1))
  obtain ⟨u, hu⟩ := C_mem (y := y - y') (k := m) ⟨p ^ (N + 1) * z' - z, by
    rw [map_sub]; linear_combination h2 - h1⟩
  obtain ⟨r, d, h3⟩ := lam_bdd (N + 1) z'
  obtain ⟨l, t, w, h4, h5⟩ := low N u.2
  have h6 : (N ! : AinfP p) * (y - p ^ m * (l - ac p r)).1 = aI p (c * s - p ^ m * (t - N ! * r)) := by
    simp only [map_sub, map_mul, map_pow, map_natCast, ← h4, ← hs]
    have : (N ! : AinfP p) = p ^ e * c := by exact_mod_cast congrArg (Nat.cast (R := AinfP p)) hc
    push_cast
    linear_combination y.1 * this
  obtain ⟨b, hb⟩ := xi_pow_dvd_of_dvd_image (N + 1) (c * s - p ^ m * (t - (N ! : Ainf p) * r) : Ainf p) (by
    rw [show aD p _ = iD p (aI p _) from rfl, ← h6, map_mul]
    refine Dvd.dvd.mul_left ⟨p ^ m * (iD p w - d), ?_⟩ _
    have a1 := congrArg (lam p) h2
    have a2 := congrArg (fun z => iD p z.1) hu
    have a3 := congrArg (iD p) h5
    rw [hx] at a1
    push_cast at a2 ⊢
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast, lam_cc, Subalgebra.coe_algebraMap]
      at a1 a2 a3 ⊢
    change _ = _ + xiBdRPlus p ^ _ * _ at a3
    change _ - _ * (_ - aD p r) = _
    linear_combination a2 + (p : BdRPlus p) ^ m * a3 - a1 - (p : BdRPlus p) ^ m * h3)
  have h7 : y - (p : Acris0 p) ^ m * (l - ac p r) = (p : Acris0 p) ^ m * (((p : Acris0 p) ^ e + 1) * gm (N + 1) * ac p b) :=
    Subtype.ext ((isUnit_factorial N).mul_left_cancel (by
      have : ((N + 1 : ℕ) : AinfP p) = p ^ m * (p ^ e + 1) := by
        exact_mod_cast congrArg (Nat.cast (R := AinfP p)) hN
      rw [h6, hb, map_mul, map_pow, ← gm_spec, Nat.factorial_succ, Nat.cast_mul, this]
      push_cast
      ring))
  refine ⟨cc p ((l - ac p r) + ((p : Acris0 p) ^ e + 1) * gm (N + 1) * ac p b) + z, ?_⟩
  rw [h1, sub_eq_iff_eq_add.1 h7]
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring
end
end PeriodModulesAndTowers.PeriodRingRegularity

theorem PeriodModulesAndTowers.inj {p : ℕ} [Fact p.Prime] : PeriodModulesAndTowers.T.Inj p := fun a b h =>
  PeriodModulesAndTowers.PeriodRingRegularity.lam_inj (by simp only [PeriodModulesAndTowers.PeriodRingRegularity.lam, RingHom.comp_apply, h])
end
section

open scoped TensorProduct Nat
open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Ideal

namespace PeriodModulesAndTowers.PeriodRingRegularity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

instance D_dom : IsDomain (BdR p) :=
  have := D_loc (p := p)
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (xiBdRPlus p)) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors xB_ne_zero)
theorem D_field {x : BdR p} (h : x ≠ 0) : IsUnit x := by
  obtain ⟨k, y, hy⟩ := D_rep x
  obtain ⟨m, v, rfl⟩ := D_fac (x := y) (fun e => h (by
    rw [e, map_zero] at hy; exact ((tU p).isUnit.pow k).mul_right_eq_zero.1 hy.symm))
  refine isUnit_of_mul_isUnit_right (x := (tU p).val ^ k) ?_
  rw [← hy, map_mul, map_pow]
  exact (isUnit_dD_xB.pow m).mul (v.isUnit.map _)
theorem sD_one (x : BdR p) : σD 1 x = x :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (deRhamSubmonoid p) (j := (σD (1 : Γ p)).toRingHom)
    (k := RingHom.id _) (RingHom.ext fun z => by simp [sD_d, σDp_one])) x
theorem fZ_inj : Function.Injective (fZ p) := (fZ p).toRingHom.injective
theorem exists_eq_of_fixed_bdR {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {x : BdR p}
    (h : ∀ g ∈ K.fixingSubgroup, σD g x = x) : ∃ a ∈ K, x = fZ p a := by
  obtain ⟨a, rfl⟩ := W.D_inv (K_open K) x h
  exact ⟨a, fix_mem fun g hg => fZ_inj (by rw [← fZ_σ, h g hg]), rfl⟩
theorem D_frac {H : Subgroup (Γ p)} {b c : BdR p} (hc : c ≠ 0) (h : ∀ g ∈ H, σD g b * c = b * σD g c) :
    ∃ e, (∀ g ∈ H, σD g e = e) ∧ b = e * c := by
  obtain ⟨u, rfl⟩ := D_field hc
  refine ⟨b * u⁻¹, fun g hg => (u.isUnit.mul (u.isUnit.map (σD g))).mul_right_cancel ?_, by simp⟩
  have : σD g u⁻¹.val * σD g u = 1 := by rw [← map_mul]; simp
  rw [map_mul]
  linear_combination σD g b * u * this + h g hg - b * σD g u * u.inv_mul
theorem exists_pow_mul_eq_padicInt₂ (c : ℚ_[p]) : ∃ (k : ℕ) (z : ℤ_[p]), (p : ℚ_[p]) ^ k * c = z := by
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (Padic.norm_p_lt_one (p := p))).const_mul ‖c‖).eventually (ge_mem_nhds (by simp : _ < (1 : ℝ))) |>.exists
  exact ⟨n, ⟨p ^ n * c, by rwa [norm_mul, norm_pow, mul_comm]⟩, rfl⟩

theorem rank_of {B : Type} [CommRing B] [Algebra ℤ_[p] B] (P : B → Prop) (F : PadicCoeffField p)
    [FiniteDimensional ℚ_[p] F] (κ : B →ₐ[ℤ_[p]] BdR p) (hκ : Function.Injective κ)
    (h1 : ∀ a ∈ F, ∃ e, P e ∧ κ e = fZ p a) (h2 : ∀ e, P e → ∃ a ∈ F, κ e = fZ p a) :
    ∃ e : Fin (Module.finrank ℚ_[p] F) → B, (∀ i, P (e i)) ∧ LinearIndependent ℤ_[p] e ∧
      ∀ b, P b → ∃ k : ℕ, (p : B) ^ k * b ∈ Submodule.span ℤ_[p] (Set.range e) := by
  let v := Module.finBasis ℚ_[p] F
  choose e he he' using fun i => h1 (v i) (v i).2
  refine ⟨e, he, LinearIndependent.of_comp κ.toLinearMap ?_, fun b hb => ?_⟩
  · have := (v.linearIndependent.restrict_scalars' ℤ_[p]).map'
      ((fZ p).comp (IsScalarTower.toAlgHom ℤ_[p] F (Qp p))).toLinearMap
      (LinearMap.ker_eq_bot.2 (fZ_inj.comp Subtype.val_injective))
    rw [show ⇑κ.toLinearMap ∘ e = ⇑((fZ p).comp (IsScalarTower.toAlgHom ℤ_[p] F (Qp p))).toLinearMap ∘ ⇑v
      from funext he']
    exact this
  obtain ⟨a, ha, e1⟩ := h2 b hb
  suffices ∃ k : ℕ, ∃ s ∈ Submodule.span ℤ_[p] (Set.range e), κ s = p ^ k * fZ p (⟨a, ha⟩ : F) by
    obtain ⟨k, s, hs, e2⟩ := this
    exact ⟨k, by rwa [hκ (show κ (p ^ k * b) = κ s by simp [e1, e2])]⟩
  rw [← v.sum_repr ⟨a, ha⟩]
  refine Finset.sum_induction _ (fun a : F => ∃ k : ℕ, ∃ s ∈ Submodule.span ℤ_[p] (Set.range e),
    κ s = p ^ k * fZ p a) ?_ ⟨0, 0, zero_mem _, by simp⟩ fun i _ => ?_
  · rintro x y ⟨k, s, hs, e2⟩ ⟨k', s', hs', e2'⟩
    refine ⟨k + k', p ^ k' • s + p ^ k • s', add_mem (nsmul_mem hs _) (nsmul_mem hs' _), ?_⟩
    simp [e2, e2']; ring
  · obtain ⟨k, z, hz⟩ := exists_pow_mul_eq_padicInt₂ (v.repr ⟨a, ha⟩ i)
    refine ⟨k, z • e i, Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
    rw [map_smul, he', ← map_smul, ← map_natCast (fZ p), ← map_pow, ← map_mul]
    congr 1
    rw [← algebraMap_smul ℚ_[p], show algebraMap ℤ_[p] ℚ_[p] z = z from rfl, ← hz]
    simp [Algebra.smul_def, mul_assoc]

theorem deRhamPeriodRingRegular_holds_aux : T.DeRhamPeriodRingRegular p := fun K _ =>
  { dom := D_dom
    unit := by have := (isUnit_p_bdRPlus (p := p)).map (dD p); rwa [map_natCast] at this
    one := sD_one
    mul := sD_mul
    frac := fun _ _ => D_frac
    line := fun _ _ _ _ h _ => D_field h
    rank := rank_of (fun e => ∀ g ∈ K.fixingSubgroup, σD g e = e) K (AlgHom.id _ _) (fun _ _ h => h)
      (fun a ha => ⟨fZ p a, fun g hg => by rw [fZ_σ, show g a = a from hg ⟨a, ha⟩], rfl⟩) fun _ => exists_eq_of_fixed_bdR }

theorem maximalUnramifiedSubfield_le (K : PadicCoeffField p) : MaximalUnramifiedSubfield K ≤ K := IntermediateField.adjoin_le_iff.2 fun _ h => h.1
instance finiteDimensional_kur (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : FiniteDimensional ℚ_[p] (MaximalUnramifiedSubfield K) :=
  Module.Finite.of_injective (IntermediateField.inclusion (maximalUnramifiedSubfield_le K)).toLinearMap
    (IntermediateField.inclusion_injective (maximalUnramifiedSubfield_le K))
theorem th_W {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {w} (h : w ∈ WittResidueFieldSet K) :
    ∃ a ∈ K, (θ p w : ℂ_[p]) = a ∧ aD p w = fD p a := by
  obtain ⟨a, h1, h2⟩ := exists_eq_of_invariant_BdR (K_open K) (x := aD p w) fun g hg => by
    rw [galois_ainfToBdRPlus]; exact congrArg _ (WittVector.ext fun i => (h i).2 g hg)
  exact ⟨a, fix_mem h1, by rw [← thetaBdR_ainfToBdRPlus, h2, thetaBdR_algClosureToBdRPlus], h2⟩
theorem tm_mem_Wk {K : PadicCoeffField p} {x} (h : x ∈ kS K) : tm x ∈ WittResidueFieldSet K :=
  mem_wittSubring_iff.1 ⟨WittVector.teichmuller p ⟨x, h⟩, WittVector.map_teichmuller _ _ _⟩
theorem of_W {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {w} (h : w ∈ WittResidueFieldSet K) :
    ∃ a ∈ MaximalUnramifiedSubfield K, aD p w = fD p a := by
  obtain ⟨S, -, -, -, -, -, -, hS⟩ := BreuilKisin.wkR K inferInstance
  have key : ∀ (n : ℕ) w, w ∈ WittResidueFieldSet K → ∃ a ∈ MaximalUnramifiedSubfield K, ‖(θ p w : ℂ_[p]) - a‖ ≤ ‖(p : ℂ_[p])‖ ^ n := fun n => by
    induction n with
    | zero => exact fun w _ => ⟨0, zero_mem _, by simpa using nOC _⟩
    | succ n ih =>
      intro w hw
      obtain ⟨w', e⟩ : (p : Ainf p) ∣ w - tm (w.coeff 0) := by
        rw [← mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero]
        rfl
      have h0 := tm_mem_Wk (mem_wittResidue_iff_coeff_mem.1 hw 0)
      obtain ⟨a, ha, h1⟩ := ih w' (hS _ (mem_wittSubring_iff.1 (sub_mem (mem_wittSubring_iff.2 hw) (mem_wittSubring_iff.2 h0))) _ e)
      obtain ⟨b, hb, h2, -⟩ := th_W h0
      obtain ⟨f, f0, hf⟩ := (hw 0).1
      have h3 : b ^ p ^ f = b := coe_inj (by
        rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, ← h2, theta_teichmuller_eq_untilt₂]
        conv_rhs => rw [← hf, map_pow]
        rfl)
      have h4 : 1 < p ^ f := Nat.one_lt_pow f0.ne' (Fact.out : p.Prime).one_lt
      refine ⟨b + p * a, add_mem ?_ (mul_mem (natCast_mem _ _) ha), ?_⟩
      · by_cases b0 : b = 0
        · exact b0 ▸ zero_mem _
        refine IntermediateField.subset_adjoin _ _ ⟨hb, p ^ f - 1, by omega, ?_,
          mul_right_cancel₀ b0 (by rw [← pow_succ, Nat.sub_add_cancel h4.le, h3, one_mul])⟩
        exact ((Nat.coprime_self_sub_left h4.le).2 (Nat.coprime_one_left _)).coprime_dvd_right
          (dvd_pow_self p f0.ne')
      · rw [sub_eq_iff_eq_add'.1 e, map_add, map_mul, map_natCast, PadicComplex.coe_eq, map_add, map_mul,
          map_natCast, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, ← h2]
        push_cast
        rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, pow_succ']
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  obtain ⟨a, -, h1, h2⟩ := th_W h
  refine ⟨a, ?_, h2⟩
  choose b hb hb' using fun n => key n w h
  have : FiniteDimensional ℚ_[p] (MaximalUnramifiedSubfield K).toSubmodule := finiteDimensional_kur K
  refine (MaximalUnramifiedSubfield K).toSubmodule.closed_of_finiteDimensional.mem_of_tendsto (f := b) (b := Filter.atTop) ?_
    (.of_forall hb)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt (p := p)))
  have := hb' n
  rwa [h1, PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_sub, ← PadicComplex.coe_eq,
    PadicComplex.norm_extends, norm_sub_rev] at this
theorem algebraMap_padicInt_mem_witt {K : PadicCoeffField p} (z : ℤ_[p]) : algebraMap _ (Ainf p) z ∈ WittResidueFieldSet K := fun i =>
  ⟨⟨1, one_pos, by rw [pow_one]; exact congrArg (·.coeff i) (φA.commutes z)⟩,
    fun g _ => congrArg (·.coeff i) ((σA g).commutes z)⟩
theorem exists_Wk_eq_pow_mul_of_mem_kur {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {a} (h : a ∈ MaximalUnramifiedSubfield K) :
    ∃ c : ℕ, ∃ w ∈ WittResidueFieldSet K, aD p w = p ^ c * fD p a := by
  replace h : a ∈ (MaximalUnramifiedSubfield K).toSubalgebra := h
  rw [MaximalUnramifiedSubfield, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    fun _ _ => Algebra.IsAlgebraic.isAlgebraic _] at h
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨ha, m, m0, hm, e⟩ := ha
    obtain ⟨f, f0, hf⟩ : ∃ f, 0 < f ∧ a ^ p ^ f = a := ⟨_, Nat.totient_pos.2 m0, by
      rw [pow_eq_pow_of_modEq (Nat.ModEq.pow_totient hm.symm) e, pow_one]⟩
    have n1 : ‖a‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) m0.ne').1 (by rw [← norm_pow, e, norm_one])
    let a' : PadicComplexIntegers₃ p := ⟨a, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rw [PadicComplex.norm_extends, n1])⟩
    have hf' : a' ^ p ^ f = a' := Subtype.ext (by
      change (a : ℂ_[p]) ^ _ = a
      rw [PadicComplex.coe_eq, ← map_pow, hf])
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' f0
    obtain ⟨x, hx⟩ := ex_seq (fun n => a' ^ p ^ (n * f)) fun n => by
      conv_rhs => rw [← hf']
      simp only [← pow_mul, ← pow_add, ← pow_succ]
      congr 2; ring
    have hk : x ∈ kS K := ⟨⟨f + 1, f0, tilt_ext_untilt_rt fun n => by
        rw [map_pow, map_pow, hx, ← pow_mul, mul_comm, pow_mul, hf']⟩, fun g hg => tilt_ext_untilt_rt fun n => by
      rw [rt_galois_comm, untilt_σF, hx, map_pow]
      exact congrArg (· ^ _) (Subtype.ext ((σC_coe g a).trans (congrArg _ (hg ⟨a, ha⟩))))⟩
    obtain ⟨b, -, h1, h2⟩ := th_W (tm_mem_Wk hk)
    have := hx 0
    rw [tiltRoot_zero, zero_mul, pow_zero, pow_one] at this
    rw [theta_teichmuller_eq_untilt₂, this] at h1
    exact ⟨0, _, tm_mem_Wk hk, by rw [h2, ← coe_inj h1]; simp⟩
  | algebraMap r =>
    obtain ⟨k, z, hz⟩ := exists_pow_mul_eq_padicInt₂ r
    refine ⟨k, _, algebraMap_padicInt_mem_witt z, ?_⟩
    rw [← algClosureToBdRPlus_padicInt, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p),
      show algebraMap ℤ_[p] ℚ_[p] z = z from rfl, ← hz]
    simp
  | add x y _ _ a b =>
    obtain ⟨c, w, hw, e⟩ := a
    obtain ⟨c', w', hw', e'⟩ := b
    refine ⟨c + c', p ^ c' * w + p ^ c * w', mem_wittSubring_iff.1 (add_mem (mul_mem (pow_mem (natCast_mem _ _) _)
      (mem_wittSubring_iff.2 hw)) (mul_mem (pow_mem (natCast_mem _ _) _) (mem_wittSubring_iff.2 hw'))), ?_⟩
    simp [e, e']; ring
  | mul x y _ _ a b =>
    obtain ⟨c, w, hw, e⟩ := a
    obtain ⟨c', w', hw', e'⟩ := b
    exact ⟨c + c', w * w', mem_wittSubring_iff.1 (mul_mem (mem_wittSubring_iff.2 hw) (mem_wittSubring_iff.2 hw')), by simp [e, e']; ring⟩
end
end PeriodModulesAndTowers.PeriodRingRegularity

theorem PeriodModulesAndTowers.deRhamPeriodRingRegular_holds {p : ℕ} [Fact p.Prime] : PeriodModulesAndTowers.T.DeRhamPeriodRingRegular p := PeriodModulesAndTowers.PeriodRingRegularity.deRhamPeriodRingRegular_holds_aux
end
section

open scoped TensorProduct Nat
open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Ideal

namespace PeriodModulesAndTowers.PeriodRingRegularity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_κM : ∃ κ : Bmax p →ₐ[ℤ_[p]] BdR p, Function.Injective κ ∧
    (∀ g x, κ (σM g x) = σD g (κ x)) ∧ ∀ y, κ (bT p _ y) = dD p (Z.ιp y) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : Bmax p →+* BdR p, ∀ x, κ (bT p _ x) = dD p (Z.ιp x) :=
    ⟨IsLocalization.Away.lift (tB p _) (g := (dD p).comp Z.ιp)
      ((Z.associated_tBdRPlus_xi.map (dD p)).isUnit_iff.2 isUnit_dD_xB), IsLocalization.Away.lift_eq _ _⟩
  refine ⟨⟨κ, fun a => (hκ _).trans (congrArg _ (Z.ιp_i _))⟩, (injective_iff_map_eq_zero κ).2 fun x hx => ?_,
    fun g => RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (tB p ℤ_[p]))
      (j := κ.comp (σM g).toRingHom) (k := (σD g).toRingHom.comp κ) (RingHom.ext fun z => ?_)), hκ⟩
  · obtain ⟨d, y, hy⟩ := clear fun _ : Unit => x
    have := congrArg κ (hy ())
    rw [hκ, map_mul, hx, mul_zero, map_eq_zero_iff _ dD_injective, map_eq_zero_iff _ Z.ιp_inj] at this
    exact (tT_unit.pow d).mul_right_eq_zero.1 (by rw [← hy (), this, map_zero])
  · change κ (σT _ g (bT p _ z)) = σD g (κ (bT p _ z))
    rw [σT_b, hκ, hκ, sD_d, Z.ιp_σ]

theorem βT_inj : Function.Injective (βT (p := p) ℤ_[p]) := (injective_iff_map_eq_zero _).2 fun x hx => by
  obtain ⟨⟨y, s⟩, h⟩ := IsLocalization.surj (muMon p) x
  have h1 := congrArg (βT ℤ_[p]) h
  rw [map_mul, hx, zero_mul, show algebraMap _ (Bcris p) y = cB y from rfl, βT_c, eq_comm,
    map_eq_zero_iff _ (bT_injective coef_padicInt₂)] at h1
  have : y = 0 := lam_inj (by simp only [lam, RingHom.comp_apply, h1, map_zero])
  rw [this, map_zero] at h
  exact (IsLocalization.map_units (Bcris p) s).mul_left_eq_zero.1 h
theorem isUnit_p_bcris : IsUnit (p : Bcris p) := by
  have h : mu p ∈ muSet p := ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩
  have := map_dvd cB (φJ (b := mu p) (mem_sup_right (show θ p _ = 0 by
    rw [mu, map_sub, theta_teichmuller_eq_untilt₂, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, map_one, sub_self])))
  rw [map_natCast] at this
  exact isUnit_of_dvd_unit this (mu_unit (good_φ.mu _ h))
theorem βT_a (w : Ainf p) : βT ℤ_[p] (cB (aC w)) = bT p _ (iB _ w) :=
  (βT_c _).trans (congrArg (fun z => bT p _ (mB p _ z)) (cM_alg w))

theorem K0_W {K : PadicCoeffField p} {b} (h : b ∈ K0 ℤ_[p] K) : ∃ c : ℕ, ∃ w ∈ WittResidueFieldSet K, (p : Z.B0 p) ^ c * b = iB _ w := by
  obtain ⟨c, h⟩ := h
  refine ⟨c, ?_⟩
  generalize (p : Z.B0 p) ^ c * b = y at h
  induction h using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, w, hw, rfl⟩ := hy
    exact ⟨_, mem_wittSubring_iff.1 (mul_mem (mem_wittSubring_iff.2 (algebraMap_padicInt_mem_witt a)) (mem_wittSubring_iff.2 hw)), by
      rw [map_mul]; exact congrArg (· * _) (aB_alg a)⟩
  | zero => exact ⟨0, mem_wittSubring_iff.1 (zero_mem _), by simp⟩
  | add x y _ _ a b =>
    obtain ⟨w, hw, rfl⟩ := a
    obtain ⟨w', hw', rfl⟩ := b
    exact ⟨_, mem_wittSubring_iff.1 (add_mem (mem_wittSubring_iff.2 hw) (mem_wittSubring_iff.2 hw')), (map_add _ _ _).symm⟩
  | neg x _ a =>
    obtain ⟨w, hw, rfl⟩ := a
    exact ⟨_, mem_wittSubring_iff.1 (neg_mem (mem_wittSubring_iff.2 hw)), (map_neg _ _).symm⟩
theorem exists_kur_of_mem_K0 {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {b} (h : b ∈ K0 ℤ_[p] K) :
    ∃ a ∈ MaximalUnramifiedSubfield K, Z.ιp b = fD p a := by
  obtain ⟨c, w, hw, e⟩ := K0_W h
  obtain ⟨a, ha, e'⟩ := of_W hw
  refine ⟨a / p ^ c, div_mem ha (pow_mem (natCast_mem _ _) _), (G.isUnit_p_bdRPlus.pow c).mul_left_cancel ?_⟩
  have := congrArg Z.ιp e
  rw [map_mul, map_pow, map_natCast, RingHom.comp_apply, Z.ιp_i] at this
  rw [this, e', ← map_natCast (fD p), ← map_pow, ← map_mul, mul_div_cancel₀]
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
theorem M_inv {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {x : Bmax p}
    (h : ∀ g ∈ K.fixingSubgroup, σM g x = x) : ∃ b ∈ K0 ℤ_[p] K, x = bT p _ b := by
  obtain ⟨d, y, hy⟩ := clear fun _ : Unit => x
  obtain ⟨b, hb, e⟩ := exists_eq_t_pow_mul_of_semiInvariant (BreuilKisin.rg p) (BreuilKisin.fn p) (K := K) d (b := y ()) fun g hg => bT_injective coef_padicInt₂ (by
    have := h g hg
    rw [σM] at this
    rw [← σT_b, map_mul, hy, map_mul, map_pow, σT_b, W.σ_t, this, map_mul, map_pow, mul_pow, mul_assoc])
  exact ⟨b, hb, (tT_unit.pow d).mul_left_cancel (by rw [← hy (), e, map_mul, map_pow])⟩

theorem ex_vec {B : Type} [CommRing B] [Algebra ℤ_[p] B] [Nontrivial B] (hp : IsUnit (p : B))
    (σ : Γ p → B →ₐ[ℤ_[p]] B) (H : Subgroup (Γ p)) (z : Γ p → ℤ_[p]) {W V : Qp p ⊗[ℤ_[p]] B}
    (h : W * V = 1) (hW : ∀ g ∈ H, z g • algClosureTensorMap (σ g) W = W) :
    ∃ w, w ≠ 0 ∧ ∀ g ∈ H, z g • σ g w = w := by
  obtain ⟨q, hq⟩ : ∃ q : ℚ_[p] →+* B, ∀ a : ℤ_[p], q a = algebraMap _ _ a :=
    ⟨IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (g := algebraMap ℤ_[p] B) fun y => by
      rw [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero y.2)]
      simp only [map_mul, map_pow, map_natCast]
      exact ((Units.isUnit _).map _).mul (hp.pow _), IsLocalization.lift_eq _⟩
  have qσ : ∀ g a, σ g (q a) = q a := fun g => RingHom.congr_fun
    (padic_ringHom_ext_padicInt (f := (σ g).toRingHom.comp q) fun a => by simp [hq])
  obtain ⟨L, hL⟩ : ∃ L : (Qp p →ₗ[ℚ_[p]] ℚ_[p]) → Qp p ⊗[ℤ_[p]] B →ₗ[ℤ_[p]] B,
      ∀ l a b, L l (a ⊗ₜ b) = q (l a) * b :=
    ⟨fun l => TensorProduct.lift ((LinearMap.mul ℤ_[p] B).comp
      ((⟨q, hq⟩ : ℚ_[p] →ₐ[ℤ_[p]] B).toLinearMap.comp (l.restrictScalars ℤ_[p]))), fun _ _ _ => rfl⟩
  have h1 : ∀ l g x, L l (algClosureTensorMap (σ g) x) = σ g (L l x) := fun l g x => by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [algClosureTensorMap, hL, qσ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ l a b x, L l (x * a ⊗ₜ b) = L (l.comp (LinearMap.mulRight _ a)) x * b := fun l a b x => by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [hL, mul_assoc]
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  by_contra! hc
  have h3 : ∀ l, L l W = 0 := fun l => by_contra fun h0 => by
    obtain ⟨g, hg, e⟩ := hc _ h0
    exact e (by rw [← h1, ← map_smul, hW g hg])
  have h4 : ∀ l y, L l (W * y) = 0 := fun l y => by
    induction y using TensorProduct.inductionOn with
    | tmul a b => rw [h2, h3, zero_mul]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := Qp p))
  have := h4 l V
  rw [h, Algebra.TensorProduct.one_def, hL, hl] at this
  simp at this

theorem ex_per (hS : T.Sen p) {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (η : Γ p → ℤ_[p]ˣ)
    (h1 : ∀ g ∈ H, ∀ h ∈ H, η (g * h) = η g * η h) (h2 : ContinuousOn (fun g => (η g : ℤ_[p])) H)
    {x : BdR p} (h0 : x ≠ 0) (h : ∀ g ∈ H, σD g x = (η g : ℤ_[p]) • x) :
    ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ ∃ w : Bcris p, w ≠ 0 ∧ ∀ g ∈ H', (η g : ℤ_[p]) • σB g w = w := by
  obtain ⟨k, y, hy⟩ := D_rep x
  obtain ⟨m, v, rfl⟩ := D_fac (x := y) (fun e => h0 (by
    rw [e, map_zero] at hy; exact ((tU p).isUnit.pow k).mul_right_eq_zero.1 hy.symm))
  obtain ⟨w, hw⟩ := tBdRPlus_associated_xi (p := p)
  obtain ⟨u, hu⟩ : ∃ u : (BdRPlus p)ˣ, (tU p).val ^ m * dD p u = (tU p).val ^ k * x :=
    ⟨w ^ m * v, by rw [← hy, ← hw]; simp [tUnit_bdR_val, mul_pow, mul_assoc]⟩
  let χ : Γ p → ℤ_[p]ˣ := fun g => cyclotomicCharacter (Qp p) p g.toRingEquiv
  have χm : ∀ g h, χ (g * h) = χ g * χ h := fun g h => Units.ext (chi_mul g h)
  let η' : Γ p → ℤ_[p]ˣ := fun g => η g * χ g ^ ((k : ℤ) - m)
  have a1 : ∀ g ∈ H, ∀ h ∈ H, η' (g * h) = η' g * η' h := fun g hg h hh => by
    simp only [η', h1 g hg h hh, χm, mul_zpow]; exact mul_mul_mul_comm _ _ _ _
  have a2 : ContinuousOn (fun g => (η' g : ℤ_[p])) H := h2.mul
    (Units.continuous_val.comp ((cyclotomicCharacter.continuous p ℚ_[p] (Qp p)).zpow _)).continuousOn
  let Q : ℤ_[p]ˣ →* (Qp p)ˣ := Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom
  have a3 : ∀ g, Q (η' g) = Q (η g) * epsL g ^ ((k : ℤ) - m) := fun g => by
    simp only [η', map_mul, map_zpow]; rfl
  obtain ⟨H', le, ho', hu'⟩ := hS H η' (thD p u) ho a1 a2 ((G.D_unit _).1 u.isUnit) fun g hg => by
    have h1 := congrArg (σD g) hu
    have h' : σD g x = dD p (fD p (algebraMap _ _ (η g : ℤ_[p]))) * x := by
      rw [h g hg, Algebra.smul_def, ← (fZ p).commutes]; rfl
    simp only [map_mul, map_pow, tUnit_bdR_val, sD_d, galois_tBdRPlus, h', mul_pow, mul_assoc] at h1 hu
    have h2 : dD p (fD p (epsL g) ^ m * σDp g u) =
        dD p (fD p (epsL g) ^ k * (fD p (algebraMap _ _ (η g : ℤ_[p])) * u)) :=
      ((tU p).isUnit.pow m).mul_left_cancel (by
        simp only [map_mul, map_pow, tUnit_bdR_val]
        linear_combination h1 - dD p (fD p (epsL g)) ^ k * dD p (fD p (algebraMap _ _ (η g : ℤ_[p]))) * hu)
    have h3 := congrArg (thD p) (dD_injective h2)
    simp only [map_mul, map_pow, thetaBdR_algClosureToBdRPlus, thetaBdR_galois] at h3
    have e : algebraMap ℚ_[p] ℂ_[p] (η' g : ℤ_[p]) = ((Q (η' g) : Qp p) : ℂ_[p]) := rfl
    rw [e, a3, Units.val_mul, PadicComplex.coe_eq, map_mul, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq,
      coe_epsL_zpow_eq_eC_zpow, zpow_sub₀ (cyclotomicCharacter_padicComplex_ne_zero g), zpow_natCast, zpow_natCast, ← mul_div_assoc, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g)), mul_comm, mul_comm _ (eC g ^ k), mul_assoc]
    exact h3
  have cq : Continuous (algebraMap ℤ_[p] (Qp p)) := (AddMonoidHomClass.isometry_of_norm _ norm_algebraMap_padicInt₆).continuous
  have c1 := ((local_admissibility_laws p).unr 1 H' (dgL fun _ g => Q (η' g)) ⟨ho', fun a ha b hb => Units.ext (by
      simp [dgL, a1 a (le ha) b (le hb)]), continuous_id.matrix_diagonal.comp_continuousOn
      (continuousOn_pi.2 fun _ => cq.comp_continuousOn (a2.mono le))⟩
    fun g hg hd => Units.ext (by simp [dgL, hu' g hg hd])).1
  obtain ⟨-, W, hW⟩ := ((local_admissibility_laws p).twist 1 H' _ (dgL fun _ g => Q (η g)) (m - k) fun g _ => by
    ext i j
    obtain rfl := Subsingleton.elim i j
    simp only [dgL, a3, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, ← Units.val_mul]
    rw [mul_left_comm, ← zpow_add]; simp).1 c1
  have : Nontrivial (Bcris p) := (βT ℤ_[p]).toRingHom.domain_nontrivial
  refine ⟨H', le, ho', ex_vec isUnit_p_bcris σB H' _ (W := W.val 0 0) (V := W⁻¹.val 0 0)
    (by simpa [Matrix.mul_apply] using congrFun (congrFun W.mul_inv 0) 0) fun g hg => ?_⟩
  have := congrFun (congrFun (hW g hg) 0) 0
  simp only [act, dgL, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.diagonal_apply_eq] at this
  rw [← algebraMap_smul (Qp p), Algebra.smul_def]
  exact this

theorem reg_of (hS : T.Sen p) (hF : T.Frac p) {B : Type} [CommRing B] [Algebra ℤ_[p] B]
    (σ : Γ p → B →ₐ[ℤ_[p]] B) (β : Bcris p →ₐ[ℤ_[p]] B) (i : B →ₐ[ℤ_[p]] Bmax p)
    (hi : Function.Injective i) (h1 : ∀ y, i (β y) = βT _ y) (h2 : ∀ g y, i (σ g y) = σM g (i y))
    (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : Regular σ K.fixingSubgroup (Module.finrank ℚ_[p] (MaximalUnramifiedSubfield K)) := by
  obtain ⟨κ, k1, k2, k3⟩ := ex_κM (p := p)
  let j := κ.comp i
  have j1 : Function.Injective j := k1.comp hi
  have j2 : ∀ g y, j (σ g y) = σD g (j y) := fun g y => (congrArg κ (h2 g y)).trans (k2 _ _)
  have dom : IsDomain B := j1.isDomain j.toRingHom
  obtain ⟨u, hu⟩ : IsUnit (p : B) := by simpa using isUnit_p_bcris.map β
  have a1 : ∀ (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K], ∀ a ∈ MaximalUnramifiedSubfield K,
      ∃ e, (∀ g ∈ K.fixingSubgroup, σ g e = e) ∧ j e = fZ p a := fun K _ a ha => by
    obtain ⟨c, w, -, e⟩ := exists_Wk_eq_pow_mul_of_mem_kur ha
    have : j (u⁻¹.val ^ c * β (cB (aC w))) = fZ p a := by
      have b1 : j (β (cB (aC w))) = j u ^ c * fZ p a := by
        rw [AlgHom.comp_apply, h1, βT_a, k3, RingHom.comp_apply, Z.ιp_i, e, hu, map_mul, map_pow,
          map_natCast, map_natCast]; rfl
      rw [map_mul, b1, ← mul_assoc, ← map_pow, ← map_mul, ← mul_pow]; simp
    exact ⟨_, fun g hg => j1 (by rw [j2, this, fZ_σ, show g a = a from hg ⟨a, maximalUnramifiedSubfield_le K ha⟩]), this⟩
  have a2 : ∀ (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] e, (∀ g ∈ K.fixingSubgroup, σ g e = e) →
      ∃ a ∈ MaximalUnramifiedSubfield K, j e = fZ p a := fun K _ e he => by
    obtain ⟨b, hb, e1⟩ := M_inv (K := K) (x := i e) fun g hg => by rw [← h2, he g hg]
    obtain ⟨a, ha, e2⟩ := exists_kur_of_mem_K0 hb
    exact ⟨a, ha, by rw [AlgHom.comp_apply, e1, k3, e2]; rfl⟩
  refine ⟨dom, ⟨u, hu⟩, fun b => j1 (by rw [j2, sD_one]), fun g h b => j1 (by rw [j2, j2, j2, sD_mul]),
    fun b c hc h => ?_, fun η b m1 m2 b0 h => ?_, rank_of _ _ j j1 (a1 K) (a2 K)⟩
  · obtain ⟨e, he, e1⟩ := D_frac (H := K.fixingSubgroup) ((map_ne_zero_iff _ j1).2 hc) (b := j b)
      fun g hg => by rw [← j2, ← j2, ← map_mul, h g hg, map_mul]
    obtain ⟨a, ha, rfl⟩ := exists_eq_of_fixed_bdR he
    obtain ⟨d, y, hy⟩ := clear ![i b, i c]
    have y0 := hy 0
    have y1 := hy 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at y0 y1
    have e2 : Z.ιp (y 0) = fD p a * Z.ιp (y 1) := dD_injective (by
      rw [map_mul, ← k3, ← k3, y0, y1, map_mul, map_mul, mul_left_comm]
      exact congrArg _ e1)
    obtain ⟨w, hw, e3⟩ := hF K a (y 0) (y 1) inferInstance ha (fun e => hc (hi (by
      rw [e, map_zero] at y1
      rw [map_zero]; exact (tT_unit.pow d).mul_right_eq_zero.1 y1.symm)))
      (by rw [← coe_bmaxToDeRham_eq_iota coef_padicInt₂, ← Z.jD_iota_eq_io, ← Z.jD_iota_eq_io, e2, map_mul, coe_algClosureToBdRPlus])
    obtain ⟨a', ha', e4⟩ := exists_kur_of_mem_K0 hw
    rw [← coe_bmaxToDeRham_eq_iota coef_padicInt₂, ← Z.jD_iota_eq_io, e4, ← coe_algClosureToBdRPlus] at e3
    obtain rfl := (fD p).injective (jD_padicInt_bijective.1 e3)
    obtain ⟨e, he, e5⟩ := a1 K _ ha'
    exact ⟨e, he, j1 (by rw [map_mul, e5, e1])⟩
  · obtain ⟨H', le, ho, w, w0, hw⟩ := ex_per hS (K_open K) η m1 m2 ((map_ne_zero_iff _ j1).2 b0)
      fun g hg => by rw [← j2, h g hg, map_smul]
    obtain ⟨K', _, rfl⟩ := ex_K ho
    have βσ : ∀ g y, β (σB g y) = σ g (β y) := fun g y => hi (by rw [h2, h1, h1, βT_σ, σM])
    obtain ⟨a, ha, e1⟩ := a2 K' (b * β w) fun g hg => by
      rw [map_mul, h g (le hg), smul_mul_assoc, ← mul_smul_comm, ← βσ, ← map_smul, hw g hg]
    have a0 : a ≠ 0 := fun e => mul_ne_zero b0 (fun e' : β w = 0 => w0 (βT_inj (by
      rw [← h1, e', map_zero, map_zero]))) (j1 (by rw [e1, e, map_zero, map_zero]))
    obtain ⟨e, -, e2⟩ := a1 K' _ (inv_mem ha)
    exact IsUnit.of_mul_eq_one (β w * e) (j1 (by
      rw [← mul_assoc, map_mul, e1, e2, ← map_mul, mul_inv_cancel₀ a0, map_one, map_one]))

theorem exists_equivariant_algHom_bmax (A : Type) [CommRing A] [Algebra ℤ_[p] A] : ∃ f : Bmax p →ₐ[ℤ_[p]] BmaxInvertT p A,
    ∀ g x, f (σM g x) = σT A g (f x) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : Bmax p →+* BmaxInvertT p A, ∀ x, κ (bT p _ x) = bT p _ (periodRingBaseChange₂ A x) :=
    ⟨IsLocalization.Away.lift (tB p _) (g := (bT p _).comp (periodRingBaseChange₂ A))
      (by rw [RingHom.comp_apply, coeffMap_period_t]; exact tT_unit), IsLocalization.Away.lift_eq _ _⟩
  refine ⟨⟨κ, fun a => (hκ _).trans (congrArg _ (baseChange_padicInt_scalar _ a))⟩,
    fun g => RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (tB p ℤ_[p]))
      (j := κ.comp (σM g).toRingHom) (k := (σT A g).toRingHom.comp κ) (RingHom.ext fun z => ?_))⟩
  change κ (σT _ g (bT p _ z)) = σT A g (κ (bT p _ z))
  rw [σT_b, hκ, hκ, σT_b, coeffMap_galois_comm]
end
end PeriodModulesAndTowers.PeriodRingRegularity

namespace PeriodModulesAndTowers
variable {p : ℕ} [Fact p.Prime]
theorem regCris (hS : T.Sen p) (hF : T.Frac p) : T.RegCris p := fun K _ =>
  PeriodRingRegularity.reg_of hS hF σB (AlgHom.id _ _) (βT _) PeriodRingRegularity.βT_inj (fun _ => rfl) βT_σ K
theorem regMax (hS : T.Sen p) (hF : T.Frac p) (K : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] K) :
    Regular σM K.fixingSubgroup (Module.finrank ℚ_[p] (MaximalUnramifiedSubfield K)) :=
  PeriodRingRegularity.reg_of hS hF σM (βT _) (AlgHom.id _ _) (fun _ _ h => h) (fun _ => rfl) (fun _ _ => rfl) K
theorem admMax {n : ℕ} (H : Subgroup (Γ p)) (ρ : LRep p n) : Adm σM H ρ ↔ Adm σB H ρ :=
  ⟨fun h => let ⟨f, hf⟩ := PeriodRingRegularity.exists_equivariant_algHom_bmax (p := p) (OE (⊥ : PadicCoeffField p)); cris_T.2 (adm_map f hf h),
    adm_map (βT _) βT_σ⟩
end PeriodModulesAndTowers
end
section

open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.PowerSeriesFiltrations Ideal

namespace PeriodModulesAndTowers.DecompositionGroupFraction
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def v (x : Fl p) : ℝ := √2 * Real.logb ‖(p : ℂ_[p])‖ (nF x)
theorem s_pos : (0 : ℝ) < √2 := by positivity
theorem s_ge : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
theorem s_le : √2 ≤ (2 : ℝ) := Real.sqrt_le_iff.2 (by norm_num)
theorem v_mul {x y : Fl p} (hx : x ≠ 0) (hy : y ≠ 0) : v (x * y) = v x + v y := by
  rw [v, tiltNorm_mul₂, Real.logb_mul (tiltNorm_pos hx).ne' (tiltNorm_pos hy).ne', mul_add]; rfl
theorem v_pow (x : Fl p) (n : ℕ) : v (x ^ n) = n * v x := by
  rw [v, tiltNorm_pow₃, Real.logb_pow, v]; ring
theorem v_one : v (1 : Fl p) = 0 := by simp [v, tiltNorm_one₃]
theorem valuation_pFlat : v (pb p) = √2 := by
  rw [v, tiltNorm_pFlat₄, Real.logb_self_eq_one_iff.2 ⟨norm_p_padicComplex_pos.ne', norm_p_lt.ne, by linarith [norm_p_padicComplex_pos (p := p)]⟩, mul_one]
theorem v_le {x y : Fl p} (hx : x ≠ 0) (hy : y ≠ 0) : v x ≤ v y ↔ x ∣ y := by
  rw [v, v, mul_le_mul_iff_right₀ s_pos, Real.logb_le_logb_of_base_lt_one norm_p_padicComplex_pos norm_p_lt (tiltNorm_pos hx) (tiltNorm_pos hy),
    fl1.dvd]
theorem v_rat {x : Fl p} (hx : x ≠ 0) : ∃ q : ℚ, v x = √2 * q := by
  obtain ⟨d, a, hd, e⟩ := exists_tiltNorm_pow_eq_norm_p_pow fl1 hx
  have e1 : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by
    rw [← npQ, ← PadicAlgCl.norm_extends, map_natCast]
  rw [e1, ← tiltNorm_pFlat₄, ← tiltNorm_pow₃, ← tiltNorm_pow₃] at e
  have e2 : v (x ^ d) = v (pb p ^ a) := by rw [v, e, v]
  rw [v_pow, v_pow, valuation_pFlat] at e2
  refine ⟨a / d, ?_⟩
  have : (d : ℝ) ≠ 0 := by positivity
  push_cast; field_simp; linarith
theorem irr {q r : ℚ} (h : √2 * q = (r : ℝ)) : q = 0 := by
  by_contra h0
  exact (irrational_sqrt_two.mul_ratCast h0) ⟨r, h.symm⟩

def I (c : ℝ) : Ideal (Ainf p) := span {a | ∃ (m : ℕ) (y : Fl p), y ≠ 0 ∧ c < m + v y ∧ a = p ^ m * tm y}
theorem I_mono {c d : ℝ} (h : c ≤ d) : I (p := p) d ≤ I c :=
  span_mono fun _ ⟨m, y, a, b, e⟩ => ⟨m, y, a, h.trans_lt b, e⟩
theorem J_I (c : ℝ) : J0 p * I c ≤ I (c + 1) := by
  rw [J0_eq, I, span_mul_span', span_le]
  rintro _ ⟨a, rfl | rfl, _, ⟨m, y, h0, h, rfl⟩, rfl⟩
  · exact subset_span ⟨m + 1, y, h0, by push_cast; linarith, by ring⟩
  · exact subset_span ⟨m, pb p * y, mul_ne_zero pFlat_ne_zero₇ h0, by rw [v_mul pFlat_ne_zero₇ h0, valuation_pFlat]; linarith [s_ge],
      by rw [tiltTeichmuller_mul]; ring⟩
theorem J0_pow_mul_I_le (c : ℝ) (k : ℕ) : J0 p ^ k * I c ≤ I (c + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Nat.cast_succ, ← add_assoc]
    exact (mul_mono_right ih).trans (J_I _)
theorem J0_pow_le_I {c : ℝ} {k : ℕ} (h : c < k) : J0 p ^ k ≤ I c := fun a ha => by
  have := J0_pow_mul_I_le (c - k) k (mul_mem_mul ha (subset_span ⟨0, 1, one_ne_zero, by simpa [v_one] using h, rfl⟩))
  simpa [tiltTeichmuller_one] using this
theorem dvd_of_pow_mul_teichmuller_eq {x y : Fl p} (hy : y ≠ 0) (n : ℕ) (a b : Ainf p)
    (e : p ^ n * tm x = tm y * a + p ^ (n + 1) * b) : y ∣ x := by
  induction n generalizing a with
  | zero => exact ⟨c0 a, by
      have h := congrArg c0 e
      simpa only [map_mul, map_add, map_pow, c0_p, coeffZero_teichmuller, pow_zero, one_mul, zero_add, pow_one, zero_mul, add_zero] using h⟩
  | succ n ih =>
    have h := congrArg c0 e
    simp only [map_mul, map_add, map_pow, c0_p, coeffZero_teichmuller, pow_succ, mul_zero, zero_mul, add_zero] at h
    obtain ⟨a, rfl⟩ := (p_dvd_iff a).2 ((mul_eq_zero.1 h.symm).resolve_left hy)
    exact ih a (mul_left_cancel₀ p_ne_A (by linear_combination e))
theorem pow_mul_teichmuller_notMem_ideal {x : Fl p} (hx : x ≠ 0) (n : ℕ) : p ^ n * tm x ∉ I (n + v x) := fun h => by
  have : ∀ z ∈ I (p := p) (n + v x), ∃ y ≠ 0, v x < v y ∧ ∃ a b : Ainf p, z = tm y * a + (p : Ainf p) ^ (n + 1) * b := fun z hz => by
    have h0 : v x < v (pb p * x) := by rw [v_mul pFlat_ne_zero₇ hx, valuation_pFlat]; linarith [s_pos]
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m, y, h1, h2, rfl⟩ := hz
      rcases le_or_gt m n with h | h
      · have : (m : ℝ) ≤ n := by exact_mod_cast h
        exact ⟨y, h1, by linarith, p ^ m, 0, by ring⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
        exact ⟨_, mul_ne_zero pFlat_ne_zero₇ hx, h0, 0, p ^ k * tm y, by ring⟩
    | zero => exact ⟨_, mul_ne_zero pFlat_ne_zero₇ hx, h0, 0, 0, by ring⟩
    | add z z' _ _ h1 h2 =>
      obtain ⟨y, a1, a2, a, b, rfl⟩ := h1
      obtain ⟨y', b1, b2, a', b', rfl⟩ := h2
      rcases le_total (v y) (v y') with h | h
      · obtain ⟨t, rfl⟩ := (v_le a1 b1).1 h
        exact ⟨y, a1, a2, a + tm t * a', b + b', by rw [tiltTeichmuller_mul]; ring⟩
      · obtain ⟨t, rfl⟩ := (v_le b1 a1).1 h
        exact ⟨y', b1, b2, tm t * a + a', b + b', by rw [tiltTeichmuller_mul]; ring⟩
    | smul c z _ h1 =>
      obtain ⟨y, a1, a2, a, b, rfl⟩ := h1
      exact ⟨y, a1, a2, c * a, c * b, by rw [smul_eq_mul]; ring⟩
  obtain ⟨y, h1, h2, a, b, e⟩ := this _ h
  exact h2.not_ge ((v_le h1 hx).2 (dvd_of_pow_mul_teichmuller_eq h1 n a b e))

def mo (m : ℕ) (y : Fl p) : B0 p := iB _ (p ^ m * tm y)
theorem teichmullerMonomial_mul (m n : ℕ) (x y : Fl p) : mo m x * mo n y = mo (m + n) (x * y) := by
  rw [mo, mo, mo, ← map_mul, tiltTeichmuller_mul]; congr 1; ring
theorem mo_one_eq_pow (m : ℕ) : mo m (1 : Fl p) = p ^ m := by simp [mo]
def TT (c : ℝ) : AddSubgroup (B0 p) := AddSubgroup.closure
  {b | ∃ (m : ℕ) (y : Fl p), ∃ z ∈ PrimePowMultiples₃ p 0, y ≠ 0 ∧ c < m + v y ∧ b = mo m y * z}
theorem T_mono {c d : ℝ} (h : c ≤ d) : TT (p := p) d ≤ TT c :=
  AddSubgroup.closure_mono fun _ ⟨m, y, z, hz, a, b, e⟩ => ⟨m, y, z, hz, a, h.trans_lt b, e⟩
theorem one_mem_level_zero : (1 : B0 p) ∈ PrimePowMultiples₃ p 0 := ⟨1, by simp⟩
theorem mo_mem_TT {c : ℝ} {m : ℕ} {y : Fl p} (hy : y ≠ 0) (h : c < m + v y) : mo m y ∈ TT c :=
  AddSubgroup.subset_closure ⟨m, y, 1, one_mem_level_zero, hy, h, (mul_one _).symm⟩
theorem gen_mul {c : ℝ} {b : B0 p} (hb : b ∈ TT c) (n : ℕ) {x : Fl p} (hx : x ≠ 0) {z} (hz : z ∈ PrimePowMultiples₃ p 0) :
    mo n x * z * b ∈ TT (n + v x + c) := by
  refine (AddSubgroup.closure_le ((TT _).comap (AddMonoidHom.mulLeft _))).2 ?_ hb
  rintro _ ⟨m, y, z', hz', a, b, rfl⟩
  refine AddSubgroup.subset_closure ⟨n + m, x * y, z * z', mul_mem_smallFiltration hz hz', mul_ne_zero hx a, ?_, ?_⟩
  · rw [v_mul hx a]; push_cast; linarith
  · rw [← teichmullerMonomial_mul, AddMonoidHom.coe_mulLeft]; ring
theorem mo_mul_mem_TT {c : ℝ} {b : B0 p} (hb : b ∈ TT c) (n : ℕ) {x : Fl p} (hx : x ≠ 0) :
    mo n x * b ∈ TT (n + v x + c) := by simpa using gen_mul hb n hx one_mem_level_zero
theorem p_T {c : ℝ} {b : B0 p} (hb : b ∈ TT c) (n : ℕ) : p ^ n * b ∈ TT (c + n) := by
  simpa [mo_one_eq_pow, v_one, add_comm] using mo_mul_mem_TT hb n one_ne_zero
theorem z_T {c : ℝ} {b : B0 p} (hb : b ∈ TT c) {z} (hz : z ∈ PrimePowMultiples₃ p 0) : z * b ∈ TT c := by
  simpa [mo_one_eq_pow, v_one] using gen_mul hb 0 one_ne_zero hz
theorem T_mul {c d : ℝ} {a b : B0 p} (ha : a ∈ TT c) (hb : b ∈ TT d) : a * b ∈ TT (c + d) := by
  refine (AddSubgroup.closure_le ((TT _).comap (AddMonoidHom.mulRight _))).2 ?_ ha
  rintro _ ⟨m, y, z', hz', h1, h2, rfl⟩
  exact T_mono (by linarith) (gen_mul hb m h1 hz')
theorem mem_TT_of_mem_Sm {c : ℝ} {k : ℕ} (h : c < k) {b : B0 p} (hb : b ∈ PrimePowMultiples₃ p k) : b ∈ TT c := by
  obtain ⟨z, rfl⟩ := hb
  exact AddSubgroup.subset_closure ⟨k, 1, mB p _ z, ⟨z, by simp⟩, one_ne_zero, by simpa [v_one], by rw [mo_one_eq_pow]⟩
theorem phi_T {c : ℝ} {k : ℕ} (h : k ≤ c) {b : B0 p} (hb : b ∈ TT c) : fB _ b ∈ PrimePowMultiples₃ p k := by
  refine (AddSubgroup.closure_le ((PrimePowMultiples₃ p k).comap (fB ℤ_[p]).toAddMonoidHom)).2 ?_ hb
  rintro _ ⟨m, y, z, hz, h1, h2, rfl⟩
  change fB _ (iB _ _ * z) ∈ PrimePowMultiples₃ p (k + 0)
  rw [map_mul, mor_i]
  refine mul_mem_smallFiltration ((iB_mem_Sm_iff _ _).2 ?_) (map_mem_Sm _ hz)
  change φA _ ∈ _
  rw [map_mul, map_pow, map_natCast, frobenius_teichmuller_ainf₂]
  rcases le_total k m with h3 | h3
  · exact mul_mem_right _ _ (pow_le_pow_right h3 (pow_mem_pow p_mem_J _))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨t, ht⟩ : pb p ^ j ∣ y ^ p := by
    rw [← v_le (pow_ne_zero _ pFlat_ne_zero₇) (pow_ne_zero _ h1), v_pow, v_pow, valuation_pFlat]
    have h4 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have h5 : (0 : ℝ) ≤ j := by positivity
    push_cast at h
    have h6 : (j : ℝ) ≤ v y := by linarith
    nlinarith [s_le]
  rw [ht, tiltTeichmuller_mul, tiltTeichmuller_pow, pow_add, ← mul_assoc]
  exact mul_mem_right _ _ (mul_mem_mul (pow_mem_pow p_mem_J _) (pow_mem_pow tm_pb_mem_J0 _))
theorem T_I {c : ℝ} {b : B0 p} (hb : b ∈ TT c) (K : ℕ) :
    ∃ L : ℕ, ∃ a ∈ I (c + L), (p : B0 p) ^ L * b - iB _ a ∈ PrimePowMultiples₃ p (K + L) := by
  induction hb using AddSubgroup.closure_induction with
  | mem b hb =>
    obtain ⟨m, y, z, hz, h1, h2, rfl⟩ := hb
    obtain ⟨t, ⟨L, a, -, e⟩, ht⟩ := dense z K
    have h3 : a ∈ J0 p ^ L := by
      have : t ∈ PrimePowMultiples₃ p 0 := by simpa using sub_mem hz (fiS.anti K.zero_le ht)
      rw [← iB_mem_Sm_iff, ← e]; simpa using (p_pow_mul_mem_Sm_iff L 0 t).2 this
    refine ⟨L, _, J0_pow_mul_I_le c L (mul_mem_mul h3 (subset_span ⟨m, y, h1, h2, rfl⟩)), ?_⟩
    have := (p_pow_mul_mem_Sm_iff L K _).2 (mul_mem_smallFiltration (iB_mem_Sm_zero ((p : Ainf p) ^ m * tm y)) ht |> (zero_add K ▸ ·))
    convert this using 1
    rw [map_mul, ← e, mo]; ring
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | neg b _ h =>
    obtain ⟨L, a, h1, h2⟩ := h
    exact ⟨L, -a, neg_mem h1, by convert neg_mem h2 using 1; rw [map_neg]; ring⟩
  | add b b' _ _ h h' =>
    obtain ⟨L, a, h1, h2⟩ := h
    obtain ⟨L', a', h1', h2'⟩ := h'
    refine ⟨L + L', p ^ L' * a + p ^ L * a', add_mem ?_ ?_, ?_⟩
    · exact I_mono (by push_cast; linarith) (J0_pow_mul_I_le _ L' (mul_mem_mul (pow_mem_pow p_mem_J _) h1))
    · exact I_mono (by push_cast; linarith) (J0_pow_mul_I_le _ L (mul_mem_mul (pow_mem_pow p_mem_J _) h1'))
    · have e1 := (p_pow_mul_mem_Sm_iff L' _ _).2 h2
      have e2 := (p_pow_mul_mem_Sm_iff L _ _).2 h2'
      rw [add_assoc] at e1
      rw [add_assoc, add_comm L'] at e2
      convert add_mem e1 e2 using 1
      simp only [map_add, map_mul, map_pow, map_natCast]; ring
theorem monomial_notMem_filtration {x : Fl p} (hx : x ≠ 0) (n : ℕ) : mo n x ∉ TT (n + v x) := fun h => by
  obtain ⟨K, hK⟩ := exists_nat_gt (n + v x)
  obtain ⟨L, a, h1, h2⟩ := T_I h K
  rw [← mo_one_eq_pow, teichmullerMonomial_mul, one_mul, mo, ← map_sub, iB_mem_Sm_iff] at h2
  have := add_mem (J0_pow_le_I (c := n + v x + L) (by push_cast; linarith) h2) h1
  rw [sub_add_cancel] at this
  exact pow_mul_teichmuller_notMem_ideal hx (L + n) (I_mono (by push_cast; linarith) this)
end
end PeriodModulesAndTowers.DecompositionGroupFraction
end
section

open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.PowerSeriesFiltrations Ideal Finset

namespace PeriodModulesAndTowers.DecompositionGroupFraction
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def U (c : ℝ) : AddSubgroup (B0 p) where
  carrier := {b | ∃ L : ℕ, (p : B0 p) ^ L * b ∈ TT (c + L)}
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨L, h⟩ => ⟨L, by rw [mul_neg]; exact neg_mem h⟩
  add_mem' := fun ⟨L, h⟩ ⟨L', h'⟩ => ⟨L + L', by
    convert add_mem (T_mono (c := c + (L + L' : ℕ)) (by push_cast; linarith) (p_T h L'))
      (T_mono (by push_cast; linarith) (p_T h' L)) using 1
    ring⟩
theorem z_U {c : ℝ} {b z : B0 p} (hb : b ∈ U c) (hz : z ∈ PrimePowMultiples₃ p 0) : z * b ∈ U c :=
  let ⟨L, h⟩ := hb; ⟨L, by rw [mul_left_comm]; exact z_T h hz⟩
def Val (b : B0 p) (w : ℝ) : Prop := ∃ (L n : ℕ) (x : Fl p), x ≠ 0 ∧ w + L = n + v x ∧
  (p : B0 p) ^ L * b - mo n x ∈ TT (n + v x)
theorem Val.U {b : B0 p} {w : ℝ} (h : Val b w) (c : ℝ) : b ∈ U c ↔ c < w := by
  obtain ⟨L, n, x, hx, e, h⟩ := h
  refine ⟨fun ⟨L', h'⟩ => not_le.1 fun hc => monomial_notMem_filtration hx (L' + n) ?_, fun hc => ⟨L, ?_⟩⟩
  · convert sub_mem (T_mono (c := (L' + n : ℕ) + v x) (by push_cast; linarith) (p_T h' L))
      (T_mono (by push_cast; linarith) (p_T h L')) using 1
    rw [← one_mul x, ← teichmullerMonomial_mul, mo_one_eq_pow, one_mul]; ring
  · simpa using add_mem (T_mono (c := c + L) (by linarith) h) (mo_mem_TT (m := n) hx (by linarith))
theorem Val.mul {a b : B0 p} {w w' : ℝ} (h : Val a w) (h' : Val b w') : Val (a * b) (w + w') := by
  obtain ⟨L, n, x, hx, e, h⟩ := h
  obtain ⟨L', m, y, hy, e', h'⟩ := h'
  refine ⟨L + L', n + m, x * y, mul_ne_zero hx hy, by rw [v_mul hx hy]; push_cast; linarith, ?_⟩
  have e1 := T_mul h h'
  have e2 := mo_mul_mem_TT h' n hx
  have e3 := mo_mul_mem_TT h m hy
  rw [add_comm] at e3
  convert add_mem (add_mem e1 e2) e3 using 1
  · rw [v_mul hx hy]; push_cast; congr 1; ring
  · rw [← teichmullerMonomial_mul]; ring
theorem val_p (k : ℕ) : Val ((p : B0 p) ^ k) k := ⟨0, k, 1, one_ne_zero, by simp [v_one], by simp [mo_one_eq_pow]⟩
theorem Val.pow {a : B0 p} {w : ℝ} (h : Val a w) (k : ℕ) : Val (a ^ k) (k * w) := by
  induction k with
  | zero => simpa using val_p (p := p) 0
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul h
theorem Val.rat {a : B0 p} {w : ℝ} (h : Val a w) : ∃ (n : ℤ) (q : ℚ), w = n + √2 * q := by
  obtain ⟨L, n, x, hx, e, -⟩ := h
  obtain ⟨q, hq⟩ := v_rat hx
  exact ⟨n - L, q, by push_cast; linarith⟩
theorem mem_or_exists_dominant_monomial (k : ℕ) {c : ℝ} (m : ℕ) (a : Ainf p) (h : c < m + k) : iB ℤ_[p] ((p : Ainf p) ^ m * a) ∈ TT c ∨
    ∃ n ≥ m, ∃ x ≠ 0, iB ℤ_[p] ((p : Ainf p) ^ m * a) - mo n x ∈ TT (n + v x) := by
  induction k generalizing m a with
  | zero => exact .inl (mem_TT_of_mem_Sm (by simpa using h) ((iB_mem_Sm_iff _ _).2 (mul_mem_right _ _ (pow_mem_pow p_mem_J _))))
  | succ k ih =>
    obtain ⟨a', e⟩ := split_p a
    generalize c0 a = y at e
    have e1 : iB ℤ_[p] ((p : Ainf p) ^ m * a) = mo m y + iB _ ((p : Ainf p) ^ (m + 1) * a') := by
      rw [mo, ← map_add]; exact congrArg (iB ℤ_[p]) (by rw [e]; ring)
    rw [e1]
    have H := ih (m + 1) a' (by push_cast at h ⊢; linarith)
    generalize iB ℤ_[p] ((p : Ainf p) ^ (m + 1) * a') = b at H
    by_cases hy : y = 0
    · rw [hy, show mo m (0 : Fl p) = 0 by simp [mo], zero_add]
      exact H.imp_right fun ⟨n, h1, h2⟩ => ⟨n, by omega, h2⟩
    rcases H with H | ⟨n, h1, x, hx, H⟩
    · rcases lt_or_ge c (m + v y) with h2 | h2
      · exact .inl (add_mem (mo_mem_TT hy h2) H)
      · exact .inr ⟨m, le_rfl, y, hy, by simpa using T_mono h2 H⟩
    rcases lt_trichotomy (m + v y) (n + v x) with h2 | h2 | h2
    · exact .inr ⟨m, le_rfl, y, hy, by simpa using add_mem (T_mono h2.le H) (mo_mem_TT hx h2)⟩
    · obtain ⟨q, hq⟩ := v_rat hx
      obtain ⟨r, hr⟩ := v_rat hy
      have h3 : r - q = 0 := irr (r := n - m) (by push_cast; linarith)
      rw [hq, hr, sub_eq_zero.1 h3, add_left_inj, Nat.cast_inj] at h2
      omega
    · exact .inr ⟨n, by omega, x, hx, by rw [add_sub_assoc]; exact add_mem (mo_mem_TT hy h2) H⟩
theorem val_ex {b : B0 p} (hb : b ≠ 0) : ∃ w, Val b w := by
  by_contra H
  refine hb ((rg p _ coef_padicInt₂).phi_inj ((fiS.sep _ fun k => ?_).trans (map_zero _).symm))
  obtain ⟨t, ⟨L, a, -, e⟩, ht⟩ := dense b (k + 1)
  have e1 : (p : B0 p) ^ L * b - iB _ a ∈ PrimePowMultiples₃ p (k + 1 + L) := by
    rw [← e, ← mul_sub]; exact (p_pow_mul_mem_Sm_iff _ _ _).2 ht
  have h1 : iB ℤ_[p] a ∈ TT (k + L : ℕ) := by
    have := mem_or_exists_dominant_monomial (k + L + 1) (c := (k + L : ℕ)) 0 a (by push_cast; linarith)
    rw [pow_zero, one_mul] at this
    rcases this with h | ⟨n, -, x, hx, h⟩
    · exact h
    rcases lt_or_ge ((k + L : ℕ) : ℝ) (n + v x) with h2 | h2
    · simpa using add_mem (T_mono h2.le h) (mo_mem_TT hx h2)
    · refine (H ⟨n + v x - L, L, n, x, hx, by ring, ?_⟩).elim
      simpa using add_mem (mem_TT_of_mem_Sm (c := n + v x) (by push_cast at h2 ⊢; linarith) e1) h
  have h2 := phi_T le_rfl (add_mem (mem_TT_of_mem_Sm (by push_cast; linarith) e1) h1)
  rwa [sub_add_cancel, map_mul, map_pow, map_natCast, p_pow_mul_mem_Sm_iff] at h2
theorem val_int {a : Qp p} (ha : ‖a‖ ≤ 1) {b c : B0 p} (e : ιp b = fD p a * ιp c) {w w' : ℝ}
    (hb : Val b w) (hc : Val c w') : w' ≤ w := not_lt.1 fun hw => by
  have hi : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  have h1 := (spectralValue_le_one_iff (minpoly.monic hi)).1 ha
  have h2 := minpoly.aeval ℚ_[p] a
  have h3 := (minpoly.monic hi).coeff_natDegree
  generalize minpoly ℚ_[p] a = f at h1 h2 h3
  have h4 : ∑ i ∈ range (f.natDegree + 1), padicToBmaxPlus (f.coeff i) * (b ^ i * c ^ (f.natDegree - i)) = 0 :=
    ιp_inj (by
      rw [Polynomial.aeval_eq_sum_range] at h2
      have := congrArg (fun x => fD p x * ιp c ^ f.natDegree) h2
      simp only [map_sum, sum_mul, map_zero, zero_mul] at this ⊢
      refine (sum_congr rfl fun i hi => ?_).trans this
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hi)
      rw [Algebra.smul_def, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, ιp_q, algClosureToBdRPlus_padic, e, hj,
        Nat.add_sub_cancel_left]
      ring)
  rw [sum_range_succ, h3, map_one, one_mul, Nat.sub_self, pow_zero, mul_one, add_eq_zero_iff_neg_eq] at h4
  refine lt_irrefl _ (((hb.pow f.natDegree).U (f.natDegree * w)).1 (h4 ▸ neg_mem (sum_mem fun i hi => z_U ?_ ?_)))
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
    rw [((hb.pow _).mul (hc.pow _)).U, hj, add_assoc, Nat.add_sub_cancel_left]
    push_cast
    have : (0 : ℝ) ≤ j := by positivity
    nlinarith
  · exact (qB_coe_eq_zB (p := p) ⟨_, h1 i⟩).symm ▸ iB_mem_Sm_zero _
theorem norm_le {a : Qp p} (ha : ‖a‖ < 1) {b c : B0 p} (hc : c ≠ 0) (e : ιp b = fD p a * ιp c) :
    ‖a‖ ≤ ‖(p : Qp p)‖ := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have c0 : ιp c ≠ 0 := (map_ne_zero_iff _ ιp_inj).2 hc
  obtain ⟨w, hw⟩ := val_ex (b := b) fun h => by
    rw [h, map_zero] at e
    exact c0 (((IsUnit.mk0 a a0).map (fD p)).mul_right_eq_zero.1 e.symm)
  obtain ⟨w', hw'⟩ := val_ex hc
  obtain ⟨x, hx⟩ := untilt_surj (p := p) ⟨(a : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rw [PadicComplex.norm_extends]; exact ha.le)⟩
  have e1 : nF x = ‖a‖ := by rw [nF, hx, PadicComplex.norm_extends]
  obtain ⟨d, k, hd, e2⟩ := exists_tiltNorm_pow_eq_norm_p_pow fl1 (x := x) fun h => a0 (by rw [← norm_eq_zero, ← e1, h, tiltNorm_zero])
  have e3 : ‖(p : ℚ_[p])‖ = ‖(p : Qp p)‖ := by rw [← PadicAlgCl.norm_extends, map_natCast]
  rw [e1, e3] at e2
  have p0 : 0 < ‖(p : Qp p)‖ := npQ (p := p) ▸ norm_p_padicComplex_pos
  have p1 : (p : Qp p) ^ k ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 p0)
  have u1 : ‖a ^ d / p ^ k‖ = 1 := by rw [norm_div, norm_pow, norm_pow, e2, div_self (by positivity)]
  have e4 : ιp (b ^ d) = fD p (a ^ d / p ^ k) * ιp ((p : B0 p) ^ k * c ^ d) := by
    rw [map_mul, ← mul_assoc, map_pow ιp (p : B0 p), map_natCast, ← map_natCast (fD p), ← map_pow, ← map_mul,
      div_mul_cancel₀ _ p1, map_pow, map_pow, map_pow, e, mul_pow]
  have h1 := val_int u1.le e4 (hw.pow d) ((val_p k).mul (hw'.pow d))
  have h2 := val_int (a := (a ^ d / (p : Qp p) ^ k)⁻¹) (by rw [norm_inv, u1, inv_one]) (by
    rw [e4, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (norm_ne_zero_iff.1 (u1 ▸ one_ne_zero)), map_one, one_mul])
    ((val_p k).mul (hw'.pow d)) (hw.pow d)
  obtain ⟨n, q, rfl⟩ := hw.rat
  obtain ⟨n', q', rfl⟩ := hw'.rat
  have h3 : d * (q - q') = 0 := irr (r := k - d * (n - n')) (by push_cast; linarith)
  rw [sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by positivity))] at h1 h2
  have h4 : (k : ℤ) = d * (n - n') := by
    have : (k : ℝ) = d * (n - n') := by linarith
    exact_mod_cast this
  obtain ⟨j, rfl⟩ : d ∣ k := Int.natCast_dvd_natCast.1 ⟨_, h4⟩
  rw [pow_mul', pow_left_inj₀ (by positivity) (by positivity) hd.ne'] at e2
  cases j with
  | zero => rw [e2] at ha; simp at ha
  | succ j =>
    rw [e2, pow_succ]
    exact mul_le_of_le_one_left p0.le (pow_le_one₀ p0.le (npQ (p := p) ▸ norm_p_lt).le)
theorem unr {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] (hp : IsUnif K p) (a : OE K) :
    ∃ b, ιp b = fD p a := by
  obtain ⟨W, hW⟩ := exists_isWittRingOfResidueField wkR K inferInstance
  choose w hw nx e1 using th_step hW inferInstance hp
  obtain ⟨s, hs, e⟩ := hW.lim (fun N => ∑ i ∈ range N, w (nx^[i] a) * (p : Ainf p) ^ i)
    (fun _ => sum_mem fun _ _ => mul_mem (hw _) (pow_mem (natCast_mem _ _) _))
    fun k => by rw [sum_range_succ, add_sub_cancel_left]; exact dvd_mul_left _ _
  have e2 : ∀ N, ((a : Qp p) : ℂ_[p]) = Θ (∑ i ∈ range N, w (nx^[i] a) * (p : Ainf p) ^ i) +
      (p : ℂ_[p]) ^ N * (nx^[N] a : Qp p) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, map_add, map_mul, map_pow, map_natCast, Function.iterate_succ_apply']
      have := e1 (nx^[N] a)
      rw [PadicComplex.coe_eq p (p : Qp p), map_natCast] at this
      linear_combination ih + (p : ℂ_[p]) ^ N * this
  have e4 : Θ s = (a : Qp p) := sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℂ_[p])) norm_p_lt) fun N => by
      obtain ⟨c, hc⟩ := e N
      have e3 := congrArg Θ hc
      rw [map_sub, map_mul, map_pow, map_natCast] at e3
      rw [show Θ s - (a : Qp p) = (p : ℂ_[p]) ^ N * (Θ c + -((nx^[N] a : Qp p) : ℂ_[p])) by
        linear_combination e3 - e2 N, norm_mul, norm_pow]
      refine mul_le_of_le_one_right (by positivity) ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (nOC _) ?_))
      rw [norm_neg, PadicComplex.norm_extends]; exact (nx^[N] a).2.2))
  obtain ⟨a', -, e5⟩ := GaloisInvariantsOfPeriods.exists_eq_of_invariant_BdR (GaloisInvariantsOfPeriods.K_open K) (x := ιp (iB _ s)) fun g hg => by
    rw [← ιp_σ, mor_i]; exact congrArg (fun t => ιp (iB _ t)) (hW.σ hs hg)
  refine ⟨_, e5.trans (congrArg _ (coe_inj ?_))⟩
  exact (thetaBdR_algClosureToBdRPlus a').symm.trans ((congrArg _ (e5.symm.trans (ιp_i s))).trans ((thetaBdR_ainfToBdRPlus s).trans e4))
end
end PeriodModulesAndTowers.DecompositionGroupFraction

namespace PeriodModulesAndTowers
open DecompositionGroupFraction
theorem frac (p : ℕ) [Fact p.Prime] : T.Frac p := fun K a b c _ ha hc e => by
  let S : Subalgebra ℚ_[p] (Qp p) :=
    { carrier := {a | a ∈ K ∧ ∃ b c : B0 p, c ≠ 0 ∧ ιp b = fD p a * ιp c}
      mul_mem' := by
        rintro _ _ ⟨a, x, y, h, hx⟩ ⟨b, x', y', h', hx'⟩
        refine ⟨mul_mem a b, x * x', y * y', mul_ne_zero h h', ?_⟩
        rw [map_mul, map_mul, map_mul, hx, hx', mul_mul_mul_comm]
      add_mem' := by
        rintro _ _ ⟨a, x, y, h, hx⟩ ⟨b, x', y', h', hx'⟩
        refine ⟨add_mem a b, x * y' + x' * y, y * y', mul_ne_zero h h', ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, map_add, hx, hx', add_mul, mul_assoc, mul_assoc,
          mul_comm (ιp y')]
      algebraMap_mem' := fun q => ⟨K.algebraMap_mem q, padicToBmaxPlus q, 1, one_ne_zero, by
        rw [ιp_q, algClosureToBdRPlus_padic, map_one, mul_one]⟩ }
  let F : PadicCoeffField p := S.toIntermediateField fun x hx =>
    S.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  have le : F ≤ K := fun _ h => h.1
  have : FiniteDimensional ℚ_[p] F := FiniteDimensional.of_injective
    (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have hp : IsUnif F p := ⟨natCast_mem _ _, norm_pos_iff.1 (npQ (p := p) ▸ norm_p_padicComplex_pos), npQ (p := p) ▸ norm_p_lt,
    fun x ⟨_, _, _, h1, h2⟩ h3 => norm_le h3 h1 h2⟩
  have aF : a ∈ F := ⟨ha, b, c, hc, jD_padicInt_bijective.1 (by
    rw [map_mul, jD_iota_eq_io, jD_iota_eq_io, coe_bmaxToDeRham_eq_iota, coe_algClosureToBdRPlus]; exact e)⟩
  obtain ⟨k, hk⟩ := ex_scale a
  obtain ⟨y, hy⟩ := unr hp ⟨_, mul_mem (pow_mem (natCast_mem _ _) _) aF, hk⟩
  obtain ⟨q, hq⟩ := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow k
  have e1 : ιp (q⁻¹.val * y) = fD p a := (q.isUnit.map ιp).mul_left_cancel (by
    rw [← map_mul, Units.mul_inv_cancel_left, hy, hq, map_mul, map_pow, map_pow, map_natCast, map_natCast])
  refine ⟨_, GaloisInvariantsOfPeriods.mem_coefficientUnramifiedSubring_of_invariant (fn p) (b := q⁻¹.val * y) fun g hg => ιp_inj ((ιp_σ g _).trans ?_), ?_⟩
  · rw [e1, galois_algClosureToBdRPlus, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ ha]
  · rw [← coe_bmaxToDeRham_eq_iota coef_padicInt₂, ← jD_iota_eq_io, e1, coe_algClosureToBdRPlus]
end PeriodModulesAndTowers
end
section

open PadicHodge Finset
namespace PeriodModulesAndTowers.SenRamifiedTowerTraces
variable {p : ℕ} [Fact p.Prime]

theorem prod_approx (w : ℕ → Qp p) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hw : ∀ i, ‖w i‖ ≤ ε) (N : ℕ) :
    ‖∏ i ∈ range N, (1 + w i) - 1‖ ≤ ε ∧ ‖∏ i ∈ range N, (1 + w i) - 1 - ∑ i ∈ range N, w i‖ ≤ ε * ε := by
  induction N with
  | zero => simp; exact ⟨h0, by positivity⟩
  | succ N ih =>
    rw [prod_range_succ, sum_range_succ]
    set P := ∏ i ∈ range N, (1 + w i)
    have a : ‖(P - 1) * w N‖ ≤ ε * ε := by rw [norm_mul]; exact mul_le_mul ih.1 (hw N) (norm_nonneg _) h0
    constructor
    · rw [show P * (1 + w N) - 1 = (P - 1) + (w N + (P - 1) * w N) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih.1
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hw N) (a.trans (by nlinarith)))))
    · rw [show P * (1 + w N) - 1 - (∑ i ∈ range N, w i + w N) =
        (P - 1 - ∑ i ∈ range N, w i) + (P - 1) * w N by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih.2 a)

theorem gen {v b : ℤ_[p]} (h0 : v ≠ 1) (h1 : ‖v - 1‖ ≤ ‖(p : ℤ_[p])‖) (hb : ‖b - 1‖ ≤ ‖v - 1‖) :
    ∃ i : ℕ, ‖b - v ^ i‖ ≤ ‖(p : ℤ_[p])‖ * ‖v - 1‖ := by
  have h2 : ((v - 1 : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.2 (sub_ne_zero.2 h0)
  obtain ⟨w, hw⟩ : ∃ w, b - 1 = w * (v - 1) := ⟨⟨((b - 1 : ℤ_[p]) : ℚ_[p]) / (v - 1 : ℤ_[p]), by
    rw [norm_div]; exact div_le_one_of_le₀ hb (norm_nonneg _)⟩,
    Subtype.ext (div_mul_cancel₀ _ h2).symm⟩
  have h3 : ∀ j : ℕ, ∃ w, v ^ j - 1 = (j + (v - 1) * w) * (v - 1) := fun j => by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨w * v + j, by push_cast; linear_combination v * hw⟩
  obtain ⟨w', hw'⟩ := h3 (w.appr 1)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec 1 w)
  refine ⟨w.appr 1, ?_⟩
  rw [show b - v ^ w.appr 1 = (a * p + -w' * (v - 1)) * (v - 1) by
    linear_combination hw - hw' - (v - 1) * ha, norm_mul]
  refine mul_le_mul_of_nonneg_right ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_))
    (norm_nonneg _) <;> rw [norm_mul]
  · exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans h1

variable {H : Subgroup (Γ p)} (χ : H →* ℤ_[p]ˣ)
def CharacterBallSubgroup (r : ℝ) (hr : 0 ≤ r) : Subgroup (Γ p) where
  carrier := {g | ∃ h : g ∈ H, ‖(χ ⟨g, h⟩ : ℤ_[p]) - 1‖ ≤ r}
  one_mem' := ⟨H.one_mem, by rw [show (⟨1, H.one_mem⟩ : H) = 1 from rfl]; simpa⟩
  mul_mem' := by
    rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [show (⟨a * b, mul_mem ha hb⟩ : H) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul, Units.val_mul,
      show ∀ x y : ℤ_[p], x * y - 1 = (x - 1) + x * (y - 1) from fun x y => by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans h2
  inv_mem' := by
    rintro a ⟨ha, h1⟩
    refine ⟨inv_mem ha, ?_⟩
    rw [show (⟨a⁻¹, inv_mem ha⟩ : H) = (⟨a, ha⟩ : H)⁻¹ from rfl, map_inv,
      show ∀ x : ℤ_[p]ˣ, (x⁻¹ : ℤ_[p]ˣ) - (1 : ℤ_[p]) = -(x⁻¹ : ℤ_[p]ˣ) * (x - 1) from fun x => by
        linear_combination x.inv_mul]
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans h1

theorem mem_Hs {r hr} (g : H) : (g : Γ p) ∈ CharacterBallSubgroup χ r hr ↔ ‖(χ g : ℤ_[p]) - 1‖ ≤ r :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨g.2, h⟩⟩

theorem open_Hs (hH : IsOpen (H : Set (Γ p))) (hc : Continuous fun g => (χ g : ℤ_[p])) {r : ℝ} (hr : 0 < r) :
    IsOpen (CharacterBallSubgroup χ r hr.le : Set (Γ p)) := by
  have h1 := (IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p]) hr.ne').preimage hc
  convert hH.isOpenMap_subtype_val _ h1 using 1
  ext g
  exact ⟨fun ⟨h, h2⟩ => ⟨⟨g, h⟩, mem_closedBall_iff_norm.2 h2, rfl⟩,
    by rintro ⟨g, h, rfl⟩; exact ⟨g.2, mem_closedBall_iff_norm.1 h⟩⟩

theorem key (hH : IsOpen (H : Set (Γ p))) (hc : Continuous fun g => (χ g : ℤ_[p])) (x : ℂ_[p]) (hx0 : x ≠ 0)
    (hx : ∀ g : H, σC g.1 x = (algebraMap ℤ_[p] (Qp p) (χ g) : Qp p) * x) (σ : H) (hσ : Deg σ.1 0 0)
    (h1 : ‖(χ σ : ℤ_[p]) - 1‖ < ‖(p : ℤ_[p])‖) : χ σ = 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  by_contra hne
  set u : ℤ_[p] := (χ σ : ℤ_[p]) with hu
  have hu1 : u ≠ 1 := fun h => hne (Units.ext h)
  have hq : ‖(p : ℤ_[p])‖ < 1 := by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ hp1
  have hq0 : 0 < ‖(p : ℤ_[p])‖ := (norm_nonneg _).trans_lt h1
  have hu0 : 0 < ‖u - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hu1)
  let r : ℕ → ℝ := fun n => ‖(p : ℤ_[p])‖ ^ n * ‖u - 1‖
  have hr : ∀ n, 0 < r n := fun n => by positivity
  let U : ℕ → Subgroup (Γ p) := fun n => CharacterBallSubgroup χ (r n) (hr n).le
  let L : ℕ → IntermediateField ℚ_[p] (Qp p) := fun n => IntermediateField.fixedField (U n)
  have hL : ∀ n z, z ∈ L n ↔ ∀ g ∈ U n, g z = z := fun n z => IntermediateField.mem_fixedField_iff _ _
  have hn : ∀ n, ‖(χ (σ ^ p ^ n) : ℤ_[p]) - 1‖ = r n := fun n => by
    rw [map_pow, Units.val_pow_eq_pow_val]; exact norm_pow_p_pow h1 n
  have T : Tow σ.1 L := by
    refine ⟨fun n z hz => (hL _ _).2 ?_, fun n z hz => ?_, fun n z hz h => (hL _ _).2 ?_,
      fin_fixed _ (open_Hs χ hH hc (hr 1)), hσ⟩
    · rintro g ⟨hg, h⟩
      have := (hL _ _).1 hz _ ((mem_Hs χ (σ⁻¹ * ⟨g, hg⟩ * σ)).2 (by
        rwa [map_mul, map_mul, map_inv, inv_mul_cancel_comm]))
      simpa using congrArg σ.1 this
    · exact (hL _ _).1 hz _ ((mem_Hs χ (σ ^ p ^ n)).2 (hn n).le)
    · rintro g ⟨hg, h2⟩
      obtain ⟨i, hi⟩ := gen (v := (χ (σ ^ p ^ n) : ℤ_[p])) (b := (χ ⟨g, hg⟩ : ℤ_[p]))
        (sub_ne_zero.1 (norm_pos_iff.1 ((hr n).trans_eq (hn n).symm)))
        (by rw [hn]; exact (mul_le_of_le_one_left hu0.le (pow_le_one₀ hq0.le hq.le)).trans h1.le)
        (by rw [hn]; exact h2)
      have h3 := (hL _ _).1 hz _ ((mem_Hs χ (((σ ^ p ^ n) ^ i)⁻¹ * ⟨g, hg⟩)).2 (by
        rw [map_mul, map_inv, show ∀ x y : ℤ_[p]ˣ, (x⁻¹ * y : ℤ_[p]ˣ) - (1 : ℤ_[p]) =
          (x⁻¹ : ℤ_[p]ˣ) * (y - x) from fun x y => by push_cast; linear_combination x.inv_mul, norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
        rw [map_pow, Units.val_pow_eq_pow_val]
        refine hi.trans ?_
        rw [hn]; simp only [r, pow_succ', mul_assoc, le_refl]))
      have h4 : ((σ.1 ^ p ^ n) ^ i) z = z := by
        clear h3 hi
        induction i with
        | zero => rfl
        | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, h]
      have h5 := congrArg ((σ.1 ^ p ^ n) ^ i) h3
      rw [h4, ← AlgEquiv.mul_apply] at h5
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, mul_inv_cancel_left] using h5
  obtain ⟨θ, t0, t1, hθ⟩ := T.trace
  have hpp : (1 : ℝ) ≤ p ^ p := one_le_pow₀ hp1.le
  obtain ⟨n, n1, n2⟩ : ∃ n : ℕ, θ ^ n < ((p : ℝ) ^ p)⁻¹ ∧ ‖(p : ℤ_[p])‖ ^ n < ((p : ℝ) ^ p * p ^ p)⁻¹ :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one t0 t1).eventually (gt_mem_nhds (by positivity))).and
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq).eventually (gt_mem_nhds (by positivity)))).exists
  have hxn := norm_pos_iff.2 hx0
  obtain ⟨b, b1, b2⟩ := axC (U n) x (r n * ‖x‖) (mul_pos (hr n) hxn) (by
    rintro g ⟨hg, h⟩
    rw [hx ⟨g, hg⟩, ← sub_one_mul, norm_mul, ← UniformSpace.Completion.coe_one,
      ← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends, ← map_one (algebraMap ℤ_[p] (Qp p)),
      ← map_sub, norm_algebraMap_padicInt₆]
    exact mul_le_mul_of_nonneg_right h hxn.le)
  set ε := (p : ℝ) ^ p * r n with hε
  have e0 : 0 < ε := mul_pos (by positivity) (hr n)
  have e1 : (p : ℝ) ^ p * ε < 1 := by
    rw [hε, ← mul_assoc, ← lt_inv_mul_iff₀ (by positivity), mul_one]
    exact (mul_le_of_le_one_right (by positivity) (h1.trans hq).le).trans_lt n2
  have e2 : ε < 1 := (le_mul_of_one_le_left e0.le hpp).trans_lt e1
  rw [← mul_assoc, ← hε] at b2
  have b3 : ‖b‖ = ‖x‖ := by
    have h : ‖x - b‖ < ‖x‖ := b2.trans_lt (mul_lt_of_lt_one_left hxn e2)
    rw [← PadicComplex.norm_extends, show (b : ℂ_[p]) = x + -(x - b) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h.ne'), norm_neg,
      max_eq_left h.le]
  have b0 : b ≠ 0 := norm_pos_iff.1 (b3 ▸ hxn)
  set a := algebraMap ℤ_[p] (Qp p) u with ha
  have a1 : ‖a‖ = 1 := by rw [ha, norm_algebraMap_padicInt₆]; exact PadicInt.norm_units _
  have a0 : a ≠ 0 := norm_pos_iff.1 (a1 ▸ one_pos)
  have b4 : ‖σ.1 b - a * b‖ ≤ ε * ‖x‖ := by
    rw [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_mul,
      ← σC_coe, show σC σ.1 b - (a : ℂ_[p]) * b = a * (x - b) + -σC σ.1 (x - b) by rw [map_sub, hx]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rwa [norm_neg, norm_σC]))
    rwa [norm_mul, PadicComplex.norm_extends, a1, one_mul]
  set w := σ.1 b / (a * b) - 1 with hw
  have bL : b ∈ L n := (hL _ _).2 b1
  have wL : w ∈ L n := sub_mem (div_mem (T.stab _ _ bL)
    (mul_mem ((hL _ _).2 fun g _ => galois_apply_algebraMap_padicInt g u) bL)) (one_mem _)
  have w1 : ‖w‖ ≤ ε := by
    rwa [hw, div_sub_one (mul_ne_zero a0 b0), norm_div, norm_mul, a1, one_mul, b3, div_le_iff₀ hxn]
  have w2 : ∀ N, ∏ i ∈ range N, (1 + (σ.1 ^ i) w) = (σ.1 ^ N) b / (a ^ N * b) := fun N => by
    induction N with
    | zero => simp [b0]
    | succ N ih =>
      have : (σ.1 ^ N) b ≠ 0 := (map_ne_zero _).2 b0
      rw [prod_range_succ, ih, hw, map_sub, map_one, map_div₀, map_mul, ha, galois_apply_algebraMap_padicInt, ← ha, pow_succ σ.1,
        AlgEquiv.mul_apply]
      field_simp; ring
  have w3 := (prod_approx (fun i => (σ.1 ^ i) w) e0.le e2.le (fun i => by rwa [norm_gal]) (p ^ n)).2
  have w4 := hθ n w wL
  rw [w2, T.per n b bL] at w3
  have w5 : ‖b / (a ^ p ^ n * b) - 1‖ = r n := by
    rw [show b / (a ^ p ^ n * b) - 1 = -(a ^ p ^ n - 1) / a ^ p ^ n by field_simp; ring, norm_div, norm_neg,
      norm_pow, a1, one_pow, div_one, ha, ← map_pow, ← map_one (algebraMap ℤ_[p] (Qp p)), ← map_sub, norm_algebraMap_padicInt₆]
    exact norm_pow_p_pow h1 n
  refine lt_irrefl (r n) ?_
  conv_lhs => rw [← w5, ← sub_add_cancel (b / (a ^ p ^ n * b) - 1) (∑ i ∈ range (p ^ n), (σ.1 ^ i) w)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (w3.trans_lt ?_) (w4.trans_lt ?_))
  · nlinarith [mul_lt_of_lt_one_left (hr n) e1]
  · refine (mul_le_mul_of_nonneg_left w1 (by positivity)).trans_lt ?_
    rw [hε, ← mul_assoc]
    refine mul_lt_of_lt_one_left (hr n) ?_
    rwa [← lt_mul_inv_iff₀ (by positivity), one_mul]
end PeriodModulesAndTowers.SenRamifiedTowerTraces

namespace PeriodModulesAndTowers
theorem sen (p : ℕ) [Fact p.Prime] : T.Sen p := fun H η x hH hm hc hx0 hx => by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let χ : H →* ℤ_[p]ˣ := MonoidHom.mk' (fun g => η g) fun a b => hm a a.2 b b.2
  have hc' : Continuous fun g : H => (χ g : ℤ_[p]) := continuousOn_iff_continuous_domRestrict.1 hc
  have hq0 : 0 < ‖(p : ℤ_[p])‖ := by rw [PadicInt.norm_p]; positivity
  refine ⟨SenRamifiedTowerTraces.CharacterBallSubgroup χ _ (half_pos hq0).le, fun g hg => hg.1, SenRamifiedTowerTraces.open_Hs χ hH hc' (half_pos hq0), ?_⟩
  rintro g ⟨hg, h⟩ hd
  refine SenRamifiedTowerTraces.key χ hH hc' x hx0 (fun g => ?_) ⟨g, hg⟩ hd (h.trans_lt (half_lt_self hq0))
  rw [hx g g.2, IsScalarTower.algebraMap_apply ℚ_[p] (Qp p) ℂ_[p]]
  rfl
end PeriodModulesAndTowers
end
section

open scoped Matrix TensorProduct
open Module PadicHodge
set_option linter.unusedSectionVars false
namespace PeriodModulesAndTowers.FontainePeriodRegularity
variable {p : ℕ} [Fact p.Prime] {n f : ℕ} {B : Type} [CommRing B] [Algebra ℤ_[p] B]
  {σ : Γ p → B →ₐ[ℤ_[p]] B} {H : Subgroup (Γ p)}

theorem ex_alg [Nontrivial B] (h : IsUnit (p : B)) :
    ∃ _ : Algebra ℚ_[p] B, IsScalarTower ℤ_[p] ℚ_[p] B := by
  have : ∀ y : nonZeroDivisors ℤ_[p], IsUnit (algebraMap ℤ_[p] B y) := fun y => by
    rw [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero y.2), map_mul, map_pow, map_natCast]
    exact ((Units.isUnit _).map _).mul (h.pow _)
  refine ⟨(IsLocalization.lift (S := ℚ_[p]) this).toAlgebra, ?_⟩
  let _ := (IsLocalization.lift (S := ℚ_[p]) this).toAlgebra
  exact .of_algebraMap_eq fun x => (IsLocalization.lift_eq this x).symm

noncomputable def tau (A : Type) [Field A] [Algebra ℤ_[p] A] (s : B →ₐ[ℤ_[p]] B) :
    A ⊗[ℤ_[p]] B →+* A ⊗[ℤ_[p]] B := (coeffTensorMap A s).toRingHom

theorem mem_Dsp {A : Type} [Field A] [Algebra ℤ_[p] A] (ρ : Γ p → GL (Fin n) A) (x) :
    x ∈ PeriodInvariants₃ σ H ρ ↔ ∀ g : H, th (tau A (σ g)) (ρ g).val x = x :=
  ⟨fun h g => h g g.2, fun h g hg => h ⟨g, hg⟩⟩

section
variable [Algebra ℚ_[p] B] [IsScalarTower ℤ_[p] ℚ_[p] B]
  {A : Type} [Field A] [Algebra ℤ_[p] A] [Algebra ℚ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]

theorem hom_ext {C : Type} [CommRing C] {φ ψ : ℚ_[p] →+* C}
    (h : ∀ x : ℤ_[p], φ (algebraMap _ _ x) = ψ (algebraMap _ _ x)) (c) : φ c = ψ c :=
  DFunLike.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext h)) c

theorem tower : letI := Algebra.TensorProduct.rightAlgebra (R := ℤ_[p]) (A := A) (B := B)
    IsScalarTower ℚ_[p] B (A ⊗[ℤ_[p]] B) := by
  let _ := Algebra.TensorProduct.rightAlgebra (R := ℤ_[p]) (A := A) (B := B)
  refine .of_algebraMap_eq (hom_ext (ψ := (algebraMap B _).comp (algebraMap _ B)) fun x => ?_)
  rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] B,
    ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (A ⊗[ℤ_[p]] B)]
  exact (Algebra.TensorProduct.includeRight.commutes x).symm

theorem regular_basis_aux (R : Regular σ H f) {ι : Type} (a : Basis ι ℚ_[p] A) :
    letI := Algebra.TensorProduct.rightAlgebra (R := ℤ_[p]) (A := A) (B := B)
    ∃ (β : Basis ι B (A ⊗[ℤ_[p]] B)) (e : Fin f → B),
      Ctx (fun g : H => (σ g : B →+* B)) (fun g : H => (tau A (σ g))) a β e := by
  let _ := Algebra.TensorProduct.rightAlgebra (R := ℤ_[p]) (A := A) (B := B)
  obtain ⟨e, h1, h2, h3⟩ := R.rank
  have := IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors ℤ_[p]) ℚ_[p] B A
  let φ : B ⊗[ℚ_[p]] A ≃ₐ[B] A ⊗[ℤ_[p]] B :=
    (Algebra.TensorProduct.equivOfCompatibleSMul ℤ_[p] ℚ_[p] B B A).trans
      (Algebra.TensorProduct.commRight _ _ _)
  refine ⟨(Algebra.TensorProduct.basis B a).map φ.toLinearEquiv, e,
    fun g => hom_ext (φ := (σ g : B →+* B).comp (algebraMap _ _)) fun x => ?_,
    fun g b => rfl, fun g c => (coeffTensorMap A (σ g)).commutes c, fun i => ?_, fun i g => h1 i g g.2,
    (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 h2, fun b hb => ?_⟩
  · rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact (σ g).commutes x
  · rw [Basis.map_apply, Algebra.TensorProduct.basis_apply]
    rfl
  · obtain ⟨k, hk⟩ := h3 b fun g hg => hb ⟨g, hg⟩
    have := Submodule.smul_mem _ ((p : ℚ_[p]) ^ k)⁻¹ (Submodule.span_subset_span ℤ_[p] ℚ_[p] _ hk)
    rwa [← map_natCast (algebraMap ℚ_[p] B), ← map_pow, ← Algebra.smul_def, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)), one_smul] at this
end

variable {A : Type} [Field A] [Algebra ℤ_[p] A] [Algebra ℚ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]

theorem adm_rank (R : Regular σ H f) (ρ : Γ p → GL (Fin n) A) (W : GL (Fin n) (A ⊗[ℤ_[p]] B))
    (hW : ∀ g ∈ H, (ρ g).val.map (algebraMap _ _) * W.val.map (coeffTensorMap A (σ g)) = W.val) :
    finrank A (PeriodInvariants₃ σ H ρ) = n * f := by
  have := R.dom
  obtain ⟨_, _⟩ := ex_alg R.unit
  let _ := Algebra.TensorProduct.rightAlgebra (R := ℤ_[p]) (A := A) (B := B)
  have := tower (p := p) (A := A) (B := B)
  obtain ⟨β, e, C⟩ := regular_basis_aux R (Module.Free.chooseBasis ℚ_[p] A)
  exact C.of_adm _ _ (mem_Dsp ρ) W fun g => hW g g.2

theorem fin_main [FiniteDimensional ℚ_[p] A] (R : Regular σ H f) (ρ : Γ p → GL (Fin n) A)
    (η : Γ p → ℤ_[p]ˣ) (hm : ∀ g ∈ H, ∀ h ∈ H, η (g * h) = η g * η h)
    (hc : ContinuousOn (fun g => (η g : ℤ_[p])) H)
    (hη : ∀ g ∈ H, ((η g : ℤ_[p]) : ℚ_[p]) * chi ℚ_[p] (ρ g).val = 1) :
    Module.Finite A (PeriodInvariants₃ σ H ρ) ∧ finrank A (PeriodInvariants₃ σ H ρ) ≤ n * f ∧ (finrank A (PeriodInvariants₃ σ H ρ) = n * f →
      ∃ W : GL (Fin n) (A ⊗[ℤ_[p]] B),
        ∀ g ∈ H, (ρ g).val.map (algebraMap _ _) * W.val.map (coeffTensorMap A (σ g)) = W.val) := by
  classical
  have := R.dom
  obtain ⟨_, _⟩ := ex_alg R.unit
  let _ := Algebra.TensorProduct.rightAlgebra (R := ℤ_[p]) (A := A) (B := B)
  have := tower (p := p) (A := A) (B := B)
  obtain ⟨β, e, C⟩ := regular_basis_aux R (Module.finBasis ℚ_[p] A)
  obtain ⟨h1, h2, h3⟩ := C.main (fun g : H => (ρ g).val) (fun b c hc h =>
    (R.frac b c hc fun g hg => h ⟨g, hg⟩).imp fun _ a => ⟨fun g => a.1 g g.2, a.2⟩)
    (fun b hb h => R.line η b hm hc hb fun g hg => by
      conv_rhs => rw [← h ⟨g, hg⟩, Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] B,
        ← mul_assoc, ← map_mul]
      rw [show algebraMap ℤ_[p] ℚ_[p] (η g) * _ = 1 from hη g hg, map_one, one_mul]
      rfl) _ (mem_Dsp ρ)
  exact ⟨h1, h2, fun h => (h3 h).imp fun W a g hg => a ⟨g, hg⟩⟩

section
variable {E : Type} [Field E] [Algebra ℤ_[p] E] [Algebra E A] [IsScalarTower ℤ_[p] E A]
noncomputable def jm (p : ℕ) [Fact p.Prime] (E A B : Type) [Field E] [Field A] [CommRing B]
    [Algebra ℤ_[p] E] [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] [Algebra E A] [IsScalarTower ℤ_[p] E A] :
    E ⊗[ℤ_[p]] B →ₐ[E] A ⊗[ℤ_[p]] B :=
  Algebra.TensorProduct.map (Algebra.ofId E A) (AlgHom.id ℤ_[p] B)
theorem jm_cmap_comm (s : B →ₐ[ℤ_[p]] B) (y) : jm p E A B (coeffTensorMap E s y) = coeffTensorMap A s (jm p E A B y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

theorem rank_base_change (ρ' : Γ p → GL (Fin n) E) (ρ : Γ p → GL (Fin n) A)
    (h : ∀ g ∈ H, Matrix.GeneralLinearGroup.map (algebraMap E A) (ρ' g) = ρ g)
    [Module.Finite E (PeriodInvariants₃ σ H ρ')] :
    Module.Finite A (PeriodInvariants₃ σ H ρ) ∧ finrank E (PeriodInvariants₃ σ H ρ') = finrank A (PeriodInvariants₃ σ H ρ) := by
  refine finrank_invariants_baseChange (fun g : H => (tau E (σ g))) (fun g : H => (tau A (σ g)))
    (jm p E A B).toLinearMap (fun l => TensorProduct.AlgebraTensorModule.map l LinearMap.id)
    (fun l c y => ?_) (eq_top_iff.2 fun y _ => ?_) (fun g y => jm_cmap_comm _ _) (fun l g y => ?_)
    (fun g : H => (ρ' g).val) (PeriodInvariants₃ σ H ρ') (mem_Dsp (σ := σ) (H := H) ρ') (PeriodInvariants₃ σ H ρ)
    fun x => ?_
  rotate_right
  · have : ∀ g : H, (ρ g).val = (ρ' g).val.map (algebraMap E A) := fun g =>
      (congrArg Units.val (h g g.2)).symm
    simp only [mem_Dsp, this]
  · induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul a b =>
      have : (jm p E A B).toLinearMap (a ⊗ₜ b) = algebraMap E A a ⊗ₜ b := rfl
      rw [this, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_comm c,
        ← Algebra.smul_def, TensorProduct.AlgebraTensorModule.map_tmul, map_smul, smul_eq_mul,
        smul_eq_mul, mul_comm]
      rfl
  · induction y using TensorProduct.inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
    | tmul a b =>
      have : a ⊗ₜ[ℤ_[p]] b = a • (jm p E A B).toLinearMap (1 ⊗ₜ b) := by
        simp [jm, TensorProduct.smul_tmul']
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl

theorem admissible_baseChange (ρ' : Γ p → GL (Fin n) E) (ρ : Γ p → GL (Fin n) A)
    (h : ∀ g ∈ H, Matrix.GeneralLinearGroup.map (algebraMap E A) (ρ' g) = ρ g)
    (W : GL (Fin n) (E ⊗[ℤ_[p]] B))
    (hW : ∀ g ∈ H, (ρ' g).val.map (algebraMap _ _) * W.val.map (coeffTensorMap E (σ g)) = W.val) :
    ∃ W : GL (Fin n) (A ⊗[ℤ_[p]] B),
      ∀ g ∈ H, (ρ g).val.map (algebraMap _ _) * W.val.map (coeffTensorMap A (σ g)) = W.val := by
  refine ⟨Matrix.GeneralLinearGroup.map (jm p E A B).toRingHom W, fun g hg => ?_⟩
  have := congrArg (fun M => Matrix.map M (jm p E A B).toRingHom) (hW g hg)
  simp only [Matrix.map_mul] at this
  refine Eq.trans ?_ this
  congr 1
  · rw [← h g hg]
    ext i j
    exact (IsScalarTower.algebraMap_apply E A _ _).symm.trans ((jm p E A B).commutes _).symm
  · ext i j
    exact (jm_cmap_comm _ _).symm
end
end PeriodModulesAndTowers.FontainePeriodRegularity
end
section

open scoped Matrix TensorProduct
open Module PadicHodge
namespace PeriodModulesAndTowers.FontainePeriodRegularity
variable {p : ℕ} [Fact p.Prime] {n f : ℕ} {H : Subgroup (Γ p)}

theorem chi_mul {k E : Type} [Field k] [Field E] [Algebra k E] (M N : Matrix (Fin n) (Fin n) E) :
    chi k (M * N) = chi k M * chi k N := by
  rw [chi, chi, chi, ← LinearMap.det_comp, Matrix.toLin'_mul]; rfl
theorem chi_one {k E : Type} [Field k] [Field E] [Algebra k E] :
    chi k (1 : Matrix (Fin n) (Fin n) E) = 1 := by
  rw [chi, Matrix.toLin'_one]; exact LinearMap.det_id
theorem chi_cont (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] :
    Continuous (chi ℚ_[p] : Matrix (Fin n) (Fin n) E → ℚ_[p]) := by
  let α := Module.finBasis ℚ_[p] (Fin n → E)
  have : ContinuousSMul ℚ_[p] E := inferInstanceAs (ContinuousSMul ℚ_[p] E.toSubmodule)
  have : (chi ℚ_[p] : Matrix (Fin n) (Fin n) E → ℚ_[p]) = fun M =>
      Matrix.det (Matrix.of fun i j => α.coord i (M *ᵥ α j)) := funext fun M => by
    rw [chi, ← LinearMap.det_toMatrix α]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [this]
  exact Continuous.matrix_det (continuous_matrix fun i j =>
    (α.coord i).continuous_of_finiteDimensional.comp (continuous_id.matrix_mulVec continuous_const))

theorem ex_eta {ρ : LRep p n} (h : IsRepL H ρ) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (ρ' : Γ p → GL (Fin n) E)
    (e : ∀ g ∈ H, Matrix.GeneralLinearGroup.map (algebraMap E (Qp p)) (ρ' g) = ρ g) :
    ∃ η : Γ p → ℤ_[p]ˣ, (∀ g ∈ H, ∀ h ∈ H, η (g * h) = η g * η h) ∧
      ContinuousOn (fun g => (η g : ℤ_[p])) H ∧
      ∀ g ∈ H, ((η g : ℤ_[p]) : ℚ_[p]) * chi ℚ_[p] (ρ' g).val = 1 := by
  have e' : ∀ g ∈ H, ∀ i j, (((ρ' g).val i j : E) : Qp p) = (ρ g).val i j := fun g hg i j => by
    rw [← e g hg]; rfl
  have mul : ∀ g ∈ H, ∀ g' ∈ H, ρ' (g * g') = ρ' g * ρ' g' := fun g hg g' hg' => by
    ext i j
    rw [e' _ (H.mul_mem hg hg'), h.2.1 g hg g' hg', ← e g hg, ← e g' hg', ← map_mul]
    rfl
  have one : ρ' 1 = 1 := by
    have := mul 1 H.one_mem 1 H.one_mem
    rwa [mul_one, left_eq_mul] at this
  have ct : ContinuousOn (fun g => chi ℚ_[p] (ρ' g).val) H :=
    (chi_cont E).comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      Topology.IsInducing.subtypeVal.continuousOn_iff.2
        ((continuousOn_pi.1 (continuousOn_pi.1 h.2.2 i) j).congr fun g hg => e' g hg i j))
  have hm : ∀ g ∈ H, ∀ g' ∈ H, chi ℚ_[p] (ρ' (g * g')).val = chi ℚ_[p] (ρ' g).val * chi ℚ_[p] (ρ' g').val :=
    fun g hg g' hg' => by rw [mul g hg g' hg', Units.val_mul, chi_mul]
  have nm := norm_char H (H.isClosed_of_isOpen h.1).isCompact _ hm (by rw [one]; exact chi_one) ct
  have ne : ∀ g ∈ H, chi ℚ_[p] (ρ' g).val ≠ 0 := fun g hg => norm_ne_zero_iff.1 ((nm g hg).symm ▸ one_ne_zero)
  have : ∀ g, ∃ η : ℤ_[p]ˣ, g ∈ H → ((η : ℤ_[p]) : ℚ_[p]) = (chi ℚ_[p] (ρ' g).val)⁻¹ := fun g => by
    by_cases hg : g ∈ H
    · exact ⟨PadicInt.mkUnits (u := (chi ℚ_[p] (ρ' g).val)⁻¹) (by rw [norm_inv, nm g hg, inv_one]),
        fun _ => rfl⟩
    · exact ⟨1, fun a => (hg a).elim⟩
  choose η hη using this
  refine ⟨η, fun g hg g' hg' => Units.ext (Subtype.ext ?_), Topology.IsInducing.subtypeVal.continuousOn_iff.2
    ((ct.inv₀ ne).congr fun g hg => hη g hg), fun g hg => by rw [hη g hg, inv_mul_cancel₀ (ne g hg)]⟩
  rw [Units.val_mul, PadicInt.coe_mul, hη _ (H.mul_mem hg hg'), hη g hg, hη g' hg', hm g hg g' hg', mul_inv]

theorem ex_model {ρ : LRep p n} (h : IsRepL H ρ) : ∃ (E : PadicCoeffField p) (ρ' : Γ p → GL (Fin n) E),
    FiniteDimensional ℚ_[p] E ∧
      ∀ g ∈ H, Matrix.GeneralLinearGroup.map (algebraMap E (Qp p)) (ρ' g) = ρ g := by
  obtain ⟨X, hX⟩ := (PadicHodge.trans p).lat n H ρ h
  have h' : IsRepL H fun g => X * ρ g * X⁻¹ := ⟨h.1, fun a ha b hb => by
    simp only [h.2.1 a ha b hb]; group, by
    simp only [Units.val_mul]
    exact (continuousOn_const.mul h.2.2).mul continuousOn_const⟩
  let S : Set (Qp p) := Set.range (fun q : Fin n × Fin n => X.val q.1 q.2) ∪
    Set.range fun q : Fin n × Fin n => (X⁻¹).val q.1 q.2
  have : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  obtain ⟨E, r, le, fd, hr⟩ := (PadicHodge.trans p).fld n H _ h' hX (IntermediateField.adjoin ℚ_[p] S)
    (IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x)
  have mem : ∀ g ∈ H, ∀ i j, (ρ g).val i j ∈ E := fun g hg i j => by
    have : ρ g = X⁻¹ * toL r g * X := by rw [hr g hg]; group
    rw [this, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_apply]
    exact sum_mem fun a _ => mul_mem (sum_mem fun b _ => mul_mem
      (le (IntermediateField.subset_adjoin _ _ (Or.inr ⟨(i, b), rfl⟩))) ((r g).val b a).2.1)
      (le (IntermediateField.subset_adjoin _ _ (Or.inl ⟨(a, j), rfl⟩)))
  have : ∀ g, ∃ M : GL (Fin n) E, g ∈ H →
      Matrix.GeneralLinearGroup.map (algebraMap E (Qp p)) M = ρ g := fun g => by
    by_cases hg : g ∈ H
    · let M : Matrix (Fin n) (Fin n) E := Matrix.of fun i j => ⟨_, mem g hg i j⟩
      have : M.det ≠ 0 := fun h0 => (ρ g).det_ne_zero (by
        have := (algebraMap E (Qp p)).map_det M
        rw [h0, map_zero] at this
        exact this.symm)
      exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M this, fun _ => Units.ext rfl⟩
    · exact ⟨1, fun a => (hg a).elim⟩
  choose ρ' h using this
  exact ⟨E, ρ', fd, h⟩
end PeriodModulesAndTowers.FontainePeriodRegularity

namespace PeriodModulesAndTowers
open FontainePeriodRegularity
theorem font (p : ℕ) [Fact p.Prime] : T.Font p := by
  intro B _ _ σ H f n ρ R h
  have adm : Adm σ H ρ → finrank (Qp p) (PeriodInvariants₃ σ H ρ) = n * f := fun ⟨W, hW⟩ => adm_rank R ρ W hW
  have key : ∀ (E : PadicCoeffField p) (ρ' : Γ p → GL (Fin n) E), FiniteDimensional ℚ_[p] E →
      (∀ g ∈ H, Matrix.GeneralLinearGroup.map (algebraMap E (Qp p)) (ρ' g) = ρ g) →
      Module.Finite (Qp p) (PeriodInvariants₃ σ H ρ) ∧ finrank (Qp p) (PeriodInvariants₃ σ H ρ) ≤ n * f ∧
      finrank E (PeriodInvariants₃ σ H ρ') = finrank (Qp p) (PeriodInvariants₃ σ H ρ) ∧
      (finrank (Qp p) (PeriodInvariants₃ σ H ρ) = n * f → ∃ W : GL (Fin n) (E ⊗[ℤ_[p]] B), ∀ g ∈ H,
        (ρ' g).val.map (algebraMap _ _) * W.val.map (coeffTensorMap E (σ g)) = W.val) := fun E ρ' _ e => by
    obtain ⟨η, a, b, c⟩ := ex_eta h E ρ' e
    obtain ⟨h1, h2, h3⟩ := fin_main R ρ' η a b c
    obtain ⟨h4, h5⟩ := rank_base_change (σ := σ) ρ' ρ e
    exact ⟨h4, h5 ▸ h2, h5, fun x => h3 (h5.trans x)⟩
  obtain ⟨E, ρ', fd, e⟩ := ex_model h
  obtain ⟨h1, h2, -, h4⟩ := key E ρ' fd e
  refine ⟨h1, h2, ⟨adm, fun x => (h4 x).elim fun W hW => admissible_baseChange ρ' ρ e W hW⟩, fun E ρ' fd e => ?_⟩
  obtain ⟨-, -, h3, h4⟩ := key E ρ' fd e
  exact ⟨h3, fun x => h4 (adm x), fun ⟨W, hW⟩ => admissible_baseChange ρ' ρ e W hW⟩
end PeriodModulesAndTowers
end
