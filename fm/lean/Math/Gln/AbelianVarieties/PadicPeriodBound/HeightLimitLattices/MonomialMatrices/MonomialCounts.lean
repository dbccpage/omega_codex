import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Substitution
import Mathlib.Probability.CDF

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ta
open ProbabilityTheory MeasureTheory

theorem cdf_lip {s t : ℝ} (h : s ≤ t) : cdf (gaussianReal 0 1) t - cdf (gaussianReal 0 1) s ≤ t - s := by
  have e := (cdf (gaussianReal 0 1)).measure_Ioc s t
  rw [measure_cdf, gaussianReal_apply _ one_ne_zero] at e
  rw [← ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 h), ← e, ← Real.volume_Ioc, ← setLIntegral_one]
  refine lintegral_mono fun x => ENNReal.ofReal_le_one.2 ?_
  refine mul_le_one₀ (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)) (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
  · simp only [NNReal.coe_one]; linarith [Real.pi_gt_three]
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

theorem tail_eq {σ : ℝ} (h : 0 < σ) (a : ℝ) :
    (gaussianReal 0 1).real {z | a ≤ σ * z} = 1 - cdf (gaussianReal 0 1) (a / σ) := by
  haveI := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have : {z | a ≤ σ * z} = (Set.Iio (a / σ))ᶜ := by ext z; simp [div_le_iff₀' h]
  rw [this, probReal_compl_eq_one_sub measurableSet_Iio, cdf_eq_real, measureReal_congr Iio_ae_eq_Iic]

theorem tail_near {δ : ℝ} (hδ : 0 < δ) : ∃ θ > 0, ∀ σ₀ σ a : ℝ, 0 < σ₀ → |σ - σ₀| ≤ θ * σ₀ →
    |(gaussianReal 0 1).real {z | a ≤ σ * z} - (gaussianReal 0 1).real {z | a ≤ σ₀ * z}| ≤ δ := by
  set c := cdf (gaussianReal 0 1) with hc
  obtain ⟨R₁, h₁⟩ := eventually_atTop.1 ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually_const_le (show 1 - δ < 1 by linarith))
  obtain ⟨R₂, h₂⟩ := eventually_atBot.1 ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually_le_const hδ)
  obtain ⟨R, hR, r₁, r₂⟩ : ∃ R, 0 < R ∧ R₁ ≤ R ∧ -R ≤ R₂ := ⟨|R₁| + |R₂| + 1, by positivity,
    by linarith [le_abs_self R₁, abs_nonneg R₂], by linarith [neg_abs_le R₂, abs_nonneg R₁]⟩
  refine ⟨min (1 / 2) (δ / (2 * R)), by positivity, fun σ₀ σ a h0 h => ?_⟩
  generalize hθ : min (1 / 2) (δ / (2 * R)) = θ at h
  have t₁ : θ ≤ 1 / 2 := hθ ▸ min_le_left _ _
  have t₂ : θ * (2 * R) ≤ δ := (le_div_iff₀ (by positivity)).1 (hθ ▸ min_le_right _ _)
  have t₀ : 0 ≤ θ := by rw [← hθ]; positivity
  have hσ : 0 < σ := by nlinarith [(abs_le.1 h).1]
  rw [tail_eq hσ, tail_eq h0, ← hc]
  have k : |a / σ₀ - a / σ| ≤ θ * |a / σ| := by
    rw [show a / σ₀ - a / σ = (σ - σ₀) / σ₀ * (a / σ) by field_simp, abs_mul, abs_div, abs_of_pos h0]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h0).2 h) (abs_nonneg _)
  generalize a / σ₀ = s at k ⊢
  generalize a / σ = t at k ⊢
  have k' := abs_le.1 k
  have b₁ := fun x => cdf_le_one (gaussianReal 0 1) x
  have b₀ := fun x => cdf_nonneg (gaussianReal 0 1) x
  rw [abs_le]
  by_cases l : |t| ≤ 2 * R
  · have : θ * |t| ≤ δ := (mul_le_mul_of_nonneg_left l t₀).trans t₂
    rcases le_total s t with e | e
    · constructor <;> linarith [cdf_lip e, c.mono e]
    · constructor <;> linarith [cdf_lip e, c.mono e]
  · have q : θ * |t| ≤ 1 / 2 * |t| := mul_le_mul_of_nonneg_right t₁ (abs_nonneg _)
    rcases abs_cases t with e | e
    · constructor <;> linarith [h₁ s (by linarith), h₁ t (by linarith), b₁ s, b₁ t]
    · constructor <;> linarith [h₂ s (by linarith), h₂ t (by linarith), b₀ s, b₀ t]

theorem nu_equiv {Ω Γ Γ' : Type} [Fintype Ω] [Fintype Γ] {_ : Fintype Γ'} {ε : ℝ} {f : Ω → Γ} (e : Γ ≃ Γ')
    (h : IsNearUniform ε f) : IsNearUniform ε fun ω => e (f ω) := by
  unfold IsNearUniform at h ⊢
  refine le_trans (le_of_eq (Fintype.sum_equiv e _ _ fun x => ?_).symm) h
  rw [card_congr e]
  congr 5
  ext ω; simp

theorem abs_length_step_sub_le_of_nearUniform (hN : MonomialMatrixLimitStatement) {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, ∀ᶠ P : ℕ in atTop, ∀ a : ℝ, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
    ∀ [NeZero P] (F : Type) [Field F] (W : LeveledPartitionPartyModel F) (Ω : Type) [Fintype Ω] (w : ℕ) (ν : UniformizingLabelling Ω w) (E : Ω → ZMod P),
      P ≤ w → IsNearUniform ε E → |FiniteLengthSystem.lg ((W.F (ν.par (Setoid.ker E))).step a) - p| ≤ δ := by
  classical
  obtain ⟨θ, θ0, h⟩ := tail_near hδ
  refine ⟨θ ^ 2 / 8, by positivity, ?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (8 / θ ^ 2)] with P hP a
  have hP : 8 ≤ Real.log P * θ ^ 2 := (div_le_iff₀ (by positivity)).1 hP
  have L0 : 0 < Real.log P := by nlinarith [sq_pos_of_pos θ0]
  refine ⟨(gaussianReal 0 1).real {z | a ≤ √(Real.log P) * z}, measureReal_nonneg, measureReal_le_one, ?_⟩
  intro _ F _ W Ω _ w ν E hw hE
  have N := hN.2.1 Ω w ν F W
  have cd : card (Unit → ZMod P) = P := by simp
  obtain ⟨Ψ, -, sm, ds, -, nr⟩ := N.flat (ι := Unit) (Γ := fun _ => ZMod P) (fun _ => E) (θ ^ 2 / 8)
    (by convert hw using 1; convert cd) (nu_equiv (Equiv.funUnique Unit _).symm hE)
  rw [N.law]
  refine h _ _ a (Real.sqrt_pos.2 L0) ?_
  have n1 := nr Set.univ
  have z : Ψ 0 = 0 := by simpa using sm 0 0
  have d1 := ds (Set.univ.indicator 1) 0
  have k : (Setoid.ker fun ω (_ : (Set.univ : Set Unit)) => E ω) = Setoid.ker E := by
    ext x y; simp [Setoid.ker_def, funext_iff]
  rw [k] at n1
  rw [z] at d1
  have d2 : √(Real.log P) = dist (Ψ (Set.univ.indicator 1)) 0 := by
    rw [Real.sqrt_eq_iff_mul_self_eq L0.le dist_nonneg, ← sq, d1]; simp
  refine le_trans (b := 2 * √(θ ^ 2 / 8 * Real.log P + 1)) ?_ ?_
  · rw [d2, abs_sub_comm]
    refine (abs_dist_sub_le _ _ _).trans (n1.trans (le_of_eq ?_))
    simp
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt L0.le]
    linarith

variable {V : Type} [Fintype V]
theorem card_eq (T : ℕ) : card (Mon V T) = (T + card V).choose (card V) := by
  classical
  have key : ∀ P : Option V →₀ ℕ, P.sum (fun _ => id) = P none + P.some.degree := fun P => by
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option, Finsupp.degree_eq_sum]; rfl
  have := Fintype.card_of_bijective (β := Mon V T) (f := fun s : Sym (Option V) T => ⟨(Sym.equivNatSum _ _ s).1.some, by
      have := (Sym.equivNatSum _ _ s).2
      rw [key] at this; omega⟩) ⟨fun a b h => (Sym.equivNatSum _ _).injective (Subtype.ext (by
        have h₁ := (Sym.equivNatSum _ _ a).2
        have h₂ := (Sym.equivNatSum _ _ b).2
        have h' : (Sym.equivNatSum _ _ a).1.some = (Sym.equivNatSum _ _ b).1.some := congrArg Subtype.val h
        rw [key] at h₁ h₂
        ext (_ | v)
        · rw [h'] at h₁; omega
        · exact DFunLike.congr_fun h' v)), fun d => ⟨(Sym.equivNatSum _ _).symm ⟨d.1.optionElim (T - d.1.degree), by
          have := d.2
          rw [key, Finsupp.some_optionElim, Finsupp.optionElim_apply_none]; omega⟩, Subtype.ext (by
          simp only [Equiv.apply_symm_apply, Finsupp.some_optionElim])⟩⟩
  rw [← this, Sym.card_sym_eq_choose, card_option, show card V + 1 + T - 1 = T + card V by omega, Nat.choose_symm_add]

theorem card_grow {b k : ℕ} (hb : card V ≤ b) (j : ℕ) :
    (card (Mon V (k + j)) : ℝ) ≤ (1 + b * (1 / (k + 1))) ^ j * card (Mon V k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    have e := Nat.choose_mul_succ_eq (k + j + card V) (card V)
    rw [show k + j + card V + 1 - card V = k + j + 1 by omega, ← card_eq,
      show (k + j + card V + 1).choose (card V) = card (Mon V (k + (j + 1))) by rw [card_eq]; congr 1; omega] at e
    have e' : (card (Mon V (k + j)) : ℝ) * (k + j + card V + 1) = card (Mon V (k + (j + 1))) * (k + j + 1) := by exact_mod_cast e
    have hb' : (card V : ℝ) ≤ b := by exact_mod_cast hb
    have l : (k + j + card V + 1 : ℝ) ≤ (1 + b * (1 / (k + 1))) * (k + j + 1) := by
      have : (b : ℝ) * (1 / (k + 1)) * (k + 1) = b := by field_simp
      have : (0 : ℝ) ≤ b * (1 / (k + 1)) * j := by positivity
      linarith
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < k + j + 1 by positivity)
    rw [← e', mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _)

theorem card_cover {T m k : ℕ} (hm : 0 < m) (h : T < m * (k + 1)) : card (Mon V T) ≤ card (Mon V k) * m ^ card V := by
  classical
  have := Fintype.card_le_of_injective (β := Mon V k × (V → Fin m)) (fun d : Mon V T =>
    (⟨Finsupp.equivFunOnFinite.symm fun v => d.1 v / m, by
      have := d.2
      rw [Finsupp.degree_eq_sum] at this ⊢
      refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := m) (lt_of_le_of_lt (le_trans ?_ this) h))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => Nat.mul_div_le _ _⟩, fun v => ⟨d.1 v % m, Nat.mod_lt _ hm⟩))
    fun a b e => Subtype.ext (Finsupp.ext fun v => by
      have h₁ : a.1 v / m = b.1 v / m := DFunLike.congr_fun (congrArg Subtype.val (congrArg Prod.fst e)) v
      have h₂ : a.1 v % m = b.1 v % m := congrArg Fin.val (congrFun (congrArg Prod.snd e) v)
      rw [← Nat.div_add_mod (a.1 v) m, h₁, h₂, Nat.div_add_mod])
  simpa using this
end Ta
end HeightLimitLattices
