import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
section
open Matrix
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace PrincipalSeriesHeckeU
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp)
variable {k : Type} [NormedField k] {ι : Type} [Fintype ι]

abbrev Rt (k : Type) [NormedField k] : Rp (G2 k) where
  Y := G2 k → ℂ
  π := { toFun := fun h => { toFun := rt h, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
         map_one' := LinearMap.ext fun f => funext fun g => by show f (g * 1) = f g; rw [mul_one]
         map_mul' := fun g h => LinearMap.ext fun f => funext fun x => by
           show f (x * (g * h)) = f (x * g * h); rw [mul_assoc] }

theorem rightRegular_apply₃ (h : G2 k) (f : G2 k → ℂ) : (Rt k).π h f = rt h f := rfl

abbrev AtkinOperatorOnFunctions (ϖ : kˣ) (b : ι → k) : Module.End ℂ (G2 k → ℂ) := AtkinOperator (Rt k) ϖ b

theorem Uf_apply_eq_sum (ϖ : kˣ) (b : ι → k) (f : G2 k → ℂ) (g : G2 k) :
    AtkinOperatorOnFunctions ϖ b f g = ∑ i, f (g * (n (b i) * diag ϖ 1)) := by
  have := atkinOperator_apply (Rt k) ϖ b f
  rw [show AtkinOperatorOnFunctions ϖ b f = AtkinOperator (Rt k) ϖ b f from rfl, this]
  simp only [Finset.sum_apply]
  rfl

def wm : G2 k := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩
def nl (t : k) : G2 k := ⟨!![1, 0; t, 1], !![1, 0; -t, 1], by simp [one_fin_two], by simp [one_fin_two]⟩

theorem cont_n : Continuous (n : k → G2 k) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [n] <;> fun_prop
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [n, Units.inv_mk] <;> fun_prop

theorem continuous_lower_unipotent : Continuous (nl : k → G2 k) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [nl] <;> fun_prop
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [nl, Units.inv_mk] <;> fun_prop

theorem lowerUnipotent_zero₅ : nl (0 : k) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nl]

theorem ball_of_open {S : Set (G2 k)} (hS : IsOpen S) (h1 : (1 : G2 k) ∈ S) {c : k → G2 k} (hc : Continuous c)
    (h0 : c 0 = 1) : ∃ ε : ℝ, 0 < ε ∧ ∀ t : k, ‖t‖ < ε → c t ∈ S := by
  have := (hS.preimage hc).mem_nhds (show (0 : k) ∈ c ⁻¹' S by simpa [h0] using h1)
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 this
  exact ⟨ε, hε, fun t ht => h (by simpa using ht)⟩

def Law (χ₁ χ₂ : kˣ →* ℂˣ) (f : G2 k → ℂ) : Prop := ∀ (x : k) a d g,
  f (n x * diag a d * g) = χ₁ a * χ₂ d * (√(‖(a : k)‖ / ‖(d : k)‖) : ℝ) * f g

def IsUnipotentSmooth₂ (f : G2 k → ℂ) : Prop := ∃ ε : ℝ, 0 < ε ∧ ∀ t : k, ‖t‖ < ε → rt (n t) f = f ∧ rt (nl t) f = f

variable {χ₁ χ₂ : kˣ →* ℂˣ}

theorem transformation_law_of_mem_principalSeries {f : G2 k → ℂ} (hf : f ∈ PS χ₁ χ₂) : Law χ₁ χ₂ f := by
  induction hf using Submodule.span_induction with
  | mem f h => exact h.2
  | zero => intro x a d g; simp
  | add f f' _ _ h h' => intro x a d g; simp only [Pi.add_apply, h x a d g, h' x a d g]; ring
  | smul c f _ h => intro x a d g; simp only [Pi.smul_apply, smul_eq_mul, h x a d g]; ring

theorem smooth_of_mem_principalSeries {f : G2 k → ℂ} (hf : f ∈ PS χ₁ χ₂) : IsUnipotentSmooth₂ f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    have h1 : (1 : G2 k) ∈ {h | rt h f = f} := by ext g; simp [rt]
    obtain ⟨ε₁, h₁, a₁⟩ := ball_of_open h.1 h1 cont_n n_zero
    obtain ⟨ε₂, h₂, a₂⟩ := ball_of_open h.1 h1 continuous_lower_unipotent lowerUnipotent_zero₅
    exact ⟨min ε₁ ε₂, lt_min h₁ h₂, fun t ht => ⟨a₁ t (ht.trans_le (min_le_left _ _)), a₂ t (ht.trans_le (min_le_right _ _))⟩⟩
  | zero => exact ⟨1, one_pos, fun t _ => ⟨rfl, rfl⟩⟩
  | add f f' _ _ h h' =>
    obtain ⟨ε₁, h₁, a₁⟩ := h
    obtain ⟨ε₂, h₂, a₂⟩ := h'
    refine ⟨min ε₁ ε₂, lt_min h₁ h₂, fun t ht => ?_⟩
    have e₁ := a₁ t (ht.trans_le (min_le_left _ _))
    have e₂ := a₂ t (ht.trans_le (min_le_right _ _))
    have c₁ : ∀ g, f (g * n t) = f g := congrFun e₁.1
    have c₂ : ∀ g, f' (g * n t) = f' g := congrFun e₂.1
    have c₃ : ∀ g, f (g * nl t) = f g := congrFun e₁.2
    have c₄ : ∀ g, f' (g * nl t) = f' g := congrFun e₂.2
    exact ⟨by ext g; simp [rt, c₁, c₂], by ext g; simp [rt, c₃, c₄]⟩
  | smul c f _ h =>
    obtain ⟨ε, hε, a⟩ := h
    refine ⟨ε, hε, fun t ht => ?_⟩
    have e := a t ht
    have c₁ : ∀ g, f (g * n t) = f g := congrFun e.1
    have c₂ : ∀ g, f (g * nl t) = f g := congrFun e.2
    exact ⟨by ext g; simp [rt, c₁], by ext g; simp [rt, c₂]⟩

variable {ϖ : kˣ} {b : ι → k} {f : G2 k → ℂ}

theorem law_U (hf : Law χ₁ χ₂ f) : Law χ₁ χ₂ (AtkinOperatorOnFunctions ϖ b f) := by
  intro x a d g
  simp only [Uf_apply_eq_sum, mul_assoc (n x * diag a d), hf x a d, Finset.mul_sum]

theorem sq_a (hq : ‖(ϖ : k)‖ = (Fintype.card ι : ℝ)⁻¹) (hc : (Fintype.card ι : ℝ) ≠ 0) :
    (Fintype.card ι : ℝ) * √‖(ϖ : k)‖ = √(Fintype.card ι) := by
  have h0 : (0 : ℝ) ≤ Fintype.card ι := by positivity
  rw [hq, Real.sqrt_inv]
  nth_rewrite 1 [← Real.mul_self_sqrt h0]
  have : √(Fintype.card ι : ℝ) ≠ 0 := by
    intro h; rw [Real.sqrt_eq_zero h0] at h; exact hc h
  field_simp

theorem sq_b (hq : ‖(ϖ : k)‖ = (Fintype.card ι : ℝ)⁻¹) : √(1 / ‖(ϖ : k)‖) = √(Fintype.card ι) := by
  rw [hq]; simp

theorem U_one (hf : Law χ₁ χ₂ f) (hq : ‖(ϖ : k)‖ = (Fintype.card ι : ℝ)⁻¹) (hc : (Fintype.card ι : ℝ) ≠ 0) :
    AtkinOperatorOnFunctions ϖ b f 1 = (√(Fintype.card ι) : ℝ) * χ₁ ϖ * f 1 := by
  have h : ∀ i, f (1 * (n (b i) * diag ϖ 1)) = χ₁ ϖ * (√‖(ϖ : k)‖ : ℝ) * f 1 := fun i => by
    have := hf (b i) ϖ 1 1
    simpa using this
  simp only [Uf_apply_eq_sum, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← sq_a hq hc]
  push_cast
  ring

theorem w_step (ϖ : kˣ) (x c : k) : wm * n x * (n c * diag ϖ 1) = n 0 * diag 1 ϖ * (wm * n ((x + c) / ϖ)) := by
  have := ϖ.ne_zero
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n, diag, wm, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem U_w (hf : Law χ₁ χ₂ f) (hq : ‖(ϖ : k)‖ = (Fintype.card ι : ℝ)⁻¹) (x : k) :
    AtkinOperatorOnFunctions ϖ b f (wm * n x) = (√(Fintype.card ι) : ℝ) * χ₂ ϖ * ∑ i, f (wm * n ((x + b i) / ϖ)) := by
  simp only [Uf_apply_eq_sum, w_step, hf 0 1 ϖ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ‖((1 : kˣ) : k)‖ = 1 by simp, sq_b hq]
  simp only [map_one, Units.val_one, one_mul]
  ring

theorem weyl_mul_unipotent_eq_bruhat {x : k} (hx : x ≠ 0) : wm * n x =
    n x⁻¹ * diag (-(Units.mk0 x hx)⁻¹) (Units.mk0 x hx) * nl x⁻¹ := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n, diag, wm, nl, Matrix.mul_apply, Fin.sum_univ_two, hx]

theorem supp (hf : Law χ₁ χ₂ f) (hs : IsUnipotentSmooth₂ f) (h1 : f 1 = 0) : ∃ R : ℝ, 0 < R ∧ ∀ x : k, R < ‖x‖ → f (wm * n x) = 0 := by
  obtain ⟨ε, hε, h⟩ := hs
  refine ⟨ε⁻¹, by positivity, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hx
    exact absurd hx (not_lt.2 (by positivity))
  have ht : ‖x⁻¹‖ < ε := by
    rw [norm_inv]
    exact inv_lt_of_inv_lt₀ hε hx
  have h2 : f (nl x⁻¹) = 0 := by
    have := congrFun (h _ ht).2 1
    simpa [rt, h1] using this
  rw [weyl_mul_unipotent_eq_bruhat hx0, hf, h2, mul_zero]

theorem bruhat (g : G2 k) : (∃ (x : k) (a d : kˣ), g = n x * diag a d * 1) ∨
    ∃ (x : k) (a d : kˣ) (y : k), g = n x * diag a d * (wm * n y) := by
  have hdet : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  obtain ⟨p, c, r, s, hg⟩ : ∃ p c r s, g.val = !![p, c; r, s] := ⟨_, _, _, _, Matrix.eta_fin_two _⟩
  rw [hg, Matrix.det_fin_two_of] at hdet
  by_cases hr : r = 0
  · left
    subst hr
    rw [mul_zero, sub_zero] at hdet
    have hp := left_ne_zero_of_mul hdet
    have hs := right_ne_zero_of_mul hdet
    refine ⟨c / s, Units.mk0 p hp, Units.mk0 s hs, ?_⟩
    apply Units.ext
    rw [hg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [n, diag, Matrix.mul_apply, Fin.sum_univ_two, hs]
  · right
    have hu : c - p * s / r ≠ 0 := by
      intro h
      apply hdet
      field_simp at h
      linear_combination -h
    refine ⟨p / r, Units.mk0 _ hu, Units.mk0 r hr, s / r, ?_⟩
    apply Units.ext
    rw [hg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [n, diag, wm, Matrix.mul_apply, Fin.sum_univ_two, hr] <;> field_simp <;> ring
end PrincipalSeriesHeckeU
end GT
end
end
section
open Matrix
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace PrincipalSeriesHeckeU
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp)
variable {k : Type} [NormedField k] {ι : Type} [Fintype ι]
variable {χ₁ χ₂ : kˣ →* ℂˣ} {ϖ : kˣ} {b : ι → k} {f : G2 k → ℂ}

def Z (R : ℝ) (f : G2 k → ℂ) : Prop := ∀ x : k, R < ‖x‖ → f (wm * n x) = 0

theorem le_norm_add (hu : IsUltrametricField k) {x c : k} (hc : ‖c‖ ≤ 1) (hx : 1 < ‖x‖) : ‖x‖ ≤ ‖x + c‖ := by
  have h := hu (x + c) (-c)
  rw [add_neg_cancel_right, norm_neg] at h
  rcases le_max_iff.1 h with h | h
  · exact h
  · linarith

theorem Z_U (hu : IsUltrametricField k) (hb : Reps b) (hϖ : Unif ϖ) (hf : Law χ₁ χ₂ f)
    (hq : ‖(ϖ : k)‖ = (Fintype.card ι : ℝ)⁻¹) {R : ℝ} (hZ : Z R f) : Z (max 1 (R * ‖(ϖ : k)‖)) (AtkinOperatorOnFunctions ϖ b f) := by
  intro x hx
  have h0 : 0 < ‖(ϖ : k)‖ := norm_pos_iff.2 ϖ.ne_zero
  have h1 := (le_max_left _ _).trans_lt hx
  have h2 := (le_max_right _ _).trans_lt hx
  rw [U_w hf hq, Finset.sum_eq_zero, mul_zero]
  intro i _
  apply hZ
  rw [norm_div, lt_div_iff₀ h0]
  exact h2.trans_le (le_norm_add hu (hb.1 i) h1)

theorem law_pow (hf : Law χ₁ χ₂ f) (m : ℕ) : Law χ₁ χ₂ ((AtkinOperatorOnFunctions ϖ b ^ m) f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact law_U ih

theorem Z_pow (hu : IsUltrametricField k) (hb : Reps b) (hϖ : Unif ϖ) (hq : ‖(ϖ : k)‖ = (Fintype.card ι : ℝ)⁻¹) (m : ℕ) :
    ∀ (f : G2 k → ℂ) (R : ℝ), Law χ₁ χ₂ f → Z R f → R * ‖(ϖ : k)‖ ^ m ≤ 1 → Z 1 ((AtkinOperatorOnFunctions ϖ b ^ m) f) := by
  induction m with
  | zero =>
    intro f R _ hZ hR x hx
    simpa using hZ x (by simp at hR; linarith)
  | succ m ih =>
    intro f R hf hZ hR
    rw [pow_succ, Module.End.mul_apply]
    refine ih _ _ (law_U hf) (Z_U hu hb hϖ hf hq hZ) ?_
    have hp : ‖(ϖ : k)‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hϖ.1.le
    rw [max_mul_of_nonneg _ _ (by positivity)]
    exact max_le (by simpa using hp) (by rw [mul_assoc, ← pow_succ']; exact hR)

theorem one_pow (hf : Law χ₁ χ₂ f) (hq : ‖(ϖ : k)‖ = (Fintype.card ι : ℝ)⁻¹) (hc : (Fintype.card ι : ℝ) ≠ 0)
    (h1 : f 1 = 0) (m : ℕ) : (AtkinOperatorOnFunctions ϖ b ^ m) f 1 = 0 := by
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, U_one (law_pow hf m) hq hc, ih, mul_zero]

theorem final (hu : IsUltrametricField k) (hb : Reps b) (hϖ : Unif ϖ) (hq : ‖(ϖ : k)‖ = (Fintype.card ι : ℝ)⁻¹)
    (hc : (Fintype.card ι : ℝ) ≠ 0) {F : G2 k → ℂ} (hf : Law χ₁ χ₂ F) (hn : NFix (Rt k) F) (h1 : F 1 = 0)
    (hZ : Z 1 F) : AtkinOperatorOnFunctions ϖ b F = (((√(Fintype.card ι) : ℝ) : ℂ) * χ₂ ϖ) • F := by
  have h0 : 0 < ‖(ϖ : k)‖ := norm_pos_iff.2 ϖ.ne_zero
  have fix : ∀ t : k, ‖t‖ ≤ 1 → F (wm * n t) = F wm := fun t ht => congrFun (hn t ht) wm
  have hw : ∀ y : k, AtkinOperatorOnFunctions ϖ b F (wm * n y) = (((√(Fintype.card ι) : ℝ) : ℂ) * χ₂ ϖ) * F (wm * n y) := by
    intro y
    by_cases hy : ‖y‖ ≤ 1
    · obtain ⟨i₀, hi₀, hun⟩ := hb.2 (-y) (by simpa using hy)
      have e : ∀ i, ‖-y - b i‖ = ‖y + b i‖ := fun i => by
        rw [← norm_neg]; congr 1; ring
      have hs : ‖y + b i₀‖ < 1 := by rw [← e]; exact hi₀
      rw [U_w hf hq, Finset.sum_eq_single i₀, fix _ (norm_div_le hϖ hs), fix _ hy]
      · intro i _ hi
        apply hZ
        have h2 : 1 ≤ ‖y + b i‖ := by
          by_contra h
          exact hi (hun i (by show ‖-y - b i‖ < 1; rw [e]; exact not_le.1 h))
        rw [norm_div, lt_div_iff₀ h0, one_mul]
        exact hϖ.1.trans_le h2
      · simp
    · have hy' := not_le.1 hy
      rw [Z_U hu hb hϖ hf hq hZ y (max_lt hy' (by rw [one_mul]; exact hϖ.1.trans hy')), hZ y hy', mul_zero]
  ext g
  rcases bruhat g with ⟨x, a, d, rfl⟩ | ⟨x, a, d, y, rfl⟩
  · rw [law_U hf, Pi.smul_apply, hf, U_one hf hq hc, h1]
    simp
  · rw [law_U hf, Pi.smul_apply, hf, hw, smul_eq_mul]
    ring

theorem lem2 (hu : IsUltrametricField k) (hb : Reps b) (hϖ : Unif ϖ) (hq : ‖(ϖ : k)‖ = (Fintype.card ι : ℝ)⁻¹)
    (hc : (Fintype.card ι : ℝ) ≠ 0) (hf : Law χ₁ χ₂ f) (hs : IsUnipotentSmooth₂ f) (hn : NFix (Rt k) f) (h1 : f 1 = 0) :
    ∃ m : ℕ, AtkinOperatorOnFunctions ϖ b ((AtkinOperatorOnFunctions ϖ b ^ m) f) = (((√(Fintype.card ι) : ℝ) : ℂ) * χ₂ ϖ) • (AtkinOperatorOnFunctions ϖ b ^ m) f := by
  obtain ⟨R, hR, hZ⟩ := supp hf hs h1
  obtain ⟨m, hm⟩ := pow_small hϖ (inv_pos.2 hR)
  refine ⟨m, final hu hb hϖ hq hc (law_pow hf m) (nfix_Ul_pow_of_nfix hu hb hϖ hn m) (one_pow hf hq hc h1 m) ?_⟩
  refine Z_pow hu hb hϖ hq m f R hf hZ ?_
  have := (hm m le_rfl).le
  calc R * ‖(ϖ : k)‖ ^ m ≤ R * R⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hR.ne'

theorem principalSeries_heckeU_eigenvalue_cases (hu : IsUltrametricField k) {ρ : Rp (G2 k)} (hb : Reps b) (hϖ : Unif ϖ) (hq : ‖(ϖ : k)‖ = (Fintype.card ι : ℝ)⁻¹)
    {A : Submodule ℂ (G2 k → ℂ)} (hA : A ≤ PS χ₁ χ₂) (hinv : SymplecticTransfer.IsRightInvariantSpace A) {T : (G2 k → ℂ) →ₗ[ℂ] ρ.Y}
    (hT : A.map T = ⊤) (hTi : ∀ g, ∀ f ∈ A, T (rt g f) = ρ.π g (T f)) {a : ℂ} (hE : UEig ρ ϖ b a) :
    a = 0 ∨ a = √(Fintype.card ι) * χ₁ ϖ ∨ a = √(Fintype.card ι) * χ₂ ϖ := by
  obtain ⟨y, hy0, hy, hay⟩ := hE
  rw [UOp_eq_Ul] at hay
  have hne := nonempty_of_reps hb
  have hc0 : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hc0
  have hcC : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hc0
  obtain ⟨f₀, hf₀, hTf₀⟩ : y ∈ A.map T := hT ▸ Submodule.mem_top
  have hUA : ∀ f ∈ A, AtkinOperatorOnFunctions ϖ b f ∈ A ∧ T (AtkinOperatorOnFunctions ϖ b f) = AtkinOperator ρ ϖ b (T f) := by
    intro f hf
    have e : AtkinOperatorOnFunctions ϖ b f = ∑ i, rt (n (b i) * diag ϖ 1) f := atkinOperator_apply (Rt k) ϖ b f
    rw [e, atkinOperator_apply, map_sum]
    exact ⟨A.sum_mem fun i _ => hinv _ _ hf, Finset.sum_congr rfl fun i _ => hTi _ _ hf⟩
  have hUpA : ∀ (m : ℕ), ∀ f ∈ A, (AtkinOperatorOnFunctions ϖ b ^ m) f ∈ A ∧ T ((AtkinOperatorOnFunctions ϖ b ^ m) f) = (AtkinOperator ρ ϖ b ^ m) (T f) := by
    intro m
    induction m with
    | zero => intro f hf; simpa using hf
    | succ m ih =>
      intro f hf
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, (hUA _ (ih f hf).1).2, (ih f hf).2]
      exact ⟨(hUA _ (ih f hf).1).1, rfl⟩
  obtain ⟨ε, hε, hsm⟩ := smooth_of_mem_principalSeries (hA hf₀)
  obtain ⟨N, hN⟩ := pow_small hϖ hε
  have hf₁ := hinv (((diag ϖ 1)⁻¹) ^ N) f₀ hf₀
  have hn₁ : NFix (Rt k) (rt (((diag ϖ 1)⁻¹) ^ N) f₀) :=
    nfix_diag_inv_pow_of_fixed_ball (ρ := Rt k) hϖ fun t ht => (hsm t (ht.trans_lt (hN N le_rfl))).1
  set f₂ := (AtkinOperatorOnFunctions ϖ b ^ N) (rt (((diag ϖ 1)⁻¹) ^ N) f₀) with hf₂d
  have hf₂ : f₂ ∈ A := (hUpA N _ hf₁).1
  have hTf₂ : T f₂ = ((Fintype.card ι : ℂ) ^ N) • y := by
    rw [hf₂d, (hUpA N _ hf₁).2, hTi _ _ hf₀, hTf₀]
    exact U_pow_e hb hϖ hy N
  have hn₂ : NFix (Rt k) f₂ := nfix_Ul_pow_of_nfix hu hb hϖ hn₁ N
  have hn₂' : NFix (Rt k) (AtkinOperatorOnFunctions ϖ b f₂) := nfix_Ul_of_nfix hu hb hϖ hn₂
  set α₁ : ℂ := ((√(Fintype.card ι) : ℝ) : ℂ) * χ₁ ϖ with hα₁
  set α₂ : ℂ := ((√(Fintype.card ι) : ℝ) : ℂ) * χ₂ ϖ with hα₂
  set f₃ : G2 k → ℂ := AtkinOperatorOnFunctions ϖ b f₂ - α₁ • f₂ with hf₃d
  have hf₃ : f₃ ∈ A := A.sub_mem (hUA _ hf₂).1 (A.smul_mem _ hf₂)
  have hTf₃ : T f₃ = ((a - α₁) * (Fintype.card ι : ℂ) ^ N) • y := by
    rw [hf₃d, map_sub, map_smul, (hUA _ hf₂).2, hTf₂, map_smul, hay, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  have hn₃ : NFix (Rt k) f₃ := by
    intro x hx
    rw [hf₃d, map_sub, map_smul, hn₂ x hx, hn₂' x hx]
  have h13 : f₃ 1 = 0 := by
    simp only [hf₃d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [U_one (transformation_law_of_mem_principalSeries (hA hf₂)) hq hc, sub_self]
  obtain ⟨m, hm⟩ := lem2 hu hb hϖ hq hc (transformation_law_of_mem_principalSeries (hA hf₃)) (smooth_of_mem_principalSeries (hA hf₃)) hn₃ h13
  have h0 := congrArg T hm
  rw [(hUA _ (hUpA m _ hf₃).1).2, map_smul, (hUpA m _ hf₃).2, hTf₃, map_smul, map_smul, U_pow_eig hay, map_smul, hay,
    smul_smul, smul_smul, smul_smul, smul_smul] at h0
  have h1 := sub_eq_zero.2 h0
  rw [← sub_smul] at h1
  have h2 := (smul_eq_zero.1 h1).resolve_right hy0
  have h3 : ((a - α₁) * (Fintype.card ι : ℂ) ^ N) * a ^ m * (a - α₂) = 0 := by
    rw [← h2]; ring
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  rcases mul_eq_zero.1 h3 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact absurd h (pow_ne_zero _ hcC)
    · exact absurd h (pow_ne_zero _ ha)
  · exact Or.inr (sub_eq_zero.1 h)
end PrincipalSeriesHeckeU
end GT
end
end
section
open Matrix
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace TemperedRankTwoDichotomy
open PrincipalSeriesHeckeU
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp)
variable {k : Type} [NormedField k] {ι : Type} [Fintype ι]
variable {χ₁ χ₂ : kˣ →* ℂˣ} {ϖ : kˣ} {b : ι → k} {f : G2 k → ℂ}

theorem e_eq (ϖ : kˣ) : (diag ϖ 1)⁻¹ = n 0 * diag ϖ⁻¹ (1 : kˣ) * 1 := by
  rw [n_zero, one_mul, mul_one, inv_eq_iff_mul_eq_one]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, Matrix.mul_apply, Fin.sum_univ_two]

theorem ne_e (hf : Law χ₁ χ₂ f) (h : f 1 ≠ 0) (N : ℕ) : f (((diag ϖ 1)⁻¹) ^ N) ≠ 0 := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    have e : ((diag ϖ 1)⁻¹) ^ (N + 1) = n 0 * diag ϖ⁻¹ (1 : kˣ) * ((diag ϖ 1)⁻¹) ^ N := by
      rw [pow_succ', e_eq, mul_one]
    rw [e, hf]
    have h0 : ‖((ϖ⁻¹ : kˣ) : k)‖ ≠ 0 := norm_ne_zero_iff.2 (ϖ⁻¹).ne_zero
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) ?_) ih
    have : 0 < √(‖((ϖ⁻¹ : kˣ) : k)‖ / ‖((1 : kˣ) : k)‖) := Real.sqrt_pos.2 (by simp [h0.symm.lt_of_le (norm_nonneg _)] )
    exact_mod_cast this.ne'

theorem one_pow' (hf : Law χ₁ χ₂ f) (hq : ‖(ϖ : k)‖ = (Fintype.card ι : ℝ)⁻¹) (hc : (Fintype.card ι : ℝ) ≠ 0) (m : ℕ) :
    (AtkinOperatorOnFunctions ϖ b ^ m) f 1 = (((√(Fintype.card ι) : ℝ) : ℂ) * χ₁ ϖ) ^ m * f 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, U_one (law_pow hf m) hq hc, ih, pow_succ']
    ring

theorem eig_gen (hu : IsUltrametricField k) (hb : Reps b) (hϖ : Unif ϖ) (hq : ‖(ϖ : k)‖ = (Fintype.card ι : ℝ)⁻¹)
    {ρ : Rp (G2 k)} {T : ρ.Y →ₗ[ℂ] (G2 k → ℂ)} (hi : Function.Injective T) (hm : ∀ y, T y ∈ PS χ₁ χ₂)
    (he : ∀ g y, T (ρ.π g y) = rt g (T y)) {y₀ : ρ.Y} (h0 : y₀ ≠ 0) (hne : χ₁ ϖ ≠ χ₂ ϖ) :
    UEig ρ ϖ b (√(Fintype.card ι) * χ₁ ϖ) := by
  have hne' := nonempty_of_reps hb
  have hc0 : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hc0
  have hs : ((√(Fintype.card ι) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) hc.symm)
    exact_mod_cast this.ne'
  set α₁ : ℂ := ((√(Fintype.card ι) : ℝ) : ℂ) * χ₁ ϖ with hα₁
  set α₂ : ℂ := ((√(Fintype.card ι) : ℝ) : ℂ) * χ₂ ϖ with hα₂
  have a0 : α₁ ≠ 0 := mul_ne_zero hs (Units.ne_zero _)
  have a12 : α₁ - α₂ ≠ 0 := fun h => hne (Units.ext (mul_left_cancel₀ hs (sub_eq_zero.1 h)))
  have hU : ∀ y, T (AtkinOperator ρ ϖ b y) = AtkinOperatorOnFunctions ϖ b (T y) := fun y => by
    have e : AtkinOperatorOnFunctions ϖ b (T y) = ∑ i, rt (n (b i) * diag ϖ 1) (T y) := atkinOperator_apply (Rt k) ϖ b (T y)
    rw [e, atkinOperator_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => he _ _
  have hUp : ∀ (m : ℕ) y, T ((AtkinOperator ρ ϖ b ^ m) y) = (AtkinOperatorOnFunctions ϖ b ^ m) (T y) := fun m => by
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hU, ih]
  have hT0 : T y₀ ≠ 0 := fun h => h0 (hi (by simpa using h))
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hT0
  set y₁ := ρ.π g y₀ with hy₁
  have h1 : T y₁ 1 ≠ 0 := by
    rw [hy₁, he]
    simpa [rt] using hg
  obtain ⟨ε, hε, hsm⟩ := smooth_of_mem_principalSeries (hm y₁)
  obtain ⟨N, hN⟩ := pow_small hϖ hε
  set y₂ := ρ.π (((diag ϖ 1)⁻¹) ^ N) y₁ with hy₂
  have n₂ : NFix ρ y₂ := nfix_diag_inv_pow_of_fixed_ball hϖ fun t ht => hi (by rw [he]; exact (hsm t (ht.trans_lt (hN N le_rfl))).1)
  have h2 : T y₂ 1 ≠ 0 := by
    rw [hy₂, he]
    simpa [rt] using ne_e (ϖ := ϖ) (transformation_law_of_mem_principalSeries (hm y₁)) h1 N
  have nsub : ∀ (c : ℂ), NFix ρ (AtkinOperator ρ ϖ b y₂ - c • y₂) := fun c x hx => by
    rw [map_sub, map_smul, n₂ x hx, nfix_Ul_of_nfix hu hb hϖ n₂ x hx]
  have law₂ := transformation_law_of_mem_principalSeries (hm y₂)
  set y₃ := AtkinOperator ρ ϖ b y₂ - α₁ • y₂ with hy₃
  have v₃ : T y₃ 1 = 0 := by
    rw [hy₃, map_sub, map_smul, hU]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [U_one law₂ hq hc, sub_self]
  have f₃ : NFix (Rt k) (T y₃) := fun x hx => by
    rw [rightRegular_apply₃, ← he, nsub α₁ x hx]
  obtain ⟨m, hm'⟩ := lem2 hu hb hϖ hq hc (transformation_law_of_mem_principalSeries (hm y₃)) (smooth_of_mem_principalSeries (hm y₃)) f₃ v₃
  have hk : AtkinOperator ρ ϖ b ((AtkinOperator ρ ϖ b ^ m) y₃) = α₂ • (AtkinOperator ρ ϖ b ^ m) y₃ := hi (by
    rw [hU, hUp, map_smul, hUp]; exact hm')
  set z := (AtkinOperator ρ ϖ b ^ m) (AtkinOperator ρ ϖ b y₂ - α₂ • y₂) with hz
  have hz1 : T z 1 ≠ 0 := by
    rw [hz, hUp, one_pow' (transformation_law_of_mem_principalSeries (hm _)) hq hc, map_sub, map_smul, hU]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [U_one law₂ hq hc, ← sub_mul]
    exact mul_ne_zero (pow_ne_zero _ a0) (mul_ne_zero a12 h2)
  refine ⟨z, fun h => hz1 (by simp [h]), nfix_Ul_pow_of_nfix hu hb hϖ (nsub α₂) m, ?_⟩
  rw [UOp_eq_Ul]
  have c : ∀ w, AtkinOperator ρ ϖ b ((AtkinOperator ρ ϖ b ^ m) w) = (AtkinOperator ρ ϖ b ^ m) (AtkinOperator ρ ϖ b w) := fun w => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ]
  simp only [hy₃, hz, map_sub, map_smul, c] at hk ⊢
  linear_combination (norm := module) hk
end TemperedRankTwoDichotomy
end GT
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace PrincipalSeriesHeckeU
theorem UM_completion_of_locF (hL : LocF) (K : Type) [Field K] [NumberField K] (v : Pl K) : IsUltrametricField (Fv K v) := by
  have hO := fun x => ((hL K v).2.2.1 x).1
  have key : ∀ x y : Fv K v, ‖x‖ ≤ ‖y‖ → ‖x + y‖ ≤ ‖y‖ := by
    intro x y h
    by_cases hy : y = 0
    · subst hy
      rw [norm_zero] at h
      rw [norm_le_zero_iff.1 h]
      simp
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h1 : ‖x / y‖ ≤ 1 := by rw [norm_div]; exact (div_le_one hy').2 h
    have h2 : ‖x / y + 1‖ ≤ 1 := (hO _).2 (add_mem ((hO _).1 h1) ((hO _).1 (by simp)))
    have h3 : x + y = (x / y + 1) * y := by field_simp
    rw [h3, norm_mul]
    exact mul_le_of_le_one_left hy'.le h2
  intro x y
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact (key x y h).trans (le_max_right _ _)
  · rw [add_comm]; exact (key y x h).trans (le_max_left _ _)

theorem q_loc (hL : LocF) {K : Type} [Field K] [NumberField K] {v : Pl K} {ι : Type} [Fintype ι]
    {b : ι → Fv K v} {ϖ : (Fv K v)ˣ} (hb : Reps b) (hϖ : Unif ϖ) : ‖(ϖ : Fv K v)‖ = (Fintype.card ι : ℝ)⁻¹ := by
  rw [((hL K v).2.1 ϖ).1.1 hϖ, (hL K v).1 ι b hb]
  rfl

theorem rad_n {k : Type} [NormedField k] {u : G2 k}
    (hu : u ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin 2 => if a ≤ 0 then (1 : ℤ) else 0) k) : ∃ x : k, u = n x := by
  induction hu using Subgroup.closure_induction with
  | mem g h =>
    refine ⟨g.val 0 1, Units.ext ?_⟩
    have h₁ := h 0 0 (by simp)
    have h₂ := h 1 1 (by simp)
    have h₃ := h 1 0 (by simp)
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all [n]
  | one => exact ⟨0, n_zero.symm⟩
  | mul g h _ _ h₁ h₂ =>
    obtain ⟨x, rfl⟩ := h₁
    obtain ⟨y, rfl⟩ := h₂
    exact ⟨x + y, n_add x y⟩
  | inv g _ h =>
    obtain ⟨x, rfl⟩ := h
    exact ⟨-x, inv_eq_of_mul_eq_one_right (by rw [n_add, add_neg_cancel, n_zero])⟩
end PrincipalSeriesHeckeU
open PrincipalSeriesHeckeU

theorem auxiliary_property : PrincipalSeriesAtkinOperator := by
  intro hL K _ _ v ρ χ₁ χ₂ ι _ b ϖ a _ ⟨A, hA, hinv, T, hT, hTi⟩ hb hϖ hE
  exact principalSeries_heckeU_eigenvalue_cases (UM_completion_of_locF hL K v) hb hϖ (q_loc hL hb hϖ) hA hinv hT hTi hE

def SupercuspidalHeckeUSmooth : Prop := LocF → ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (ρ : Rp (GLv (Fin 2) v)) (ι : Type) [Fintype ι]
  (b : ι → Fv K v) ϖ a, SymplecticTransfer.Smooth ρ.π → SCusp ρ → Reps b → Unif ϖ → UEig ρ ϖ b a → a = 0

theorem supercuspidalHeckeUSmooth_holds : SupercuspidalHeckeUSmooth := by
  intro hL K _ _ v ρ ι _ b ϖ a hsm hs hb hϖ hE
  refine supercuspidal_heckeU_eigenvalue_eq_zero (UM_completion_of_locF hL K v) hb hϖ (fun ξ => ?_) (fun y => ?_) hE
  · obtain ⟨ε, hε, h⟩ := ball_of_open (hsm ξ) (show (1 : G2 (Fv K v)) ∈ {h | ρ.π h ξ = ξ} by simp) cont_n n_zero
    exact ⟨ε, hε, h⟩
  · refine Submodule.span_mono ?_ (hs 0 ⟨1, by decide⟩ y)
    rintro x ⟨u, hu, y', rfl⟩
    obtain ⟨t, rfl⟩ := rad_n hu
    exact ⟨t, y', rfl⟩
end GT
end
end
