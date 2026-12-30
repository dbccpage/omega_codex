import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Weighted
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.AlmostDirectSums
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part04

open Filter Matrix Fintype Topology
open scoped NNReal
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open FiniteVariables Finset Function
open PeriodBoundConeSystems
variable {A : Arith} {w : ℕ} (𝒮 : PrimeJetSystems A w) {σ Γ : Type} [Fintype σ]
section
variable (q : Nat.Primes) (t : ℝ)
def zc (a : JetWeights₂ σ q.1 w) (E : σ → NameSampleSpace → ZMod (q.1 ^ w)) : (A.res q).M.F := if h : 7 ≤ q.1 ∧ JointlyUniform E then sc t • (𝒮 q h.1).1.comb E a else 0
def zk (a : JetWeights₂ σ q.1 w) (V : σ → NameSampleSpace → ℤ) : (A.res q).M.F := if h : ∃ E : σ → NameSampleSpace → ZMod (q.1 ^ w), Hat t E V then zc 𝒮 q t a h.choose else 0
variable {𝒮 q t} {E E' : σ → NameSampleSpace → ZMod (q.1 ^ w)} {V : σ → NameSampleSpace → ℤ} {a a' : JetWeights₂ σ q.1 w} {ϱ : ℝ≥0} {Z : NameSampleSpace → Γ} {y y' : (A.res q).M.F}
theorem scaledJetSum_eq_smul_comb (h : 7 ≤ q.1) (u : JointlyUniform E) : zc 𝒮 q t a E = sc t • (𝒮 q h).1.comb E a := dif_pos ⟨h, u⟩
theorem scaledJetSum_eq_comb (h : 7 ≤ q.1) (u : JointlyUniform E) : zc 𝒮 q t a E = (𝒮 q h).1.comb E (sc t • a) := (scaledJetSum_eq_smul_comb h u).trans ((𝒮 q h).1.comb_smul E _ a u).symm
theorem windowJetSum_eq_scaledJetSum (u : JointlyUniform E) (x T d) : zs 𝒮 q t x T d E = zc 𝒮 q t (cf q.1 w x T d) E := by
  by_cases h : 7 ≤ q.1
  · exact (dif_pos h).trans (scaledJetSum_eq_smul_comb h u).symm
  · rw [zs, zc, dif_neg h, dif_neg fun k : _ ∧ _ => h k.1]
theorem jetSum_eq_of_coefficients (x T d) : S.zm 𝒮 q t x T d V = zk 𝒮 q t (cf q.1 w x T d) V := by
  by_cases h : ∃ E : σ → NameSampleSpace → ZMod (q.1 ^ w), Hat t E V
  · rw [S.zm, zk, dif_pos h, dif_pos h, windowJetSum_eq_scaledJetSum h.choose_spec.1]
  · rw [S.zm, zk, dif_neg h, dif_neg h]
theorem singleJetSum_eq_integerJetSum (x T n) (V : NameSampleSpace → ℤ) : zh 𝒮 q t x T n V = zk 𝒮 q t (cf q.1 w x T fun _ : Unit => n) fun _ => V := jetSum_eq_of_coefficients x T _
theorem scaledJetSum_add : zc 𝒮 q t (a + a') E = zc 𝒮 q t a E ⊞₂ zc 𝒮 q t a' E := by
  by_cases h : 7 ≤ q.1 ∧ JointlyUniform E
  · rw [scaledJetSum_eq_comb h.1 h.2, scaledJetSum_eq_comb h.1 h.2, scaledJetSum_eq_comb h.1 h.2, smul_add, (𝒮 q h.1).1.comb_add _ _ _ h.2]
  · rw [zc, zc, zc, dif_neg h, dif_neg h, dif_neg h, zero_box]
theorem scaledJetSum_zero : zc 𝒮 q t 0 E = 0 := by
  by_cases h : 7 ≤ q.1 ∧ JointlyUniform E
  · rw [scaledJetSum_eq_smul_comb h.1 h.2, comb_zero _ h.2, HCone.smul_zero]
  · exact dif_neg h
theorem intJetSum_add : zk 𝒮 q t (a + a') V = zk 𝒮 q t a V ⊞₂ zk 𝒮 q t a' V := by
  unfold zk; split_ifs; exacts [scaledJetSum_add, (zero_box _).symm]
theorem integerJetSum_zero : zk 𝒮 q t 0 V = 0 := by
  unfold zk; split_ifs; exacts [scaledJetSum_zero, rfl]
theorem boxSum_scaledJetSum (c : ℕ → JetWeights₂ σ q.1 w) (N) : HCone.boxSum (fun i => zc 𝒮 q t (c i) E) N = zc 𝒮 q t (∑ i ∈ range N, c i) E := by
  induction N with
  | zero => exact scaledJetSum_zero.symm
  | succ n ih => rw [sum_range_succ, scaledJetSum_add, ← ih]; rfl
theorem boxSum_intJetSum (c : ℕ → JetWeights₂ σ q.1 w) (N) : HCone.boxSum (fun i => zk 𝒮 q t (c i) V) N = zk 𝒮 q t (∑ i ∈ range N, c i) V := by
  induction N with
  | zero => exact integerJetSum_zero.symm
  | succ n ih => rw [sum_range_succ, intJetSum_add, ← ih]; rfl
theorem finsetBoxSum_scaledJetSum {B : Type} (s : Finset B) (c : B → JetWeights₂ σ q.1 w) : finsetBoxSum s (fun i => zc 𝒮 q t (c i) E) = zc 𝒮 q t (∑ i ∈ s, c i) E :=
  boxSum_rel (r := fun y c => y = zc 𝒮 q t c E) scaledJetSum_zero.symm (by rintro _ c _ c' rfl rfl; exact scaledJetSum_add.symm) fun _ _ => rfl
theorem finsetBoxSum_intJetSum {B : Type} (s : Finset B) (c : B → JetWeights₂ σ q.1 w) : finsetBoxSum s (fun i => zk 𝒮 q t (c i) V) = zk 𝒮 q t (∑ i ∈ s, c i) V :=
  boxSum_rel (r := fun y c => y = zk 𝒮 q t c V) integerJetSum_zero.symm (by rintro _ c _ c' rfl rfl; exact intJetSum_add.symm) fun _ _ => rfl
theorem scaledJetSum_fixed : FixX (A.res q) (fun ω α => E α ω) (zc 𝒮 q t a E) := by
  by_cases h : 7 ≤ q.1 ∧ JointlyUniform E
  · rw [scaledJetSum_eq_comb h.1 h.2]; exact comb_fixed _ h.2 _
  · rw [zc, dif_neg h]; exact (fix_cone _).zero
theorem inner_scaledJetSum_nonneg (l : Loc Z) (f : FixX (A.res q) Z y) : 0 ≤ ip y (zc 𝒮 q t a E) := by
  by_cases h : 7 ≤ q.1 ∧ JointlyUniform E
  · rw [scaledJetSum_eq_comb h.1 h.2]; exact inner_jetComb_nonneg _ h.2 l f
  · rw [zc, dif_neg h, coneInner_zero_right]
theorem inner_scaledJetSum_eq_zero_of_indep (i : Indep (fun ω α => E α ω) Z) (f : FixX (A.res q) Z y) : ip (zc 𝒮 q t a E) y = 0 := by
  by_cases h : 7 ≤ q.1 ∧ JointlyUniform E
  · rw [scaledJetSum_eq_comb h.1 h.2]; exact inner_comb_eq_zero_of_indep _ h.2 i f
  · rw [zc, dif_neg h, coneInner_comm, coneInner_zero_right]
theorem boxAdd_scaledJetSum_right_comm (i : Indep (fun ω α => E α ω) Z) (f : FixX (A.res q) Z y) (f' : FixX (A.res q) Z y') : (y ⊞₂ zc 𝒮 q t a E) ⊞₂ y' = (y ⊞₂ y') ⊞₂ zc 𝒮 q t a E :=
  flat3 (inner_scaledJetSum_eq_zero_of_indep i f) (inner_scaledJetSum_eq_zero_of_indep i f') (inner_scaledJetSum_eq_zero_of_indep i ((fix_cone Z).box f f')).le
theorem scaledJetSum_norm_sq_le_and_dist_clip_le {C : ℝ} (t0 : 0 < t) (l : Real.log q.1 ≤ C * t) (h : Wt ϱ a) : nrm (zc 𝒮 q t a E) ^ 2 ≤ card σ * ϱ ^ 2 * w * |C| ∧
    ∀ r : ℝ≥0, 0 < r → dist (zc 𝒮 q t a E) ((zc 𝒮 q t a E).clip r) ≤ 4 * nrm (zc 𝒮 q t a E) ^ 2 / r := by
  by_cases k : 7 ≤ q.1 ∧ JointlyUniform E
  · refine ⟨?_, fun r p => dist_clip_le_of_subGaussian (by rw [scaledJetSum_eq_comb k.1 k.2]; exact fun n => (𝒮 q k.1).1.moment E _ n k.2) p⟩
    rw [scaledJetSum_eq_smul_comb k.1 k.2, nrm_smul, mul_pow, sc_sq t0.le, inv_mul_le_iff₀ t0, mul_comm t, mul_assoc _ _ t]
    exact (norm_comb_sq_le _ k.2 h).trans (mul_le_mul_of_nonneg_left (l.trans (mul_le_mul_of_nonneg_right (le_abs_self C) t0.le)) (by positivity))
  · rw [zc, dif_neg k, nrm_zero]
    refine ⟨by rw [zero_pow two_ne_zero]; positivity, fun r p => ?_⟩
    simpa only [varFiltration_const, nrm_zero] using dist_clip_le_of_subGaussian (subGaussian_varFiltration (W := A.res q) (Vars.loc_const ())) p
variable (h : 7 ≤ q.1) (u : JointlyUniform E)
include h u
theorem scaledJetSum_single (α) (a) : zc 𝒮 q t a (fun _ : Unit => E α) = zc 𝒮 q t (onR α a) E := by rw [scaledJetSum_eq_smul_comb h u, scaledJetSum_eq_smul_comb h (jointlyUniform_single (u.one α)), jetComb_single _ u]
theorem scaledJetSum_embedding {σ' : Type} [Fintype σ'] (e : σ' ↪ σ) (z : ∀ x, x.1 ∉ Set.range e → a x = 0) : zc 𝒮 q t a E = zc 𝒮 q t (fun x => a (e x.1, x.2)) fun α => E (e α) := by
  rw [scaledJetSum_eq_smul_comb h u, scaledJetSum_eq_smul_comb h (u.sub e.injective), (𝒮 q h).1.sub E e a u z]; rfl
theorem scaledJetSum_eq_finsetBoxSum : zc 𝒮 q t a E = finsetBoxSum univ fun α => zc 𝒮 q t (fun x => a (α, x.2)) fun _ : Unit => E α := by
  rw [scaledJetSum_eq_smul_comb h u, jetComb_eq_box_sum _ u, smul_finsetBoxSum]; exact finsetBoxSum_congr₃ fun α _ => (scaledJetSum_eq_smul_comb h (jointlyUniform_single (u.one α))).symm
theorem renaming_smul_scaledJetSum (g : Ren) : g • zc 𝒮 q t a E = zc 𝒮 q t a fun α => variableMap₂ g (E α) := by
  rw [scaledJetSum_eq_comb h u, scaledJetSum_eq_comb h (E := fun α => variableMap₂ g (E α)) (u.variableMap₃ g)]; exact (𝒮 q h).1.equi E _ g u
theorem inner_scaledJetSum_eq_of_uniform (u' : JointlyUniform E') : ip (zc 𝒮 q t a E) (zc 𝒮 q t a' E) = ip (zc 𝒮 q t a E') (zc 𝒮 q t a' E') := by
  rw [scaledJetSum_eq_comb h u, scaledJetSum_eq_comb h u, scaledJetSum_eq_comb h u', scaledJetSum_eq_comb h u', inner_comb_eq_of_uniform _ u u']
theorem inner_scaledJetSum_eq_sum {F : NameSampleSpace → ZMod (q.1 ^ w)} (f : JetTheory.Unif F) : ip (zc 𝒮 q t a E) (zc 𝒮 q t a' E) =
    ∑ α, ip (zc 𝒮 q t (fun x => a (α, x.2)) fun _ : Unit => F) (zc 𝒮 q t (fun x => a' (α, x.2)) fun _ : Unit => F) := by
  rw [scaledJetSum_eq_comb h u, scaledJetSum_eq_comb h u, inner_comb_eq_sum _ u f]; exact sum_congr rfl fun α _ => by rw [scaledJetSum_eq_comb h (jointlyUniform_single f), scaledJetSum_eq_comb h (jointlyUniform_single f)]; rfl
theorem inner_scaledJetSum_add_independent (i : Indep (fun ω α => E α ω) Z) (f : FixX (A.res q) Z y) (f' : FixX (A.res q) Z y') :
    ip (zc 𝒮 q t a E ⊞₂ y) (zc 𝒮 q t a' E ⊞₂ y') = ip (zc 𝒮 q t a E) (zc 𝒮 q t a' E) + ip y y' := by
  rw [scaledJetSum_eq_comb h u, scaledJetSum_eq_comb h u, inner_jetComb_add_independent _ u i f f']
theorem scaledJetSum_shift_boxAdd_eq (i : Indep (fun ω α => E α ω) Z) (l : Wt 1 a) (κ : σ → Γ → ZMod (q.1 ^ w)) :
    zc 𝒮 q t a (fun α ω => E α ω + κ α (Z ω)) ⊞₂ sc t • FZ _ Z = zc 𝒮 q t a E ⊞₂ sc t • FZ _ Z := by
  rw [scaledJetSum_eq_comb h u, scaledJetSum_eq_comb h (E := fun α ω => E α ω + κ α (Z ω)) (ShiftOrder.shift u i fun z α => κ α z).1]
  exact comb_shift_boxAdd_eq _ u i (fun α x => by simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sum] using mul_le_of_le_one_right' (l α x)) κ
theorem scaledJetSum_shear {α γ : σ} (n : γ ≠ α) (l : ∀ x, a (α, x) ≤ a (γ, x)) (χ) : zc 𝒮 q t a (Sh E α γ χ) = zc 𝒮 q t a E := by
  rw [scaledJetSum_eq_smul_comb h u, scaledJetSum_eq_smul_comb h (unif_sh u n χ), comb_shear₂ _ u n l]
theorem scaledJetSum_linear_change_of_det_ne_zero [Fact (q.1 ^ w).Prime] (a) (M : Matrix σ σ (ZMod (q.1 ^ w))) (d : M.det ≠ 0) : JointlyUniform (fun α ω => ∑ γ, M α γ * E γ ω) ∧
    zc 𝒮 q t (alR σ a) (fun α ω => ∑ γ, M α γ * E γ ω) = zc 𝒮 q t (alR σ a) E := have k := jetComb_invertible_matrix (𝒮 q h).1 a M d E u
  ⟨k.1, by rw [scaledJetSum_eq_smul_comb h u, scaledJetSum_eq_smul_comb h k.1, k.2]⟩
theorem scaledJetSum_add_vars_boxAdd {α γ : σ} (n : γ ≠ α) (a) : JointlyUniform (fun (_ : Unit) ω => E γ ω + E α ω) ∧
    zc 𝒮 q t a (fun (_ : Unit) ω => E γ ω + E α ω) ⊞₂ zc 𝒮 q t a (fun _ : Unit => E γ) = zc 𝒮 q t (onR α a + onR γ a) E := by
  have k : JointlyUniform (fun (_ : Unit) ω => E γ ω + E α ω) := jointlyUniform_single (by simpa using (unif_sh u n.symm 1).one γ)
  exact ⟨k, by rw [scaledJetSum_eq_smul_comb h u, scaledJetSum_eq_smul_comb h k, scaledJetSum_eq_smul_comb h (jointlyUniform_single (u.one γ)), ← jetComb_add_variables _ u n, smul_box]⟩
omit u in
theorem mul_dist_mean_scaledJetSum_sq {N : ℕ} {E : Option (Fin N) → NameSampleSpace → ZMod (q.1 ^ w)} (u : JointlyUniform E) (N0 : 0 < N) (a) {z : ℕ → (A.res q).M.F}
    (e : ∀ i : Fin N, z i = zc 𝒮 q t (onR none a + onR (some i) a) E) :
    N * dist (sN z N) (zc 𝒮 q t a fun _ : Unit => E none) ^ 2 = nrm (zc 𝒮 q t a fun _ : Unit => E none) ^ 2 := by
  rw [scaledJetSum_eq_comb h (jointlyUniform_single (u.row none))]
  refine mul_dist_mean_comb_sq _ u N0 _ fun i => (e i).trans ((scaledJetSum_eq_comb h u).trans (congrArg _ (funext fun x => ?_)))
  simp only [onR, Pi.smul_apply, Pi.add_apply, smul_add, smul_ite, _root_.smul_zero]
end

variable {𝒮} {b : Base} {ι : ExponentialSizeIndexSets b} {q : ℕ → Nat.Primes} {t : ℕ → ℝ} {ϱ : ℝ≥0} {a : ∀ j, JetWeights₂ σ (q j).1 w}
abbrev HatVariableFamily (ι : ExponentialSizeIndexSets b) (σ : Type) (q : ℕ → Nat.Primes) (w : ℕ) := ∀ j, ι.ι j → σ → NameSampleSpace → ZMod ((q j).1 ^ w)
abbrev IntegerVariableFamily (ι : ExponentialSizeIndexSets b) (σ : Type) := ∀ j, ι.ι j → σ → NameSampleSpace → ℤ
variable {E E' : HatVariableFamily ι σ q w} {V V' : IntegerVariableFamily ι σ}
def IsUniformHatOf (t : ℕ → ℝ) (E : HatVariableFamily ι σ q w) (V : IntegerVariableFamily ι σ) : Prop := (∀ᶠ x in ae ι, JointlyUniform (E x.1 x.2)) ∧ ∀ α, Sml t fun j s ω => E j s α ω - (V j s α ω : ZMod _)
def Hh (q : ℕ → Nat.Primes) (w : ℕ) (t : ℕ → ℝ) (V : IntegerVariableFamily ι σ) : Prop := ∀ᶠ x in ae ι, ∃ E : σ → NameSampleSpace → ZMod ((q x.1).1 ^ w), Hat (t x.1) E (V x.1 x.2)
theorem Hat.sub {σ' : Type} [Fintype σ'] {t : ℝ} {m : ℕ} [NeZero m] {E : σ → NameSampleSpace → ZMod m} {V} (h : Hat t E V) {e : σ' → σ} (i : Injective e) :
    Hat t (fun α => E (e α)) fun α => V (e α) := ⟨JointlyUniform.sub h.1 i, fun _ => h.2 _⟩
theorem Hh.sub {σ' : Type} [Fintype σ'] (h : Hh q w t V) {e : σ' → σ} (i : Injective e) : Hh q w t fun j s α => V j s (e α) :=
  Eventually.mono h fun _ ⟨_, k⟩ => ⟨_, k.sub i⟩
theorem IsUniformHatOf.sub {σ' : Type} [Fintype σ'] (h : IsUniformHatOf t E V) {e : σ' → σ} (i : Injective e) : IsUniformHatOf t (fun j s α => E j s (e α)) fun j s α => V j s (e α) :=
  ⟨h.1.mono fun _ k => k.sub i, fun _ => h.2 _⟩
theorem IsUniformHatOf.congr (h : IsUniformHatOf t E V) (l : ∀ α, Sml t fun j s ω => V j s α ω - V' j s α ω) : IsUniformHatOf t E V' :=
  ⟨h.1, fun α => (h.2 α).two (l α) (fun _ _ x y => x + y) (.of_forall fun _ _ => by push_cast; ring)⟩
theorem IsLogPrimeScale.seven (c : IsLogPrimeScale b q t) : ∀ᶠ x in ae ι, 7 ≤ (q x.1).1 := let ⟨_, h⟩ := c.2; ae_lev (p := fun j => 7 ≤ (q j).1) (h.mono fun _ a => a.1)
variable (c : IsLogPrimeScale b q t)
include c
theorem Sml.mass {X Y : ∀ j, ι.ι j → NameSampleSpace → ZMod ((q j).1 ^ w)} (h : ∀ ε > (0 : ℝ), ∀ᶠ x in ae ι, Loc (X x.1 x.2) ∧ Loc (Y x.1 x.2) ∧
    pr (fun ω => X x.1 x.2 ω ≠ Y x.1 x.2 ω) ≤ ε) : Sml t fun j s ω => X j s ω - Y j s ω := fun ε e => by
  obtain ⟨T, C, k⟩ := c
  filter_upwards [h (ε / 2 / (w * |C| + 1)) (by positivity), ae_lev k, ae_lev (T.eventually_ge_atTop (4 / ε))] with x ⟨l, l', m⟩ ⟨_, k⟩ T
  have f := H_le_fano (Vars.loc₂ l l' (· - ·)) 0
  simp only [sub_ne_zero, ZMod.card, Nat.cast_pow, Real.log_pow] at f
  have p := eventProb_nonneg fun ω => X x.1 x.2 ω ≠ Y x.1 x.2 ω
  have g := Vars.binEntropy_le p (eventProb_le_one _)
  have s := Real.sqrt_le_one.2 (eventProb_le_one fun ω => X x.1 x.2 ω ≠ Y x.1 x.2 ω)
  have t0 : 0 ≤ t x.1 := le_trans (by positivity) T
  rw [le_div_iff₀ (by positivity)] at m
  rw [div_le_iff₀ e] at T
  have r := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_right (le_abs_self C) t0)) (Nat.cast_nonneg (α := ℝ) w)) p
  exact ⟨Vars.loc₂ l l' _, by nlinarith [mul_le_mul_of_nonneg_right m t0, mul_nonneg p t0]⟩
theorem inv_small (n : ℕ) (ε : ℝ) (e : 0 < ε) : ∀ᶠ x in ae ι, (t x.1)⁻¹ ^ (n + 1) ≤ ε :=
  ae_lev (p := fun j => (t j)⁻¹ ^ (n + 1) ≤ ε) (((c.1.inv_tendsto_atTop.pow (n + 1)).eventually (gt_mem_nhds (by simpa using e))).mono fun _ => le_of_lt)
theorem IsUniformHatOf.of (h : ∀ᶠ x in ae ι, Hat (t x.1) (E x.1 x.2) (V x.1 x.2)) : IsUniformHatOf t E V := ⟨h.mono fun _ k => k.1, fun α => .mass c fun ε e =>
  (h.and (inv_small c 3 ε e)).mono fun _ k => ⟨(k.1.1.one α).1, (k.1.2 α).1.comp _, (k.1.2 α).2.trans k.2⟩⟩
theorem Hh.ex (h : Hh q w t V) : ∃ E : HatVariableFamily ι σ q w, IsUniformHatOf t E V ∧ ∀ᶠ x in ae ι, ∀ a, zk 𝒮 _ (t x.1) a (V x.1 x.2) = zc 𝒮 _ (t x.1) a (E x.1 x.2) :=
  ⟨fun j s => if h : ∃ E : σ → NameSampleSpace → ZMod ((q j).1 ^ w), Hat (t j) E (V j s) then h.choose else 0,
    .of c (Eventually.mono h fun _ k => by rw [dif_pos k]; exact k.choose_spec), Eventually.mono h fun _ k _ => by simp only [zk, dif_pos k]⟩
variable (wt : ∀ j, Wt ϱ (a j))
include wt
theorem tight_scaledJetSum (E : HatVariableFamily ι σ q w) : Tight (fun j => A.res (q j)) fun j s => zc 𝒮 _ (t j) (a j) (E j s) := fun ε e => by
  obtain ⟨T, C, k⟩ := c
  have p : 0 < 4 * (card σ * ϱ ^ 2 * w * |C|) / ε + 1 := by positivity
  refine ⟨⟨_, p.le⟩, (k.and (T.eventually_gt_atTop 0)).mono fun j k s => ?_⟩
  have := scaledJetSum_norm_sq_le_and_dist_clip_le (𝒮 := 𝒮) (E := E j s) k.2 k.1.2 (wt j)
  refine (this.2 _ p).trans ((div_le_iff₀ p).2 ?_)
  rw [mul_add, mul_div_cancel₀ _ e.ne']
  linarith [this.1]
theorem tight_intJetSum (V : IntegerVariableFamily ι σ) : Tight (fun j => A.res (q j)) fun j s => zk 𝒮 _ (t j) (a j) (V j s) := fun ε e => by
  obtain ⟨r, h⟩ := (tight_scaledJetSum (𝒮 := 𝒮) c wt fun j s => if h : ∃ E : σ → NameSampleSpace → ZMod ((q j).1 ^ w), Hat (t j) E (V j s) then h.choose else 0) ε e
  refine ⟨r, h.mono fun j h s => ?_⟩
  have := h s
  dsimp only [zk] at this ⊢
  split_ifs at this ⊢
  · exact this
  · exact (Fil.dist_clip_le_two_mul_dist_clip _ (A := 0) zero_le).trans (by rw [Fil.Within.clip_eq_self (R := 0) Fil.within_zero]; simpa using e.le)
theorem scaledJetSum_near_of_small_sub (u : ∀ᶠ x in ae ι, JointlyUniform (E x.1 x.2)) (u' : ∀ᶠ x in ae ι, JointlyUniform (E' x.1 x.2)) (h : ∀ α, Sml t fun j s ω => E j s α ω - E' j s α ω) :
    Nea (W := fun j => A.res (q j)) (fun j s => zc 𝒮 _ (t j) (a j) (E j s)) fun j s => zc 𝒮 _ (t j) (a j) (E' j s) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  have p : (0 : ℝ) < card σ * (4 * ϱ) + 1 := by positivity
  filter_upwards [u, u', c.seven, ae_lev (c.1.eventually_gt_atTop 0), eventually_all.2 fun α => h α ((ε / (card σ * (4 * ϱ) + 1)) ^ 2) (by positivity)]
    with x u u' s t0 h
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, scaledJetSum_eq_smul_comb s u, scaledJetSum_eq_smul_comb s u', HCone.dist_smul]
  refine (mul_le_mul_of_nonneg_left (dist_comb_le_sum_sqrt_entropy _ u u' (wt _)) (sc _).2).trans_lt ?_
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ (4 * ϱ * (ε / (card σ * (4 * ϱ) + 1))) fun α _ => ?_).trans_lt ?_
  · rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by positivity)).2 (by positivity)
    rw [mul_pow, Real.sq_sqrt (H_nonneg _), NNReal.val_eq_coe, sc_sq t0.le, inv_mul_le_iff₀' t0]
    exact (h α).2
  · rw [card_univ, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc, div_lt_iff₀ p]; linarith
theorem intJetSum_near (h : Hh q w t V) (k : IsUniformHatOf t E V) :
    Nea (W := fun j => A.res (q j)) (fun j s => zk 𝒮 _ (t j) (a j) (V j s)) fun j s => zc 𝒮 _ (t j) (a j) (E j s) :=
  let ⟨_, k', e⟩ := h.ex (𝒮 := 𝒮) c
  (Nea.of_eq (e.mono fun _ e => e _)).trans (scaledJetSum_near_of_small_sub c wt k'.1 k.1 fun α => (k'.2 α).two (k.2 α) (fun _ _ x y => x - y) (.of_forall fun _ _ => by ring))
variable {k : ℕ → Type} [∀ j, Field (k j)] (S : Sys (fun j => A.res (q j)) b k)
theorem limit_intJetSum_eq_limit_scaledJetSum (h : Hh q w t V) (k : IsUniformHatOf t E V) : S.par (fun j s => zk 𝒮 _ (t j) (a j) (V j s)) = S.par fun j s => zc 𝒮 _ (t j) (a j) (E j s) :=
  limit_eq_of_near S (tight_intJetSum c wt V) (tight_scaledJetSum c wt E) (intJetSum_near c wt h k)
theorem limit_intJetSum_congr_of_small_entropy (h : Hh q w t V) (h' : Hh q w t V') (l : ∀ α, Sml t fun j s ω => V j s α ω - V' j s α ω) :
    S.par (fun j s => zk 𝒮 _ (t j) (a j) (V j s)) = S.par fun j s => zk 𝒮 _ (t j) (a j) (V' j s) :=
  let ⟨_, k, _⟩ := h.ex (𝒮 := 𝒮) c; (limit_intJetSum_eq_limit_scaledJetSum c wt S h k).trans (limit_intJetSum_eq_limit_scaledJetSum c wt S h' (k.congr l)).symm
theorem limit_intJetSum_restrict_embedding {σ' : Type} [Fintype σ'] (e : σ' ↪ σ) (z : ∀ j x, x.1 ∉ Set.range e → a j x = 0) (h : Hh q w t V) :
    S.par (fun j s => zk 𝒮 _ (t j) (a j) (V j s)) = S.par fun j s => zk 𝒮 _ (t j) (fun x => a j (e x.1, x.2)) fun α => V j s (e α) :=
  let ⟨E, k, _⟩ := h.ex (𝒮 := 𝒮) c
  have wt' : ∀ j, Wt ϱ fun x : σ' × _ => a j (e x.1, x.2) := fun j α => wt j (e α)
  (limit_intJetSum_eq_limit_scaledJetSum c wt S h k).trans ((par_ae S (tight_scaledJetSum c wt E) (tight_scaledJetSum c wt' _) ((k.1.and c.seven).mono fun _ u => scaledJetSum_embedding u.2 u.1 e (z _))).trans
    (limit_intJetSum_eq_limit_scaledJetSum c wt' S (h.sub e.injective) (k.sub e.injective)).symm)
theorem limit_intJetSum_eq_finsetBoxSum (h : Hh q w t V) : S.par (fun j s => zk 𝒮 _ (t j) (a j) (V j s)) =
    finsetBoxSum univ fun α => S.par fun j s => zk 𝒮 _ (t j) (fun x => a j (α, x.2)) fun _ : Unit => V j s α :=
  let ⟨E, k, _⟩ := h.ex (𝒮 := 𝒮) c
  have wt' : ∀ α j, Wt ϱ fun x : Unit × _ => a j (α, x.2) := fun _ j _ => wt j _
  have p := limit_finsetBoxSum_of_tight S univ fun α => tight_scaledJetSum (𝒮 := 𝒮) c (wt' α) fun j s _ => E j s α
  (limit_intJetSum_eq_limit_scaledJetSum c wt S h k).trans ((par_ae S (tight_scaledJetSum c wt E) p.1 ((k.1.and c.seven).mono fun _ u => scaledJetSum_eq_finsetBoxSum u.2 u.1)).trans (p.2.trans (finsetBoxSum_congr₃ fun α _ =>
    (limit_intJetSum_eq_limit_scaledJetSum c (wt' α) S (h.sub (e := fun _ => α) fun _ _ _ => rfl) (k.sub (e := fun _ => α) fun _ _ _ => rfl)).symm)))
omit wt in
theorem limit_eq_limit_scaledJetSum_coeff (h : ∀ᶠ x in ae ι, Hat (t x.1) (E x.1 x.2) (V x.1 x.2)) (x T : ℕ → ℝ) (d) :
    S.par (fun j s => JetModuleSystems.S.zm 𝒮 _ (t j) (x j) (T j) d (V j s)) = S.par fun j s => zc 𝒮 _ (t j) (cf _ w (x j) (T j) d) (E j s) := by
  simp only [jetSum_eq_of_coefficients]
  exact limit_intJetSum_eq_limit_scaledJetSum c (fun _ => sum_jetCoeff_le_one d) S (h.mono fun _ k => ⟨_, k⟩) (.of c h)

end JetModuleSystems.U
