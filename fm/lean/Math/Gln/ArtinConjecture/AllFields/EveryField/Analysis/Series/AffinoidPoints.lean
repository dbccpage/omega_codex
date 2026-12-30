import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Basic
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.HighestVector
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.CauchyEstimates
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Polynomial Matrix
namespace ArtinAllFields.EF.An.RatioSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology CritCl
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s : Bool} {𝒱 : Weight N} {S : Finset (Emb p K)}
  {y y' : Mats K N} {w t : ℂ_[p]}

theorem gen_zero_eq_weightPow_mul (u) : gen s 𝒱 u 0 w y = pw w (∏ σ ∈ cmType K !s, y σ 0 0) * tv 𝒱 y u := by
  simp only [gen, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]; rfl

theorem norm_weightPow_sub_one_le (hp : 2 < p) (hw : ‖w‖ ≤ 1) (h : ‖t - 1‖ ≤ (p : ℝ)⁻¹) : ‖pw w t - 1‖ ≤ ‖t - 1‖ := by
  rw [pw, eq_one (h.trans_lt p1), Int.log_one_right, zpow_zero, mul_one]
  have := WeightCharacter.mul_le hw (WeightCharacter.norm_log hp h).le
  exact (WeightCharacter.norm_exp hp (this.trans h)).trans this

theorem norm_weightPow_prod_eq_one [HasQuad K] (hp : 2 < p) (hw : ‖w‖ ≤ 1) (ω : AffinoidPoint K N) (s) : ‖pw w (∏ σ ∈ cmType K s, ω.y σ 0 0)‖ = 1 := by
  have := norm_weightPow_sub_le (w' := 0) hp hw (by simp) (ω.isPw_prod_entry_zero_zero s)
  rw [pw0, sub_zero] at this
  exact eq_one ((this.trans (mul_le_of_le_one_left (by positivity) hw)).trans_lt p1)

theorem none_le (i j) : ‖(1 : Matrix (Fin N) (Fin N) ℂ_[p]) i j‖ ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp

structure Lam (y : Mats K N) : Prop where
  le : ∀ σ i j, ‖y σ i j‖ ≤ 1
  col : ∀ i, (y · i 0) ∈ small K

theorem Lam.zero : Lam (0 : Mats K N) := ⟨by simp, fun _ => (small K).zero_mem⟩
theorem Lam.add (h : Lam y) (k : Lam y') : Lam (y + y') := ⟨fun _ _ _ => norm_add_le_of_le₉ (h.le ..) (k.le ..), fun i => (small K).add_mem (h.col i) (k.col i)⟩
theorem Lam.smul (h : Lam y) (k : ‖t‖ ≤ 1) : Lam (t • y) := ⟨fun σ i j => WeightCharacter.mul_le k (h.le σ i j), fun i => WeightCharacter.small_smul k (h.col i)⟩

def Lam.pt (h : Lam y) (hw : ‖w‖ ≤ 1) : AffinoidPoint K N where
  w := w
  y := 1 + y
  le := hw
  mem := by
    refine ⟨1, ?_⟩
    simp only [Units.val_one, norm_one, map_one, div_one, Pi.add_apply, Pi.one_apply, Matrix.add_apply]
    exact ⟨le_rfl, fun σ i j => norm_add_le_of_le₉ (none_le i j) (h.le ..), fun i => by simpa only [Matrix.one_apply, add_sub_cancel_left] using h.col i⟩

theorem small_div {a b : Emb p K → ℂ_[p]} (ha : a ∈ small K) (hb : b ∈ small K) : a / (1 + b) ∈ small K := by
  have mul {a} (ha : a ∈ small K) : b * a ∈ small K := by
    induction hb using Submodule.span_induction with
    | mem c h => obtain ⟨z, h, rfl⟩ := h; exact WeightCharacter.small_mul h.le ha
    | zero => simp
    | add _ _ _ _ h k => rw [add_mul]; exact add_mem h k
    | smul t _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ t h
  have : Tendsto (fun n : ℕ => b ^ n * a / (1 + b)) atTop (𝓝 0) := tendsto_pi_nhds.2 fun σ => by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_small hb σ)).mul_const (a σ)).div_const (1 + b σ)
  obtain ⟨n, h⟩ := (this.eventually (WeightCharacter.small_nhds K)).exists
  clear this
  induction n generalizing a with
  | zero => simpa using h
  | succ n ih =>
    convert sub_mem ha (ih (mul ha) (by rwa [← mul_assoc, ← pow_succ])) using 1
    ext σ
    have : 1 + b σ ≠ 0 := norm_ne_zero_iff.1 ((eq_one (by simpa using norm_small hb σ)).trans_ne one_ne_zero)
    change a σ / (1 + b σ) = a σ - b σ * a σ / (1 + b σ)
    field_simp; ring

theorem cc_small (ω : AffinoidPoint K N) (i) : (fun σ => cc σ i ω - if i = 0 then 1 else 0) ∈ small K := by
  split_ifs with i0
  · simp only [i0, cc, div_self (y_spec ω _).1, sub_self]; exact (small K).zero_mem
  obtain ⟨z, -, -, h⟩ := ω.mem
  convert small_div (h i) (h 0) using 1
  ext σ
  simp only [i0, if_true, if_false, sub_zero, Pi.div_apply, Pi.add_apply, Pi.one_apply, add_sub_cancel, cc,
    div_div_div_cancel_right₀ ((map_ne_zero (embIn ℂ_[p] σ)).2 z.ne_zero)]

theorem div_le (ω : AffinoidPoint K N) (σ i j) : ‖ω.y σ i j / ω.y σ 0 0‖ ≤ 1 := by
  rw [norm_div]; exact div_le_one_of_le₀ ((y_spec ω σ).2 i j) (norm_nonneg _)

theorem mats_near {h : ℕ} {x : GL (Fin N) K} (hx : x ∈ lev K N h) (σ i j) : ‖(mats x.val σ - 1) i j‖ ≤ (p : ℝ)⁻¹ ^ (h + 1) := by
  rw [show mats x.val σ - 1 = (embIn ℂ_[p] σ).mapMatrix (x.val - 1) by rw [RingHom.map_sub, RingHom.map_one]; rfl]
  exact (norm_embedding₂ σ _).trans_le (mem_lev.1 hx i j)

theorem lev_mon {h : ℕ} {x : GL (Fin N) K} (hx : x ∈ lev K N h) : x ∈ mon K N := iwahori_le_monoid (K := K) (N := N) (lev_le hx)

variable (K 𝒱) in
theorem row_le (h : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ (u) (r : (Emb p K → 𝒱.d) → ℂ_[p]) (b : ℝ),
    (∀ x ∈ lev K N h, ‖r ⬝ᵥ tv 𝒱 (mats x.val)‖ ≤ b) → ‖(p : ℂ_[p]) ^ k * r u‖ ≤ b := by
  let T : Submodule ℂ_[p] ((Emb p K → 𝒱.d) → ℂ_[p]) :=
    { carrier := {v | ∀ᶠ t : ℂ_[p] in 𝓝 0, ∀ r b, (∀ x ∈ lev K N h, ‖r ⬝ᵥ tv 𝒱 (mats x.val)‖ ≤ b) → ‖t * r ⬝ᵥ v‖ ≤ b}
      zero_mem' := Eventually.of_forall fun _ _ _ k => by simpa using (norm_nonneg _).trans (k 1 (lev K N h).one_mem)
      add_mem' := fun a b => (Eventually.and a b).mono fun t h r b k => by rw [dotProduct_add, mul_add]; exact norm_add_le_of_le₉ (h.1 r b k) (h.2 r b k)
      smul_mem' := fun c _ a => (((continuous_mul_const c).tendsto' 0 0 (zero_mul _)).eventually a).mono fun t h r b k => by
        rw [dotProduct_smul, smul_eq_mul, ← mul_assoc]; exact h r b k }
  have key (A : Matrix (Emb p K → 𝒱.d) (Emb p K → 𝒱.d) ℂ_[p]) : A *ᵥ tv 𝒱 (1 : Mats K N) ∈ T := by
    have hA := (𝒱.span_loc (K := K) (R := ℂ_[p]) 1 (U := lev K N h) ((lev K N h).isOpen_of_mem_nhds (g := 1) ((basis_lev (K := K) (N := N)).mem h))
      ⟨1, (lev K N h).one_mem⟩).ge (Submodule.mem_top (x := A))
    induction hA using Submodule.span_induction with
    | mem A k =>
      obtain ⟨x, hx, rfl⟩ := k
      rw [Highest.twist_eq, Units.smul_def, Matrix.smul_mulVec]
      refine T.smul_mem _ ?_
      rw [← tensorHighestVector_eq_mulVec 𝒱 (y := 1) (y' := mats x.val) (fun σ => 𝒱.ρ (x.val.map (embIn ℂ_[p] σ))) fun σ => by rw [← highestVector_mul, Pi.one_apply, mul_one]; rfl]
      exact (tendsto_norm_zero.eventually_le_const one_pos).mono fun t l r b k => WeightCharacter.mul_le l (k x hx)
    | zero => rw [Matrix.zero_mulVec]; exact T.zero_mem
    | add _ _ _ _ a b => rw [Matrix.add_mulVec]; exact T.add_mem a b
    | smul c _ _ a => rw [Matrix.smul_mulVec]; exact T.smul_mem _ a
  obtain ⟨v, ne⟩ : ∃ v, 𝒱.vec v ≠ 0 := Function.ne_iff.1 𝒱.vec_ne
  replace ne : tv 𝒱 (1 : Mats K N) (fun _ => v) ≠ 0 := by simp [tv, hv, ne]
  refine eventually_all.2 fun u => ?_
  have : Pi.single u 1 ∈ T := by
    have := key (.single u (fun _ => v) (tv 𝒱 (1 : Mats K N) fun _ => v)⁻¹)
    rwa [Matrix.single_mulVec, inv_mul_cancel₀ ne] at this
  exact ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((np (p := p)).trans_lt p1)).eventually this).mono fun k h r b l => by
    simpa only [dotProduct_single, mul_one] using h r b l

theorem crit_le (f : Crit K s 𝒱) (ω) : ‖f ω‖ ≤ 1 := (Crit.exists_iff.1 ⟨f, rfl⟩).1 ω

theorem approx (f : Crit K s 𝒱) {ε : ℝ} (e : 0 < ε) : ∃ g ∈ polys s 𝒱 (cmType K !s), (∀ ω, ‖g ω‖ ≤ 1) ∧ ∀ ω, ‖f ω - g ω‖ ≤ ε := by
  obtain ⟨g, m, h⟩ := (Crit.exists_iff.1 ⟨f, rfl⟩).2 _ (lt_min e one_pos)
  exact ⟨g, m, fun ω => norm_le_of_norm_sub_le (crit_le f ω) (le_min_iff.1 (h ω)).2, fun ω => (le_min_iff.1 (h ω)).1⟩

theorem fn_sum {α : Type} (t : Finset α) (f : α → Fn K N) (ω) : (∑ i ∈ t, f i) ω = ∑ i ∈ t, f i ω :=
  map_sum (AddMonoidHom.mk' (fun f : Fn K N => f ω) fun _ _ => rfl) f t
theorem crit_sum {α : Type} (t : Finset α) (f : α → Crit K s 𝒱) (ω) : (∑ i ∈ t, f i) ω = ∑ i ∈ t, f i ω :=
  map_sum (AddMonoidHom.mk' (fun f : Crit K s 𝒱 => f ω) fun _ _ => rfl) f t
theorem fn_smul (Q : (NormalClosureIntegers K)[X]) (f : Fn K N) (ω) : (Q • f) ω = Q.aeval ω.w * f ω := rfl
end ArtinAllFields.EF.An.RatioSeries
