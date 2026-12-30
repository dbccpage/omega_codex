import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.RestrictedSeries
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.UniformLimits
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.CofactorAnalyticity
open ArtinSoluble ArtinSoluble.L Filter Topology
open CritCl (add_le p1)
variable {p : ℕ} [Fact p.Prime] {ι T : Type} {r : ℝ}

def SupLe (Q : MvPolynomial ι ℂ_[p]) (r : ℝ) : Prop := ∀ t : ι → ℂ_[p], (∀ i, ‖t i‖ ≤ 1) → ‖Q.eval t‖ ≤ r

open MvPolynomial in
theorem SupLe.coeff [Finite ι] {Q : MvPolynomial ι ℂ_[p]} (h : SupLe Q r) (m) : ‖Q.coeff m‖ ≤ r := by
  suffices H : ∀ n (Q : MvPolynomial (Fin n) ℂ_[p]), SupLe Q r → ∀ m, ‖Q.coeff m‖ ≤ r by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    rw [← CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain e e.injective]
    exact H _ _ (fun t ht => by rw [eval_rename]; exact h _ fun _ => ht _) _
  intro n Q h m
  induction n with
  | zero => simpa only [Subsingleton.elim m 0, eval_zero, CompatibilityTheory.MvPolynomial.constantCoeff_eq] using h 0 (by simp)
  | succ n ih =>
    rw [← m.cons_tail, ← CompatibilityTheory.MvPolynomial.finSuccEquiv_coeff_coeff]
    refine ih _ (fun t ht => ?_) _
    rw [← Polynomial.coeff_map]
    exact WeightCharacter.coeff_le (fun w hw => by rw [← eval_eq_eval_mv_eval']; exact h _ (Fin.cases hw.le ht)) _

theorem SupLe.div {P Q : MvPolynomial ι ℂ_[p]} (h : SupLe (P * Q) r) {a : ι → ℂ_[p]} (ha : ∀ i, ‖a i‖ ≤ 1) (ne : P.eval a ≠ 0) :
    SupLe Q (r / ‖P.eval a‖) := fun b hb => by
  let l : MvPolynomial ι ℂ_[p] →ₐ[ℂ_[p]] ℂ_[p][X] := MvPolynomial.aeval fun i => .C (a i) + .X * .C (b i + -a i)
  have e (F w) : (l F).eval w = F.eval fun i => a i + w * (b i + -a i) := by
    induction F using MvPolynomial.induction_on with
    | C c => simp [l]
    | add _ _ a b => simp [a, b]
    | mul_X _ _ a => rw [map_mul, Polynomial.eval_mul, a]; simp [l]
  let v := NormedField.toAbsoluteValue ℂ_[p]
  have le (F : ℂ_[p][X]) (k) : ‖F.coeff k‖ ≤ F.gaussNorm v 1 := by
    have := F.le_gaussNorm v zero_le_one k; rwa [one_pow, mul_one] at this
  have n0 (F : ℂ_[p][X]) := (norm_nonneg _).trans (le F 0)
  have h1 : ‖P.eval a‖ ≤ (l P).gaussNorm v 1 := by simpa [Polynomial.coeff_zero_eq_eval_zero, e] using le (l P) 0
  have h2 : ‖(l Q).eval 1‖ ≤ (l Q).gaussNorm v 1 := by
    rw [Polynomial.eval_eq_sum_range]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (n0 _) fun k _ => by simpa using le _ k
  rw [le_div_iff₀' (norm_pos_iff.2 ne)]
  refine (mul_le_mul h1 (show _ ≤ (l Q).gaussNorm v 1 by simpa [e] using h2) (norm_nonneg _) (n0 _)).trans ?_
  obtain ⟨k, hk⟩ := (l (P * Q)).exists_eq_gaussNorm v 1
  rw [← Polynomial.gaussNorm_mul (v := v) IsUltrametricDist.isNonarchimedean_norm one_pos, ← map_mul, hk, one_pow, mul_one]
  exact WeightCharacter.coeff_le (fun w hw => by rw [e]; exact h _ fun i => add_le (ha i) (WeightCharacter.mul_le hw.le (add_le (hb i) (by simpa using ha i)))) k

theorem interpolate {k : Type} [Field k] (W : Submodule k (T → k)) [FiniteDimensional k W] (B : Set T) :
    ∃ (J : Type) (_ : Fintype J) (b : J → B) (r : J → W), ∀ φ ∈ W, ∀ x ∈ B, φ x = ∑ j, φ (b j) * (r j).1 x := by
  let e (x : B) : Module.Dual k W := LinearMap.proj x.1 ∘ₗ W.subtype
  obtain ⟨J, b, -, sp, li⟩ := exists_linearIndependent' k e
  have := li.finite
  have := Fintype.ofFinite J
  let L := LinearMap.pi (e ∘ b)
  obtain ⟨S, hS⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨S, rfl⟩ := S.exists_extend
  refine ⟨J, this, b, fun j => S fun i => if j = i then 1 else 0, fun φ h x hx => ?_⟩
  have h1 : L (S (L ⟨φ, h⟩)) = L ⟨φ, h⟩ := congr(($hS (L.rangeRestrict ⟨φ, h⟩)).1)
  have h2 : Submodule.span k (.range e) ≤ (Module.Dual.eval k W (S (L ⟨φ, h⟩))).eqLocus (Module.Dual.eval k W ⟨φ, h⟩) :=
    sp ▸ Submodule.span_le.2 (Set.range_subset_iff.2 (congrFun h1))
  have h3 : e ⟨x, hx⟩ (S (L ⟨φ, h⟩)) = φ x := h2 (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
  rw [← h3, S.pi_apply_eq_sum_univ, map_sum]; rfl

theorem le_of_near {a b : ℂ_[p]} {C : ℝ} (h : ‖a‖ ≤ C) (k : ‖a - b‖ ≤ 1) : ‖b‖ ≤ C + 1 := by simpa using norm_sub_le_of_le h k

theorem exists_mul_le (C : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ a b : ℂ_[p], ‖a‖ ≤ C → ‖b‖ ≤ δ → ‖a * b‖ ≤ ε :=
  let ⟨δ, a, b⟩ := exists_pos_mul_lt e C
  ⟨min δ 1, by positivity, min_le_right _ _, fun _ _ h k => (norm_mul_le_of_le h (k.trans (min_le_left _ _))).trans b.le⟩

def cl (U : Set T) (M : Submodule ℂ_[p] (T → ℂ_[p])) : Submodule ℂ_[p] (T → ℂ_[p]) where
  carrier := {φ | ∀ ε > (0 : ℝ), ∃ g ∈ M, ∀ t ∈ U, ‖φ t - g t‖ ≤ ε}
  zero_mem' ε e := ⟨0, zero_mem _, by simp [e.le]⟩
  add_mem' a b ε e := let ⟨f, m, a⟩ := a ε e; let ⟨g, n, b⟩ := b ε e
    ⟨f + g, add_mem m n, fun t h => by simpa only [Pi.add_apply, add_sub_add_comm] using add_le (a t h) (b t h)⟩
  smul_mem' c _ a ε e := let ⟨δ, d, _, l⟩ := exists_mul_le (p := p) ‖c‖ e; let ⟨f, m, a⟩ := a δ d
    ⟨c • f, M.smul_mem c m, fun t h => by simpa [mul_sub] using l c _ le_rfl (a t h)⟩

variable {U : Set T} {M : Submodule ℂ_[p] (T → ℂ_[p])} {𝔓 : Subalgebra ℂ_[p] (T → ℂ_[p])}

theorem le_cl : M ≤ cl U M := fun f m ε e => ⟨f, m, by simp [e.le]⟩

theorem cl_seq {φ} (h : φ ∈ cl U M) : ∃ g : ℕ → T → ℂ_[p], (∀ n, g n ∈ M) ∧ (∀ n, ∀ t ∈ U, ‖φ t - g n t‖ ≤ 1) ∧ ∀ t ∈ U, Tendsto (g · t) atTop (𝓝 (φ t)) := by
  choose g m l using fun n : ℕ => h (2⁻¹ ^ n) (by positivity)
  exact ⟨g, m, fun n t h => (l n t h).trans (pow_le_one₀ (by norm_num) (by norm_num)), fun t h => tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (norm_sub_rev _ _).trans_le (l n t h)) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))⟩

variable (𝔓 U) in
def lims : Subalgebra ℂ_[p] (U → ℂ_[p]) where
  carrier := {φ | (∃ C, ∀ t, ‖φ t‖ ≤ C) ∧ ∀ ε > (0 : ℝ), ∃ g ∈ 𝔓, ∀ t, ‖φ t - g t‖ ≤ ε}
  algebraMap_mem' c := ⟨⟨‖c‖, by simp⟩, fun ε e => ⟨_, 𝔓.algebraMap_mem c, by simp [e.le]⟩⟩
  add_mem' := fun ⟨⟨_, c⟩, a⟩ ⟨⟨_, d⟩, b⟩ => ⟨⟨_, fun t => norm_add_le_of_le (c t) (d t)⟩, fun ε e => let ⟨f, m, a⟩ := a ε e; let ⟨g, n, b⟩ := b ε e
    ⟨f + g, add_mem m n, fun t => by simpa only [Pi.add_apply, add_sub_add_comm] using add_le (a t) (b t)⟩⟩
  mul_mem' := fun ⟨⟨C, c⟩, a⟩ ⟨⟨D, d⟩, b⟩ => ⟨⟨_, fun t => norm_mul_le_of_le (c t) (d t)⟩, fun ε e => by
    obtain ⟨δ, e, o, l⟩ := exists_mul_le (p := p) (max C (D + 1)) e
    obtain ⟨f, m, a⟩ := a δ e
    obtain ⟨g, n, b⟩ := b δ e
    refine ⟨f * g, mul_mem m n, fun t => (congrArg norm ?_).trans_le (add_le (l _ _ (le_max_of_le_left (c t)) (b t))
      (l _ _ (le_max_of_le_right (le_of_near (d t) ((b t).trans o))) (a t)))⟩
    simp only [Pi.mul_apply]; ring⟩

variable (𝔓 U) in
def Lim : Type := lims U 𝔓
instance : CommRing (Lim U 𝔓) := inferInstanceAs (CommRing (lims U 𝔓))
def ev (t : U) : Lim U 𝔓 →+* ℂ_[p] := (Pi.evalRingHom _ t).comp (lims U 𝔓).val.toRingHom
def cst (c : ℂ_[p]) : Lim U 𝔓 := algebraMap ℂ_[p] (lims U 𝔓) c
@[simp] theorem ev_cst (t : U) (c) : ev t (cst c : Lim U 𝔓) = c := rfl
theorem Lim.approx (u : Lim U 𝔓) : ∀ ε > (0 : ℝ), ∃ g ∈ 𝔓, ∀ t, ‖ev t u - g t‖ ≤ ε := (show lims U 𝔓 from u).2.2
theorem Lim.exists {φ : U → ℂ_[p]} (h : φ ∈ lims U 𝔓) : ∃ v : Lim U 𝔓, ∀ t, ev t v = φ t := ⟨(⟨φ, h⟩ : lims U 𝔓), fun _ => rfl⟩
theorem Lim.ext {u v : Lim U 𝔓} (h : ∀ t, ev t u = ev t v) : u = v := Subtype.ext (funext h)

theorem Lim.series {φ : U → ℂ_[p]} (u : ℕ → Lim U 𝔓) (r0 : 0 ≤ r) (r1 : r < 1) (l : ∀ t k, ‖ev t (u k)‖ ≤ r ^ k)
    (e : ∀ t, HasSum (fun k => ev t (u k)) (φ t)) : ∃ v : Lim U 𝔓, ∀ t, ev t v = φ t := by
  have H (n t) : ‖φ t - ev t (∑ k ∈ .range n, u k)‖ ≤ r ^ n := by
    rw [map_sum, ← ((hasSum_nat_add_iff' n).2 (e t)).tsum_eq]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le fun k => (l _ _).trans (pow_le_pow_of_le_one r0 r1.le (by omega))
  refine Lim.exists ⟨⟨1, fun t => by simpa using H 0 t⟩, fun ε e => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e r1
  obtain ⟨g, m, a⟩ := (∑ k ∈ .range n, u k).approx ε e
  exact ⟨g, m, fun t => by simpa using add_le ((H n t).trans hn.le) (a t)⟩

theorem Lim.isUnit {u : Lim U 𝔓} (c : ℂ_[p]) (h : ∀ t, ‖ev t u / c - 1‖ ≤ (p : ℝ)⁻¹) : IsUnit u := by
  have l (t) : ‖ev t (1 - u * cst c⁻¹)‖ ≤ (p : ℝ)⁻¹ := by simpa [norm_sub_rev, div_eq_mul_inv] using h t
  obtain ⟨v, e⟩ := Lim.series (φ := fun t => (1 - ev t (1 - u * cst c⁻¹))⁻¹) (fun k => (1 - u * cst c⁻¹) ^ k) (by positivity) (p1 (p := p))
    (fun t k => by rw [map_pow, norm_pow]; gcongr; exact l t) fun t => by
      simpa only [map_pow] using hasSum_geometric_of_norm_lt_one ((l t).trans_lt p1)
  refine .of_mul_eq_one (cst c⁻¹ * v) (Lim.ext fun t => ?_)
  rw [← mul_assoc, map_mul, e, map_sub, map_one, sub_sub_cancel]
  exact mul_inv_cancel₀ fun z => ((l t).trans_lt p1).ne (by rw [map_sub, z]; simp)

theorem Lim.exists_lim_ev_eq_weightPow (hp : 2 < p) {w c : ℂ_[p]} (hw : ‖w‖ ≤ 1) (hc : IsInPowerDomain c) (u : Lim U 𝔓) (hu : ∀ t, IsInPowerDomain (ev t u))
    (h : ∀ t, ‖ev t u / c - 1‖ ≤ (p : ℝ)⁻¹) : ∃ v : Lim U 𝔓, ∀ t, ev t v = pw w (ev t u) := by
  have l (t) : ev t (u * cst c⁻¹ - 1) = ev t u / c - 1 := by simp [div_eq_mul_inv]
  obtain ⟨v, e⟩ := Lim.series (φ := fun t => pw w (ev t u / c)) (fun k => cst (p := p) ((descPochhammer ℂ_[p] k).eval w / k.factorial) * (u * cst c⁻¹ - 1) ^ k)
    (by positivity) (inv_lt_one_of_one_lt₀ (WeightCharacter.one_lt_sqrt p)) (fun t k => by rw [map_mul, map_pow, l]; exact WeightCharacter.norm_binom hp hw (h t) k) fun t => by
      simpa only [map_mul, map_pow, l, ev_cst, add_sub_cancel] using hasSum_binomial_weightPow hp hw (h t)
  refine ⟨v * cst (pw w c), fun t => ?_⟩
  rw [map_mul, e, ev_cst, ← weightPow_mul hp hw (CritCl.isPw_div_of_isPw (hu t) hc) hc, div_mul_cancel₀]
  exact fun z => ((h t).trans_lt p1).ne (by simp [z])

end ArtinAllFields.EF.An.CofactorAnalyticity
