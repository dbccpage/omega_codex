import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.MonoidAction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An.Crit
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc CritCl
variable {p N e : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s : Bool} {𝒱 : Weight N}
  {f g : Crit K s 𝒱} {x : GL (Fin N) K} {S : Finset (Emb p K)} {ω ω' : AffinoidPoint K N}

@[ext] theorem ext (h : ∀ ω, f ω = g ω) : f = g := Subtype.ext (funext h)
@[simp] theorem zero_apply : (0 : Crit K s 𝒱) ω = 0 := rfl
@[simp] theorem add_apply : (f + g) ω = f ω + g ω := rfl
@[simp] theorem sub_apply : (f - g) ω = f ω - g ω := rfl
@[simp] theorem smul_apply (Q : (NormalClosureIntegers K)[X]) : (Q • f) ω = Q.aeval ω.w * f ω := rfl

theorem le_cl (f : Crit K s 𝒱) (D) : (∀ ω, ‖f ω‖ ≤ 1) ∧ IsUniformLimitOn s 𝒱 (cmType K !s) D f := by
  obtain ⟨f, h⟩ := f
  show (∀ ω, ‖f ω‖ ≤ 1) ∧ IsUniformLimitOn s 𝒱 (cmType K !s) D f
  induction h using Submodule.span_induction with
  | mem _ h => exact ⟨h.1, fun ε pos => (h.2 ε pos).imp fun _ k => ⟨k.1, fun ω _ => k.2 ω⟩⟩
  | zero => exact ⟨fun _ => (C.Rec.padicComplexIntegers₄ p).zero_mem, .zero⟩
  | add _ _ _ _ h k => exact ⟨fun ω => CritCl.add_le (h.1 ω) (k.1 ω), h.2.add k.2⟩
  | smul Q _ _ h => exact ⟨fun ω => (C.Rec.padicComplexIntegers₄ p).mul_mem (CritCl.norm_aeval Q ω.le) (h.1 ω), h.2.smul Q⟩

theorem exists_iff {φ : AffinoidPoint K N → ℂ_[p]} : (∃ f : Crit K s 𝒱, ⇑f = φ) ↔
    (∀ ω, ‖φ ω‖ ≤ 1) ∧ ∀ ε > (0 : ℝ), ∃ g ∈ polys s 𝒱 (cmType K !s), ∀ ω, ‖φ ω - g ω‖ ≤ ε := by
  refine ⟨?_, fun h => ⟨⟨φ, Submodule.subset_span h⟩, rfl⟩⟩
  rintro ⟨f, rfl⟩
  simpa only [IsUniformLimitOn, true_implies] using le_cl f fun _ => True

theorem exists_of_cl {φ : AffinoidPoint K N → ℂ_[p]} (l : ∀ ω, ‖φ ω‖ ≤ 1) (h : IsUniformLimitOn s 𝒱 (cmType K !s) (fun _ => True) φ) : ∃ f : Crit K s 𝒱, ∀ ω, f ω = φ ω :=
  (exists_iff.2 ⟨l, by simpa only [IsUniformLimitOn, true_implies] using h⟩).imp fun _ => congrFun

theorem dvd_iff {a : NormalClosureIntegers K} : (∃ g, f = Polynomial.C a • g) ↔ ∀ ω, ‖f ω‖ ≤ ‖a.1‖ := by
  rw [← CritCl.norm_algebraMap_OK]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨g, rfl⟩ ω
    rw [smul_apply, Polynomial.aeval_C, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ((le_cl g ⊤).1 ω)
  obtain ⟨g, e⟩ := exists_of_cl (φ := fun ω => (algebraMap _ ℂ_[p] a)⁻¹ * f ω) (fun ω => by
    rw [norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ (h ω) (norm_nonneg _)) (const_mem (inv_mem (algebraMap_normalClosureIntegers_mem a)) _ (le_cl f _).2)
  refine ⟨g, ext fun ω => ?_⟩
  rw [smul_apply, Polynomial.aeval_C, e]
  by_cases z : algebraMap _ ℂ_[p] a = 0
  · simpa [z] using h ω
  · rw [mul_inv_cancel_left₀ z]
theorem pow_dvd_iff : (∃ g, f = p ^ e • g) ↔ ∀ ω, ‖f ω‖ ≤ (p : ℝ)⁻¹ ^ e := by
  have := dvd_iff (f := f) (a := (p ^ e : ℕ))
  simp only [← CritCl.norm_algebraMap_OK, map_natCast, Nat.cast_smul_eq_nsmul] at this
  rwa [Nat.cast_pow, norm_pow, np] at this
instance : IsAdicComplete (Ideal.span {(p : (NormalClosureIntegers K)[X])}) (Crit K s 𝒱) := by
  have key (f g : Crit K s 𝒱) (n : ℕ) : f ≡ g [SMOD (Ideal.span {(p : (NormalClosureIntegers K)[X])} ^ n • ⊤ : Submodule (NormalClosureIntegers K)[X] (Crit K s 𝒱))] ↔
      ∀ ω, ‖f ω - g ω‖ ≤ (p : ℝ)⁻¹ ^ n := by
    refine .trans ?_ (pow_dvd_iff (f := f - g))
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Submodule.mem_top, true_and, eq_comm]
  refine { haus' := fun f h => ext fun ω => ?_, prec' := fun f h => ?_ }
  · exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' tend fun n => (key _ _ n).1 (h n) ω))
  simp only [key] at h ⊢
  choose φ t using fun ω => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := (f · ω)) _ 1 (p1 (p := p)) fun n => by
    rw [one_mul, dist_eq_norm]; exact h n.le_succ ω)
  have l (n ω) : ‖f n ω - φ ω‖ ≤ (p : ℝ)⁻¹ ^ n := le_of_tendsto ((t ω).const_sub _).norm (Filter.eventually_atTop.2 ⟨n, fun _ k => h k ω⟩)
  have l' (n ω) := (norm_sub_rev _ _).trans_le (l n ω)
  obtain ⟨g, e⟩ := exists_of_cl (s := s) (𝒱 := 𝒱) (φ := φ) (fun ω => by simpa using CritCl.add_le ((l' 0 ω).trans_eq (pow_zero _)) ((le_cl (f 0) ⊤).1 ω)) <| .lim fun ε pos => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (p1 (p := p))
    exact ⟨_, (le_cl (f n) _).2, fun ω _ => (l' n ω).trans hn.le⟩
  exact ⟨g, by simpa only [e] using l⟩
theorem mem_fil : f ∈ fil s 𝒱 S ↔ ∀ ε > (0 : ℝ), ∃ g ∈ polys s 𝒱 S, ∀ ω : AffinoidPoint K N, ω.w = 0 → ‖f ω - g ω‖ ≤ ε := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  show IsUniformLimitOn s 𝒱 S (·.w = 0) f
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact .zero
  | add _ _ _ _ h k => exact h.add k
  | smul Q _ _ h => exact h.smul Q
theorem fil_mono : Monotone (fil (K := K) s 𝒱) := fun S T le f h => mem_fil.2 fun ε pos => (mem_fil.1 h ε pos).imp fun _ => And.imp_left fun m =>
  Submodule.span_mono (by rintro _ ⟨k, u, m, h, e⟩; exact ⟨k, u, m, fun σ n => h σ fun i => n (le i), e⟩) m
theorem fil_top : fil s 𝒱 (cmType K !s) = ⊤ := eq_top_iff.2 fun f _ => mem_fil.2 (le_cl f _).2
theorem X_mem_fil : (.X : (NormalClosureIntegers K)[X]) • f ∈ fil s 𝒱 S := mem_fil.2 (IsUniformLimitOn.zero.congr fun ω (h : ω.w = 0) => by simp [h])
theorem fil_sat (h : p • f ∈ fil s 𝒱 S) : f ∈ fil s 𝒱 S := by
  rw [← Nat.cast_smul_eq_nsmul (NormalClosureIntegers K)[X]] at h
  refine mem_fil.2 ((const_mem (inv_mem (natCast_mem (NormalClosureCoefficientField K) p)) _ (mem_fil.1 h)).congr fun ω _ => ?_)
  rw [smul_apply, map_natCast, inv_mul_cancel_left₀ p0]
theorem fil_closed (h : ∀ e : ℕ, ∃ g, f - p ^ e • g ∈ fil s 𝒱 S) : f ∈ fil s 𝒱 S := mem_fil.2 <| IsUniformLimitOn.lim fun ε pos => by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (p1 (p := p))
  obtain ⟨g, m⟩ := h n
  refine ⟨_, mem_fil.1 m, fun ω _ => ?_⟩
  rw [sub_apply, sub_sub_cancel]; exact (pow_dvd_iff.1 ⟨g, rfl⟩ ω).trans hn.le

variable [HasQuad K] (hp : 2 < p)
include hp

theorem of_gen (u) {m} (h : ∀ σ ∈ cmType K s, m σ = 0) : of s 𝒱 (gen s 𝒱 u m) ω = gen s 𝒱 u m ω.w ω.y := 
  Classical.epsilon_spec (exists_of_cl (gen_le (s := s) hp u m) (cl_gen u fun σ n => h σ (by simpa [cmType] using n))) ω
theorem of_top : of s 𝒱 (top s 𝒱) ω = top s 𝒱 ω.w ω.y := by
  refine Classical.epsilon_spec (exists_of_cl (s := s) (𝒱 := 𝒱) (φ := fun ω : AffinoidPoint K N => top s 𝒱 ω.w ω.y) (fun ω => ?_) ?_) ω
  · refine (C.Rec.padicComplexIntegers₄ p).mul_mem (CritCl.norm_weightPow_le_one hp ω.le (ω.isPw_prod_entry_zero_zero _)) (prod_mem fun σ _ => prod_mem fun i _ => pow_mem ?_ _)
    rw [Matrix.det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => y_le ω σ _ _)
  obtain ⟨u, n, e⟩ := 𝒱.exists_covec
  refine (cl_row (fun _ => ((u ⬝ᵥ 𝒱.vec : ℤ) : ℂ_[p])⁻¹ • fun i => (u i : ℂ_[p])) fun _ i =>
    (NormalClosureCoefficientField K).mul_mem (inv_mem (intCast_mem _ (u ⬝ᵥ 𝒱.vec))) (intCast_mem _ (u i))).congr fun ω _ => ?_
  simp only [smul_dotProduct, e, smul_eq_mul, inv_mul_cancel_left₀ ((Int.cast_ne_zero (α := ℂ_[p])).2 n), top]

theorem apply_mul (f : Crit K s 𝒱) {b : Mats K N} (hb : ∀ σ, (b σ).BlockTriangular id) (hw : ω'.w = ω.w) (hy : ω'.y = ω.y * b) :
    f ω' = pw ω.w (∏ σ ∈ cmType K !s, b σ 0 0) * (∏ σ, ∏ i, b σ i i ^ 𝒱.hw i) * f ω := (le_cl f _).2.apply_mul hp hb hw hy

theorem act_apply (hx : x ∈ mon K N) (f : Crit K s 𝒱) (ω) : act s 𝒱 x f ω = f (ω.mul x) := by
  choose A e using fun f : Crit K s 𝒱 => exists_of_cl (fun ω => (le_cl f ⊤).1 (ω.mul x)) ((le_cl f _).2.act hp hx (fun _ => id) (pw_prod_lin_mem_multiplierSubring hp hx _))
  exact Classical.epsilon_spec (p := fun A : Module.End (NormalClosureIntegers K)[X] (Crit K s 𝒱) => ∀ (f : Crit K s 𝒱) ω, A f ω = f (ω.mul x))
    ⟨⟨⟨A, fun _ _ => by ext; simp [e]⟩, fun _ _ => by ext; simp [e]⟩, e⟩ f ω
theorem isAct : IsAct (mon K N) fun x => act s 𝒱 x := by
  refine ⟨iwahori_le_monoid, fun _ => map_add _, fun f => ext fun ω => ?_, fun x hx y hy f => ext fun ω => ?_⟩
  · rw [act_apply hp (one_mem _)]
    exact congrArg _ (AffinoidPoint.ext (ω.mul_w 1) (funext fun σ => by simp [ω.mul_y (one_mem _), mats]))
  · rw [act_apply hp (mul_mem hx hy), act_apply hp hy, act_apply hp hx, ω.mul_mul hx hy]
theorem act_mem_fil (hx : x ∈ mon K N) (h : f ∈ fil s 𝒱 S) : act s 𝒱 x f ∈ fil s 𝒱 S := mem_fil.2 <|
  (IsUniformLimitOn.act hp hx (mem_fil.1 h) (by simp) (multiplierSubring_congr (one_mem _) fun ω (h : ω.w = 0) => by rw [h, pw0]; rfl)).congr fun ω _ => (act_apply hp hx f ω).symm

theorem act_centre {z : Kˣ} (hz : ‖(z : K)‖ ≤ 1) {Q} (h : Near K e (fun w => pw w (∏ σ ∈ cmType K !s, embIn ℂ_[p] σ z)) Q) (f : Crit K s 𝒱) :
    ∃ g, act s 𝒱 (dg N 0 z) f = (.C ((∏ σ, integralEmbedding σ (z : K)) ^ ∑ i, 𝒱.hw i) * Q) • f + p ^ e • g := by
  simp only [← sub_eq_iff_eq_add']
  refine pow_dvd_iff.2 fun ω => ?_
  have d : (dg N 0 z).val = .diagonal fun _ => (z : K) := rfl
  rw [sub_apply, act_apply hp (stepDiagonal_mem_monoid hz), apply_mul hp f (b := fun σ => .diagonal fun _ => embIn ℂ_[p] σ z)
    (fun _ => Matrix.blockTriangular_diagonal _) (ω.mul_w _) (by rw [ω.mul_y (stepDiagonal_mem_monoid hz), d]; ext σ i j; simp [mats, mul_comm]), smul_apply, map_mul, Polynomial.aeval_C]
  simp only [Matrix.diagonal_apply_eq, Finset.prod_pow_eq_pow_sum, Finset.prod_pow, ← CritCl.algebraMap_integralEmbedding _ hz, ← map_prod, ← map_pow]
  generalize (∏ σ, integralEmbedding σ (z : K)) ^ ∑ i, 𝒱.hw i = a
  rw [mul_comm (algebraMap _ _ a), ← sub_mul, ← sub_mul]
  simpa only [mul_one, map_prod, CritCl.algebraMap_integralEmbedding _ hz] using
    norm_mul_le_of_le (norm_mul_le_of_le (a₂ := algebraMap _ ℂ_[p] a) (r₂ := 1) (h _ ω.le) a.2.2) ((le_cl f ⊤).1 ω)

theorem act_ofRow (hx : x ∈ mon K N) (r) (h : ω.w = 0) : act s 𝒱 x (ofRow s 𝒱 r) ω = ofRow s 𝒱 (Matrix.vecMul r (rho 𝒱 x)) ω := by
  have val (r) (ω : AffinoidPoint K N) : ofRow s 𝒱 r ω = ∑ u, algebraMap _ ℂ_[p] (r u) * gen s 𝒱 u 0 ω.w ω.y :=
    (map_sum (AddMonoidHom.mk' (fun f : Crit K s 𝒱 => f ω) fun _ _ => add_apply) _ _).trans <| Finset.sum_congr rfl fun u _ => by
      rw [AddMonoidHom.mk'_apply, smul_apply, Polynomial.aeval_C, of_gen hp u (m := 0) fun _ _ => rfl]
  have m (σ) : mats x.val σ = (x.val.map (integralEmbedding σ)).map (algebraMap _ ℂ_[p]) :=
    Matrix.ext fun i j => (CritCl.algebraMap_integralEmbedding σ (mem_integral_iff_norm_le_one.1 (mon_le hx) i j)).symm
  have e (u) : gen s 𝒱 u 0 (ω.mul x).w (ω.mul x).y = ∑ v, algebraMap _ ℂ_[p] (rho 𝒱 x u v) * gen s 𝒱 v 0 ω.w ω.y := by
    have e (v) : algebraMap _ ℂ_[p] (rho 𝒱 x u v) = ∏ σ, 𝒱.ρ (mats x.val σ) (u σ) (v σ) := by
      simp only [m, ← 𝒱.map_ρ]; exact map_prod _ _ _
    simp only [e]
    rw [gen_mul hx, expand fun σ => 𝒱.ρ (mats x.val σ) (u σ), h, pw0, pw0]
  rw [act_apply hp hx, val, val]
  simp only [e, Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

end ArtinAllFields.EF.An.Crit
