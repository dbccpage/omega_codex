import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.HighlyRamifiedCharacter
import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.Rigidity
import Gln.GaussianModel.RankTwo.Main

noncomputable section
namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open NumberField GaussianFoundations.Ideles Automorphic Standard Rankin
open Filter (atTop cofinite eventually_all eventually_ne_atTop)
open GaussianFoundations.HeckeCharacters₂ (Power)
open Complex (I)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {X : Twist f} {ψ : Hecke F} {v : Place F}

def traces (f : Eigenform F) (x : Power F) : ℂ := f.α x.1 ^ (x.2 : ℕ) + f.β x.1 ^ (x.2 : ℕ)

theorem ramanujan (n : ¬v.asIdeal ∣ f.level) : ‖f.α v‖ = 1 ∧ ‖f.β v‖ = 1 := (RankTwoForms.Main.riemann_hypothesis_gl2_cusp_forms F f).2.1 v n

variable (X) in
theorem hasProd_twist {s : ℂ} (l : 1 < s.re) : HasProd (fun v => RankTwoForms.Statement.eulerFactor 1 v (f.α v * X.value v) (f.β v * X.value v) s) (X.L s) :=
  (X.sums s l).tsum_eq ▸ hasProd_sym (Complex.ne_zero_of_one_lt_re l) (X.sums s l).summable

theorem twist_ne_zero (e : ∀ v : Place F, ψ.χ v.asIdeal = X.value v) {s : ℂ} (l : 1 ≤ s.re) : X.L s ≠ 0 := fun z => by
  obtain ⟨g, k⟩ := Opposite.exists_twist f ψ
  obtain ⟨L, d, prod, riemann⟩ := (RankTwoForms.Main.riemann_hypothesis_gl2_cusp_forms F g).1
  let P (v : Place F) (s : ℂ) := (1 - g.α v * (pnorm v : ℂ) ^ (-s)) * (1 - g.β v * (pnorm v : ℂ) ^ (-s))
  have dP (v) : Differentiable ℂ (P v) := by
    have := (differentiable_neg (𝕜 := ℂ)).const_cpow (.inl (Nat.cast_ne_zero.2 (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm v).ne_zero))
    exact ((this.const_mul _).const_sub 1).mul ((this.const_mul _).const_sub 1)
  have b (v) : ‖g.α v‖ ≤ 1 ∧ ‖g.β v‖ ≤ 1 := by by_cases m : v ∈ X.S; simp [k, e, Twist.value, m]; simp [k, ramanujan (X.out v m), ψ.norm_le]
  have := eq_of_far d ((Differentiable.fun_finsetProd fun v (_ : v ∈ primeFactors g.level) => dP v).mul X.entire) 1 (fun s l => ?_) s
  · linarith [riemann s (by linarith) (this.trans (mul_eq_zero_of_right _ z))]
  refine ((hasProd_subtype_iff_mulIndicator (s := {v : Place F | ¬v.asIdeal ∣ g.level}) (f := fun v => RankTwoForms.Statement.eulerFactor 1 v (g.α v) (g.β v) s)).1 (prod s l)).unique
    (((hasProd_subtype_iff_mulIndicator.1 ((primeFactors g.level).hasProd (P · s))).mul (hasProd_twist X l)).congr_fun fun v => ?_)
  have n : P v s ≠ 0 := mul_ne_zero (Complex.slitPlane_ne_zero (hasSum_term (b v).1 l v).2) (Complex.slitPlane_ne_zero (hasSum_term (b v).2 l v).2)
  simp only [← e, mul_comm _ (ψ.χ _), ← (k v).1, ← (k v).2, Set.mulIndicator_apply, eulerFactor_one, ← mul_inv, Finset.mem_coe, mem_primeFactors g.level_ne_bot, Set.mem_ofPred_eq]
  split_ifs
  exacts [(mul_inv_cancel₀ n).symm, (one_mul _).symm]

theorem twist_regular (d : X.Deep) (e : ∀ v : Place F, ψ.χ v.asIdeal = X.value v) : traces f * values ψ ∈ regular F := by
  obtain ⟨a, b⟩ := forall_and.1 fun v => show ‖f.α v * X.value v‖ ≤ 1 ∧ ‖f.β v * X.value v‖ ≤ 1 by
    by_cases m : v ∈ X.S; simp [Twist.value, m]; simp [← e, ramanujan (X.out v m), ψ.norm_le]
  have le {z : Place F → ℂ} (h : ∀ v, ‖z v‖ ≤ 1) (x : Power F) : ‖z x.1 ^ (x.2 : ℕ)‖ ≤ 1 := (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) (h _))
  rw [show traces f * values ψ = fun x => (f.α x.1 * X.value x.1) ^ (x.2 : ℕ) + (f.β x.1 * X.value x.1) ^ (x.2 : ℕ) by ext; simp [traces, values, e, mul_pow, add_mul]]
  refine mem_regular (fun x => norm_add_le_of_le (le a x) (le b x)) (fun s => (X.entire.analyticAt s).meromorphicAt) (fun s l => ?_) ?_
  · rw [(hasProd_twist X l).unique (((hasProd_term a l).mul (hasProd_term b l)).congr_fun fun v => eulerFactor_one ..), ← Complex.exp_add,
      ← (summable_term (le a) l).tsum_add (summable_term (le b) l)]
    simp only [term, add_div]
  obtain ⟨c, n, ρ, shifts⟩ := exists_shifts f
  obtain ⟨μ, type⟩ := exists_type X.dual.χ
  filter_upwards [eventually_all.2 fun i => eventually_ne_atTop (ρ i + μ i.1).im] with t high
  have step := (shifts X μ d type).step (t * I + 2)
  rw [add_sub_cancel_right] at step
  exact ⟨X.entire.analyticAt _, left_ne_zero_of_mul (step.trans_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero n (pow_ne_zero _ (Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 X.ne))))
    (Finset.prod_ne_zero_iff.2 fun i _ z => high i (by simp [← sub_eq_zero.1 z]))) (twist_ne_zero e (by simp))) ((map_ne_zero _).2 (twist_ne_zero e (by simp)))))⟩

variable (f) in
theorem exists_regular : ∃ ψ : Hecke F, (∀ v : Place F, ¬v.asIdeal ∣ f.level → IsCoprime v.asIdeal ψ.𝔪) ∧
    ∀ φ : Hecke F, φ.𝔪 ∣ f.level → traces f * values (ψ * φ) ∈ regular F := by
  obtain ⟨X, d, only⟩ := exists_deep f
  obtain ⟨ψ, e⟩ := d.exists_hecke
  refine ⟨ψ, fun v n => (ψ.ne_zero_iff.1 (by simp [e, Twist.value, mt (only v) n])).2, fun φ k => ?_⟩
  have le (v) : absAt v f.level ≤ absAt v φ.𝔪 := by
    obtain ⟨𝔡, e⟩ := k
    rw [e, absAt_mul φ.ne_bot (right_ne_zero_of_mul (e ▸ f.level_ne_bot))]; exact mul_le_of_le_one_right (absAt_pos ..).le (absAt_le_one ..)
  let Y : Twist f := ⟨X.𝔠, X.ne, X.le, X.χ * idelic φ, fun {u} h => by
    simp [X.kills h, arch_eq_one_iff.1 h.1, idelic_of_congr φ (fun v => (h.2 v).1) fun v => (h.2 v).2.trans ((X.le v).trans (le v))]⟩
  have mul (c) : Y.χ c = X.χ c * idelic φ c := rfl
  refine twist_regular (X := Y) (fun v m => ?_) fun v => ?_
  · obtain ⟨small, u, e, l, n⟩ := d v m
    exact ⟨small, u, e, l, by rwa [mul, idelic_local φ e (l.trans (small.trans (Twist.sq_level_le.trans (le v)))), mul_one]⟩
  rw [GaussianFoundations.Statement.Hecke.mul_χ, e, Twist.value, Twist.value, mul, show Y.S = X.S from rfl]
  split_ifs with m
  · simp
  · rw [← idelic_prime φ fun d => X.out v m (d.trans k)]; rfl

theorem form_known (n : ¬v.asIdeal ∣ f.level) {𝔫 : Ideal (𝓞 F)} (o : ¬v.asIdeal ∣ 𝔫) :
    ∃ ψ : Hecke F, IsCoprime v.asIdeal ψ.𝔪 ∧ ∀ φ : Hecke F, φ.𝔪 ∣ 𝔫 → traces f * values (ψ * φ) ∈ known v := by
  have sub {x} (h : RankTwoForms.Statement.InCompletion (f.level * 𝔫) x) : RankTwoForms.Statement.InCompletion f.level x :=
    h.imp_right fun h v => (h v).imp fun _ h => ⟨Ideal.le_of_dvd (dvd_mul_right ..) h.1, h.2⟩
  obtain ⟨ψ, c, h⟩ := exists_regular { f with
    level := f.level * 𝔫
    level_ne_bot := mul_ne_zero f.level_ne_bot fun e => o (e ▸ dvd_zero _)
    right := fun g k h => f.right g k fun i j => (h i j).imp sub sub
    hecke := fun v ϖ n => f.hecke v ϖ fun d => n (d.mul_right _)
    det := fun v ϖ n => f.det v ϖ fun d => n (d.mul_right _) }
  replace c := c v (v.prime.not_dvd_mul n o)
  refine ⟨ψ, c, fun φ d => ⟨mul_mem (add_mem (mem_waves (ramanujan n).1) (mem_waves (ramanujan n).2)) (mem_waves ((ψ * φ).norm_eq _ v.ne_bot
    (GaussianFoundations.Statement.Hecke.coprime_inf.2 ⟨c, isCoprime_place.2 fun k => o (k.trans d)⟩))), _, fun η u => ?_, .of_forall fun _ _ => rfl⟩⟩
  rw [values_mul, mul_assoc, mul_assoc, ← values_mul, ← values_mul]
  exact h (φ * η) (by simpa [u] using d.mul_left _)

end FiniteCoverTheory.Forms.AllPrimesCuspForms
