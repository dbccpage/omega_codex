import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.PointwiseVanishing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.QuotientRing

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology TensorProduct FormsAsCovers.Infinity FormsAsCovers.Tests
open FormsAsCovers.Summit.Exact (TheoryConstantsCost Fit)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X aeval)
open FormsAsCovers.Infinity.Norm (Setup Twice twice_id twice_const)
open FormsAsCovers.Infinity.Norm.Setup (co_comp)
open FormsAsCovers.Near.Arch (value tendsto_value)
variable {P I σ : Type} [Divisors P] [Fintype σ]

section
variable {F : Setup (whole P)} (U : Ultrafilter P)

theorem value_aeval (y : σ → F.coords) (q : MvPolynomial σ ℝ) : Tendsto (aeval y q).1 (F.near F.z U) (𝓝 (aeval (value U ∘ y) q)) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; exact tendsto_const_nhds
  | add _ _ a b => rw [map_add, map_add]; exact a.add b
  | mul_X _ _ a => simp only [map_mul, MvPolynomial.aeval_X]; exact a.mul (tendsto_value ..)

theorem tendsto_centred (f : F.coords) : Tendsto (f - value U f • 1).1 (F.near F.z U) (𝓝 0) := (tendsto_sub_nhds_zero_iff.2 (tendsto_value U f)).congr (by simp)

theorem co_triple {l} {f g h : F.coords} (a : Tendsto f.1 l (𝓝 0)) (b : Tendsto g.1 l (𝓝 0)) (c : Tendsto h.1 l (𝓝 0)) : F.co l (f * g * h) = 0 := by
  have cube (s t : ℝ) : F.co l ((f + s • g + t • h) ^ 3) = 0 := by
    simpa using co_comp (f := f + s • g + t • h) (g := (f + s • g + t • h) ^ 3) ((a.add (b.const_mul s)).add (c.const_mul t)) ((twice_id.mul twice_id).mul twice_id) fun _ => pow_three' _
  refine (smul_eq_zero_iff_right (show (24 : ℝ) ≠ 0 by simp)).1 ?_
  have e : (24 : ℝ) • (f * g * h) = (f + (1 : ℝ) • g + (1 : ℝ) • h) ^ 3 + (f + (-1 : ℝ) • g + (-1 : ℝ) • h) ^ 3 - (f + (1 : ℝ) • g + (-1 : ℝ) • h) ^ 3 - (f + (-1 : ℝ) • g + (1 : ℝ) • h) ^ 3 := by
    ext; simp; ring
  simp only [← map_smul, e, map_sub, map_add, cube, add_zero, sub_zero]

def hess (F : Norm.Setup (whole P)) (U : Ultrafilter P) (u : P → ℂ) : ℂ ⊗[ℝ] F.Local (F.near F.z U) :=
  1 ⊗ₜ F.cls _ (X fun p => (u p).re) + Complex.I ⊗ₜ F.cls _ (X fun p => (u p).im)
end

theorem GreenClassMap.null_of_eval {C A : Type} [CommRing C] [Algebra ℂ C] [CommRing A] [Algebra ℂ A] {G : GreenClassMap C A} {ω} (h : ∀ k, G.eval (1 ⊗ₜ k * ω) = 0) : ω ∈ G.null := fun k => by
  induction k with
  | tmul a k => rw [tmul_eq_smul_one_tmul, smul_mul_assoc, map_smul, h, smul_zero]
  | add _ _ a b => rw [add_mul, map_add, a, b, add_zero]

namespace Scope
variable {S : Scope P I} {f : I → P → ℝ} {c : I → ℝ}

theorem sum_of_points (f : σ → S.reals) (Q : σ → S.normed)
    (h : ∀ i, ∃ τ ∈ (whole P).Div, ∃ L : ℝ, ∃ᶠ H in Polar.large P, ∀ F : Setup (whole P), F.z = S.z → F.H = H → ∀ U, Near.Arch.IsFinite F τ U →
      (∀ᶠ p in U, 0 < S.Δ (S.l i) p ∧ L * S.z p < S.W p) → ∀ t : σ → ℝ, (∀ s, Tendsto ((f s).1 i) U (𝓝 (t s))) → ∑ s, t s • F.cls (F.near F.z U) ((Q s).1 i) = 0) (k) :
    ∑ s, S.green (k * ComplexifiedQuotient.of _ (f s)) * ComplexifiedQuotient.of _ (Q s) = 0 := by
  suffices ∀ k, ∑ s, S.green (ComplexifiedQuotient.of _ k * ComplexifiedQuotient.of _ (f s)) * ComplexifiedQuotient.of _ (Q s) = 0 by
    obtain ⟨a, b, rfl⟩ := ComplexifiedQuotient.exists_eq k
    simp only [add_mul, smul_mul_assoc, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, this, smul_zero, add_zero]
  intro k
  simp only [← map_mul, green_of, fun s => cl_eq (moderate_reals (k * f s).2), ← map_sum]
  refine ComplexifiedQuotient.of_eq_zero.2 fun Δ g pos le => (nil_of_points (fun s => (k * f s).2) (Q · |>.2) (fun i => moderate_div g (S.l i)) (fun _ => pos _) fun i =>
    (h i).imp fun τ => .imp_right <| .imp fun L h => (h.and_eventually (eventually_all.2 fun s => eventually_coord (f s).2 i)).mono fun H ⟨h, co⟩ F ez e U fin on t lim => ?_).congr (by simp [var])
  have near s := (tendsto_value U ⟨_, co s F ez e⟩).mono_left (Near.Arch.le_near fin.1)
  obtain ⟨c, -, const⟩ := k.2.1.elim fun j le => (isCompact_closedBall (0 : ℝ) ((S.l i + 2) ^ j)).ultrafilter_le_nhds' (U.map (k.1 i))
    (univ_mem' (f := U.1) fun p => mem_closedBall_zero_iff.2 (le (i, p))) |>.imp fun _ => And.imp_left fun _ => trivial
  simp only [fun s => tendsto_nhds_unique (lim s) (Tendsto.mul (f := k.1 i) const (near s)), mul_smul, ← Finset.smul_sum,
    h F ez e U fin (on.mono fun p => .imp_left (·.trans_le (le _ p))) _ near, smul_zero]

theorem sum_of_local (x : σ → S.reals) (L : List (MvPolynomial σ ℝ × List (MvPolynomial σ ℝ)))
    (h : ∀ i (F : Setup (whole P)) U (y : σ → F.coords), (∀ s, (y s).1 = (x s).1 i) →
      (L.map fun t => aeval (value U ∘ y) t.1 • (t.2.map fun q => F.co (F.near F.z U) (aeval y q)).prod).sum = 0) (k) :
    (L.map fun t => S.green (k * ComplexifiedQuotient.of _ (aeval x t.1)) * (t.2.map fun q => S.green (ComplexifiedQuotient.of _ (aeval x q))).prod).sum = 0 := by
  simp only [← Fin.sum_univ_fun_getElem L] at h ⊢
  refine .trans ?_ (sum_of_points (fun s : Fin L.length => aeval x L[s.1].1) (fun s => (L[s.1].2.map fun q => var (moderate_reals (aeval x q).2)).prod) (fun i => ⟨0, zero_mem _, 0,
    ((eventually_all.2 fun s => eventually_coord (x s).2 i).mono fun H co F ez e U fin _ t lim => ?_).frequently⟩) k)
  · simp only [map_list_prod, List.map_map, Function.comp_def, green_of, ← cl_eq]
  let y s : F.coords := ⟨_, co s F ez e⟩
  have same (q : MvPolynomial σ ℝ) : (aeval x q).1 i = (aeval y q).1 := by induction q using MvPolynomial.induction_on <;> simp [*, y]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans (h i F U y fun _ => rfl)
  simp only [same] at lim
  rw [tendsto_nhds_unique (lim s) ((value_aeval U y _).mono_left (Near.Arch.le_near fin.1))]
  simp only [SubmonoidClass.coe_list_prod, Pi.list_prod_apply, map_list_prod, List.map_map, Function.comp_def, var, same, ← ez, Setup.co_apply]

theorem green_third (k f g h) : S.green k * S.green (f * g * h) + S.green (k * f * g) * S.green h + S.green (k * g * h) * S.green f + S.green (k * f * h) * S.green g =
    S.green (k * f) * S.green (g * h) + S.green (k * g) * S.green (f * h) + S.green (k * h) * S.green (f * g) := by
  have real {p : S.C → Prop} (x) (base : ∀ a, p (ComplexifiedQuotient.of _ a)) (step : ∀ a b (c : ℂ), p a → p b → p (a + c • b)) : p x :=
    let ⟨a, b, e⟩ := ComplexifiedQuotient.exists_eq x; e ▸ step _ _ _ (base a) (base b)
  induction f using real; rename_i f; induction g using real; rename_i g; induction h using real; rename_i h
  · have := sum_of_local ![f, g, h] [(1, [X 0 * X 1 * X 2]), (X 0 * X 1, [X 2]), (X 1 * X 2, [X 0]), (X 0 * X 2, [X 1]), (-X 0, [X 1 * X 2]), (-X 1, [X 0 * X 2]), (-X 2, [X 0 * X 1])]
      (fun _ F U y _ => by
        have near s := tendsto_centred U (y s)
        have := co_triple (near 0) (near 1) (near 2)
        simp [mul_sub, sub_mul] at this ⊢; linear_combination (norm := module) this) k
    simp [← mul_assoc] at this; linear_combination this
  all_goals
    rename_i a b c x y
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, map_add, map_smul]
    linear_combination (norm := module) x + c • y

theorem green_square (k f) : S.green k * S.green (f ^ 2) ^ 2 + 4 * S.green (k * f ^ 2) * S.green f ^ 2 = 4 * S.green (k * f) * S.green f * S.green (f ^ 2) := by
  have real (f : S.reals) := sum_of_local (fun _ : Unit => f) [(1, [X () ^ 2, X () ^ 2]), ((4 : ℕ) • X () ^ 2, [X (), X ()]), (-((4 : ℕ) • X ()), [X (), X () ^ 2])] (fun _ F U y _ => by
    have := Setup.co_sq (tendsto_centred U (y ()))
    simp [mul_sub, sub_mul, sq] at this ⊢
    simp only [Algebra.smul_def, map_mul, map_ofNat] at this ⊢; linear_combination this) k
  obtain ⟨a, b, rfl⟩ := ComplexifiedQuotient.exists_eq f
  replace real (t : ℝ) := real (a + t • b)
  have two (k x y : S.C) (t : ℂ) : S.green (k * (x + t • y) ^ 2) = S.green (k * x ^ 2) + (2 * t) • S.green (k * (x * y)) + t ^ 2 • S.green (k * y ^ 2) := by
    simp only [← map_smul, ← map_add]; congr 1; simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]; ring
  have one := two 1
  simp only [one_mul] at one
  simp only [List.map, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, map_neg, map_nsmul, map_pow, map_one, MvPolynomial.aeval_X, map_add, map_smul, ← Complex.coe_smul,
    mul_one, mul_neg, mul_smul_comm, two, one, mul_add] at real ⊢
  have z := real 0; have p := real 1; have q := real (-1); have r := real 2; have s := real (-2)
  push_cast at z p q r s
  refine smul_right_injective _ (show (24 : ℂ) ≠ 0 by simp) ?_
  simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat, map_neg, map_one, map_zero] at z p q r s ⊢
  generalize algebraMap ℂ S.A Complex.I = t
  linear_combination 6 * (t ^ 2 - 1) * (t ^ 2 - 4) * z - 4 * t * (t ^ 2 - 4) * ((t + 1) * p + (t - 1) * q) + t * (t ^ 2 - 1) * ((t + 2) * r + (t - 2) * s)

variable (S) in
def greens : GreenClassMap S.C S.A where
  a := S.green
  third := green_third
  square := green_square
  one f := by simpa [mul_comm] using sum_of_local (S := S) Empty.elim [(1, [1])] (by simp) f

theorem a_co {f} (h : f ∈ S.coords) : S.greens.a (S.co f) = S.clC fun i p => S.z p * f i p := by
  simp only [greens, co_eq h, map_add, map_smul, green_of, clC, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; rfl

theorem a_real (h : f ∈ S.reals) : S.greens.a (S.co fun i p => f i p) = S.cl fun i => S.z * f i := by rw [co_real h]; exact green_of _

theorem a_scalar (s : Slow S.l c) (f) : S.greens.a (S.co (fun i _ => c i) * f) = S.scalar c * S.greens.a f := by
  have real (f : S.reals) : S.green (ComplexifiedQuotient.of _ ⟨_, reals_slow s⟩ * ComplexifiedQuotient.of _ f) = S.scalar c * S.green (ComplexifiedQuotient.of _ f) := by
    rw [← map_mul, green_of, green_of, ← cl_smul s (moderate_reals f.2)]; exact congrArg _ (funext₂ fun _ _ => mul_left_comm ..)
  obtain ⟨a, b, rfl⟩ := ComplexifiedQuotient.exists_eq f
  simp only [greens, co_real (reals_slow s), mul_add, mul_smul_comm, map_add, map_smul, real]

theorem null_of_points {σ : Type} [Fintype σ] {f u : σ → I → P → ℂ} (hf : ∀ s, f s ∈ S.coords)
    (hu : ∀ s, (fun i p => (u s i p).re) ∈ moderate P S.l ∧ (fun i p => (u s i p).im) ∈ moderate P S.l)
    (h : ∀ i, ∃ τ ∈ (whole P).Div, ∃ L : ℝ, ∃ᶠ H in Polar.large P, ∀ F : Norm.Setup (whole P), F.z = S.z → F.H = H → ∀ U : Ultrafilter P, Near.Arch.IsFinite F τ U →
      (∀ᶠ p in U, 0 < S.Δ (S.l i) p ∧ L * S.z p < S.W p) → ∀ v : σ → ℂ, (∀ s, Tendsto (f s i) U (𝓝 (v s))) → ∑ s, v s • hess F U (u s i) = 0) :
    ∑ s, S.clC (u s) ⊗ₜ S.co (f s) ∈ S.greens.null := by
  have key (c : ℂ) := sum_of_points (S := S) (fun x : σ × Bool => ⟨_, (S.coords.smul_mem (hf x.1) (c * cond x.2 Complex.I 1)).1⟩) (fun x => cond x.2 (var (hu x.1).2) (var (hu x.1).1)) fun i =>
    (h i).imp fun τ => .imp_right <| .imp fun L h => (h.and_eventually (eventually_all.2 fun s => (eventually_coord (hf s).1 i).and (eventually_coord (hf s).2 i))).mono
      fun H ⟨h, co⟩ F ez e U fin on t lim => by
        obtain ⟨v, near⟩ : ∃ v : σ → ℂ, ∀ s, Tendsto (f s i) U (𝓝 (v s)) := ⟨_, fun s => (((tendsto_value U ⟨_, (co s).1 F ez e⟩).ofReal.add
          ((tendsto_value U ⟨_, (co s).2 F ez e⟩).ofReal.mul_const Complex.I)).mono_left (Near.Arch.le_near fin.1)).congr fun _ => Complex.re_add_im _⟩
        have val x : t x = (c * cond x.2 Complex.I 1 * v x.1).re := tendsto_nhds_unique (lim x) ((Complex.continuous_re.tendsto _).comp ((near _).const_mul _))
        refine .trans ?_ (congr(TensorProduct.lid ℝ _ (Complex.reLm.rTensor _ (c • $(h F ez e U fin on v near)))).trans (by simp))
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, val, hess, Finset.smul_sum, smul_add, smul_tmul', map_sum, map_add, LinearMap.rTensor_tmul, lid_tmul]
        exact Finset.sum_congr rfl fun _ _ => (add_comm ..).trans (by congr 2 <;> simp; ring)
  have parts {g} (h : g ∈ S.coords) : S.co g = ComplexifiedQuotient.of _ ⟨_, h.1⟩ - Complex.I • ComplexifiedQuotient.of _ ⟨_, (S.coords.smul_mem h Complex.I).1⟩ := by
    rw [co_eq h, sub_eq_add_neg, ← smul_neg, ← map_neg]; congr 3; ext; simp
  refine GreenClassMap.null_of_eval fun k => .trans ?_ (congr($(key 1 k) - Complex.I • $(key Complex.I k)).trans (by simp))
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← smul_mul_assoc, ← sub_mul, ← map_smul S.green, ← map_sub S.green]
  simp only [smul_mul_assoc, ← mul_smul_comm, ← mul_sub, one_mul, mul_smul, ← parts (S.coords.smul_mem (hf _) _)]
  simp [Finset.mul_sum, Fintype.sum_prod_type, GreenClassMap.eval, greens, clC, ← cl_eq, add_mul, mul_comm (S.green _), add_comm]

theorem twice_exp : Twice Real.exp Real.exp Real.exp := ⟨Real.hasDerivAt_exp, Real.hasDerivAt_exp, Real.continuous_exp⟩

theorem value_exp {F : Setup (whole P)} {U} {a b : F.coords} (e : ∀ p, b.1 p = Real.exp (a.1 p)) : value U b = Real.exp (value U a) ∨ ∀ f, F.co (F.near F.z U) f = 0 := by
  obtain bot | _ := (F.near F.z U).eq_or_neBot
  exacts [.inr fun f => (Setup.co_congr (g := 0) (by rw [bot]; exact eventually_bot)).trans (map_zero _),
    .inl (tendsto_nhds_unique (tendsto_value U b) ((tendsto_value U a).rexp.congr (e · |>.symm)))]

theorem bracket_exp {l r : S.reals} (eq : ∀ i p, r.1 i p = Real.exp (l.1 i p)) :
    ∀ g, S.greens.bracket (ComplexifiedQuotient.of _ r) g - 1 ⊗ₜ ComplexifiedQuotient.of _ r * S.greens.bracket (ComplexifiedQuotient.of _ l) g ∈ S.greens.null := by
  have real (g : S.reals) := sum_of_local ![l, r, g] [(1, [X 1 * X 2]), (-X 2, [X 1]), (-X 1, [X 2]), (-X 1, [X 0 * X 2]), (X 1 * X 2, [X 0]), (X 1 * X 0, [X 2])] fun i F U y e => by
    have e p : (y 1).1 p = Real.exp ((y 0).1 p) := by simp [e, eq]
    obtain v | v := value_exp (U := U) e
    swap; · simp [v]
    have rest := (twice_exp.sub (twice_const (value U (y 1)))).sub ((twice_const (value U (y 1))).mul (twice_id.sub (twice_const (value U (y 0)))))
    have near s := tendsto_centred U (y s)
    have := Setup.co_mul (f := y 1 - value U (y 1) • 1 - value U (y 1) • (y 0 - value U (y 0) • 1)) (((near 1).sub ((near 0).const_mul _)).trans (by simp)) (near 2)
      ((Setup.semi_comp (tendsto_value U (y 0)) (rest.mul rest).neg (by simp [v])).congr (.of_forall fun p => by simp [e, sq]))
    simp [mul_sub, sub_mul, mul_comm (y 2)] at this ⊢; linear_combination (norm := module) this
  refine fun g => GreenClassMap.null_of_eval fun k => ?_
  obtain ⟨a, b, rfl⟩ := ComplexifiedQuotient.exists_eq g
  have x := real a k; have y := real b k
  simp [GreenClassMap.bracket, GreenClassMap.eval, greens, mul_sub, mul_add, add_mul] at x y ⊢
  simp only [Algebra.smul_def]; linear_combination x + algebraMap ℂ S.A Complex.I * y

theorem flat_exp {l r : S.reals} (eq : ∀ i p, r.1 i p = Real.exp (l.1 i p)) : S.greens.flat (ComplexifiedQuotient.of _ r) (-S.greens.a (ComplexifiedQuotient.of _ l)) ∈ S.greens.null := by
  refine GreenClassMap.null_of_eval fun k => ?_
  have := sum_of_local ![l, r] [(X 1, [X 1]), (X 1, [X 1]), (-((2⁻¹ : ℝ) • 1), [X 1 * X 1]), (-X 1 ^ 2, [X 0])] (fun i F U y e => by
    have e p : (y 1).1 p = Real.exp ((y 0).1 p) := by simp [e, eq]
    obtain v | v := value_exp (U := U) e
    · simp [v, co_comp (tendsto_value U (y 0)) twice_exp e, co_comp (g := y 1 * y 1) (tendsto_value U (y 0)) (twice_exp.mul twice_exp) (by simp [e])]; module
    · simp [v]) k
  simp [GreenClassMap.flat, GreenClassMap.bracket, GreenClassMap.eval, greens, mul_sub, mul_add, ← Complex.coe_smul] at this ⊢
  simp only [mul_comm (S.green k), mul_comm (S.green (k * _))] at this
  linear_combination (norm := module) this

theorem isExp (h : f ∈ S.reals) (e : (fun i p => Real.exp (f i p)) ∈ S.reals) : letI r := S.co fun i p => (Real.exp (f i p) : ℝ); letI l := S.co fun i p => f i p
    (∀ g, S.greens.bracket r g - 1 ⊗ₜ r * S.greens.bracket l g ∈ S.greens.null) ∧ S.greens.flat r (-S.greens.a l) ∈ S.greens.null := by
  rw [co_real h, co_real e]
  exact ⟨bracket_exp fun _ _ => rfl, flat_exp fun _ _ => rfl⟩

end Scope
end FormsAsCovers.Summit.Height
