import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Derivations

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
theorem de_succ_eq_bracket {k : Type} [Field k] {α β : k} {r} (μ : Fin r → k) (B j x) : de α β μ B (j + 1) x = (fun a => D0 α β (de α β μ B j x a) + μ a • de α β μ B j x a) - de α β μ B j (fun a => D0 α β (x a) + μ a • x a) - (β - α) • de α β μ B j x := funext fun a => by
  have := congrFun₂ (Tm_add_mul (α := α) (β := β) (κ := β - α) (μ := μ) (ν := μ) (ω := 0) (p := (Tm α β (β - α) μ μ)^[j] B) 0 (replicateCol (Fin 1) x)) a 0
  simp only [de, Function.iterate_succ_apply', j.succ_ne_zero, if_false, add_zero, ← a0_eq_D0, ← aw_eq_X_mul_dw, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, map_add]
  change a0 α β ((_ *ᵥ x) a) + (μ a - 0 - _) • (_ *ᵥ x) a = (_ *ᵥ x) a + (_ *ᵥ fun b => a0 α β (x b) + (μ b - 0 - 0) • x b) a at this
  simp only [sub_zero, add_zero] at this
  split_ifs
  · simp only [a0_aw_comm, map_smul, map_add, Pi.zero_apply]; linear_combination (norm := module) -this
  · simp only [Pi.zero_apply, map_zero]; linear_combination (norm := module) -this
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {E c c' e e' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧} {G : Subgroup (MulAut Q)} {L : (Q → ℂ_[p]) → Q → ℂ_[p]} {α β : ℂ_[p]} {θ d : MulAut Q →₀ ℂ_[p]}
variable (U L) in
def Lo : Prop := ∀ a, IsPolynomialAlongLayer a → IsPolynomialAlongLayer (L a) ∧ ((∀ y ∉ U, a y = 0) → ∀ y ∉ U, L a y = 0) ∧ ∀ b (t : ℂ_[p]), IsPolynomialAlongLayer b → IsPolynomialAlongLayer (t • a + b) ∧ L (t • a + b) = t • L a + L b
def IsCoefficientwiseImage (L : (Q → ℂ_[p]) → Q → ℂ_[p]) (c c' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧) : Prop := ∀ i n j, IsPolynomialAlongLayer (xt i n j c) ∧ xt i n j c' = L (xt i n j c)
theorem Lo.ax (h : Lo U L) (q : ∀ i n j, IsPolynomialAlongLayer (xt i n j c)) (a : ActsOnCoefficients L c c') : IsCoefficientwiseImage L c c' := fun i n j => ⟨q i n j, funext fun y => by
  by_cases w : y ∈ U
  · exact (extendByZero_apply_coe₂ i n j ⟨y, w⟩).trans (a i n j ⟨y, w⟩)
  · rw [extendByZero_apply_of_not_mem₂ _ _ _ w, (h _ (q i n j)).2.1 (fun _ => extendByZero_apply_of_not_mem₂ _ _ _) y w]⟩
theorem IsCoefficientwiseImage.ac (a : IsCoefficientwiseImage L c c') : ActsOnCoefficients L c c' := fun i n j y => (extendByZero_apply_coe₂ ..).symm.trans (congrFun (a i n j).2 y)
def Lo.g (h : Lo U L) (z : IsPolynomialAlongLayer (0 : Q → ℂ_[p])) : Submodule ℂ_[p] ((Q → ℂ_[p]) × (Q → ℂ_[p])) :=
  have o : L 0 = 0 := by simpa using ((h 0 z).2.2 0 1 z).2
  ⟨⟨⟨{x | IsPolynomialAlongLayer x.1 ∧ x.2 = L x.1}, fun {a b} u v => by simpa [u.2, v.2, eq_comm] using (h _ u.1).2.2 _ 1 v.1⟩, z, o.symm⟩, fun t a u => by simpa [u.2, o, eq_comm] using (h _ u.1).2.2 _ t z⟩
variable (h : Lo U L) (a : IsCoefficientwiseImage L c c')
include h a
theorem IsCoefficientwiseImage.z : IsPolynomialAlongLayer (0 : Q → ℂ_[p]) := by simpa using ((h _ (a 0 0 0).1).2.2 _ (-1) (a 0 0 0).1).1
theorem IsCoefficientwiseImage.sub (b : IsCoefficientwiseImage L e e') : IsCoefficientwiseImage L (c - e) (c' - e') := fun i n j => by simp only [map_sub]; exact sub_mem (show (_, _) ∈ h.g (a.z h) from a i n j) (show (_, _) ∈ h.g (a.z h) from b i n j)
theorem IsCoefficientwiseImage.add (b : IsCoefficientwiseImage L e e') : IsCoefficientwiseImage L (c + e) (c' + e') := fun i n j => by simp only [map_add]; exact add_mem (show (_, _) ∈ h.g (a.z h) from a i n j) (show (_, _) ∈ h.g (a.z h) from b i n j)
theorem IsCoefficientwiseImage.mul (f : PolynomialPowerSeries ℂ_[p]⟦X⟧) : IsCoefficientwiseImage L (f • c) (f • c') := fun i n j => by
  have : ∑ e ∈ Finset.HasAntidiagonal.antidiagonal j, ∑ b ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i, cf a.1 b.1 e.1 f • (xt a.2 b.2 e.2 c, xt a.2 b.2 e.2 c') ∈ h.g (a.z h) :=
    sum_mem fun _ _ => sum_mem fun _ _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (a ..)
  simpa only [xt_mul_eq_sum_antidiagonal, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk] using And.intro this.1 this.2
omit h a [TopologicalSpace Q] in
theorem xt_D0_and_xt_aw (i n j) : xt i n j (a0 α β ∘ c) = (i * α + j * β) • xt i n j c + (n + 1 : ℂ_[p]) • xt i (n + 1) j c ∧ xt i n (j + 1) (aw ∘ c) = (i + 1 : ℂ_[p]) • xt (i + 1) n j c ∧ xt i n 0 (aw ∘ c) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext y <;> by_cases w : y ∈ U <;> first | (lift y to U using w; simp [extendByZero_apply_coe₂, a0_eq_D0, aw_eq_X_mul_dw]) | simp [extendByZero_apply_of_not_mem₂ _ _ _ w]
theorem IsCoefficientwiseImage.d0 : IsCoefficientwiseImage L (a0 α β ∘ c) (a0 α β ∘ c') := fun i n j => by
  simp only [(xt_D0_and_xt_aw i n j).1]; exact add_mem ((h.g (a.z h)).smul_mem _ (show (_, _) ∈ h.g (a.z h) from a i n j)) ((h.g (a.z h)).smul_mem _ (show (_, _) ∈ h.g (a.z h) from a i (n + 1) j))
theorem IsCoefficientwiseImage.w : IsCoefficientwiseImage L (aw ∘ c) (aw ∘ c') := fun i n j => by
  cases j with
  | zero => simp only [(xt_D0_and_xt_aw (α := 0) (β := 0) i n 0).2.2]; exact (h.g (a.z h)).zero_mem
  | succ j => simp only [(xt_D0_and_xt_aw (α := 0) (β := 0) i n j).2.1]; exact (h.g (a.z h)).smul_mem _ (show (_, _) ∈ h.g (a.z h) from a (i + 1) n j)
omit h a
variable [IsTopologicalGroup Q] (H : AdK p G) (o : IsOpen (U : Set Q))
include H o
theorem lo_lw_of_support_subset (m : ∀ k ∈ θ.support, k ∈ G) : Lo U (lw θ) := fun a q => by
  obtain ⟨A, e⟩ := exists_end_eq_logCombination H m
  have u : IsPolynomialAlongLayer (A ⟨a, q⟩).1 := (A ⟨a, q⟩).2
  rw [e] at u
  refine ⟨u, fun z y w => ?_, fun b t r => ⟨(adP H).add_mem ((adP H).smul_mem t q) r, ?_⟩⟩
  swap
  · have := e (t • ⟨a, q⟩ + ⟨b, r⟩)
    rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, e, e] at this
    exact this.symm
  simp only [lw, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_eq_zero fun k s => by rw [log_apply_eq_zero_of_not_mem H (m k s) o z w, smul_zero]
variable (m : ∀ k ∈ θ.support ∪ d.support, k ∈ G)
include m
theorem lo_lw_and_lo_ad (j) : Lo U (lw θ) ∧ Lo U (ad θ d α β j) := by
  have t := lo_lw_of_support_subset H o fun k s => m k (Finset.mem_union_left _ s)
  refine ⟨t, ?_⟩
  induction j with
  | zero => exact lo_lw_of_support_subset H o fun k s => m k (Finset.mem_union_right _ s)
  | succ j I =>
    intro a q
    simp only [ad, Function.iterate_succ_apply', br, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at I ⊢
    refine ⟨(adP H).add_mem (sub_mem (t _ (I a q).1).1 (I _ (t a q).1).1) ((adP H).smul_mem _ (I a q).1), fun z y w => ?_, fun b s r => ⟨((t a q).2.2 b s r).1, ?_⟩⟩
    · rw [(t _ (I a q).1).2.1 ((I a q).2.1 z) y w, (I _ (t a q).1).2.1 ((t a q).2.1 z) y w, (I a q).2.1 z y w]; simp
    · rw [((I a q).2.2 b s r).2, ((t a q).2.2 b s r).2, ((t _ (I a q).1).2.2 _ s (I b r).1).2, ((I _ (t a q).1).2.2 _ s (t b r).1).2]; module
theorem ax_ad_eq_de {r} {b : Fin r → _} {μ B} (q : ∀ c ∈ PlaneCocycles E, ∀ i n j, IsPolynomialAlongLayer (xt i n j c)) (s : Ba θ d α β E b μ B) (l : _) (el : l = Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) b) :
    (∀ x, IsCoefficientwiseImage (lw θ) (l x) (a0 α β ∘ l x - l fun a => D0 α β (x a) + μ a • x a)) ∧ ∀ j x, IsCoefficientwiseImage (ad θ d α β j) (l x) ((if j = 0 then aw ∘ l x else 0) - (-1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) ^ j • l (de α β μ B j x)) := by
  have t := (lo_lw_and_lo_ad (α := α) (β := β) H o m 0).1
  have z {L : (Q → ℂ_[p]) → _} (h : Lo U L) : IsCoefficientwiseImage (U := U) L 0 0 := fun i n j => by rw [map_zero]; exact (h.g (adP H).zero_mem).zero_mem
  have S {L : (Q → ℂ_[p]) → _} (h : Lo U L) {b' : Fin r → U → _} (a : ∀ i, ActsOnCoefficients L (b i) (b' i)) (x : Fin r → _) : IsCoefficientwiseImage L (l x) (∑ i, x i • b' i) := by
    rw [el, Fintype.linearCombination_apply]
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => exact z h
    | insert i u w I => rw [Finset.sum_insert w, Finset.sum_insert w]; exact ((h.ax (q _ (s.2.1.le (Submodule.subset_span ⟨i, rfl⟩))) (a i)).mul h _).add h I
  have T (x) : IsCoefficientwiseImage (lw θ) (l x) (a0 α β ∘ l x - l fun a => D0 α β (x a) + μ a • x a) := by
    convert S t (fun i => (s.2.2 i).1) x using 1
    ext1 y
    simp only [el, Fintype.linearCombination_apply, Pi.sub_apply, Function.comp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, a0_mul₂, ← a0_eq_D0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Algebra.smul_def]; ring
  refine ⟨T, fun j => ?_⟩
  induction j with
  | zero =>
    intro x
    convert S (lo_lw_and_lo_ad (α := α) (β := β) H o m 0).2 (fun i => (s.2.2 i).2) x using 1
    ext1 y
    simp only [el, de, Fintype.linearCombination_apply, Pi.sub_apply, Pi.add_apply, Function.comp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, aw_mul, ← aw_eq_X_mul_dw, if_true, pow_zero, one_mul, Function.iterate_zero, id,
      mulVec, dotProduct, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (x _), mul_assoc]; ring
  | succ j I =>
    intro x i n e
    have A := (lo_lw_and_lo_ad (α := α) (β := β) H o m j).2
    have h1 := ((show IsCoefficientwiseImage (lw θ) (if j = 0 then aw ∘ l x else 0) (if j = 0 then aw ∘ _ else 0) by split_ifs; exacts [(T x).w t, z t]).sub t ((T (de α β μ B j x)).mul t ((-1) ^ j)) i n e).2
    have h2 := (((I x).d0 (α := α) (β := β) A).sub A (I fun a => D0 α β (x a) + μ a • x a) i n e).2
    refine ⟨(T x i n e).1, ?_⟩
    rw [ad, Function.iterate_succ_apply', ← ad]
    simp only [br, Pi.add_apply, Pi.smul_apply]
    rw [← (I x i n e).2, ← (T x i n e).2, ← h1, ← h2, ← map_smul (xt i n e), ← map_sub, ← map_add, de_succ_eq_bracket, map_sub l, map_sub l, LinearMap.map_smul_of_tower]
    congr 1
    ext1 y
    have (f : PolynomialPowerSeries ℂ_[p]⟦X⟧) : a0 α β ((-1) ^ j * f) = (-1) ^ j * a0 α β f := by rcases neg_one_pow_eq_or (PolynomialPowerSeries ℂ_[p]⟦X⟧) j with u | u <;> simp [u]
    by_cases u : j = 0 <;> simp only [u, j.succ_ne_zero, if_true, if_false, zero_add, one_ne_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Function.comp, smul_eq_mul, map_sub, map_zero, this, a0_aw_comm, pow_zero, one_mul] <;> simp only [Algebra.smul_def] <;> ring
end ProPGrothendieck.SO.P
