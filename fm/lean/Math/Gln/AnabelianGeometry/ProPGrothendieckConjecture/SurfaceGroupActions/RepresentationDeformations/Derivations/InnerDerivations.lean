import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter B
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q} {σ n : Type}
theorem iteratedDifference_concat_eq_sub {Q A : Type} [Monoid Q] [CommRing A] (l : List Q) (x : Q) (f : Q → A) : IteratedDifference₂ (l ++ [x]) f = IteratedDifference₂ l ((fun y => f (x * y)) - f) := by
  induction l with
  | nil => rfl
  | cons z l i => simp only [List.cons_append, IteratedDifference₂, i]
theorem kf_df {c} {f : X.F} (h : IsKilledByAugmentationPower O (c + 1) f) {x} (m : x ∈ O) : IsKilledByAugmentationPower O c ((fun y => f (x * y)) - f) :=
  ⟨(h.1.comp (continuous_const_mul x)).sub h.1, fun l u v => iteratedDifference_concat_eq_sub l x f ▸ h.2 _ (by simp [u]) fun z w => (List.mem_append.1 w).elim (v z) fun e => List.mem_singleton.1 e ▸ m⟩
theorem polynomial_mul_of_add_eq (k) : ∀ c d (f h : X.F), c + d = k → IsKilledByAugmentationPower O c f → IsKilledByAugmentationPower O d h → IsKilledByAugmentationPower O k (f * h) := by
  induction k with
  | zero => intro c d f h e a b; obtain rfl : c = 0 := by omega
            rw [show f = 0 from a.2 [] rfl (by simp), zero_mul]; exact (evP O 0).zero_mem
  | succ k i =>
    rintro (_ | c) (_ | d) f h e a b
    any_goals rw [show f = 0 from a.2 [] rfl (by simp), zero_mul]; exact (evP O _).zero_mem
    · rw [show h = 0 from b.2 [] rfl (by simp), mul_zero]; exact (evP O _).zero_mem
    refine ⟨a.1.mul b.1, fun l u v => ?_⟩
    obtain rfl | ⟨l, x, rfl⟩ := l.eq_nil_or_concat'
    · simp at u
    have m := v x (by simp)
    rw [iteratedDifference_concat_eq_sub, show (fun y => (f * h) (x * y)) - f * h = ((fun y => f (x * y)) - f) * ((fun y => h (x * y)) - h + h) + f * ((fun y => h (x * y)) - h) from funext fun y => by simp; ring]
    exact ((evP O k).add_mem (i c (d + 1) _ _ (by omega) (kf_df a m) ((evP O _).add_mem (polynomialOnSubgroup_mono (kf_df b m) le_rfl d.le_succ) b)) (i (c + 1) d _ _ (by omega) a (kf_df b m))).2 l
      (by simpa using u) fun z w => v z (by simp [w])
variable (O) in
def kfS : Submodule ℂ_[p] X.F where
  carrier := {f | ∃ c, IsKilledByAugmentationPower O c f}
  zero_mem' := ⟨0, (evP O 0).zero_mem⟩
  add_mem' := fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, (evP O _).add_mem (polynomialOnSubgroup_mono a le_rfl (by omega)) (polynomialOnSubgroup_mono b le_rfl (by omega))⟩
  smul_mem' r _ := fun ⟨c, a⟩ => ⟨c, (evP O c).smul_mem r a⟩
theorem kf_cm {κ : Type} [Finite κ] {u : κ → X.F} (h : ∀ k, u k ∈ kfS O) : ∀ᶠ c in atTop, ∀ k, IsKilledByAugmentationPower O c (u k) :=
  eventually_all.2 fun k => let ⟨c, a⟩ := h k; (eventually_ge_atTop c).mono fun _ b => polynomialOnSubgroup_mono a le_rfl b
open Classical in
theorem kf_co {κ : Type} [Fintype κ] (u v : κ → PS p σ) (I) : (∑ k, u k * v k) I = ∑ j : κ × Finset.HasAntidiagonal.antidiagonal I, u j.1 j.2.1.1 * v j.1 j.2.1.2 := by
  show MvPowerSeries.coeff I (∑ k, u k * v k) = _
  rw [map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ => by rw [MvPowerSeries.coeff_mul, ← Finset.sum_coe_sort]; rfl
theorem map_cocycle_value {G A B : Type} [Group G] [AddCommGroup A] [AddCommGroup B] {g : ℕ} (f : A →+ B) (c : G → G → A) (a b : Fin g → G) : f (cv c a b) = cv (fun x y => f (c x y)) a b := by
  simp [cv]
theorem kf_ci (c : X.Q → X.Q → PS p σ) (a b : Fin X.g → X.Q) (I) : cv c a b I = cv (fun x y => c x y I) a b := map_cocycle_value (MvPowerSeries.coeff I).toAddMonoidHom c a b
theorem coefficient_operator_leibniz_and_cocycle_value (ka : OperatorOnTwoVariableFunctions) {ν T} (nt : IsNaturalTensorDerivation X.χ 0 ν) (o : IsInducedOperator ν T) (oO : IsOpen (O : Set X.Q)) {κ : Type} [Fintype κ] {u v : κ → X.Q → PS p σ}
    (a : ∀ k, u k ∈ evR X σ (kfS O) ∧ v k ∈ evR X σ (kfS O)) :
    (∀ f ∈ evR X σ (kfS O), (∀ x y, f (x * y) = ∑ k, u k x * v k y) → ∀ x y, M.cf T f (x * y) = ∑ k, M.cf T (u k) x * v k y + ∑ k, u k x * M.cf T (v k) y) ∧
    (IsTrivialActionTwoCocycle (fun x y => ∑ k, u k x * v k y) → cv (fun x y => ∑ k, M.cf T (u k) x * v k y + ∑ k, u k x * M.cf T (v k) y) X.a X.b = 0) := by
  classical
  have k := fun I => (kf_cm fun j : κ × Finset.HasAntidiagonal.antidiagonal I => (a j.1).1 j.2.1.1).and (kf_cm fun j : κ × Finset.HasAntidiagonal.antidiagonal I => (a j.1).2 j.2.1.2)
  have e : ∀ I x y, (∑ k, M.cf T (u k) x * v k y + ∑ k, u k x * M.cf T (v k) y) I = _ := fun I x y =>
    (congrArg₂ (· + ·) (kf_co _ _ I) (kf_co _ _ I)).trans Finset.sum_add_distrib.symm
  refine ⟨fun f b d x y => funext fun I => ?_, fun d => funext fun I => ?_⟩
  · obtain ⟨c, ⟨s, t⟩, r⟩ := ((k I).and (kf_cm fun _ : Unit => b I)).exists
    exact ((ka p X 0 ν T O c _ _ _ nt o oO fun j => ⟨s j, t j⟩).1 _ (r ()) (fun x y => (congrFun (d x y) I).trans (kf_co _ _ I)) x y).trans (e I x y).symm
  · obtain ⟨c, s, t⟩ := (k I).exists
    have := (ka p X 0 ν T O c _ _ _ nt o oO fun j => ⟨s j, t j⟩).2 rfl fun x y z => by
      have w := fun x y => kf_co (fun k => u k x) (fun k => v k y) I
      exact (congrArg₂ (· + ·) (w _ _) (w _ _)).symm.trans ((congrFun (d x y z) I).trans (congrArg₂ (· + ·) (w _ _) (w _ _)))
    rw [kf_ci]
    refine .trans ?_ this
    congr 1
    exact funext₂ (e I)
variable [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
theorem matrix_mul_mem_and_operator_leibniz {T : X.F →ₗ[ℂ_[p]] X.F} (h : ∀ c f g, IsKilledByAugmentationPower O c f → IsKilledByAugmentationPower O c g → T (f * g) = T f * g + f * T g) {U V : X.Q → Matrix n n (PS p σ)}
    (a : U ∈ evM X σ n (kfS O)) (b : V ∈ evM X σ n (kfS O)) : U * V ∈ evM X σ n (kfS O) ∧ cw T (U * V) = cw T U * V + U * cw T V := by
  classical
  have e : ∀ k l I, (fun q => (U * V) q k l I) = ∑ j : n × Finset.HasAntidiagonal.antidiagonal I, (fun q => U q k j.1 j.2.1.1) * fun q => V q j.1 l j.2.1.2 := fun k l I =>
    funext fun q => (kf_co _ _ I).trans (by rw [Finset.sum_apply]; rfl)
  refine ⟨fun k l I => e k l I ▸ Submodule.sum_mem _ fun j _ => let ⟨c, s⟩ := a k j.1 j.2.1.1; let ⟨d, t⟩ := b j.1 l j.2.1.2; ⟨_, polynomial_mul_of_add_eq _ c d _ _ rfl s t⟩,
    funext fun q => Matrix.ext fun k l => funext fun I => ?_⟩
  refine .trans ?_ ((congrArg₂ (· + ·) (kf_co _ _ I) (kf_co _ _ I)).trans Finset.sum_add_distrib.symm).symm
  show T (fun q => (U * V) q k l I) q = _
  rw [e, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, s⟩ := a k j.1 j.2.1.1
  obtain ⟨d, t⟩ := b j.1 l j.2.1.2
  exact congrFun (h (c + d) _ _ (polynomialOnSubgroup_mono s le_rfl (by omega)) (polynomialOnSubgroup_mono t le_rfl (by omega))) q
section
variable {A : Type} [CommRing A]
def dualNumberMatrix₂ (a b : Matrix n n A) : Matrix n n (DualNumber A) := .of fun k l => ⟨a k l, b k l⟩
omit [DecidableEq n] [Fintype n] in
theorem dualNumberMatrix_fst_snd (a b : Matrix n n A) (k l) : (dualNumberMatrix₂ a b k l).fst = a k l ∧ (dualNumberMatrix₂ a b k l).snd = b k l := ⟨rfl, rfl⟩
omit [DecidableEq n] in
theorem dualNumberMatrix_mul (a b c d : Matrix n n A) : dualNumberMatrix₂ a b * dualNumberMatrix₂ c d = dualNumberMatrix₂ (a * c) (a * d + b * c) := by
  ext k l <;> simp [dualNumberMatrix_fst_snd, mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib]
omit [DecidableEq n] [Fintype n] in
theorem dualNumberMatrix_add (a b c d : Matrix n n A) : dualNumberMatrix₂ a b + dualNumberMatrix₂ c d = dualNumberMatrix₂ (a + c) (b + d) := rfl
omit [DecidableEq n] in
theorem snd_trace_dualNumberMatrix (a b : Matrix n n A) : (dualNumberMatrix₂ a b).trace.snd = b.trace := by simp [dualNumberMatrix_fst_snd, trace, TrivSqZeroExt.snd_sum]
omit [Fintype n] in
theorem dualNumberMatrix_one_zero : dualNumberMatrix₂ (1 : Matrix n n A) 0 = 1 := by ext k l <;> by_cases h : k = l <;> simp [dualNumberMatrix_fst_snd, one_apply, h]
end
def coeffVanishingBelowIdeal (I : σ →₀ ℕ) : Ideal (PS p σ) where
  carrier := {f | ∀ J ≤ I, f J = 0}
  zero_mem' _ _ := rfl
  add_mem' a b J h := (congrArg₂ (· + ·) (a J h) (b J h)).trans (add_zero 0)
  smul_mem' r f a J h := by
    classical
    refine (MvPowerSeries.coeff_mul J r f).trans (Finset.sum_eq_zero fun x m => mul_eq_zero_of_right _ (a _ (le_trans ?_ h)))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m]; exact le_add_self
theorem kf_in {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralResiduallyTrivial ρ) (Z) : (De ρ fun q => Z * ρ q - ρ q * Z) ∧ IsInnerUpToScalar ρ fun q => Z * ρ q - ρ q * Z := by
  refine ⟨⟨fun k l I => ?_, fun x y => by simp only [map_mul]; noncomm_ring⟩, 1, Z, one_ne_zero, fun _ => one_smul _ _⟩
  classical
  refine .congr ?_ fun q => (congrArg₂ (· - ·) (kf_co _ _ I) (kf_co _ _ I)).symm
  exact (continuous_finsetSum _ fun _ _ => (f _ _ _).1.const_mul _).sub (continuous_finsetSum _ fun _ _ => (f _ _ _).1.mul_const _)
end ProPGrothendieck.SurfaceGroupOuterActions
