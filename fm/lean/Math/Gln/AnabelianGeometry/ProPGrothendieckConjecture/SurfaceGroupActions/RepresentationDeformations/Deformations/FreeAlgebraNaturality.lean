import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
theorem freeAlgebra_span_pow_induction {K I : Type} [Field K] {P : ℕ → FreeAlgebra K I → Prop} (one : P 0 1) (zero : ∀ c, P c 0) (add : ∀ c x y, P c x → P c y → P c (x + y)) (sm : ∀ c (a : K) x, P c x → P c (a • x))
    (mul : ∀ c k x, P c x → P (c + 1) (FreeAlgebra.ι K k * x)) {c x} (h : x ∈ Submodule.span K (Set.range (FreeAlgebra.ι K : I → _)) ^ c) : P c x := by
  refine Submodule.pow_induction_on_left' _ (C := fun c x _ => P c x) (fun r => ?_) (fun x y i _ _ => add i x y) (fun m hm i x _ k => ?_) h
  · rw [Algebra.algebraMap_eq_smul_one]; exact sm _ _ _ one
  · induction hm using Submodule.span_induction with
    | mem _ e => obtain ⟨j, rfl⟩ := e; exact mul _ _ _ k
    | zero => rw [zero_mul]; exact zero _
    | add _ _ _ _ a b => rw [add_mul]; exact add _ _ _ a b
    | smul a _ _ b => rw [smul_mul_assoc]; exact sm _ _ _ b
theorem iteratedDifference_append_singleton₃ {Q A : Type} [Semigroup Q] [AddCommGroup A] (l : List Q) (x) (f : Q → A) : IteratedDifference₂ (l ++ [x]) f = IteratedDifference₂ l fun v => f (x * v) - f v := by
  induction l with
  | nil => rfl
  | cons a l h => funext y; simp only [List.cons_append, IteratedDifference₂, h]
theorem exists_eq_X_pow_mul_of_coeff_eq {C : Type} [CommRing C] {f g : PowerSeries C} {m : ℕ} (h : ∀ j < m + 1, f.coeff j = (PowerSeries.X ^ m * g).coeff j) :
    ∃ u, f = PowerSeries.X ^ m * u ∧ u.constantCoeff = g.constantCoeff := by
  obtain ⟨u, e⟩ := PowerSeries.X_pow_dvd_iff.2 fun j a => show PowerSeries.coeff j (f - PowerSeries.X ^ m * g) = (0 : C) by rw [map_sub, h j a, sub_self]
  exact ⟨g + PowerSeries.X * u, by linear_combination e, by simp⟩
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n]
theorem sy_zero_of_lt {w : GeometricWordSpace X} {m i : ℕ} {δ} (h : HasLeadingTerm₃ w m δ) (d : ∀ k, δ k ∈ Submodule.span ℚ_[p] (Set.range (FreeAlgebra.ι ℚ_[p] : X.I → GeneratorFreeAlgebra X)) ^ (m + 1)) (l : i < m) : HasLeadingTerm₃ w i 0 := by
  intro f hf k
  have key := freeAlgebra_span_pow_induction (P := fun c x => ∀ L : MonoidAlgebra ℚ_[p] X.Q →ₗ[ℚ_[p]] ℂ_[p], (∀ l : List X.Q, l.length = c → IteratedDifference₂ l (fun q => L (.of _ _ q)) = 0) →
      L (FreeAlgebra.lift ℚ_[p] (fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) x) = 0)
    (fun L e => by rw [map_one, ← map_one (MonoidAlgebra.of ℚ_[p] X.Q)]; exact congrFun (e [] rfl) 1) (fun _ _ _ => by rw [map_zero, map_zero])
    (fun c x y a b L e => by rw [map_add, map_add, a L e, b L e, add_zero]) (fun c a x b L e => by rw [map_smul, map_smul, b L e, smul_zero])
    (fun c k x a L e => by
      rw [map_mul, FreeAlgebra.lift_ι_apply]
      refine a (L ∘ₗ LinearMap.mulLeft _ _) fun l u => ?_
      rw [← e (l ++ [X.z k]) (by simp [u]), iteratedDifference_append_singleton₃]
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, sub_mul, one_mul, map_sub, map_mul]) (d k)
    (Finsupp.linearCombination ℚ_[p] f ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ_[p]).toLinearMap) fun l u => by
      rw [← (polynomialOnSubgroup_mono hf le_rfl (show i + 2 ≤ m + 1 by omega)).2 l u fun _ _ => trivial]
      congr 1; funext q
      exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  rw [h f (polynomialOnSubgroup_mono hf le_rfl (by omega)) k, Pi.zero_apply, map_zero]
  exact key.trans (by simp)
variable {A : Type} [CommRing A] [Algebra ℚ_[p] A] {t : A} (r : X.Q →* Matrix n n A) (hr : ∀ q, ∃ y, r q = 1 + t • y) {Y : X.I → Matrix n n A} (hY : ∀ i, r (X.z i) = 1 + t • Y i)
  {w : GeometricWordSpace X} {m : ℕ} {δ} (h : HasLeadingTerm₃ w m δ) (d : ∀ k, δ k ∈ Submodule.span ℚ_[p] (Set.range (FreeAlgebra.ι ℚ_[p] : X.I → GeneratorFreeAlgebra X)) ^ (m + 1))
include hr hY h d
theorem word_evaluation_generator_eq_lift (L : A →ₗ[ℚ_[p]] ℂ_[p]) (hL : ∀ a, L (t ^ (m + 2) * a) = 0) (k l : n) (c : Continuous fun q => L (r q k l)) (i) :
    ev w (fun q => L (r q k l)) (X.z i) = L (t ^ (m + 1) * FreeAlgebra.lift ℚ_[p] Y (δ i) k l) := by
  have e : ∀ s : List X.Q, ∃ P : Matrix n n A, ∀ y, IteratedDifference₂ s (fun q => L (r q k l)) y = L (t ^ s.length * (P * r y) k l) := fun s => by
    induction s with
    | nil => exact ⟨1, fun y => by simp [IteratedDifference₂]⟩
    | cons a s j =>
      obtain ⟨P, j⟩ := j; obtain ⟨u, b⟩ := hr a
      refine ⟨P * u, fun y => ?_⟩
      simp only [IteratedDifference₂, j, map_mul, b, add_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, add_sub_cancel_left, List.length_cons, pow_succ, mul_assoc]
  rw [h _ ⟨c, fun s u _ => funext fun y => by obtain ⟨P, j⟩ := e s; rw [j, u, hL]; rfl⟩ i]
  have a : ∀ x : MonoidAlgebra ℚ_[p] X.Q, (x.coeff.sum fun q c => c • L (r q k l)) = L (MonoidAlgebra.lift ℚ_[p] _ _ r x k l) := fun x => by
    simp [MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply]
  rw [a, ← smul_eq_mul, ← Matrix.smul_apply]
  refine congrArg (fun M : Matrix n n A => L (M k l)) ?_
  refine freeAlgebra_span_pow_induction (P := fun c x => MonoidAlgebra.lift ℚ_[p] _ _ r (FreeAlgebra.lift ℚ_[p] (fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) x) = t ^ c • FreeAlgebra.lift ℚ_[p] Y x)
    (by simp only [map_one, pow_zero, one_smul]) (fun _ => by simp only [map_zero, smul_zero]) (fun c x y a b => by simp only [map_add, a, b, smul_add])
    (fun c a x b => by simp only [map_smul, b, smul_comm a]) (fun c k x b => ?_) (d i)
  simp only [map_mul, b, FreeAlgebra.lift_ι_apply, map_sub, MonoidAlgebra.lift_of, map_one, hY, add_sub_cancel_left, smul_mul_smul_comm, pow_succ']
theorem exists_X_pow_mul_constantCoeff_eq_lift (π : A →ₗ[ℚ_[p]] PS p Unit) (hπ : ∀ (j : ℕ) a, π (t ^ j * a) = PowerSeries.X ^ j * π a) {D : X.Q → Matrix n n (PS p Unit)} (hD : ∀ q k l, D q k l = π (r q k l))
    (c : ∀ k l I, Continuous fun q => D q k l I) : ∃ U : X.I → Matrix n n (PS p Unit), ∀ i k l, cw (ev w) D (X.z i) k l = PowerSeries.X ^ (m + 1) * U i k l ∧
    PowerSeries.constantCoeff (U i k l) = PowerSeries.constantCoeff (π (FreeAlgebra.lift ℚ_[p] Y (δ i) k l)) := by
  choose U hU using fun i k l => exists_eq_X_pow_mul_of_coeff_eq (f := cw (ev w) D (X.z i) k l) (g := π (FreeAlgebra.lift ℚ_[p] Y (δ i) k l)) (m := m + 1) fun j hj => by
    have := word_evaluation_generator_eq_lift r hr hY h d ((PowerSeries.coeff j).restrictScalars ℚ_[p] ∘ₗ π) (fun a => by
      exact PowerSeries.X_pow_dvd_iff.1 ⟨_, hπ _ a⟩ j hj) k l (by have := c k l (.single () j); simp only [hD] at this; exact this) i
    rw [← hπ]
    refine Eq.trans ?_ this
    change ev w (fun y => D y k l _) _ = _
    simp only [hD]; rfl
  exact ⟨fun i => of (U i), hU⟩
end
section
variable {K A B n I : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Fintype n] [DecidableEq n]
def dualNumberMapAlgHom (f : A →ₐ[K] B) : DualNumber A →ₐ[K] DualNumber B where
  toFun x := .inl (f x.fst) + .inr (f x.snd)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' c := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
theorem fst_dualNumberMapAlgHom (f : A →ₐ[K] B) (x) : (dualNumberMapAlgHom f x).fst = f x.fst := by simp [dualNumberMapAlgHom]
theorem snd_dualNumberMapAlgHom (f : A →ₐ[K] B) (x) : (dualNumberMapAlgHom f x).snd = f x.snd := by simp [dualNumberMapAlgHom]
def matrixOfDualParts (x y : Matrix n n A) : Matrix n n (DualNumber A) := .of fun k l => ⟨x k l, y k l⟩
omit [CommRing A] [Fintype n] [DecidableEq n] in
theorem fst_matrixOfDualParts (x y : Matrix n n A) (k l) : (matrixOfDualParts x y k l).fst = x k l := rfl
omit [CommRing A] [Fintype n] [DecidableEq n] in
theorem snd_matrixOfDualParts (x y : Matrix n n A) (k l) : (matrixOfDualParts x y k l).snd = y k l := rfl
omit [DecidableEq n] in
theorem matrixOfDualParts_mul (x y x' y' : Matrix n n A) : matrixOfDualParts x y * matrixOfDualParts x' y' = matrixOfDualParts (x * x') (y * x' + x * y') := by
  ext k l <;> simp [fst_matrixOfDualParts, snd_matrixOfDualParts, mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib, add_comm]
omit [Fintype n] in
theorem matrixOfDualParts_one_zero : matrixOfDualParts 1 0 = (1 : Matrix n n (DualNumber A)) := by
  ext k l <;> by_cases h : k = l <;> simp [fst_matrixOfDualParts, snd_matrixOfDualParts, one_apply, h]
omit [Fintype n] in
theorem matrixOfDualParts_one_add_smul (t : A) (x y : Matrix n n A) : matrixOfDualParts (1 + t • x) (t • y) = 1 + (TrivSqZeroExt.inl t : DualNumber A) • matrixOfDualParts x y := by
  rw [← matrixOfDualParts_one_zero]; ext k l <;> simp [fst_matrixOfDualParts, snd_matrixOfDualParts]
theorem exists_linear_lift_eq_matrixOfDualParts (Y : I → Matrix n n A) (a : FreeAlgebra K I) : ∃ d : (I → Matrix n n A) →ₗ[A] Matrix n n A, ∀ ξ, FreeAlgebra.lift K (du Y ξ) a = matrixOfDualParts (FreeAlgebra.lift K Y a) (d ξ) := by
  induction a using FreeAlgebra.induction with
  | grade0 c => exact ⟨0, fun ξ => by rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← matrixOfDualParts_one_zero]; ext k l <;> simp [fst_matrixOfDualParts, snd_matrixOfDualParts]⟩
  | grade1 i => exact ⟨.proj i, fun ξ => by simp only [FreeAlgebra.lift_ι_apply]; rfl⟩
  | mul a b u v =>
    obtain ⟨d, u⟩ := u; obtain ⟨e, v⟩ := v
    exact ⟨.mulRight A (FreeAlgebra.lift K Y b) ∘ₗ d + .mulLeft A (FreeAlgebra.lift K Y a) ∘ₗ e, fun ξ => by rw [map_mul, u, v, matrixOfDualParts_mul, map_mul]; rfl⟩
  | add a b u v =>
    obtain ⟨d, u⟩ := u; obtain ⟨e, v⟩ := v
    exact ⟨d + e, fun ξ => by rw [map_add, u, v, map_add]; rfl⟩
theorem exists_linear_trace_snd_lift {g : ℕ} (Y : I → Matrix n n A) (δ δ' : Fin g ⊕ Fin g → FreeAlgebra K I) : ∃ F : (I → Matrix n n A) →ₗ[A] A, ∀ ξ,
    (mu (FreeAlgebra.lift K (du Y ξ) ∘ δ) (FreeAlgebra.lift K (du Y ξ) ∘ δ')).trace.snd = F ξ := by
  obtain ⟨d, h⟩ := exists_linear_lift_eq_matrixOfDualParts Y (mu δ δ')
  refine ⟨traceLinearMap n A A ∘ₗ d, fun ξ => ?_⟩
  rw [show mu (FreeAlgebra.lift K (du Y ξ) ∘ δ) (FreeAlgebra.lift K (du Y ξ) ∘ δ') = FreeAlgebra.lift K (du Y ξ) (mu δ δ') by simp [mu], h]
  simp [snd_matrixOfDualParts, trace, TrivSqZeroExt.snd_sum]
theorem map_freeAlgebra_lift_matrix (f : A →ₐ[K] B) (Y : I → Matrix n n A) (a : FreeAlgebra K I) : (FreeAlgebra.lift K Y a).map f = FreeAlgebra.lift K (fun i => (Y i).map f) a :=
  AlgHom.congr_fun (show f.mapMatrix.comp (FreeAlgebra.lift K Y) = FreeAlgebra.lift K (fun i => (Y i).map f) by ext1; funext i; simp) a
end
end ProPGrothendieck.SurfaceGroupOuterActions.B
