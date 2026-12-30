import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.ProductDecomposition

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace Polynomial

theorem end_apply_comm_of_finiteDimensional {K Q : Type} [Field K] (M : Submodule K (Q → K)) [FiniteDimensional K M] (F : Q → Q → K) (h : ∀ x, F x ∈ M)
    (S S' : Module.End K (Q → K)) (x y : Q) : S (fun v => S' (F v) y) x = S' (fun w => S (fun v => F v w) x) y := by
  let b := Module.finBasis K M
  let a : _ → Q → K := fun i v => b.repr ⟨F v, h v⟩ i
  have e (v) : F v = ∑ i, a i v • (b i : Q → K) := by
    have := (congrArg Subtype.val (b.sum_repr ⟨F v, h v⟩)).symm
    rwa [Submodule.coe_sum] at this
  have e1 : (fun v => S' (F v) y) = ∑ i, S' (b i) y • a i := by
    funext v; rw [e v]; simp [mul_comm]
  have e2 (w) : (fun v => F v w) = ∑ i, (b i : Q → K) w • a i := by
    funext v; rw [e v]; simp [mul_comm]
  have e3 : (fun w => S (fun v => F v w) x) = ∑ i, S (a i) x • (b i : Q → K) := by
    funext w; rw [e2 w]; simp [mul_comm]
  rw [e1, e3]; simp [mul_comm]

theorem eq_zero_of_eigenvalue_not_integer {K Q : Type} [Field K] [IsAlgClosed K] (M : Submodule K (Q → K)) [FiniteDimensional K M] (T : Module.End K (Q → K))
    (hT : ∀ f ∈ M, T f ∈ M) (hz : ∀ f ∈ M, f ≠ 0 → ∀ z : K, T f = z • f → ∃ k : ℤ, z = k) (F : Q → Q → K) (h : ∀ x, F x ∈ M)
    (h' : ∀ y, (fun v => F v y) ∈ M) (z : K) (nz : ¬ ∃ k : ℤ, z = k) (r : ∀ x y, z * F x y = T (fun v => F v y) x + T (F x) y) : F = 0 := by
  let A : Module.End K M := T.restrict hT
  have ae (q : K[X]) (u : M) : (aeval A q u : Q → K) = aeval T q u := by
    induction q using Polynomial.induction_on' with
    | add q s i j => simp [i, j]
    | monomial n c => simp only [aeval_monomial, A]; rw [Module.End.pow_restrict]; rfl
  let g := minpoly K A
  have g0 (u) (m : u ∈ M) : aeval T g u = 0 := by rw [← ae g ⟨u, m⟩, minpoly.aeval]; rfl
  have gr (t : K) (e : g.IsRoot t) : ∃ k : ℤ, t = k := by
    obtain ⟨u, hu⟩ := (Module.End.hasEigenvalue_iff_isRoot.2 e).exists_hasEigenvector
    exact hz u u.2 (fun e => hu.2 (Subtype.ext e)) t (congrArg Subtype.val hu.apply_eq_smul)
  let B : Module.End K (Q → K) := algebraMap K _ z - T
  have pw (n : ℕ) : ∀ x y, (T ^ n) (F x) y = (B ^ n) (fun v => F v y) x := by
    induction n with
    | zero => intros; rfl
    | succ n i =>
      intro x y
      rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply, show (T ^ n) (F x) = _ from funext (i x), ← end_apply_comm_of_finiteDimensional M F h]
      refine congrFun (congrArg _ (funext fun v => ?_)) x
      simp only [B, LinearMap.sub_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r v y]; ring
  have pq (q : K[X]) (x y) : aeval T q (F x) y = aeval B q (fun v => F v y) x := by
    induction q using Polynomial.induction_on' with
    | add q s i j => simp [i, j]
    | monomial n c => simp [aeval_monomial, pw]
  have co : IsCoprime g (g.comp (C z - X)) := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).2 fun t => ?_
    by_contra! e
    obtain ⟨k, e1⟩ := gr t (by simpa using e.1)
    obtain ⟨l, e2⟩ := gr (z - t) (by simpa [eval_comp] using e.2)
    exact nz ⟨k + l, by push_cast; rw [← e1, ← e2]; ring⟩
  obtain ⟨a, b, e⟩ := co
  funext x y
  have k2 : aeval T (g.comp (C z - X)) (fun v => F v y) = 0 := by
    funext v
    rw [aeval_comp, map_sub, aeval_C, aeval_X, ← pq, g0 _ (h v)]; rfl
  have := congrArg (fun q => aeval T q (fun v => F v y) x) e
  simpa [k2, g0 _ (h' y)] using this.symm

variable {p : ℕ} [Fact p.Prime] {X : Fr p}
open Classical in
def subgroupCharFunction (V : Subgroup X.Q) : X.F := fun q => if q ∈ V then 1 else 0
theorem isLocallyConstant_subgroupCharFunction {V : Subgroup X.Q} (o : IsOpen (V : Set X.Q)) : IsLocallyConstant (subgroupCharFunction V) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  by_cases m : x ∈ V
  · exact ⟨V, o, m, fun y n => by simp [subgroupCharFunction, m, show y ∈ V from n]⟩
  · exact ⟨(V : Set X.Q)ᶜ, (V.isClosed_of_isOpen o).isOpen_compl, m, fun y n => by simp [subgroupCharFunction, m, show y ∉ V from n]⟩
theorem degreeBelow_subgroupCharFunction {V : Subgroup X.Q} (o : IsOpen (V : Set X.Q)) (c : ℕ) : IsKilledByAugmentationPower V (c + 1) (subgroupCharFunction V) := by
  refine polynomialOnSubgroup_mono (c := 1) ⟨(isLocallyConstant_subgroupCharFunction o).continuous, fun l u v => ?_⟩ le_rfl (by omega)
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 u
  funext y
  have k : x * y ∈ V ↔ y ∈ V := V.mul_mem_cancel_left (v x (by simp))
  show subgroupCharFunction V (x * y) - subgroupCharFunction V y = 0
  unfold subgroupCharFunction
  by_cases n : y ∈ V
  · rw [if_pos n, if_pos (k.2 n), sub_self]
  · rw [if_neg n, if_neg (mt k.1 n), sub_self]
theorem iteratedDifference_eq_zero_of_notMem₂ {V : Subgroup X.Q} {f : X.F} (h : ∀ x ∉ V, f x = 0) (l : List X.Q) (v : ∀ x ∈ l, x ∈ V) : ∀ x ∉ V, IteratedDifference₂ l f x = 0 := by
  induction l with
  | nil => exact h
  | cons a l i =>
    intro x m
    have := i fun z n => v z (by simp [n])
    simp [IteratedDifference₂, this x m, this (a * x) (by rwa [V.mul_mem_cancel_left (v a (by simp))])]
def supportedDegreeBelow (V : Subgroup X.Q) (c : ℕ) : Submodule ℂ_[p] X.F where
  carrier := {f | IsKilledByAugmentationPower V c f ∧ ∀ x ∉ V, f x = 0}
  zero_mem' := ⟨(evP V c).zero_mem, fun _ _ => rfl⟩
  add_mem' a b := ⟨(evP V c).add_mem a.1 b.1, fun x m => by simp [a.2 x m, b.2 x m]⟩
  smul_mem' t _ a := ⟨(evP V c).smul_mem t a.1, fun x m => by simp [a.2 x m]⟩
theorem subgroupCharFunction_mem {V : Subgroup X.Q} (o : IsOpen (V : Set X.Q)) (c : ℕ) : subgroupCharFunction V ∈ supportedDegreeBelow V (c + 1) := ⟨degreeBelow_subgroupCharFunction o c, fun x m => by simp [subgroupCharFunction, m]⟩
theorem left_translate_sub_mem_supportedDegreeBelow {V : Subgroup X.Q} {c : ℕ} {f : X.F} (h : f ∈ supportedDegreeBelow V (c + 1)) {x} (m : x ∈ V) : (fun v => f (x * v)) - f ∈ supportedDegreeBelow V c := by
  refine ⟨⟨(h.1.1.comp (continuous_const.mul continuous_id)).sub h.1.1, fun l u v => ?_⟩, fun y n => ?_⟩
  · have := h.1.2 (l ++ [x]) (by simp [u]) (by simpa [or_imp, forall_and, m] using v)
    rwa [B.dl_append] at this
  · simp [h.2 y n, h.2 (x * y) (by rwa [V.mul_mem_cancel_left m])]
theorem right_translate_sub_mem_supportedDegreeBelow {V : Subgroup X.Q} {c : ℕ} {f : X.F} (h : f ∈ supportedDegreeBelow V (c + 1)) {x} (m : x ∈ V) : (fun v => f (v * x)) - f ∈ supportedDegreeBelow V c := by
  refine ⟨⟨(h.1.1.comp (continuous_id.mul continuous_const)).sub h.1.1, fun l u v => ?_⟩, fun y n => ?_⟩
  · rw [B.iteratedDifference_sub₅, B.iteratedDifference_mul_right₃]
    funext y
    have k (w) (n : w ∈ V) : IteratedDifference₂ l f w = IteratedDifference₂ l f 1 := by
      simpa [IteratedDifference₂, sub_eq_zero] using congrFun (h.1.2 (w :: l) (by simp [u]) (by simpa [n] using v)) 1
    by_cases n : y ∈ V
    · simp [k y n, k _ (V.mul_mem n m)]
    · simp [iteratedDifference_eq_zero_of_notMem₂ h.2 l v y n, iteratedDifference_eq_zero_of_notMem₂ h.2 l v (y * x) (by rwa [V.mul_mem_cancel_right m])]
  · simp [h.2 y n, h.2 (y * x) (by rwa [V.mul_mem_cancel_right m])]
def finiteCombinationMap {n : Type} [Fintype n] (φ : n → X.Q → ℚ_[p]) : (n → ℂ_[p]) →ₗ[ℂ_[p]] X.F where
  toFun := cb φ
  map_add' a b := by funext q; simp [cb, Finset.sum_add_distrib]
  map_smul' t a := by funext q; simp [cb, Finset.mul_sum]
theorem finiteDimensional_supportedDegreeBelow (an : LogarithmConvergenceBounds) {V : Subgroup X.Q} (o : IsOpen (V : Set X.Q)) (c : ℕ) : FiniteDimensional ℂ_[p] (supportedDegreeBelow V c) := by
  obtain ⟨d, ρ, φ, -, -, h, -⟩ := ((an p X).2 V c o).2.2
  exact Submodule.finiteDimensional_of_le (S₂ := (finiteCombinationMap φ).range) fun f m => let ⟨x, e⟩ := h f m.1; ⟨x, e.symm⟩
theorem eq_zero_of_isZeroExtendedHom_of_isOpen {O V : Subgroup X.Q} (o : IsOpen (O : Set X.Q)) {f : X.F} (h : IsZeroExtendedHom V f) (e : ∀ x ∈ O, f x = 0) : f = 0 := by
  funext x
  by_cases m : x ∈ V
  · have := O.quotient_finite_of_isOpen o
    obtain ⟨n, a, -, b⟩ := O.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite x
    have k (n : ℕ) : f (x ^ n) = n * f x := by
      induction n with
      | zero => simpa using e 1 O.one_mem
      | succ n i => rw [pow_succ, h.2.2 _ (V.pow_mem m n) x m, i]; push_cast; ring
    simpa [k, a.ne'] using e _ b
  · exact h.2.1 x m

theorem integralWeightsOnJets_of_inducedOperatorExists : LogarithmConvergenceBounds → InducedOperatorExists → LayerCohomology → InducedOperatorGroupLaw → IntegralWeightsOnJets₂ := by
  intro an op ha cm p _ X Θ T0 V c f z nt iw o0 o pl off ne ev
  obtain ⟨T, oT, hT, -⟩ := op p X 1 Θ nt
  have ag : T0 f = T f := by
    obtain ⟨d, ρ, φ, t, -, h, -⟩ := ((an p X).2 V c o).2.2
    obtain ⟨x, rfl⟩ := h f pl
    rw [o0 _ ρ φ t, oT _ ρ φ t]
  rw [ag] at ev
  have cut (O : Subgroup X.Q) (oo : IsOpen (O : Set X.Q)) (c f) (pl : IsKilledByAugmentationPower O c f) : T (subgroupCharFunction O * f) = subgroupCharFunction O * T f := by
    obtain ⟨-, a, b⟩ := hT O (c + 1) (subgroupCharFunction O) f oo (degreeBelow_subgroupCharFunction oo c) (polynomialOnSubgroup_mono pl le_rfl (by omega))
    rw [a, b (isLocallyConstant_subgroupCharFunction oo), zero_mul, zero_add]
  have st (c) : ∀ f ∈ supportedDegreeBelow V c, T f ∈ supportedDegreeBelow V c := fun f m => ⟨(hT V c f f o m.1 m.1).1, fun x n => by
    have : subgroupCharFunction V * f = f := by
      funext y; by_cases k : y ∈ V
      · simp [subgroupCharFunction, k]
      · simp [m.2 y k]
    rw [← this, cut V o c f m.1]; simp [subgroupCharFunction, n]⟩
  have TI : T (subgroupCharFunction V) = 0 := (hT V 1 _ _ o (degreeBelow_subgroupCharFunction o 0) (degreeBelow_subgroupCharFunction o 0)).2.2 (isLocallyConstant_subgroupCharFunction o)
  have f1 (c f) (m : IsKilledByAugmentationPower V c f) (z : ℂ_[p]) (e : T f = z • f) (nz : ¬ ∃ k : ℤ, z = k) : f 1 = 0 := by
    have := (cm p X 1 Θ T V c f nt oT o m).1
    rw [e, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at this
    exact this.resolve_left fun e => nz ⟨0, by simpa using e⟩
  have key (c) : ∀ f ∈ supportedDegreeBelow V (c + 1), f ≠ 0 → ∀ z : ℂ_[p], T f = z • f → ∃ k : ℤ, z = k := by
    induction c with
    | zero =>
      intro f m ne z e
      by_contra nz
      refine ne (funext fun x => ?_)
      by_cases k : x ∈ V
      · simpa [IteratedDifference₂, f1 _ f m.1 z e nz] using congrFun (m.1.2 [x] rfl (by simpa using k)) 1
      · exact m.2 x k
    | succ c ih =>
      intro f m ne z e
      by_contra nz
      have := finiteDimensional_supportedDegreeBelow an o (c + 1)
      let F : X.Q → X.Q → ℂ_[p] := fun x y => subgroupCharFunction V x * subgroupCharFunction V y * (f (x * y) - f x - f y)
      have l1 (x) (k : x ∈ V) : F x = (fun v => f (x * v)) - f - f x • subgroupCharFunction V := by
        funext y; by_cases n : y ∈ V
        · simp [F, subgroupCharFunction, k, n]; ring
        · simp [F, subgroupCharFunction, n, m.2 y n, m.2 (x * y) (by rwa [V.mul_mem_cancel_left k])]
      have l2 (x) (k : x ∈ V) : (fun v => F v x) = (fun v => f (v * x)) - f - f x • subgroupCharFunction V := by
        funext y; by_cases n : y ∈ V
        · simp [F, subgroupCharFunction, k, n]
        · simp [F, subgroupCharFunction, n, m.2 y n, m.2 (y * x) (by rwa [V.mul_mem_cancel_right k])]
      have n1 (x) (k : x ∉ V) : F x = 0 := by funext y; simp [F, subgroupCharFunction, k]
      have n2 (x) (k : x ∉ V) : (fun v => F v x) = 0 := by funext y; simp [F, subgroupCharFunction, k]
      have m1 (x) : F x ∈ supportedDegreeBelow V (c + 1) := by
        by_cases k : x ∈ V
        · rw [l1 x k]; exact sub_mem (left_translate_sub_mem_supportedDegreeBelow m k) (Submodule.smul_mem _ _ (subgroupCharFunction_mem o c))
        · rw [n1 x k]; exact zero_mem _
      have m2 (x) : (fun v => F v x) ∈ supportedDegreeBelow V (c + 1) := by
        by_cases k : x ∈ V
        · rw [l2 x k]; exact sub_mem (right_translate_sub_mem_supportedDegreeBelow m k) (Submodule.smul_mem _ _ (subgroupCharFunction_mem o c))
        · rw [n2 x k]; exact zero_mem _
      have F0 : F = 0 := by
        refine eq_zero_of_eigenvalue_not_integer _ T (st _) ih F m1 m2 z nz fun x y => ?_
        by_cases k : x ∈ V
        · by_cases n : y ∈ V
          · have := (cm p X 1 Θ T V _ f nt oT o m.1).2 x y
            rw [l2 y n]; nth_rw 2 [l1 x k]
            simp only [map_sub, map_smul, TI, e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, F, subgroupCharFunction, k, n, if_true] at this ⊢
            linear_combination this
          · rw [n2 y n, (st _ _ (m1 x)).2 y n, (m1 x).2 y n]; simp
        · rw [(st _ _ (m2 y)).2 x k, n1 x k]; simp
      have ho : IsZeroExtendedHom V f := ⟨m.1.1, m.2, fun x k y n => by
        have := congrFun (congrFun F0 x) y
        simp only [F, subgroupCharFunction, k, n, if_true, Pi.zero_apply] at this
        linear_combination this⟩
      obtain ⟨O, le, sO, -⟩ := (ha.1 p X V).1 o
      obtain ⟨-, d, ρ, φ, t, hm⟩ := (ha.1 p X O).2 sO
      obtain ⟨-, -, -, -, -, inj, hh, -⟩ := ha.2 p X _ ρ φ O t hm
      obtain ⟨x, ex⟩ := (hh (subgroupCharFunction O * f)).2 ⟨(isLocallyConstant_subgroupCharFunction sO.1).continuous.mul m.1.1, fun x k => by simp [subgroupCharFunction, k],
        fun x k y n => by simp [subgroupCharFunction, k, n, O.mul_mem k n, ho.2.2 x (le k) y (le n)]⟩
      have x0 : x ≠ 0 := by
        rintro rfl
        refine ne (eq_zero_of_isZeroExtendedHom_of_isOpen sO.1 ho fun y k => ?_)
        simpa [subgroupCharFunction, k, cb] using congrFun ex y
      have e2 : Θ _ ρ *ᵥ x = z • x := by
        apply inj
        rw [← oT _ ρ φ t, show cb φ (z • x) = z • cb φ x from (finiteCombinationMap φ).map_smul z x, ← ex,
          cut O sO.1 _ f (polynomialOnSubgroup_mono m.1 le le_rfl), e, mul_smul_comm]
      refine nz (iw _ ρ φ O t hm z ?_)
      rw [IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
      exact ⟨x, x0, by rw [sub_mulVec, e2]; ext i; simp [Matrix.scalar_apply]⟩
  exact key c f ⟨polynomialOnSubgroup_mono pl le_rfl (by omega), off⟩ ne z ev
end ProPGrothendieck.SurfaceGroupOuterActions.C
