import Gln.Functoriality.SmallRank.NumberFields.Landherr.HermitianPencil
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
import Gln.Functoriality.SmallRank.NumberFields.Landherr.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.Frame
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.ClassFieldTheory.HasseNorm.UnramifiedInvolution
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.NonSplitPlaces
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.CyclicAlgebra
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section

open Polynomial Matrix
namespace UnitaryBaseChange.LandherrOddDegree
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sep_iff (p : ℂ[X]) : p.Separable ↔ ∀ z, p.eval z = 0 → (derivative p).eval z ≠ 0 := by
  rw [separable_def, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  simp only [coe_aeval_eq_eval]
  exact forall_congr' fun z => by tauto

theorem sep_fin [Nonempty ι] (M V : Matrix ι ι ℂ) (hM : M.charpoly.Separable) :
    {ε : ℂ | ¬ (M + ε • V).charpoly.Separable}.Finite := by
  let W : Matrix ι ι ℂ[X] := M.map C + (X : ℂ[X]) • V.map C
  have hW : ∀ ε, W.map (evalRingHom ε) = M + ε • V := fun ε => by
    ext i j; simp only [W, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom,
      eval_add, eval_mul, eval_X, eval_C]
  have hc : ∀ ε, W.charpoly.map (evalRingHom ε) = (M + ε • V).charpoly := fun ε => by
    rw [← charpoly_map, hW]
  have hd : ∀ ε, (derivative W.charpoly).map (evalRingHom ε) = derivative (M + ε • V).charpoly :=
    fun ε => by rw [← derivative_map, hc]
  refine (UnitaryTraceComparison.LandherrPencil.res_fin W.charpoly (derivative W.charpoly) (charpoly_monic _)
    (by rw [charpoly_natDegree_eq_dim]; exact Fintype.card_ne_zero) fun z h => ?_).subset fun ε hε => ?_
  · rw [hc, zero_smul, add_zero] at h
    rw [hd, zero_smul, add_zero]
    exact (sep_iff _).1 hM z h
  · rw [Set.mem_ofPred_eq, sep_iff] at hε
    push Not at hε
    obtain ⟨z, h1, h2⟩ := hε
    exact ⟨z, by rw [hc]; exact h1, by rw [hd]; exact h2⟩

theorem sep_nat [Nonempty ι] {κ : Type} [DecidableEq κ] (v : κ → Matrix ι ι ℂ) (s : Finset κ) :
    ∀ (A : Matrix ι ι ℂ) (c : κ → ℂ), (A + ∑ j ∈ s, c j • v j).charpoly.Separable →
      ∃ q : κ → ℕ, (A + ∑ j ∈ s, (q j : ℂ) • v j).charpoly.Separable := by
  induction s using Finset.induction_on with
  | empty => exact fun A _ h => ⟨0, by simpa using h⟩
  | insert a s ha ih =>
    intro A c h
    rw [Finset.sum_insert ha, ← add_assoc] at h
    obtain ⟨q, hq⟩ := ih _ c h
    have hF := sep_fin (A + ∑ j ∈ s, (q j : ℂ) • v j + c a • v a) (v a)
      (by rwa [add_right_comm])
    obtain ⟨k, hk⟩ := ((hF.preimage (f := fun k : ℕ => (k : ℂ) - c a)
      (fun x _ y _ e => by exact_mod_cast sub_left_injective e)).infinite_compl).nonempty
    refine ⟨Function.update q a k, ?_⟩
    rw [Finset.sum_insert ha, Function.update_self,
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]]
    have e : A + ((k : ℂ) • v a + ∑ j ∈ s, (q j : ℂ) • v j) =
        A + ∑ j ∈ s, (q j : ℂ) • v j + c a • v a + ((k : ℂ) - c a) • v a := by
      rw [sub_smul]; abel
    rw [e]
    simpa using hk

theorem sep_diag (n : ℕ) : (diagonal fun j : Fin n => (j : ℂ)).charpoly.Separable := by
  rw [charpoly_diagonal, separable_prod_X_sub_C_iff]
  intro a b h
  exact Fin.ext (by simpa using h)

end UnitaryBaseChange.LandherrOddDegree
end
section

open scoped NumberField TensorProduct Valued
open Polynomial

namespace UnitaryBaseChange.LandherrOddDegree
open DefiniteUnitaryGroup

theorem div_O {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
    [iR : Ring D] [Nontrivial D] [Algebra k D] [Module.Finite k D] (hdiv : ∀ x : D, x ≠ 0 → IsUnit x)
    {n : ℕ} (hn : 0 < n) (hd : Module.finrank k D = n ^ 2) (hu : IsUnit (n : k))
    (ex : ∀ x : D, ∃ q, IsPrd n k x q) (mul : ∀ x y : D, reducedNorm₂ n k (x * y) = reducedNorm₂ n k x * reducedNorm₂ n k y) :
    ∃ O : Subring D, (∀ x, x ∈ O ↔ ‖reducedNorm₂ n k x‖ ≤ 1) ∧ @IsOpen _ (moduleTopology k D) (O : Set D) ∧
      @IsCompact _ (moduleTopology k D) (O : Set D) := by
  obtain ⟨i, rfl⟩ : ∃ i : DivisionRing D, i.toRing = iR :=
    ⟨DivisionRing.ofIsUnitOrEqZero fun x => or_iff_not_imp_right.2 (hdiv x), rfl⟩
  obtain ⟨a, a1, a2, a3, -⟩ := exists_abs hn hd hu ex mul
  let _ : NormedDivisionRing D :=
    { toDivisionRing := inferInstance, __ := a.toNormedRing, norm_mul := a.map_mul }
  have : IsUltrametricDist D := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm a2
  let _ : NormedAlgebra k D :=
    { toAlgebra := inferInstance
      norm_smul_le := fun c x => by
        rw [Algebra.smul_def, norm_mul]
        exact (congrArg (· * ‖x‖) (a3 c)).le }
  change ∀ x : D, ‖x‖ ^ n = _ at a1
  have := FiniteDimensional.proper k D
  have hmt : IsModuleTopology k D := isModuleTopologyOfFiniteDimensional
  rw [← eq_moduleTopology k D]
  let O : Subring D :=
    { carrier := Metric.closedBall 0 1
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        simp only [Metric.mem_closedBall, dist_zero_right] at *
        exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
      neg_mem' := fun {x} hx => by simpa using hx
      mul_mem' := fun {x y} hx hy => by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_mul] at *
        exact mul_le_one₀ hx (norm_nonneg _) hy }
  refine ⟨O, fun x => ?_, IsUltrametricDist.isOpen_closedBall _ one_ne_zero,
    isCompact_closedBall _ _⟩
  change x ∈ Metric.closedBall 0 1 ↔ _
  rw [Metric.mem_closedBall, dist_zero_right, ← a1, pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne']

end UnitaryBaseChange.LandherrOddDegree
end
section

open scoped NumberField TensorProduct
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LandherrOddDegree

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]

variable (n B) in
structure StableMaximalOrders (C : AdConj E) where
  ψ : ∀ w : Pl E, conjPlace E w = w → Spl B n w
  stab : ∀ w (hw : conjPlace E w = w) (x : Ad E ⊗[E] B), pr B w x ∈ ordOf B (ψ w hw) →
    pr B w (dag B (adc C) x) ∈ ordOf B (ψ w hw)
  e : Module.Basis (Fin (n ^ 2)) E B
  M : ℕ
  M0 : 0 < M
  cmp : ∀ w (hw : conjPlace E w = w) (x : LocalAlgebraAt B w), (∀ i, Valued.v ((e.baseChange (Ew E w)).repr x i) ≤ 1) →
    (M : LocalAlgebraAt B w) * x ∈ ordOf B (ψ w hw)
  N : ReducedNormProperties n E B

variable {C : AdConj E} (Z : StableMaximalOrders n B C) {w : Pl E}
include Z

def StableMaximalOrders.O (hw : conjPlace E w = w) : Subring (LocalAlgebraAt B w) := matrixOrderSubring (Z.ψ w hw)

theorem mem_O (hw : conjPlace E w = w) (x : LocalAlgebraAt B w) : x ∈ Z.O hw ↔ ∀ i j, Valued.v (Z.ψ w hw x i j) ≤ 1 :=
  Iff.rfl

theorem charpoly_eq_map_of_pq {x : B} {q : E[X]} (h : UnitaryTraceComparison.LandherrPencil.IsReducedCharpolyOf n x q) (A : Type) [CommRing A] [Algebra E A]
    (ψ : A ⊗[E] B ≃ₐ[A] Matrix (Fin n) (Fin n) A) : (ψ (1 ⊗ₜ x)).charpoly = q.map (algebraMap E A) :=
  Z.N.uniq A _ _ _ (Z.N.cp A ψ _).1 (by simpa using isReducedCharpoly_map (x := (1 : E) ⊗ₜ[E] x) (Algebra.ofId E A) h)

theorem aeval_eq_zero_of_pq {x : B} {q : E[X]} (h : UnitaryTraceComparison.LandherrPencil.IsReducedCharpolyOf n x q) : aeval x q = 0 :=
  Algebra.TensorProduct.includeRight_injective (A := E)
    (algebraMap E E).injective (by rw [← aeval_algHom_apply, map_zero]; exact Z.N.root E _ q h)

theorem nrd_eq_coeff_zero_of_pq (hn : 0 < n) {x : B} {q} (h : UnitaryTraceComparison.LandherrPencil.IsReducedCharpolyOf n x q) : reducedNorm₂ n E x = (-1) ^ n * q.coeff 0 :=
  (Z.N.rat E x).symm.trans (reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ (unit_n E E hn) h)

theorem signature_at_complexPlace {N : ℕ} (A : Arc (E := E) B N) (hN : N = n) (i : A.I) {x : B} {q} (h : UnitaryTraceComparison.LandherrPencil.IsReducedCharpolyOf n x q) :
    (A.ψ i x).charpoly = q.map (A.φ i) := by
  subst hN
  let _ := (A.φ i).toAlgebra
  obtain ⟨Ψ, e⟩ := Z.N.cx (A.φ i) (A.ψ i) (A.scal i)
  have := charpoly_eq_map_of_pq Z h ℂ Ψ
  rwa [e, one_smul] at this

theorem valuation_coeff_le_one_of_pq (hw : conjPlace E w = w) {x : B} {q} (h : UnitaryTraceComparison.LandherrPencil.IsReducedCharpolyOf n x q) (hx : (1 : Ew E w) ⊗ₜ[E] x ∈ Z.O hw)
    (k : ℕ) : w.valuation E (q.coeff k) ≤ 1 := by
  have := UnitaryTraceComparison.LandherrPencil.valuation_charpoly_coeff_le_one _ ((mem_O Z hw _).1 hx) k
  rwa [charpoly_eq_map_of_pq Z h, coeff_map, v_alg] at this

theorem smul_mem_localOrder₂ (hw : conjPlace E w = w) {c : E} (hc : w.valuation E c ≤ 1) {x : LocalAlgebraAt B w} (hx : x ∈ Z.O hw) :
    c • x ∈ Z.O hw := by
  rw [mem_O Z hw] at *
  intro i j
  rw [← algebraMap_smul (Ew E w), map_smul, Matrix.smul_apply, smul_eq_mul, map_mul, v_alg]
  exact mul_le_one' hc (hx i j)

theorem inv_O (hw : conjPlace E w = w) {c : E} (hc : w.valuation E c < 1) {o y : LocalAlgebraAt B w} (ho : o ∈ Z.O hw)
    (hy : (1 + c • o) * y = 1) : y ∈ Z.O hw := by
  rw [mem_O Z hw] at *
  refine UnitaryTraceComparison.LandherrPencil.inv_int _ (c := algebraMap E (Ew E w) c) (by rwa [v_alg]) ho ?_
  simpa [← algebraMap_smul (Ew E w) c, -algebraMap_smul] using congrArg (Z.ψ w hw) hy

theorem pr_dag_mem_localOrder (hw : conjPlace E w = w) {x : Ad E ⊗[E] B} (hx : pr B w x ∈ Z.O hw) :
    pr B w (dag B (adc C) x) ∈ Z.O hw := Z.stab w hw x hx

theorem lat : ∀ x ∈ Om Z.e, ∀ w (hw : conjPlace E w = w), pr B w ((Z.M : E) • x) ∈ Z.O hw := fun x hx w hw => by
  rw [map_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  exact Z.cmp w hw _ fun i => by rw [repr_localComponent]; exact hx i w

theorem den (y : Ad E ⊗[E] B) : ∃ M : ℕ, 0 < M ∧ ∀ w (hw : conjPlace E w = w), pr B w ((M : E) • y) ∈ Z.O hw := by
  obtain ⟨M, a, b⟩ := exists_nsmul_mem_adelicBasisLattice Z.e y
  refine ⟨Z.M * M, mul_pos Z.M0 a, fun w hw => ?_⟩
  rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul E M]
  exact lat Z _ b w hw

theorem app (y : Ad E ⊗[E] B) {c : E} (hc : c ≠ 0) : ∃ (b : B) (o : Ad E ⊗[E] B),
    (∀ w (hw : conjPlace E w = w), pr B w o ∈ Z.O hw) ∧ (1 : Ad E) ⊗ₜ[E] b = y + c • o := by
  have hN : (Z.M : E) ≠ 0 := by exact_mod_cast Z.M0.ne'
  obtain ⟨b, hb⟩ := (dense_B (E := E) (B := B)).exists_mem_open
    ((isOpen_adelicBasisLattice Z.e).preimage (continuous_sub_right ((c * Z.M)⁻¹ • y))) ⟨(c * Z.M)⁻¹ • y, by simp⟩
  refine ⟨(c * Z.M) • b, _, lat Z _ hb, ?_⟩
  rw [TensorProduct.tmul_smul, smul_smul, smul_sub, smul_inv_smul₀ (mul_ne_zero hc hN)]; abel

end UnitaryBaseChange.LandherrOddDegree
end
end
section

open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LandherrOddDegree

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} (Z : StableMaximalOrders n B C)

theorem adj1 (A : Arc (E := E) B n) (hsg : ∀ i a, A.sg i a = 1) (i : A.I) (b : B) :
    A.ψ i (star b) = (A.ψ i b)ᴴ := by
  rw [A.adj]; simp [hsg]

def StableMaximalOrders.I (b : B) : Prop := ∀ w (hw : conjPlace E w = w), (1 : Ew E w) ⊗ₜ[E] b ∈ Z.O hw

theorem StableMaximalOrders.I.add {b b' : B} (h : Z.I b) (h' : Z.I b') : Z.I (b + b') := fun w hw => by
  rw [TensorProduct.tmul_add]; exact add_mem (h w hw) (h' w hw)

theorem StableMaximalOrders.I.nsmul {b : B} (h : Z.I b) (k : ℕ) : Z.I (k • b) := fun w hw => by
  rw [TensorProduct.tmul_smul]; exact nsmul_mem (h w hw) k

theorem StableMaximalOrders.I.zero : Z.I (0 : B) := fun w hw => by rw [TensorProduct.tmul_zero]; exact zero_mem _

theorem StableMaximalOrders.I.sum {κ : Type} (s : Finset κ) (f : κ → B) (h : ∀ k ∈ s, Z.I (f k)) : Z.I (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using StableMaximalOrders.I.zero Z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add Z (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem StableMaximalOrders.I.den (b : B) : ∃ M : ℕ, 0 < M ∧ Z.I (M • b) := by
  obtain ⟨M, h, h'⟩ := LandherrOddDegree.den Z ((1 : Ad E) ⊗ₜ[E] b)
  refine ⟨M, h, fun w hw => ?_⟩
  have := h' w hw
  rwa [← TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul] at this

theorem StableMaximalOrders.I.den_fin {κ : Type} [Fintype κ] (u : κ → B) : ∃ D : ℕ, 0 < D ∧ ∀ k, Z.I (D • u k) := by
  classical
  choose M h h' using fun k => StableMaximalOrders.I.den Z (u k)
  refine ⟨∏ k, M k, Finset.prod_pos fun k _ => h k, fun k => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), mul_nsmul']
  exact (h' k).nsmul Z _

theorem ex_herm (hn : 0 < n) (A : Arc (E := E) B n) (i : A.I) :
    ∃ s : B, star s = s ∧ (A.ψ i s).charpoly.Separable ∧ Z.I s := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : E, star a - a ≠ 0 := by
    by_contra! h
    exact IsCMField.complexConj_ne_one E (AlgEquiv.ext fun e => sub_eq_zero.1 (h e))
  set α := star a - a with hα
  have hαs : star α = -α := by simp [hα]
  let u : Fin (n ^ 2) ⊕ Fin (n ^ 2) → B :=
    Sum.elim (fun j => Z.e j + star (Z.e j)) (fun j => α • (Z.e j - star (Z.e j)))
  have hu : ∀ k, star (u k) = u k := by
    rintro (j | j)
    · simp [u, add_comm]
    · simp only [u, Sum.elim_inr, star_smul, star_sub, star_star, hαs]
      rw [neg_smul, ← smul_neg, neg_sub]
  obtain ⟨D, hD, hDI⟩ := StableMaximalOrders.I.den_fin Z u
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsc : ∀ (r : E) (b : B), A.ψ i (r • b) = A.φ i r • A.ψ i b := fun r b => by
    rw [Algebra.smul_def, map_mul, A.scal, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  let v : Fin (n ^ 2) ⊕ Fin (n ^ 2) → Matrix (Fin n) (Fin n) ℂ := fun k => A.ψ i (D • u k)
  obtain ⟨c, hc⟩ : ∃ c : _ → ℂ, ∑ k, c k • v k = Matrix.diagonal fun j : Fin n => (j : ℂ) := by
    let _ := (A.φ i).toAlgebra
    obtain ⟨Ψ, hΨ⟩ := Z.N.cx (A.φ i) (A.ψ i) (A.scal i)
    set bc := Z.e.baseChange ℂ
    set x := Ψ.symm (Matrix.diagonal fun j : Fin n => (j : ℂ))
    have hx : Matrix.diagonal (fun j : Fin n => (j : ℂ)) = ∑ j, (bc.repr x j) • A.ψ i (Z.e j) := by
      conv_lhs => rw [← Ψ.apply_symm_apply (Matrix.diagonal _), ← bc.sum_repr (Ψ.symm _)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Module.Basis.baseChange_apply, hΨ, one_smul]
    have hφ : A.φ i α ≠ 0 := (_root_.map_ne_zero _).2 ha
    have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    refine ⟨Sum.elim (fun j => bc.repr x j / (2 * D)) (fun j => bc.repr x j / (2 * D * A.φ i α)), ?_⟩
    rw [hx, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [v, u, Sum.elim_inl, Sum.elim_inr, ← Nat.cast_smul_eq_nsmul E, hsc, map_add, map_sub,
      map_natCast]
    match_scalars <;> field_simp <;> ring
  obtain ⟨q, hq⟩ := sep_nat v Finset.univ 0 c (by rw [zero_add, hc]; exact sep_diag n)
  refine ⟨∑ k, q k • D • u k, ?_, ?_, StableMaximalOrders.I.sum Z _ _ fun k _ => (hDI k).nsmul Z _⟩
  · rw [star_sum]; exact Finset.sum_congr rfl fun k _ => by rw [star_nsmul, star_nsmul, hu]
  · rw [map_sum]
    simpa only [v, zero_add, map_nsmul, Nat.cast_smul_eq_nsmul] using hq

end UnitaryBaseChange.LandherrOddDegree
end
end
section

open scoped NumberField TensorProduct Matrix ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial UnitaryTraceComparison.LandherrPencil
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LandherrOddDegree

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} (Z : StableMaximalOrders n B C)
include Z

theorem bezout (A : Arc (E := E) B n) (i : A.I) (c h : B) (H : ∀ z : ℂ, ¬ X ^ 2 ∣
    ((Matrix.scalar _ z + A.ψ i (star c)) * A.ψ i h * (Matrix.scalar _ z + A.ψ i c)).charpoly) :
    ∃ D : ℕ, 0 < D ∧ ∀ z : E, ∃ q, IsReducedCharpolyOf n ((algebraMap E B z + star c) * h * (algebraMap E B z + c)) q ∧
      (q.coeff 0 ≠ 0 ∨ q.coeff 1 ≠ 0) ∧ ∀ w : Pl E, w.valuation E D = 1 → w.valuation E z ≤ 1 →
        ¬ (w.valuation E (q.coeff 0) < 1 ∧ w.valuation E (q.coeff 1) < 1) := by
  obtain ⟨Q, hQ⟩ := Z.N.ex E[X] ((X ⊗ₜ[E] 1 + 1 ⊗ₜ star c) * 1 ⊗ₜ h * (X ⊗ₜ 1 + 1 ⊗ₜ c))
  have cop : IsCoprime (Q.coeff 0) (Q.coeff 1) := by
    let _ := (A.φ i).toAlgebra
    obtain ⟨Ψ, e⟩ := Z.N.cx (A.φ i) (A.ψ i) (A.scal i)
    refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed E ℂ _ _).2 fun z => ?_
    have := Z.N.uniq ℂ _ _ _ (Z.N.cp ℂ Ψ _).1 (isReducedCharpoly_map (aeval z) hQ)
    simp only [map_mul, map_add, Algebra.TensorProduct.map_tmul, e, aeval_X, map_one, AlgHom.id_apply,
      one_smul, Matrix.smul_one_eq_diagonal] at this
    by_contra! h0
    refine H z (X_pow_dvd_iff.2 fun d hd => ?_)
    rw [Matrix.scalar_apply, this, coeff_map]
    interval_cases d
    exacts [h0.1, h0.2]
  obtain ⟨α, β, e⟩ := cop
  obtain ⟨D, h1, h2⟩ := den_poly α
  obtain ⟨D', h1', h2'⟩ := den_poly β
  refine ⟨D * D', mul_pos h1 h1', fun z => ⟨Q.map (aeval z : E[X] →ₐ[E] E), ?_, ?_⟩⟩
  · have := isReducedCharpoly_map (aeval z) hQ
    simp only [map_mul, map_add, Algebra.TensorProduct.map_tmul, aeval_X, map_one, AlgHom.id_apply] at this
    have e : ∀ y : B, z ⊗ₜ[E] (1 : B) + 1 ⊗ₜ y = (1 : E) ⊗ₜ (algebraMap E B z + y) := fun y => by
      rw [TensorProduct.tmul_add, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]; simp
    simpa [e, IsReducedCharpolyOf] using this
  have e' := congrArg (eval z) e
  simp only [eval_add, eval_mul, eval_one] at e'
  simp only [coeff_map, RingHom.coe_coe, coe_aeval_eq_eval]
  refine ⟨?_, fun w hw hz ⟨a, b⟩ => ?_⟩
  · by_contra! h0
    simp [h0.1, h0.2] at e'
  rw [Nat.cast_mul, map_mul] at hw
  have := (w.valuation E).map_add_lt (g := 1)
    (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (valuation_eval_le_one _
      (h2 w (eq_one_of_one_le_mul_left (valuation_natCast_le_one₇ _ _) (valuation_natCast_le_one₇ _ _) hw.ge)) hz) zero_le a)
    (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (valuation_eval_le_one _
      (h2' w (eq_one_of_one_le_mul_right (valuation_natCast_le_one₇ _ _) (valuation_natCast_le_one₇ _ _) hw.ge)) hz) zero_le b)
  simp [e'] at this

theorem generic (hn : 0 < n) (A : Arc (E := E) B n) (hsg : ∀ i a, A.sg i a = 1) (i : A.I) {s h : B} (b : B)
    (h1 : star s = s) (h2 : (A.ψ i s).charpoly.Separable) (hh : (A.ψ i h).PosDef) {m : ℕ} (hm : 1 < m) :
    ∃ k : ℕ, ∀ z : ℂ,
    ¬ X ^ 2 ∣ ((Matrix.scalar _ z + A.ψ i (star (s + ((m : E) ^ (k + 2))⁻¹ • b))) * A.ψ i h *
      (Matrix.scalar _ z + A.ψ i (s + ((m : E) ^ (k + 2))⁻¹ • b))).charpoly := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra! H
  refine (pencil (A.ψ i b) (A.ψ i (star b)) (by rw [Matrix.IsHermitian, ← adj1 A hsg, h1]) h2
    hh).not_infinite (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((m : ℂ) ^ (k + 2))⁻¹)
      (fun a b e => ?_) fun k => ?_)
  · have : m ^ (a + 2) = m ^ (b + 2) := by exact_mod_cast inv_injective e
    simpa using Nat.pow_right_injective hm this
  · have e : ∀ y, A.ψ i (((m : E) ^ (k + 2))⁻¹ • y) = ((m : ℂ) ^ (k + 2))⁻¹ • A.ψ i y := fun y => by
      rw [Algebra.smul_def, map_mul, A.scal, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]; simp
    simpa only [Set.mem_ofPred_eq, star_add, star_smul, h1, star_inv₀, star_pow, star_natCast, map_add, e]
      using H k

end UnitaryBaseChange.LandherrOddDegree
end
end
section

open scoped NumberField TensorProduct Matrix ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
open UnitaryTraceComparison.LandherrPencil (valuation_natCast_le_one₇ valuation_eq_one_of_coprime part IsReducedCharpolyOf)
set_option linter.unusedSectionVars false
namespace UnitaryBaseChange.LandherrOddDegree

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} (Z : StableMaximalOrders n B C) {w : Pl E}

def J (hw : conjPlace E w = w) (y : B) : Prop := (1 : Ew E w) ⊗ₜ[E] y ∈ Z.O hw

theorem J.mul {hw : conjPlace E w = w} {y y' : B} (h : J Z hw y) (h' : J Z hw y') : J Z hw (y * y') := by
  simpa [J] using mul_mem h h'
theorem J.add {hw : conjPlace E w = w} {y y' : B} (h : J Z hw y) (h' : J Z hw y') : J Z hw (y + y') := by
  simpa [J, TensorProduct.tmul_add] using add_mem h h'
theorem J.smul (hw : conjPlace E w = w) {c : E} (hc : w.valuation E c ≤ 1) {y : B} (h : J Z hw y) : J Z hw (c • y) := by
  simpa [J] using smul_mem_localOrder₂ Z hw hc h
theorem J.star (hw : conjPlace E w = w) {y : B} (h : J Z hw y) : J Z hw (star y) := by
  have := pr_dag_mem_localOrder Z hw (x := (1 : Ad E) ⊗ₜ y) h
  rwa [dagger_tmul₂, map_one] at this

theorem unit_loc (hw : conjPlace E w = w) {h b : B} {x : FiniteAdelicUnits₃ E B}
    (hx : (1 : Ad E) ⊗ₜ[E] h = dag B (adc C) x.val * x.val) (h0 : h ≠ 0) (hb : b ≠ 0) {y : LocalAlgebraAt B w}
    (h1 : pr B w (x.val * 1 ⊗ₜ b) ∈ Z.O hw) (h2 : y ∈ Z.O hw) (h3 : pr B w (x.val * 1 ⊗ₜ b) * y = 1) :
    J Z hw (star b * h * b) ∧ J Z hw (star b * h * b)⁻¹ := by
  set u := x.val * 1 ⊗ₜ b with hu
  set u' : Ad E ⊗[E] B := 1 ⊗ₜ b⁻¹ * (x⁻¹).val with hu'
  have a1 : u' * u = 1 := by
    rw [hu, hu', mul_assoc, Units.inv_mul_cancel_left]; simp [hb, Algebra.TensorProduct.one_def]
  have a2 : u * u' = 1 := by
    rw [hu, hu', mul_assoc, ← mul_assoc (1 ⊗ₜ b)]; simp [hb, ← Algebra.TensorProduct.one_def]
  have a3 : pr B w u' = y := by rw [← mul_one (pr B w u'), ← h3, ← mul_assoc, ← map_mul, a1]; simp
  have a4 : (1 : Ad E) ⊗ₜ[E] (star b * h * b) = dag B (adc C) u * u := by
    rw [hu, adjointInvolution_mul, dagger_tmul₂, map_one, mul_assoc (1 ⊗ₜ star b), ← mul_assoc (dag B (adc C) x.val), ← hx]
    simp [mul_assoc]
  have a0 : star b * h * b ≠ 0 := by simp [h0, hb]
  have a5 : (1 : Ad E) ⊗ₜ[E] (star b * h * b)⁻¹ = u' * dag B (adc C) u' := by
    refine left_inv_eq_right_inv (a := (1 : Ad E) ⊗ₜ[E] (star b * h * b)) ?_ ?_
    · rw [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ a0, one_mul]; rfl
    · rw [a4, mul_assoc, ← mul_assoc u, a2, one_mul, ← adjointInvolution_mul, a1, dagger_one]
  constructor
  · change pr B w (1 ⊗ₜ (star b * h * b)) ∈ _
    rw [a4, map_mul]; exact mul_mem (pr_dag_mem_localOrder Z hw h1) h1
  · change pr B w (1 ⊗ₜ (star b * h * b)⁻¹) ∈ _
    rw [a5, map_mul]; exact mul_mem (a3 ▸ h2) (pr_dag_mem_localOrder Z hw (a3 ▸ h2))

theorem glob (hn : 0 < n) (A : Arc (E := E) B n) (hsg : ∀ i a, A.sg i a = 1) (i : A.I) {h : B}
    {x : (Ad E ⊗[E] B)ˣ}
    (hx : (1 : Ad E) ⊗ₜ[E] h = dag B (adc C) x.val * x.val) (h0 : h ≠ 0) (hh : (A.ψ i h).PosDef) :
    ∃ b : B, b ≠ 0 ∧ ∀ w (hw : conjPlace E w = w),
      (∃ κ : E, κ ≠ 0 ∧ J Z hw (star (κ • b) * h * κ • b) ∧ J Z hw (star (κ • b) * h * κ • b)⁻¹) ∨
      (J Z hw b ∧ J Z hw h ∧ J Z hw h⁻¹ ∧ ∃ q : E[X], IsReducedCharpolyOf n (star b * h * b) q ∧
        ¬ (w.valuation E (q.coeff 0) < 1 ∧ w.valuation E (q.coeff 1) < 1)) := by
  obtain ⟨m, hm, m1, m2⟩ : ∃ m : ℕ, 1 < m ∧ (∀ w (hw : conjPlace E w = w), pr B w ((m : E) • x.val) ∈ Z.O hw) ∧
      ∀ w (hw : conjPlace E w = w), pr B w ((m : E) • (x⁻¹).val) ∈ Z.O hw := by
    obtain ⟨a, ha, ha'⟩ := den Z x.val
    obtain ⟨b, hb, hb'⟩ := den Z (x⁻¹).val
    refine ⟨2 * a * b, by nlinarith [mul_pos ha hb], fun w hw => ?_, fun w hw => ?_⟩
    · rw [mul_right_comm, Nat.cast_mul, mul_smul, map_smul]; exact smul_mem_localOrder₂ Z hw (valuation_natCast_le_one₇ _ _) (ha' w hw)
    · rw [Nat.cast_mul, mul_smul, map_smul]; exact smul_mem_localOrder₂ Z hw (valuation_natCast_le_one₇ _ _) (hb' w hw)
  have m0 : (m : E) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hm).ne'
  obtain ⟨b₀, o, ho, e₀⟩ := app Z (x⁻¹).val (pow_ne_zero 2 m0)
  obtain ⟨s, s1, s2, s3⟩ := ex_herm Z hn A i
  obtain ⟨k, H⟩ := generic Z hn A hsg i b₀ s1 s2 hh hm
  set c := s + ((m : E) ^ (k + 2))⁻¹ • b₀ with hc
  obtain ⟨D, hD, hq⟩ := bezout Z A i c h H
  obtain ⟨r, j, r1, r2, r3, hb⟩ : ∃ r j : ℕ, 0 < r ∧ r.Coprime m ∧ D ∣ r * m ^ j ∧
      algebraMap E B ((r : E) * m ^ k)⁻¹ + c ≠ 0 := by
    obtain ⟨r, j, r1, r2, r3⟩ := part m D hD
    by_cases h0 : algebraMap E B ((r : E) * m ^ k)⁻¹ + c = 0
    · refine ⟨(1 + m) * r, j, by positivity, Nat.Coprime.mul (Nat.coprime_add_self_left.2 (Nat.coprime_one_left m)) r2,
        by rw [mul_assoc]; exact Dvd.dvd.mul_left r3 _, fun e => ?_⟩
      have e3 := (algebraMap E B).injective (add_right_cancel (e.trans h0.symm))
      rw [inv_inj] at e3
      have e4 : (1 + m) * r * m ^ k = r * m ^ k := by exact_mod_cast e3
      have h5 : 0 < m * (r * m ^ k) := Nat.mul_pos (by omega) (Nat.mul_pos r1 (Nat.pow_pos (n := k) (by omega)))
      have e5 : (1 + m) * r * m ^ k = r * m ^ k + m * (r * m ^ k) := by ring
      linarith
    · exact ⟨r, j, r1, r2, r3, h0⟩
  have r0 : (r : E) ≠ 0 := by exact_mod_cast r1.ne'
  set z : E := ((r : E) * m ^ k)⁻¹ with hz
  refine ⟨_, hb, fun w hw => ?_⟩
  have hS := hw
  have un : ∀ (b : B) (u : FiniteAdelicUnits₃ E B), b ≠ 0 → ∃ y, pr B w (u.val * 1 ⊗ₜ b) * y = 1 := fun b u hb =>
    ⟨pr B w (1 ⊗ₜ b⁻¹ * (u⁻¹).val), by
      rw [← map_mul, mul_assoc, ← mul_assoc (1 ⊗ₜ b)]; simp [hb, ← Algebra.TensorProduct.one_def]⟩
  have one : J Z hw 1 := one_mem (Z.O hw)
  by_cases c1 : w.valuation E m < 1
  · have k0 := pow_ne_zero (k + 2) m0
    have t : J Z hw ((r : E)⁻¹ • 1 + (m : E) ^ k • s) := (one.smul Z hS (by
      rw [map_inv₀, valuation_eq_one_of_coprime _ r2 c1, inv_one])).add Z (J.smul Z hS (by rw [map_pow]; exact pow_le_one' c1.le _) (s3 w hw))
    have e : (m : E) ^ (k + 2) • (algebraMap E B z + c) = b₀ + (m : E) ^ 2 • ((r : E)⁻¹ • 1 + (m : E) ^ k • s) := by
      rw [hc, hz, Algebra.algebraMap_eq_smul_one, pow_add]
      match_scalars <;> field_simp
    have e2 : pr B w (x.val * 1 ⊗ₜ ((m : E) ^ (k + 2) • (algebraMap E B z + c))) = 1 + (m : E) •
        (pr B w ((m : E) • x.val) * (pr B w o + 1 ⊗ₜ ((r : E)⁻¹ • 1 + (m : E) ^ k • s))) := by
      rw [e, TensorProduct.tmul_add, e₀, TensorProduct.tmul_smul, add_assoc, ← smul_add, mul_add, Units.mul_inv,
        map_add, map_one, mul_smul_comm, sq, mul_smul, map_smul, ← smul_mul_assoc, map_mul, map_add]
      rfl
    have ho' := mul_mem (m1 w hS) (add_mem (ho w hw) t)
    obtain ⟨y, hy⟩ := un _ x (smul_ne_zero k0 hb)
    exact Or.inl ⟨_, k0, unit_loc Z hw hx h0 (smul_ne_zero k0 hb)
      (by rw [e2]; exact add_mem (one_mem _) (smul_mem_localOrder₂ Z hS c1.le ho'))
      (inv_O Z hS c1 ho' (by rw [← e2]; exact hy)) hy⟩
  have vm : w.valuation E m = 1 := le_antisymm (valuation_natCast_le_one₇ _ _) (not_lt.1 c1)
  have dv : ∀ y, pr B w ((m : E) • y) ∈ Z.O hw → pr B w y ∈ Z.O hw := fun y hy => by
    have := smul_mem_localOrder₂ Z hS (c := (m : E)⁻¹) (by simp [vm]) hy
    rwa [map_smul, inv_smul_smul₀ m0] at this
  have x1 := dv _ (m1 w hS)
  have x2 := dv _ (m2 w hS)
  have jb : J Z hw b₀ := by
    change pr B w (1 ⊗ₜ _) ∈ _
    rw [e₀, map_add, map_smul]; exact add_mem x2 (smul_mem_localOrder₂ Z hS (by simp [vm]) (ho w hw))
  have jc : J Z hw c := J.add Z (s3 w hw) (jb.smul Z hS (by simp [vm]))
  by_cases c2 : w.valuation E r < 1
  · have k0 := mul_ne_zero r0 (pow_ne_zero k m0)
    have t : J Z hw ((m : E) ^ k • c) := jc.smul Z hS (by simp [vm])
    have e : ((r : E) * m ^ k) • (algebraMap E B z + c) = 1 + (r : E) • (m : E) ^ k • c := by
      rw [hz, Algebra.algebraMap_eq_smul_one]
      match_scalars <;> field_simp
    have e2 : pr B w (1 ⊗ₜ (((r : E) * m ^ k) • (algebraMap E B z + c))) =
        1 + (r : E) • (1 : Ew E w) ⊗ₜ[E] ((m : E) ^ k • c) := by
      rw [e, TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul]; rfl
    obtain ⟨y, hy⟩ := un _ 1 (smul_ne_zero k0 hb)
    rw [Units.val_one, one_mul, e2] at hy
    refine Or.inl ⟨_, k0, unit_loc Z hw hx h0 (smul_ne_zero k0 hb) (y := y * pr B w (x⁻¹).val) ?_
      (mul_mem (inv_O Z hS c2 t hy) x2) ?_⟩
    · rw [map_mul, e2]; exact mul_mem x1 (add_mem (one_mem _) (smul_mem_localOrder₂ Z hS c2.le t))
    · rw [map_mul, e2, mul_assoc, ← mul_assoc _ y, hy, one_mul, ← map_mul]; simp
  have vr : w.valuation E r = 1 := le_antisymm (valuation_natCast_le_one₇ _ _) (not_lt.1 c2)
  have vz : w.valuation E z ≤ 1 := by simp [hz, vr, vm]
  have jh := unit_loc Z hw hx h0 one_ne_zero (y := pr B w (x⁻¹).val)
    (by rwa [← Algebra.TensorProduct.one_def, mul_one]) x2
    (by rw [← Algebra.TensorProduct.one_def, mul_one, ← map_mul]; simp)
  rw [star_one, one_mul, mul_one] at jh
  obtain ⟨q, q1, -, q2⟩ := hq z
  refine Or.inr ⟨J.add Z (by rw [Algebra.algebraMap_eq_smul_one]; exact one.smul Z hS vz) jc, jh.1, jh.2, q, ?_,
    q2 w ?_ vz⟩
  · rwa [star_add, ← algebraMap_star_comm, show star z = z by simp [hz]]
  · obtain ⟨d, hd⟩ := r3
    have := congrArg (fun t : ℕ => w.valuation E t) hd
    simp only [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, vr, vm, one_pow, one_mul] at this
    exact eq_one_of_one_le_mul_left (valuation_natCast_le_one₇ _ _) (valuation_natCast_le_one₇ _ _) this.le


end UnitaryBaseChange.LandherrOddDegree
end
section

open scoped NumberField TensorProduct Matrix ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
open UnitaryTraceComparison.LandherrPencil (valuation_natCast_le_one₇ IsReducedCharpolyOf exM valuation_root_monic_le_one vB)
set_option linter.unusedSectionVars false
namespace UnitaryBaseChange.LandherrOddDegree

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} (Z : StableMaximalOrders n B C) {w : Pl E}
include Z

theorem J.reducedNorm₂ (hn : 0 < n) (hw : conjPlace E w = w) {y : B} (h : J Z hw y) : w.valuation E (reducedNorm₂ n E y) ≤ 1 := by
  obtain ⟨q, hq⟩ := Z.N.ex E ((1 : E) ⊗ₜ[E] y)
  simpa [nrd_eq_coeff_zero_of_pq Z hn hq] using valuation_coeff_le_one_of_pq Z hw hq h 0

theorem landC (hn : 0 < n) (A : Arc (E := E) B n) (hsg : ∀ i a, A.sg i a = 1) (unr : UnitaryLift.Unr E) (h : Bˣ)
    (hs' : star (h : B) = h) (x : (Ad E ⊗[E] B)ˣ) (hx : (1 : Ad E) ⊗ₜ[E] (h : B) = dag B (adc C) x.val * x.val)
    (hp : ∀ i, (A.ψ i h).PosDef) : ∃ b : Bˣ, h = star b * b := by
  obtain ⟨i, -⟩ := A.bij.2 (Classical.arbitrary _)
  obtain ⟨b, hb, H⟩ := glob Z hn A hsg i (x := x) hx h.ne_zero (hp i)
  have a0 : star b * h * b ≠ 0 := by simp [hb]
  obtain ⟨M, _, _, _, _, _, ι, α, hα, hι⟩ := exM (E := E) (x := star b * h * b) (by simp [hs', mul_assoc])
  have hi : Function.Injective ι := ι.toRingHom.injective
  have := NumberField.of_module_finite E M
  have rt : ∀ (m : M) q, IsReducedCharpolyOf n (ι m) q → aeval m q = 0 := fun m q hq =>
    hi (by rw [← aeval_algHom_apply, aeval_eq_zero_of_pq Z hq, map_zero])
  have α0 : α ≠ 0 := by rintro rfl; simp [← hα] at a0
  refine (hasseU unr (a := α) (hi (by simp [hι, hα, hs', mul_assoc])) α0
    (fun φ => ?_) fun w V e he hw hV => ?_).elim fun y hy => ?_
  rotate_right
  · have y0 : ι y ≠ 0 := fun e => a0 (by rw [← hα, hy, map_mul, e, mul_zero])
    refine ⟨Units.mk0 (ι y * b⁻¹) (by simp [y0, hb]), Units.ext ?_⟩
    have := congrArg ι hy
    rw [hα, map_mul, hι] at this
    change (h : B) = star (ι y * b⁻¹) * (ι y * b⁻¹)
    rw [star_mul, mul_assoc, ← mul_assoc (star (ι y)), ← this, star_inv₀]
    simp [mul_assoc, hb]
  · have key : ∀ (φ : M →+* ℂ) j, φ.comp (algebraMap E M) = A.φ j → 0 < φ α := fun φ j e => by
      obtain ⟨q, hq⟩ := Z.N.ex E ((1 : E) ⊗ₜ[E] ι α)
      have h1 : (A.ψ j (ι α)).PosDef := by
        rw [hα, map_mul, map_mul, adj1 A hsg]
        exact (hp j).conjTranspose_mul_mul_same
          (Matrix.mulVec_injective_of_isUnit ((IsUnit.mk0 b hb).map (A.ψ j)))
      have h2 : φ α ∈ (A.ψ j (ι α)).charpoly.roots := by
        rw [mem_roots (Matrix.charpoly_monic _).ne_zero, signature_at_complexPlace Z A rfl j hq, IsRoot, eval_map, ← e, ← hom_eval₂,
          ← aeval_def, rt α q hq, map_zero]
      rw [h1.1.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at h2
      obtain ⟨l, -, hl⟩ := h2
      rw [← hl]
      simpa using h1.eigenvalues_pos l
    obtain ⟨j, hj⟩ := A.bij.2 (InfinitePlace.mk (φ.comp (algebraMap E M)))
    rcases InfinitePlace.mk_eq_iff.1 hj.symm with e | e
    · exact key φ j e
    · have := key (ComplexEmbedding.conjugate φ) j e
      simpa using star_pos_iff.2 this
  · have hS := hw
    have cf : ∀ (m : M) (q : E[X]), IsReducedCharpolyOf n (ι m) q → J Z hw (ι m) → ∀ k, V ((q.map (algebraMap E M)).coeff k) ≤ 1 :=
      fun m q hq hm k => by rw [coeff_map, hV]; exact pow_le_one' (valuation_coeff_le_one_of_pq Z hS hq hm k) _
    have vle : ∀ m : M, J Z hw (ι m) → V m ≤ 1 := fun m hm => by
      obtain ⟨q, hq⟩ := Z.N.ex E ((1 : E) ⊗ₜ[E] ι m)
      exact valuation_root_monic_le_one V (hq.1.map _) (cf m q hq hm) (by rw [eval_map_algebraMap, rt m q hq])
    rcases H w hw with ⟨κ, k0, j1, j2⟩ | ⟨j1, j2, j3, q, hq, h01⟩
    · have e1 : star (κ • b) * h * κ • b = ι ((algebraMap E M κ * star (algebraMap E M κ)) * α) := by
        rw [← algebraMap_star_comm, ← map_mul, ← Algebra.smul_def, map_smul, hα]
        simp [smul_smul]
      rw [e1] at j1 j2
      rw [← map_inv₀] at j2
      have k1 : algebraMap E M κ * star (algebraMap E M κ) ≠ 0 := by simp [k0]
      have v1 := vle _ j1
      have v2 := vle _ j2
      rw [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff, α0] using k0)] at v2
      refine ⟨(algebraMap E M κ)⁻¹, ?_⟩
      rw [star_inv₀, ← mul_inv, map_inv₀]
      exact eq_inv_of_mul_eq_one_right (by rw [← map_mul]; exact le_antisymm v1 v2)
    · have j4 : J Z hw (ι α) := hα ▸ ((j1.star Z hw).mul Z j2).mul Z j1
      rw [← hα] at hq
      rcases (vle α j4).eq_or_lt with v | v
      · exact ⟨1, by simpa using v⟩
      refine ⟨algebraMap E M (reducedNorm₂ n E b), ?_⟩
      have n1 : w.valuation E (reducedNorm₂ n E (h : B)) = 1 := eq_one_of_one_le_mul_left (j2.reducedNorm₂ Z hn hS)
        (j3.reducedNorm₂ Z hn hS) (by
          rw [← map_mul, ← DefiniteUnitaryGroup.HasseNormPrinciple.nmul Z.N, mul_inv_cancel₀ h.ne_zero, ← map_one (algebraMap E B), DefiniteUnitaryGroup.HasseNormPrinciple.reducedNorm_algebraMap_eq_pow Z.N]; simp)
      have n2 : w.valuation E (q.coeff 0) = w.valuation E (reducedNorm₂ n E b * star (reducedNorm₂ n E b)) := by
        have := congrArg (w.valuation E) (nrd_eq_coeff_zero_of_pq Z hn hq)
        rw [hα, DefiniteUnitaryGroup.HasseNormPrinciple.nmul Z.N, DefiniteUnitaryGroup.HasseNormPrinciple.nmul Z.N, DefiniteUnitaryGroup.HasseNormPrinciple.reducedNorm_star₂ Z.N] at this
        simpa [n1, mul_comm] using this.symm
      rw [vB V (cf α q hq j4) (by rw [eval_map_algebraMap, rt α q hq]) v, coeff_map, hV, n2, ← hV, map_mul,
        algebraMap_star_comm]
      simp only [coeff_map, hV, pow_eq_one_iff_of_nonneg zero_le he]
      by_contra! h2
      exact h01 ⟨lt_of_le_of_ne (valuation_coeff_le_one_of_pq Z hS hq j4 0) h2.1, lt_of_le_of_ne (valuation_coeff_le_one_of_pq Z hS hq j4 1) h2.2⟩

end UnitaryBaseChange.LandherrOddDegree
end
section

open scoped NumberField TensorProduct Matrix ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
namespace UnitaryBaseChange.LandherrOddDegree

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]

theorem nonempty_localSplittings {N : ℕ} (hN : 0 < N) (ho : Odd N) (unr : UnitaryLift.Unr E) (descentField1 : Algebra.IsCentral E B)
    (hdim : Module.finrank E B = N ^ 2) (hspl : ∀ w : Pl E, conjPlace E w = w → Nonempty (Spl B N w)) (C : AdConj E) :
    Nonempty (StableMaximalOrders N B C) := by
  classical
  have hNrd := reducedNormStatement_holds N E B hN descentField1 hdim
  let e := Module.finBasisOfFinrankEq E B hdim
  obtain ⟨T₀, hT₀, hg⟩ := good_ae hN e
  have s1 : ∀ w (hw : conjPlace E w = w), ∃ ψ : Spl B N w, (∀ x ∈ ordOf B ψ, localDagger C hw x ∈ ordOf B ψ) ∧
      (w ∉ T₀ → ordOf B ψ = localBasisLattice e w) := by
    intro w hw
    obtain ⟨ψ0⟩ := hspl w hw
    by_cases hT : w ∈ T₀
    · obtain ⟨ψ, hψ⟩ := std_ex C hw ho (unr w hw) ψ0
      refine ⟨ψ, fun x hx i j => ?_, fun h => absurd hT h⟩
      rw [hψ x, Matrix.map_apply, Matrix.transpose_apply, valuation_localConj]
      exact hx j i
    · obtain ⟨ψ, hψ⟩ := (hg w hT).2 ψ0
      refine ⟨ψ, fun x hx => ?_, fun _ => hψ⟩
      rw [hψ] at hx ⊢
      exact localDagger_mem_latW C e hw (hg w hT).1 hx
  choose ψ hψ1 hψ2 using s1
  have s3 : ∀ w (hw : conjPlace E w = w), ∃ M : ℕ, 0 < M ∧ ∀ x ∈ localBasisLattice e w, M • x ∈ matrixOrderSubring (ψ w hw) :=
    fun w hw => exists_N (lat_top e w).2 (matrixOrderSubring (ψ w hw)).toAddSubgroup (ord_top (ψ w hw)).1
  choose M hM0 hM using s3
  let Mf : Pl E → ℕ := fun w => if hw : conjPlace E w = w then M w hw else 1
  refine ⟨⟨ψ, fun w hw x hx => ?_, e, ∏ w ∈ hT₀.toFinset, Mf w, Finset.prod_pos fun w _ => ?_,
    fun w hw x hx => ?_, hNrd⟩⟩
  · rw [pr_dagger_eq_localDagger C hw]; exact hψ1 w hw _ hx
  · simp only [Mf]; split_ifs with h
    exacts [hM0 w h, one_pos]
  · rw [← nsmul_eq_mul]
    by_cases hT : w ∈ T₀
    · rw [← Finset.prod_erase_mul _ _ (hT₀.mem_toFinset.2 hT), mul_nsmul']
      have : Mf w = M w hw := dif_pos hw
      rw [this]
      exact nsmul_mem (S := matrixOrderSubring (ψ w hw)) (hM w hw x hx) _
    · rw [hψ2 w hw hT]
      exact nsmul_mem (S := localBasisLattice e w) hx _

theorem star_eq_dag_adc (y : AutomorphicRepresentationsGL.FiniteAdeles₄ E ⊗[E] B) : star y = dag B (adc (UnitaryLift.cA E)) y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [TensorProduct.star_tmul, dagger_tmul₂]; rfl
  | add y y' h h' => rw [star_add, map_add, h, h']

end UnitaryBaseChange.LandherrOddDegree

open UnitaryBaseChange.LandherrOddDegree in
theorem UnitaryBaseChange.landB : UnitaryBaseChange.LandherrDivisionAlgebra := by
  intro E _ _ _ B _ _ _ _ _ N A hodd unr hsg hspl
  obtain ⟨Z⟩ := nonempty_localSplittings hodd.pos hodd unr A.central A.dim hspl (UnitaryLift.cA E)
  rintro h hs ⟨x, hx⟩ hp
  refine landC Z hodd.pos A hsg unr h ((Units.coe_star h).symm.trans (congrArg Units.val hs)) x ?_ fun i => ?_
  · have := congrArg Units.val hx
    rw [Units.val_mul, Units.coe_star, star_eq_dag_adc] at this
    exact this
  · obtain ⟨y, hy⟩ := hp i
    have hS : A.S i = 1 := by ext a b; simp [Arc.S, hsg, Matrix.one_apply]
    rw [hS, one_mul] at hy
    rw [hy]
    exact Matrix.PosDef.one.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit (Units.isUnit y))

end
section

open scoped NumberField TensorProduct
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix DefiniteUnitaryGroup

set_option linter.unusedSectionVars false

namespace UnitaryBaseChange.LandherrOddDegree
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {N : ℕ}

theorem jT_map_cw {J0 : Matrix (Fin N) (Fin N) ℤ} {w u : Pl E} (h : conjPlace E w = u) :
    (jT J0 w).map (cw C h) = jT J0 u := by
  ext i j; simp [jT]

theorem transpose_jT_of_symm {J0 : Matrix (Fin N) (Fin N) ℤ} (hJ0 : J0ᵀ = J0) (w : Pl E) : (jT J0 w)ᵀ = jT J0 w := by
  rw [jT, RingHom.mapMatrix_apply, ← transpose_map, hJ0]

theorem conjTranspose_sandwich_involutive {J0 : Matrix (Fin N) (Fin N) ℤ} (hJ0 : J0ᵀ = J0) (hJJ : J0 * J0 = 1) {w u : Pl E}
    (h : conjPlace E w = u) (h' : conjPlace E u = w) (M : Matrix (Fin N) (Fin N) (Ew E u)) :
    jT J0 u * ((jT J0 w * (M.map (cw C h'))ᵀ * jT J0 w).map (cw C h))ᵀ * jT J0 u = M := by
  have e : ((M.map (cw C h'))ᵀ).map (cw C h) = Mᵀ := by ext i j; simp [localConj_localConj₂]
  rw [Matrix.map_mul, Matrix.map_mul, jT_map_cw C h, e, transpose_mul, transpose_mul, transpose_transpose,
    transpose_jT_of_symm hJ0]
  simp only [← Matrix.mul_assoc]
  rw [jT_mul_self_eq_one hJJ, Matrix.one_mul, Matrix.mul_assoc, jT_mul_self_eq_one hJJ, Matrix.mul_one]

theorem exPsi (hN : 0 < N) (ho : Odd N) (unr : UnitaryLift.Unr E) (descentField1 : Algebra.IsCentral E B)
    (hdim : Module.finrank E B = N ^ 2) {S : Finset (Pl E)} (hSc : ∀ w, conjPlace E w ∈ S → w ∈ S)
    (hspl : ∀ w ∉ S, Nonempty (Spl B N w)) {J0 : Matrix (Fin N) (Fin N) ℤ} (hJ0 : J0ᵀ = J0)
    (hJJ : J0 * J0 = 1) :
    ∃ (e : Module.Basis (Fin (N ^ 2)) E B) (T : Set (Pl E)) (ψ : ∀ w, w ∉ S → Spl B N w),
      T.Finite ∧ (↑S : Set (Pl E)) ⊆ T ∧ (∀ w, conjPlace E w ∈ T → w ∈ T) ∧
      (∀ w (_ : w ∉ T) (hw : w ∉ S), ordOf B (ψ w hw) = (localBasisLattice e w : Set (LocalAlgebraAt B w))) ∧
      ∀ w hw u (h : conjPlace E w = u) hu x,
        ψ u hu (localDagger C h x) = jT J0 u * ((ψ w hw x).map (cw C h))ᵀ * jT J0 u := by
  classical
  let e := Module.finBasisOfFinrankEq E B hdim
  obtain ⟨T₀, hT₀, hg⟩ := good_ae hN e
  let T : Set (Pl E) := ↑S ∪ T₀ ∪ conjPlace E ⁻¹' T₀
  have hT : T.Finite := (S.finite_toSet.union hT₀).union (hT₀.preimage cPl_inj.injOn)
  have hTc : ∀ w, conjPlace E w ∈ T → w ∈ T := by
    rintro w ((h | h) | h)
    exacts [.inl (.inl (hSc w h)), .inr h, .inl (.inr (by simpa [cPl_cPl] using h))]
  have hSn : ∀ w, w ∉ S → conjPlace E w ∉ S := fun w hw h => hw (hSc w h)
  have s1 : ∀ w (hw : w ∉ S), ∃ ψ : Spl B N w, (w ∉ T → ordOf B ψ = localBasisLattice e w) ∧
      (∀ hc : conjPlace E w = w, ∀ x ∈ ordOf B ψ, localDagger C hc x ∈ ordOf B ψ) := by
    intro w hw
    obtain ⟨ψ0⟩ := hspl w hw
    by_cases hT' : w ∈ T
    · by_cases hc : conjPlace E w = w
      · obtain ⟨ψ, hψ⟩ := std_ex C hc ho (unr w hc) ψ0
        refine ⟨ψ, fun h => absurd hT' h, fun hc' x hx i j => ?_⟩
        rw [hψ x, Matrix.map_apply, transpose_apply, valuation_localConj]
        exact hx j i
      · exact ⟨ψ0, fun h => absurd hT' h, fun h => absurd h hc⟩
    · have h0 : w ∉ T₀ := fun h => hT' (.inl (.inr h))
      obtain ⟨ψ, hψ⟩ := (hg w h0).2 ψ0
      refine ⟨ψ, fun _ => hψ, fun hc x hx => ?_⟩
      rw [hψ] at hx ⊢
      exact localDagger_mem_latW C e hc (hg w h0).1 hx
  choose ψb hb1 hb2 using s1
  have s2 : ∀ w (hw : w ∉ S) (hc : conjPlace E w = w), ∃ ψ : Spl B N w,
      (∀ x, ψ (localDagger C hc x) = jT J0 w * (ψ x)ᵀ.map (cw C hc) * jT J0 w) ∧ ordOf B ψ = ordOf B (ψb w hw) :=
    fun w hw hc => std_J C hc ho (unr w hc) (ψb w hw) (hb2 w hw hc) (jT J0 w) (transpose_jT_map_cw C hJ0 hc)
      (jT_mul_self_eq_one hJJ w) (intM_jT J0 w)
  choose ψi hi1 hi2 using s2
  let r : Pl E → Pl E → Prop := WellOrderingRel
  have lat2 : ∀ w, w ∉ T → ∀ x, localDagger C (rfl : conjPlace E w = conjPlace E w) x ∈ localBasisLattice e (conjPlace E w) ↔ x ∈ localBasisLattice e w :=
    fun w hw x => by
      have h1 : w ∉ T₀ := fun h => hw (.inl (.inr h))
      have h2 : conjPlace E w ∉ T₀ := fun h => hw (.inr h)
      refine ⟨fun hx => ?_, fun hx => localDagger_mem_latW C e rfl (hg _ h2).1 hx⟩
      have := localDagger_mem_latW C e (cPl_cPl w) (hg _ h1).1 hx
      rwa [localDagger_localDagger] at this
  have s3 : ∀ w (hw : w ∉ S), ∃ ψ : Spl B N w,
      (∀ hc : conjPlace E w = w, ψ = ψi w hw hc) ∧
      (∀ t (ht : t ∉ S) (h : conjPlace E w = t), t ≠ w → r t w →
        ∀ x, ψ x = jT J0 w * ((ψb t ht (localDagger C h x)).map (cw C (cPl_symm h)))ᵀ * jT J0 w) ∧
      (∀ t (h : conjPlace E w = t), t ≠ w → ¬ r t w → ψ = ψb w hw) ∧
      (w ∉ T → ordOf B ψ = localBasisLattice e w) := by
    intro w hw
    by_cases hc : conjPlace E w = w
    · exact ⟨ψi w hw hc, fun _ => rfl, fun t _ h ht => absurd (h.symm.trans hc) ht,
        fun t h ht => absurd (h.symm.trans hc) ht, fun hT' => (hi2 w hw hc).trans (hb1 w hw hT')⟩
    by_cases hr : r (conjPlace E w) w
    · obtain ⟨ψ, h1, h2⟩ := exists_splitting_transport_involution C hJJ rfl (ψb (conjPlace E w) (hSn w hw))
      refine ⟨ψ, fun h => absurd h hc, fun t ht h _ _ x => ?_, fun t h _ h' => absurd (h ▸ hr) h',
        fun hT' => ?_⟩
      · subst h; exact h1 x
      · ext x
        have hT2 : conjPlace E w ∉ T := fun h => hT' (hTc w h)
        change x ∈ ordOf B ψ ↔ x ∈ localBasisLattice e w
        rw [h2 x, hb1 _ _ hT2]
        exact lat2 w hT' x
    · exact ⟨ψb w hw, fun h => absurd h hc, fun t _ h _ h' => absurd (h ▸ h') hr,
        fun _ _ _ _ => rfl, hb1 w hw⟩
  choose ψ hψ1 hψ2 hψ3 hψ4 using s3
  refine ⟨e, T, ψ, hT, fun w h => .inl (.inl h), hTc, fun w hT' hw => hψ4 w hw hT', ?_⟩
  intro w hw u h hu x
  by_cases hc : conjPlace E w = w
  · obtain rfl : u = w := h.symm.trans hc
    rw [hψ1 u hu h, hi1, transpose_map]
  have hne : u ≠ w := fun e => hc (h.trans e)
  have h' : conjPlace E u = w := cPl_symm h
  rcases trichotomous_of r u w with hr | hr | hr
  · rw [hψ3 u hu w h' hne.symm (asymm_of r hr), hψ2 w hw u hu h hne hr x]
    exact (conjTranspose_sandwich_involutive C hJ0 hJJ h h' _).symm
  · exact absurd hr hne
  · rw [hψ2 u hu w hw h' hne.symm hr, hψ3 w hw u h hne (asymm_of r hr), localDagger_localDagger]
end UnitaryBaseChange.LandherrOddDegree
end
section

open scoped NumberField TensorProduct
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix DefiniteUnitaryGroup

set_option linter.unusedSectionVars false

namespace UnitaryBaseChange.LandherrOddDegree
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {N : ℕ}

theorem mkFrame (hN : 0 < N) (ho : Odd N) (unr : UnitaryLift.Unr E) (descentField1 : Algebra.IsCentral E B)
    (hdim : Module.finrank E B = N ^ 2) {S : Finset (Pl E)} (hSsp : ∀ w ∈ S, conjPlace E w ≠ w ∧ conjPlace E w ∈ S)
    (hdiv : ∀ w ∈ S, ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) (hspl : ∀ w ∉ S, Nonempty (Spl B N w))
    {J0 : Matrix (Fin N) (Fin N) ℤ} (hJ0 : J0ᵀ = J0) (hJJ : J0 * J0 = 1) :
    ∃ F : Frame N B C S, ∀ w hw u (h : conjPlace E w = u) hu x,
      F.ψ u hu (localDagger C h x) = jT J0 u * ((F.ψ w hw x).map (cw C h))ᵀ * jT J0 u := by
  classical
  have hSc : ∀ w, conjPlace E w ∈ S → w ∈ S := fun w h => cPl_cPl w ▸ (hSsp _ h).2
  have hNrd := reducedNormStatement_holds N E B hN descentField1 hdim
  obtain ⟨e, T, ψ, hT, hST, hTc, hlat, hrel⟩ := exPsi C hN ho unr descentField1 hdim hSc hspl hJ0 hJJ
  have sD : ∀ w ∈ S, ∃ O : Subring (LocalAlgebraAt B w), (∀ x, x ∈ O ↔ Valued.v (reducedNorm₂ N (Ew E w) x) ≤ 1) ∧
      IsOpen (O : Set (LocalAlgebraAt B w)) ∧ IsCompact (O : Set (LocalAlgebraAt B w)) := by
    intro w hw
    have := properSpace_adicCompletion₂ w
    have hd : Module.finrank (Ew E w) (LocalAlgebraAt B w) = N ^ 2 := by rw [Module.finrank_baseChange, hdim]
    have : Nontrivial (LocalAlgebraAt B w) := Module.nontrivial_of_finrank_pos (R := Ew E w) (by rw [hd]; positivity)
    obtain ⟨O, h1, h2, h3⟩ := div_O (k := Ew E w) (D := LocalAlgebraAt B w) (hdiv w hw) hN hd (unit_n E _ hN)
      (hNrd.ex _) (hNrd.mul _)
    exact ⟨O, fun x => (h1 x).trans (nle _), h2, h3⟩
  choose OD hOD1 hOD2 hOD3 using sD
  let O : ∀ w, Subring (LocalAlgebraAt B w) := fun w => if hw : w ∈ S then OD w hw else matrixOrderSubring (ψ w hw)
  have hO1 : ∀ w (hw : w ∉ S), O w = matrixOrderSubring (ψ w hw) := fun w hw => dif_neg hw
  have hO2 : ∀ w (hw : w ∈ S), O w = OD w hw := fun w hw => dif_pos hw
  have top : ∀ w, IsOpen (O w : Set (LocalAlgebraAt B w)) ∧ IsCompact (O w : Set (LocalAlgebraAt B w)) := fun w => by
    by_cases hw : w ∈ S
    · rw [hO2 w hw]; exact ⟨hOD2 w hw, hOD3 w hw⟩
    · rw [hO1 w hw]; exact ord_top (ψ w hw)
  have s3 : ∀ w, ∃ M : ℕ, 0 < M ∧ (∀ x ∈ localBasisLattice e w, M • x ∈ O w) ∧ ∀ x ∈ O w, M • x ∈ localBasisLattice e w :=
    fun w => by
      obtain ⟨M1, h1, h2⟩ := exists_N (lat_top e w).2 (O w).toAddSubgroup (top w).1
      obtain ⟨M2, h3, h4⟩ := exists_N (top w).2 (localBasisLattice e w) (lat_top e w).1
      exact ⟨M1 * M2, mul_pos h1 h3, fun x hx => by rw [mul_comm, mul_smul]; exact nsmul_mem (h2 x hx) _,
        fun x hx => by rw [mul_smul]; exact nsmul_mem (h4 x hx) _⟩
  choose M hM0 hM1 hM2 using s3
  have hOT : ∀ w, w ∉ T → ∀ x, x ∈ O w ↔ x ∈ localBasisLattice e w := fun w hT' x => by
    have hw : w ∉ S := fun h => hT' (hST h)
    rw [hO1 w hw]; exact Set.ext_iff.1 (hlat w hT' hw) x
  refine ⟨⟨O, ψ, fun w hw => by rw [hO1 w hw]; rfl, fun w hw x => by rw [hO2 w hw]; exact hOD1 w hw x,
    fun w => (top w).1, fun w x hx => ?_, e, ∏ w ∈ hT.toFinset, M w, Finset.prod_pos fun w _ => hM0 w,
    fun w x => ?_⟩, fun w hw u h hu x => hrel w hw u h hu x⟩
  · by_cases hw : w ∈ S
    · have hc := (hSsp w hw).2
      rw [hO2 _ hc, hOD1, valuation_reducedNorm_pr_dagger C hNrd, ← hOD1 w hw, ← hO2 w hw]; exact hx
    · have hc : conjPlace E w ∉ S := fun h => hw (hSc w h)
      rw [hO1 w hw] at hx
      rw [hO1 _ hc, pr_dagger_eq_localDagger C rfl]
      change IsIntegralMatrix₆ Valued.v (ψ (conjPlace E w) hc (localDagger C rfl (pr B w x)))
      rw [hrel w hw _ rfl hc]
      refine ((intM_jT J0 _).mul (fun i j => ?_)).mul (intM_jT J0 _)
      rw [transpose_apply, Matrix.map_apply, valuation_localConj]; exact hx j i
  · have key : (x ∈ localBasisLattice e w → (∏ w ∈ hT.toFinset, M w) • x ∈ O w) ∧
        (x ∈ O w → (∏ w ∈ hT.toFinset, M w) • x ∈ localBasisLattice e w) := by
      by_cases hw : w ∈ T
      · rw [← Finset.prod_erase_mul _ _ (hT.mem_toFinset.2 hw), mul_smul]
        exact ⟨fun h => nsmul_mem (hM1 w x h) _, fun h => nsmul_mem (hM2 w x h) _⟩
      · exact ⟨fun h => nsmul_mem ((hOT w hw x).2 h) _, fun h => nsmul_mem ((hOT w hw x).1 h) _⟩
    refine ⟨fun h => nsmul_eq_mul _ x ▸ key.1 h, fun h i => ?_⟩
    have := key.2 h i
    rwa [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul] at this

end UnitaryBaseChange.LandherrOddDegree
end
section

open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup Filter

set_option linter.unusedSectionVars false

namespace UnitaryBaseChange.LandherrOddDegree
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {N : ℕ} {S : Finset (Pl E)} (F : Frame N B C S)

noncomputable def LocalOrderUnits (w : Pl E) : Subgroup (LocalAlgebraAt B w)ˣ := (F.O w).toSubmonoid.units

theorem mem_localOrderUnits_iff {w : Pl E} (x : (LocalAlgebraAt B w)ˣ) : x ∈ LocalOrderUnits F w ↔ (x : LocalAlgebraAt B w) ∈ F.O w ∧ ((x⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w :=
  Submonoid.mem_units_iff _ _

noncomputable def prU (w : Pl E) : (Ad E ⊗[E] B)ˣ →* (LocalAlgebraAt B w)ˣ := Units.map (pr B w).toRingHom.toMonoidHom

theorem prU_val (w : Pl E) (x : (Ad E ⊗[E] B)ˣ) : (prU w x : LocalAlgebraAt B w) = pr B w x.val := rfl
theorem prU_inv_val (w : Pl E) (x : (Ad E ⊗[E] B)ˣ) : ((prU w x)⁻¹ : (LocalAlgebraAt B w)ˣ).val = pr B w (x⁻¹).val := rfl

theorem O_cpt (w : Pl E) : IsCompact (F.O w : Set (LocalAlgebraAt B w)) := by
  obtain ⟨e, M, hM, h⟩ := F.cmp
  have hM' : (M : Ew E w) ≠ 0 := by exact_mod_cast hM.ne'
  refine (((lat_top e w).2).image (continuous_const_smul ((M : Ew E w)⁻¹))).of_isClosed_subset
    ((F.O w).toAddSubgroup.isClosed_of_isOpen (F.opn w)) fun x hx => ⟨(M : Ew E w) • x, fun i => ?_, ?_⟩
  · have := (h w x).2 hx i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact this
  · simp only; rw [inv_smul_smul₀ hM']

theorem isOpen_localOrderUnits (w : Pl E) : IsOpen (LocalOrderUnits F w : Set (LocalAlgebraAt B w)ˣ) :=
  ((F.opn w).preimage Units.continuous_val).inter ((F.opn w).preimage Units.continuous_coe_inv)

theorem isCompact_localOrderUnits (w : Pl E) : IsCompact (LocalOrderUnits F w : Set (LocalAlgebraAt B w)ˣ) := by
  have h := (Units.isClosedEmbedding_embedProduct (α := LocalAlgebraAt B w)).isCompact_preimage
    ((O_cpt F w).prod ((O_cpt F w).image MulOpposite.continuous_op))
  refine h.of_isClosed_subset ?_ ?_
  · exact (LocalOrderUnits F w).isClosed_of_isOpen (isOpen_localOrderUnits F w)
  · intro x hx
    exact ⟨hx.1, _, hx.2, rfl⟩

theorem continuous_prU (w : Pl E) : Continuous (prU (B := B) w) := Continuous.units_map _ (continuous_auxiliary w)

theorem prU_ext {x y : (Ad E ⊗[E] B)ˣ} (h : ∀ w, prU w x = prU w y) : x = y :=
  Units.ext (ext_localComponent₂ fun w => congrArg Units.val (h w))

theorem eventually_prU_mem_localOrderUnits (x : (Ad E ⊗[E] B)ˣ) : ∀ᶠ w in cofinite, prU w x ∈ LocalOrderUnits F w := by
  refine Filter.eventually_cofinite.2 (((F.ae x.val).union (F.ae (x⁻¹).val)).subset fun w hw => ?_)
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hw ((mem_localOrderUnits_iff F _).2 ⟨h.1, h.2⟩)

theorem exists_prU_eq_of_eventually_mem (y : ∀ w : Pl E, (LocalAlgebraAt B w)ˣ) (hy : ∀ᶠ w in cofinite, y w ∈ LocalOrderUnits F w) :
    ∃ x : (Ad E ⊗[E] B)ˣ, ∀ w, prU w x = y w := by
  have hf := Filter.eventually_cofinite.1 hy
  obtain ⟨a, ha⟩ := F.glue (fun w => (y w : LocalAlgebraAt B w)) (hf.subset fun w hw h => hw ((mem_localOrderUnits_iff F _).1 h).1)
  obtain ⟨b, hb⟩ := F.glue (fun w => ((y w)⁻¹ : (LocalAlgebraAt B w)ˣ).val)
    (hf.subset fun w hw h => hw ((mem_localOrderUnits_iff F _).1 h).2)
  refine ⟨⟨a, b, ext_localComponent₂ fun w => ?_, ext_localComponent₂ fun w => ?_⟩, fun w => Units.ext (ha w)⟩
  · rw [map_mul, ha, hb, Units.mul_inv, map_one]
  · rw [map_mul, ha, hb, Units.inv_mul, map_one]

end UnitaryBaseChange.LandherrOddDegree
end
section

open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup Filter

set_option linter.unusedSectionVars false

namespace UnitaryBaseChange.LandherrOddDegree
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {N : ℕ} {S : Finset (Pl E)} (F : Frame N B C S)

theorem prU_mem_KU_conj_place_of_dag (w : Pl E) {x y : (Ad E ⊗[E] B)ˣ} (h1 : y.val = dag B (adc C) x.val)
    (h2 : (y⁻¹).val = dag B (adc C) (x⁻¹).val) (hx : prU w x ∈ LocalOrderUnits F w) : prU (conjPlace E w) y ∈ LocalOrderUnits F (conjPlace E w) := by
  rw [mem_localOrderUnits_iff] at *
  rw [prU_val, prU_inv_val, h1, h2]
  exact ⟨F.stab w _ hx.1, F.stab w _ hx.2⟩

theorem prU_conj_place_eq_of_dag (w : Pl E) {x y x' y' : (Ad E ⊗[E] B)ˣ} (h1 : y.val = dag B (adc C) x.val)
    (h1' : y'.val = dag B (adc C) x'.val) (h : prU w x = prU w x') : prU (conjPlace E w) y = prU (conjPlace E w) y' :=
  Units.ext (by rw [prU_val, prU_val, h1, h1', pr_dagger_eq_localDagger C rfl, pr_dagger_eq_localDagger C rfl, ← prU_val, ← prU_val, h])

theorem pr_one_add_singleAdelicAlgebra_self (w : Pl E) (z : LocalAlgebraAt B w) : pr B w (1 + singleAdelicAlgebra w (z - 1)) = z := by
  rw [map_add, map_one, pr_singleAdelicAlgebra]; abel

theorem pr_one_add_singleAdelicAlgebra_of_ne {w u : Pl E} (h : u ≠ w) (z : LocalAlgebraAt B w) : pr B u (1 + singleAdelicAlgebra w (z - 1)) = 1 := by
  rw [map_add, map_one, pr_singleAdelicAlgebra_ne h, add_zero]

noncomputable def localUnitsToAdelicUnits (w : Pl E) : (LocalAlgebraAt B w)ˣ →* (Ad E ⊗[E] B)ˣ where
  toFun x := ⟨1 + singleAdelicAlgebra w (x.val - 1), 1 + singleAdelicAlgebra w ((x⁻¹ : (LocalAlgebraAt B w)ˣ).val - 1), ext_localComponent₂ fun u => by
      by_cases h : u = w
      · subst h; rw [map_mul, pr_one_add_singleAdelicAlgebra_self, pr_one_add_singleAdelicAlgebra_self, Units.mul_inv, map_one]
      · rw [map_mul, pr_one_add_singleAdelicAlgebra_of_ne h, pr_one_add_singleAdelicAlgebra_of_ne h, mul_one, map_one], ext_localComponent₂ fun u => by
      by_cases h : u = w
      · subst h; rw [map_mul, pr_one_add_singleAdelicAlgebra_self, pr_one_add_singleAdelicAlgebra_self, Units.inv_mul, map_one]
      · rw [map_mul, pr_one_add_singleAdelicAlgebra_of_ne h, pr_one_add_singleAdelicAlgebra_of_ne h, mul_one, map_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (ext_localComponent₂ fun u => by
    by_cases h : u = w
    · subst h; simp only [Units.val_mul, map_mul, pr_one_add_singleAdelicAlgebra_self]
    · simp only [Units.val_mul, map_mul, pr_one_add_singleAdelicAlgebra_of_ne h, mul_one])

theorem prU_localUnitsToAdelicUnits_self (w : Pl E) (x : (LocalAlgebraAt B w)ˣ) : prU w (localUnitsToAdelicUnits w x) = x := Units.ext (pr_one_add_singleAdelicAlgebra_self w x.val)

theorem prU_localUnitsToAdelicUnits_of_ne {w u : Pl E} (h : u ≠ w) (x : (LocalAlgebraAt B w)ˣ) : prU u (localUnitsToAdelicUnits w x) = 1 :=
  Units.ext (pr_one_add_singleAdelicAlgebra_of_ne h x.val)

theorem continuous_localUnitsToAdelicUnits (w : Pl E) : Continuous (localUnitsToAdelicUnits (B := B) w) :=
  Units.continuous_iff.2 ⟨continuous_const.add ((cont_singleAdelicAlgebra w).comp (Units.continuous_val.sub continuous_const)),
    continuous_const.add ((cont_singleAdelicAlgebra w).comp (Units.continuous_coe_inv.sub continuous_const))⟩

noncomputable def AdelicOrderUnits : Subgroup (Ad E ⊗[E] B)ˣ := ⨅ w, (LocalOrderUnits F w).comap (prU w)

theorem mem_adelicOrderUnits_iff {x : (Ad E ⊗[E] B)ˣ} : x ∈ AdelicOrderUnits F ↔ ∀ w, prU w x ∈ LocalOrderUnits F w := by
  simp [AdelicOrderUnits, Subgroup.mem_iInf]

theorem isOpen_HU : IsOpen (AdelicOrderUnits F : Set (Ad E ⊗[E] B)ˣ) := by
  have : (AdelicOrderUnits F : Set (Ad E ⊗[E] B)ˣ) = (fun x : (Ad E ⊗[E] B)ˣ => x.val) ⁻¹' F.hat ∩
      (fun x : (Ad E ⊗[E] B)ˣ => (x⁻¹).val) ⁻¹' F.hat := by
    ext x; simp only [SetLike.mem_coe, mem_adelicOrderUnits_iff, mem_localOrderUnits_iff, Set.mem_inter_iff, Set.mem_preimage, F.mem_hat]
    exact forall_and
  rw [this]
  exact (F.hat_open.preimage Units.continuous_val).inter (F.hat_open.preimage Units.continuous_coe_inv)

theorem isCompact_HU : IsCompact (AdelicOrderUnits F : Set (Ad E ⊗[E] B)ˣ) := by
  have h := (Units.isClosedEmbedding_embedProduct (α := Ad E ⊗[E] B)).isCompact_preimage
    (F.hat_cpt.prod (F.hat_cpt.image MulOpposite.continuous_op))
  refine h.of_isClosed_subset ((AdelicOrderUnits F).isClosed_of_isOpen (isOpen_HU F)) fun x hx => ?_
  have := (mem_adelicOrderUnits_iff F).1 hx
  exact ⟨F.mem_hat.2 fun w => ((mem_localOrderUnits_iff F _).1 (this w)).1, _, F.mem_hat.2 fun w => ((mem_localOrderUnits_iff F _).1 (this w)).2, rfl⟩

theorem isOpen_isCompact_adelic_level (J : ∀ w : Pl E, Subgroup (LocalAlgebraAt B w)ˣ) (hJ : ∀ w, IsOpen (J w : Set (LocalAlgebraAt B w)ˣ) ∧ J w ≤ LocalOrderUnits F w)
    (hJ' : ∀ᶠ w in cofinite, J w = LocalOrderUnits F w) :
    IsOpen {x : (Ad E ⊗[E] B)ˣ | ∀ w, prU w x ∈ J w} ∧ IsCompact {x : (Ad E ⊗[E] B)ˣ | ∀ w, prU w x ∈ J w} := by
  have hT := Filter.eventually_cofinite.1 hJ'
  have e : {x : (Ad E ⊗[E] B)ˣ | ∀ w, prU w x ∈ J w} =
      (AdelicOrderUnits F : Set (Ad E ⊗[E] B)ˣ) ∩ ⋂ w ∈ {w | ¬ J w = LocalOrderUnits F w}, prU w ⁻¹' (J w : Set (LocalAlgebraAt B w)ˣ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, mem_adelicOrderUnits_iff, Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun h => ⟨fun w => (hJ w).2 (h w), fun w _ => h w⟩, fun h w => ?_⟩
    by_cases hw : J w = LocalOrderUnits F w
    · rw [hw]; exact h.1 w
    · exact h.2 w hw
  rw [e]
  refine ⟨(isOpen_HU F).inter (hT.isOpen_biInter fun w _ => (hJ w).1.preimage (continuous_prU w)),
    (isCompact_HU F).inter_right (isClosed_biInter fun w _ =>
      ((J w).isClosed_of_isOpen (hJ w).1).preimage (continuous_prU w))⟩

theorem exists_finset_nhds_one_prU (X : Set (Ad E ⊗[E] B)ˣ) (hX : X ∈ 𝓝 1) : ∃ (T : Finset (Pl E)) (Y : ∀ w : Pl E, Set (LocalAlgebraAt B w)ˣ),
    (∀ w, Y w ∈ 𝓝 1) ∧ ∀ x, (∀ w ∈ T, prU w x ∈ Y w) → (∀ w, prU w x ∈ LocalOrderUnits F w) → x ∈ X := by
  classical
  let ι := {p : Finset (Pl E) × (∀ w : Pl E, Set (LocalAlgebraAt B w)ˣ) // ∀ w, p.2 w ∈ 𝓝 1 ∧ IsClosed (p.2 w)}
  let V : ι → Set (Ad E ⊗[E] B)ˣ := fun p => (AdelicOrderUnits F : Set (Ad E ⊗[E] B)ˣ) ∩ ⋂ w ∈ p.1.1, prU w ⁻¹' (p.1.2 w)
  have : Nonempty ι := ⟨⟨(∅, fun _ => Set.univ), fun _ => ⟨univ_mem, isClosed_univ⟩⟩⟩
  obtain ⟨p, hp⟩ := exists_subset_nhds_of_isCompact' (V := V)
    (fun p q => ⟨⟨(p.1.1 ∪ q.1.1, fun w => p.1.2 w ∩ q.1.2 w), fun w =>
      ⟨inter_mem (p.2 w).1 (q.2 w).1, (p.2 w).2.inter (q.2 w).2⟩⟩,
      fun x hx => ⟨hx.1, Set.mem_iInter₂.2 fun w hw => (Set.mem_iInter₂.1 hx.2 w (Finset.mem_union_left _ hw)).1⟩,
      fun x hx => ⟨hx.1, Set.mem_iInter₂.2 fun w hw => (Set.mem_iInter₂.1 hx.2 w (Finset.mem_union_right _ hw)).2⟩⟩)
    (fun p => (isCompact_HU F).inter_right (isClosed_biInter fun w _ => (p.2 w).2.preimage (continuous_prU w)))
    (fun p => ((AdelicOrderUnits F).isClosed_of_isOpen (isOpen_HU F)).inter
      (isClosed_biInter fun w _ => (p.2 w).2.preimage (continuous_prU w)))
    (U := X) (mem_nhdsSet_iff_forall.2 fun x hx => by
      suffices x = 1 by rw [this]; exact hX
      refine prU_ext fun w => ?_
      rw [map_one]
      by_contra hne
      obtain ⟨Y, ⟨hY, hYc⟩, hYs⟩ := (closed_nhds_basis (1 : (LocalAlgebraAt B w)ˣ)).mem_iff.1
        (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
      have := Set.mem_iInter.1 hx ⟨({w}, Function.update (fun _ => Set.univ) w Y), fun u => by
        by_cases h : u = w
        · subst h; simp only [Function.update_self]; exact ⟨hY, hYc⟩
        · simp only [Function.update_of_ne h]; exact ⟨univ_mem, isClosed_univ⟩⟩
      have h2 := Set.mem_iInter₂.1 this.2 w (Finset.mem_singleton_self w)
      simp only [Function.update_self, Set.mem_preimage] at h2
      exact hYs h2 rfl)
  exact ⟨p.1.1, p.1.2, fun w => (p.2 w).1, fun x h1 h2 => hp ⟨(mem_adelicOrderUnits_iff F).2 h2, Set.mem_iInter₂.2 h1⟩⟩

end UnitaryBaseChange.LandherrOddDegree
end
section

open scoped NumberField TensorProduct
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup

set_option linter.unusedSectionVars false

namespace UnitaryBaseChange.LandherrOddDegree
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {N : ℕ} {S : Finset (Pl E)} (F : Frame N B C S)

theorem mem_KU_iff_map_mem_integralGL (w : Pl E) (hw : w ∉ S) (x : (LocalAlgebraAt B w)ˣ) :
    x ∈ LocalOrderUnits F w ↔ Units.map (F.ψ w hw).toRingEquiv.toRingHom.toMonoidHom x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := by
  rw [mem_localOrderUnits_iff, SymplecticTransfer.mem_integralGLSubgroup]
  have e : ∀ y : LocalAlgebraAt B w, y ∈ F.O w ↔ SymplecticTransfer.IsIntegralMatrix₃ w (F.ψ w hw y) := fun y => by
    rw [← SetLike.mem_coe, F.O_spl w hw]
    exact forall_congr' fun i => forall_congr' fun j => (nle _).symm
  exact and_congr (e _) (e _)

theorem nrd_pow_eq_algebra_norm {k D : Type} [NontriviallyNormedField k] [CharZero k] [iR : Ring D] [Algebra k D]
    [Nontrivial D] [FiniteDimensional k D] [Algebra.IsCentral k D] (hdiv : ∀ x : D, x ≠ 0 → IsUnit x) {n : ℕ} (hn : 0 < n)
    (hd : Module.finrank k D = n ^ 2) (x : D) : reducedNorm₂ n k x ^ n = Algebra.norm k x := by
  obtain ⟨i, rfl⟩ : ∃ i : DivisionRing D, i.toRing = iR :=
    ⟨DivisionRing.ofIsUnitOrEqZero fun x => or_iff_not_imp_right.2 (hdiv x), rfl⟩
  exact SimpleTraceFormula.Div.nrd_pow_eq_algebraNorm hn hd x

theorem mem_KU_iff_norm_eq_one_of_division (hN : 0 < N) [Algebra.IsCentral E B] (hdim : Module.finrank E B = N ^ 2)
    (hn : ReducedNormProperties N E B) {w : Pl E} (hw : w ∈ S) (hdiv : ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) (x : (LocalAlgebraAt B w)ˣ) :
    x ∈ LocalOrderUnits F w ↔ ‖Algebra.norm (Ew E w) (x : LocalAlgebraAt B w)‖ = 1 := by
  have hd : Module.finrank (Ew E w) (LocalAlgebraAt B w) = N ^ 2 := by rw [Module.finrank_baseChange, hdim]
  have : Nontrivial (LocalAlgebraAt B w) := Module.nontrivial_of_finrank_pos (R := Ew E w) (by rw [hd]; positivity)
  have : Algebra.IsCentral (Ew E w) (LocalAlgebraAt B w) := ⟨fun x hx => by
    obtain ⟨l, hl⟩ := exists_eq_algebraMap_of_central_baseChange x fun y => ((Subalgebra.mem_center_iff.1 hx) y).symm
    exact Algebra.mem_bot.2 ⟨l, hl.symm⟩⟩
  rw [mem_localOrderUnits_iff, F.O_div w hw, F.O_div w hw, ← nrd_pow_eq_algebra_norm hdiv hN hd, norm_pow,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne']
  have h1 : reducedNorm₂ N (Ew E w) (x : LocalAlgebraAt B w) * reducedNorm₂ N (Ew E w) ((x⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) = 1 := by
    rw [← hn.mul, Units.mul_inv, hn.one]
  have h1' := congrArg Valued.v h1
  rw [map_mul, map_one] at h1'
  rw [← nle, ← nle]
  have h2 : ‖reducedNorm₂ N (Ew E w) (x : LocalAlgebraAt B w)‖ * ‖reducedNorm₂ N (Ew E w) ((x⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w)‖ = 1 := by
    rw [← norm_mul, h1, norm_one]
  constructor
  · rintro ⟨a, b⟩
    refine le_antisymm a (by_contra fun h => ?_)
    push Not at h
    exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h b).ne h2
  · intro h
    rw [h, one_mul] at h2
    exact ⟨h.le, h2.le⟩

end UnitaryBaseChange.LandherrOddDegree
end
