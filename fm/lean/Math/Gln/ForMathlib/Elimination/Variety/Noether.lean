import Gln.ForMathlib.Field.Transcendence.AlgebraicIndependent
import Gln.ForMathlib.Polynomial.Homogeneous.Direction
import Gln.ForMathlib.Polynomial.Divisibility.Relations

open Set

theorem IsIntegral.of_adjoin_of_forall_isIntegral {R S L : Type*} [CommRing R] [CommRing S]
    [CommRing L] [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L] {s : Set L} {a : L}
    (ha : IsIntegral (Algebra.adjoin R s) a) (hs : ∀ x ∈ s, IsIntegral S x) : IsIntegral S a :=
  have le : Algebra.adjoin R s ≤ (integralClosure S L).restrictScalars R := Algebra.adjoin_le hs
  isIntegral_trans (A := integralClosure S L) a
    (ha.map_of_comp_eq (Subalgebra.inclusion le).toRingHom (.id L) rfl)

namespace MvPolynomial

variable {K A ι τ : Type*} [Field K] [CommRing A] [Algebra K A]

section Normalisation

variable [Fintype τ] {x : τ → A}

theorem exists_noetherNormalization_of_isUnit {R : Type*} [CommRing R] [Algebra R A] [Nontrivial A]
    {T : Set R}
    {V : Submodule R A} (mem : ∀ j, x j ∈ V) (related : ∀ y : Option ι → A, (∀ o, y o ∈ V) →
      ∃ (P : MvPolynomial _ R) (v : Option ι → R), aeval y P = 0 ∧ v none = 1 ∧
        (∀ o ≠ none, v o ∈ T) ∧
        IsUnit (eval v (homogeneousComponent P.totalDegree P))) :
    ∃ c : ι → τ → R, (∀ i j, c i j ∈ T) ∧ ∀ j,
    IsIntegral (Algebra.adjoin R (range (∑ l, c · l • x l))) (x j) := by
  classical
  suffices ∀ J : Finset τ, ∃ c : ι → τ → R, (∀ i j, c i j ∈ T) ∧
      ∀ j ∈ J, IsIntegral
        (Algebra.adjoin R (range (∑ l ∈ J, c · l • x l))) (x j) by simpa using this .univ
  refine Finset.induction ?_ fun j J notMem ⟨c, c_mem, integral⟩ ↦ ?_
  ·
    obtain ⟨-, v, -, -, v_mem, -⟩ := related 0 (by simp)
    exact ⟨fun i _ ↦ v i, by simp [v_mem]⟩
  let y (o : Option ι) := o.elim (-x j) (∑ l ∈ J, c · l • x l)
  obtain ⟨P, v, root, one, v_mem, unit⟩ :=
    related y (Option.rec (neg_mem (mem j)) fun i ↦ V.sum_smul_mem _ fun l _ ↦ mem l)
  let c' (i l) := if l ∈ J then c i l else v i
  let B := Algebra.adjoin R (range (∑ l ∈ insert j J, c' · l • x l))
  have sheared : ∀ o, y o - v o • y none ∈ B
    | none => by simp [one]
    | some i => Algebra.subset_adjoin ⟨i, by simp +contextual [y, c', notMem, add_comm]⟩
  have y_integral : ∀ o, IsIntegral B (y o) := isIntegral_of_sub_smul_mem unit root sheared
  have new : IsIntegral B (x j) := by simpa [y] using (y_integral none).neg
  have old (l) (hl : l ∈ J) : IsIntegral B (x l) :=
    (integral l hl).of_adjoin_of_forall_isIntegral (forall_mem_range.2 fun i ↦ y_integral i)
  exact ⟨c', by grind, (Finset.forall_mem_insert ..).2 ⟨new, old⟩⟩

variable [IsDomain A]

variable (x) in
theorem exists_linear_noetherNormalization (T : Set K)
    (related : ∀ n (y : Option (Fin n) → A), (∀ o, y o ∈ Submodule.span K (range x)) →
      ¬ AlgebraicIndependent K y →
        ∃ P ≠ (0 : MvPolynomial _ K), P.totalDegree < T.encard ∧ aeval y P = 0 := by
      simp +contextual [algebraicIndependent_iff, and_comm]) :
    ∃ (n : ℕ) (c : Fin n → τ → K), (∀ i j, c i j ∈ T) ∧ AlgebraicIndependent K (∑ l, c · l • x l) ∧
      ∀ a ∈ Algebra.adjoin K (range x), IsIntegral
        (Algebra.adjoin K (range (∑ l, c · l • x l))) a := by
  obtain ⟨B, free, algebraic⟩ :=
    exists_algebraicIndependent_restrict K ((↑) : Submodule.span K (range x) → A)
  have := FiniteDimensional.span_of_finite K (finite_range x)
  have : Finite B := (free.linearIndependent.of_comp (Submodule.subtype _)).finite
  have dependent {y : Option (Fin B.ncard) → A} (hy : ∀ o, y o ∈ Submodule.span K (range x)) :
      ¬ AlgebraicIndependent K y := fun independent ↦ by
    obtain ⟨f, hf⟩ := independent.exists_comp_of_isAlgebraic fun o ↦ algebraic ⟨_, hy o⟩
    simpa using Nat.card_le_card_of_injective f hf.injective.of_comp
  obtain ⟨c, mem, integral⟩ : ∃ c : Fin B.ncard → τ → K, (∀ i j, c i j ∈ T) ∧
      ∀ j, IsIntegral (Algebra.adjoin K (range (∑ l, c · l • x l))) (x j) := by
    refine exists_noetherNormalization_of_isUnit (V := .span K (range x))
      (fun j ↦ Submodule.subset_span (mem_range_self j)) fun y hy ↦ ?_
    obtain ⟨P, ne, degree, root⟩ := related _ y hy (dependent hy)
    exact ⟨P, by simpa [root] using exists_eval_homogeneousComponent_ne_zero ne none degree⟩
  replace integral :=
    Algebra.adjoin_le (S := (integralClosure _ A).restrictScalars K) (range_subset_iff.2 integral)
  refine ⟨_, c, mem, free.of_isAlgebraic_of_card_le (fun b ↦ ?_) (by simp), integral⟩
  exact IsIntegral.isAlgebraic (integral (Algebra.span_le_adjoin K _ b.1.2))

end Normalisation

theorem finrank_restrictTotalDegree (K τ : Type*) [CommRing K] [Nontrivial K] [Fintype τ] (d : ℕ) :
    Module.finrank K (restrictTotalDegree τ K d) =
      (d + Fintype.card τ).choose (Fintype.card τ) := by
  classical
  have exponents : {m : τ →₀ ℕ | (m.sum fun _ e => e) ≤ d} =
      (Finset.range (d + 1)).biUnion fun k => (Finset.univ : Finset τ).finsuppAntidiag k := by
    ext m
    simp [Finsupp.sum_fintype]
  calc Module.finrank K (restrictTotalDegree τ K d)
      = {m : τ →₀ ℕ | (m.sum fun _ e => e) ≤ d}.ncard :=
        Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)
    _ = ∑ k ∈ Finset.range (d + 1), ((Finset.univ : Finset τ).finsuppAntidiag k).card := by
        rw [exponents, ncard_coe_finset, Finset.card_biUnion]
        intro k _ l _ hkl
        simp +contextual [Function.onFun, Finset.disjoint_left, hkl]
    _ = ∑ k ∈ Finset.range (d + 1), (Fintype.card τ).multichoose k := by
        simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
    _ = (d + Fintype.card τ).choose (Fintype.card τ) := Nat.sum_range_multichoose _ _

theorem _root_.Nat.choose_mul_add_le_pow_mul_choose {g : ℕ} (hg : 1 ≤ g) (d n : ℕ) :
    (g * d + n).choose n ≤ g ^ n * (d + n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine Nat.le_of_mul_le_mul_right ?_ n.succ_pos
    grw [← add_assoc, ← add_assoc, mul_assoc, ← Nat.add_one_mul_choose_eq,
      ← Nat.add_one_mul_choose_eq,
      ih, show g * d + n + 1 ≤ g * (d + n + 1) by nlinarith]
    exact le_of_eq (by ring)

theorem perron_exists_relation_totalDegree_le [Fintype ι] [Fintype τ] {g : ℕ} (hg : 1 ≤ g)
    {f : ι → MvPolynomial τ K} (deg : ∀ i, (f i).totalDegree ≤ g)
    (card : Fintype.card ι = Fintype.card τ + 1) : ∃ W : MvPolynomial ι K, W ≠ 0 ∧
      W.totalDegree ≤ (Fintype.card τ + 1) * g ^ Fintype.card τ ∧ aeval f W = 0 := by
  set n := Fintype.card τ
  set D := (n + 1) * g ^ n
  have maps : ∀ W ∈ restrictTotalDegree ι K D,
      (aeval f).toLinearMap W ∈ restrictTotalDegree τ K (g * D) := by
    simp only [mem_restrictTotalDegree]
    exact fun W hW ↦ (totalDegree_aeval_le_mul deg W).trans (by grw [hW, mul_comm])
  have smaller : Module.finrank K (restrictTotalDegree τ K (g * D)) <
      Module.finrank K (restrictTotalDegree ι K D) := by
    rw [finrank_restrictTotalDegree, finrank_restrictTotalDegree, card]
    refine Nat.lt_of_mul_lt_mul_right (a := n + 1) ?_
    calc (g * D + n).choose n * (n + 1)
        ≤ g ^ n * (D + n).choose n * (n + 1) := by
          gcongr
          exact Nat.choose_mul_add_le_pow_mul_choose hg D n
      _ = D * (D + n).choose n := by ring
      _ < (D + n + 1) * (D + n).choose n :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.choose_pos (by omega))
      _ = (D + (n + 1)).choose (n + 1) * (n + 1) := Nat.add_one_mul_choose_eq (D + n) n
  obtain ⟨⟨W, degree_le⟩, root, ne_zero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (aeval f).toLinearMap.restrict maps) smaller)
  exact ⟨W, by simpa using ne_zero, (mem_restrictTotalDegree ι D W).mp degree_le,
    congrArg Subtype.val root⟩

section Roots

variable [IsDomain A] {y : τ → A} {d : ℕ}

theorem exists_finset_card_le {P : MvPolynomial (Option τ) K} (degree : P.degreeOf none ≤ d)
    (leading : aeval y (optionEquivLeft K τ P).leadingCoeff ≠ 0) :
    ∃ T : Finset A, T.card ≤ d ∧ ∀ a, aeval (Option.elim · a y) P = 0 → a ∈ T := by
  classical
  let q := (optionEquivLeft K τ P).map (aeval y).toRingHom
  have ne : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.1
    ((Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ leading).trans_ne leading)
  refine ⟨q.roots.toFinset, ?_, fun a root ↦ by simpa [ne, aeval_optionElim] using! root⟩
  grw [Multiset.toFinset_card_le, q.card_roots', Polynomial.natDegree_map_le,
    natDegree_optionEquivLeft, degree]

theorem encard_setOf_aeval_eq_zero_le_pow_card [Fintype ι] {P : ι → MvPolynomial (Option τ) K}
    (degree : ∀ i, (P i).degreeOf none ≤ d)
    (leading : ∀ i, aeval y (optionEquivLeft K τ (P i)).leadingCoeff ≠ 0) :
    {x : ι → A | ∀ i, aeval (Option.elim · (x i) y) (P i) = 0}.encard ≤ (d ^ Fintype.card ι :) := by
  choose T card mem using fun i ↦ exists_finset_card_le (degree i) (leading i)
  refine le_trans (encard_le_encard (t := univ.pi (T ·)) fun x hx i _ ↦ mem i _ (hx i)) ?_
  simpa [encard_pi_eq_prod_encard] using mod_cast Finset.prod_le_pow_card _ _ _ fun i _ ↦ card i

end Roots

theorem exists_monic_forall_aeval_eq_zero_iff_dvd [IsDomain A] {y : ι → A}
    (hy : AlgebraicIndependent K y) {a : A} (ha : IsIntegral (Algebra.adjoin K (range y)) a) :
    ∃ P : MvPolynomial (Option ι) K, (optionEquivLeft K ι P).Monic ∧
      ∀ W, aeval (fun o : Option ι => o.elim a y) W = 0 ↔ P ∣ W := by
  let _ : Algebra (MvPolynomial ι K) A := (aeval y).toAlgebra
  have : FaithfulSMul (MvPolynomial ι K) A := (faithfulSMul_iff_algebraMap_injective _ _).2 hy
  have integral : IsIntegral (MvPolynomial ι K) a := isIntegral_adjoin_range_iff_isIntegralElem.1 ha
  refine ⟨(optionEquivLeft K ι).symm (minpoly (MvPolynomial ι K) a), ?_, fun W => ?_⟩
  · simpa using minpoly.monic integral
  · rw [aeval_optionElim, Polynomial.eval_map, ← map_dvd_iff (optionEquivLeft K ι),
      AlgEquiv.apply_symm_apply]
    exact minpoly.isIntegrallyClosed_dvd_iff integral _

end MvPolynomial
