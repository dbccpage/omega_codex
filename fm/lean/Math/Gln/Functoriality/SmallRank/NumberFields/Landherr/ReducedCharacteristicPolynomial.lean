import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.StrongApproximation
import Gln.Functoriality.SmallRank.NumberFields.Landherr.HermitianPencil
section

open scoped NumberField TensorProduct
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.LandherrPencil

section val
variable {M : Type} [Field M] (V : Valuation M ℤᵐ⁰)
theorem valuation_eval_le_one {p : M[X]} (hp : ∀ i, V (p.coeff i) ≤ 1) {y : M} (hy : V y ≤ 1) : V (p.eval y) ≤ 1 := by
  rw [eval_eq_sum_range]
  exact V.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hp i) (pow_le_one' hy i)

theorem valuation_root_monic_le_one {p : M[X]} (hm : p.Monic) (hp : ∀ i, V (p.coeff i) ≤ 1) {y : M} (hy : p.eval y = 0) :
    V y ≤ 1 := by
  obtain ⟨q, rfl, -, h⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap V.integer M)
    ((lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, hp i⟩, rfl⟩) hm
  exact (Valuation.integer.integers V).mem_of_integral ⟨q, h, by rwa [eval₂_eq_eval_map]⟩

theorem vB {p : M[X]} (hp : ∀ i, V (p.coeff i) ≤ 1) {y : M} (hy : p.eval y = 0) (h : V y < 1)
    (hc : V (p.coeff 0) = 1 ∨ V (p.coeff 1) = 1) : V y = V (p.coeff 0) := by
  have e := congrArg (eval y) (divX_mul_X_add p)
  have e' := congrArg (eval y) (divX_mul_X_add p.divX)
  have h1 : V (p.divX.eval y) ≤ 1 := valuation_eval_le_one V (fun i => by rw [coeff_divX]; exact hp _) h.le
  have h2 : V (p.divX.divX.eval y) ≤ 1 := valuation_eval_le_one V (fun i => by rw [coeff_divX, coeff_divX]; exact hp _) h.le
  simp only [eval_add, eval_mul, eval_X, eval_C, hy, coeff_divX, zero_add] at e e'
  have h3 : V (p.coeff 0) = V (p.divX.eval y) * V y := by
    rw [← map_mul, eq_neg_of_add_eq_zero_right e, Valuation.map_neg]
  rcases hc with hc | hc
  · exact absurd (hc.symm.trans h3) (mul_lt_one_of_nonneg_of_lt_one_right h1 zero_le h).ne'
  rw [h3, ← e', Valuation.map_add_eq_of_lt_right, hc, one_mul]
  rw [hc, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right h2 zero_le h

theorem valuation_natCast_le_one₇ (m : ℕ) : V m ≤ 1 := (natCast_mem V.integer m :)

theorem valuation_eq_one_of_coprime {r m : ℕ} (h : r.Coprime m) (hm : V m < 1) : V r = 1 := by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  by_contra hr
  have hr' := lt_of_le_of_ne (valuation_natCast_le_one₇ V r) hr
  have e' : (a : M) * r + b * m = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → M) e
  have : ∀ (a : ℤ) (x : M), V x < 1 → V (a * x) < 1 := fun a x hx => by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (intCast_mem V.integer a :) zero_le hx
  simpa [e'] using V.map_add_lt (this a _ hr') (this b _ hm)

theorem inv_int {ι : Type} [Fintype ι] [DecidableEq ι] {c : M} (hc : V c < 1) {o y : Matrix ι ι M}
    (ho : ∀ i j, V (o i j) ≤ 1) (hy : (1 + c • o) * y = 1) (i j : ι) : V (y i j) ≤ 1 := by
  obtain ⟨⟨p, q⟩, -, h⟩ := Finset.exists_max_image (Finset.univ : Finset (ι × ι)) (fun p => V (y p.1 p.2))
    ⟨(i, j), Finset.mem_univ _⟩
  refine (h (i, j) (Finset.mem_univ _)).trans (not_lt.1 fun h1 => ?_)
  have e : y p q = (1 : Matrix ι ι M) p q - c * ∑ k, o p k * y k q := by
    rw [← hy, add_mul, one_mul, smul_mul_assoc]; simp [Matrix.mul_apply]
  have h2 : V (c * ∑ k, o p k * y k q) < V (y p q) := by
    rw [map_mul]
    refine (mul_le_mul_right (V.map_sum_le fun k _ => ?_) _).trans_lt
      (mul_lt_of_lt_one_left (zero_lt_one.trans h1) hc)
    rw [map_mul]
    exact mul_le_of_le_one_of_le (ho p k) (h (k, q) (Finset.mem_univ _))
  have h3 : V ((1 : Matrix ι ι M) p q) < V (y p q) :=
    lt_of_le_of_lt (by rw [Matrix.one_apply]; split_ifs <;> simp) h1
  exact (V.map_sub_lt h3 h2).ne (congrArg V e).symm

theorem valuation_charpoly_coeff_le_one {ι : Type} [Fintype ι] [DecidableEq ι] {o : Matrix ι ι M} (ho : ∀ i j, V (o i j) ≤ 1) (k : ℕ) :
    V (o.charpoly.coeff k) ≤ 1 := by
  let o' : Matrix ι ι V.integer := fun i j => ⟨o i j, ho i j⟩
  rw [show o = o'.map V.integer.subtype from rfl, Matrix.charpoly_map, coeff_map]
  exact (o'.charpoly.coeff k).2
end val

theorem part (m D : ℕ) (hD : 0 < D) : ∃ r k, 0 < r ∧ r.Coprime m ∧ D ∣ r * m ^ k := by
  induction D using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨1, 0, by simp⟩
  | prime p hp =>
    by_cases h : p ∣ m
    · exact ⟨1, 1, by simpa using h⟩
    · exact ⟨p, 0, hp.pos, hp.coprime_iff_not_dvd.2 h, by simp⟩
  | mul a b ha hb =>
    obtain ⟨r, k, h1, h2, h3⟩ := ha (Nat.pos_of_mul_pos_right hD)
    obtain ⟨r', k', h1', h2', h3'⟩ := hb (Nat.pos_of_mul_pos_left hD)
    exact ⟨r * r', k + k', mul_pos h1 h1', h2.mul_left h2', by
      rw [pow_add, mul_mul_mul_comm]; exact mul_dvd_mul h3 h3'⟩

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)

theorem den_poly (p : E[X]) : ∃ D : ℕ, 0 < D ∧ ∀ w : Pl E, w.valuation E D = 1 → ∀ i,
    w.valuation E (p.coeff i) ≤ 1 := by
  choose M h h' using fun i => den_E (p.coeff i)
  refine ⟨∏ i ∈ p.support, M i, Finset.prod_pos fun i _ => h i, fun w hw i => ?_⟩
  by_cases hi : i ∈ p.support
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem M hi
    rw [hc, Nat.cast_mul, map_mul] at hw
    have := w.valuation_le_one (K := E) (⟨_, h' i⟩ : 𝓞 E)
    change w.valuation E (M i • _) ≤ 1 at this
    rwa [nsmul_eq_mul, map_mul, eq_one_of_one_le_mul_left (valuation_natCast_le_one₇ _ _) (valuation_natCast_le_one₇ _ _) hw.ge, one_mul] at this
  · simp [notMem_support_iff.1 hi]

variable (n) in
def IsReducedCharpolyOf (x : B) (q : E[X]) : Prop := IsPrd n E ((1 : E) ⊗ₜ[E] x) q

include Z
theorem charpoly_eq_map_reducedCharpoly₂ {x : B} {q : E[X]} (h : IsReducedCharpolyOf n x q) (A : Type) [CommRing A] [Algebra E A]
    (ψ : A ⊗[E] B ≃ₐ[A] Matrix (Fin n) (Fin n) A) : (ψ (1 ⊗ₜ x)).charpoly = q.map (algebraMap E A) :=
  Z.N.uniq A _ _ _ (Z.N.cp A ψ _).1 (by simpa using isReducedCharpoly_map (x := (1 : E) ⊗ₜ[E] x) (Algebra.ofId E A) h)

theorem aeval_reducedCharpoly₂ {x : B} {q : E[X]} (h : IsReducedCharpolyOf n x q) : aeval x q = 0 :=
  Algebra.TensorProduct.includeRight_injective (A := E)
    (algebraMap E E).injective (by rw [← aeval_algHom_apply, map_zero]; exact Z.N.root E _ q h)

theorem reducedNorm_eq_reducedCharpoly_coeff_zero (hn : 0 < n) {x : B} {q} (h : IsReducedCharpolyOf n x q) : reducedNorm₂ n E x = (-1) ^ n * q.coeff 0 :=
  (Z.N.rat E x).symm.trans (reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ (unit_n E E hn) h)

theorem reducedCharpoly_complex (A : Arch n (E := E) B) (i : A.I) {x : B} {q} (h : IsReducedCharpolyOf n x q) :
    (A.ψ i x).charpoly = q.map (A.φ i) := by
  let _ := (A.φ i).toAlgebra
  obtain ⟨Ψ, e⟩ := Z.N.cx (A.φ i) (A.ψ i) (A.scal i)
  have := charpoly_eq_map_reducedCharpoly₂ Z h ℂ Ψ
  rwa [e, one_smul] at this

variable {w : Pl E}
theorem mem_O (hw : w ∉ S) (x : LocalAlgebraAt B w) : x ∈ Z.F.O w ↔ ∀ i j, Valued.v (Z.F.ψ w hw x i j) ≤ 1 := by
  rw [← SetLike.mem_coe, Z.F.O_spl w hw]; rfl

theorem valuation_reducedCharpoly_coeff_le_one (hw : w ∉ S) {x : B} {q} (h : IsReducedCharpolyOf n x q) (hx : (1 : Ew E w) ⊗ₜ[E] x ∈ Z.F.O w) (k : ℕ) :
    w.valuation E (q.coeff k) ≤ 1 := by
  have := valuation_charpoly_coeff_le_one _ ((mem_O Z hw _).1 hx) k
  rwa [charpoly_eq_map_reducedCharpoly₂ Z h, coeff_map, v_alg] at this

theorem smul_mem_localOrder (hw : w ∉ S) {c : E} (hc : w.valuation E c ≤ 1) {x : LocalAlgebraAt B w} (hx : x ∈ Z.F.O w) :
    c • x ∈ Z.F.O w := by
  rw [mem_O Z hw] at *
  intro i j
  rw [← algebraMap_smul (Ew E w), map_smul, Matrix.smul_apply, smul_eq_mul, map_mul, v_alg]
  exact mul_le_one' hc (hx i j)

theorem inv_O (hw : w ∉ S) {c : E} (hc : w.valuation E c < 1) {o y : LocalAlgebraAt B w} (ho : o ∈ Z.F.O w)
    (hy : (1 + c • o) * y = 1) : y ∈ Z.F.O w := by
  rw [mem_O Z hw] at *
  refine inv_int _ (c := algebraMap E (Ew E w) c) (by rwa [v_alg]) ho ?_
  simpa [← algebraMap_smul (Ew E w) c, -algebraMap_smul] using congrArg (Z.F.ψ w hw) hy

theorem proj_adjoint_mem_localOrder (hw : conjPlace E w = w) {x : Ad E ⊗[E] B} (hx : pr B w x ∈ Z.F.O w) :
    pr B w (dag B (adc C) x) ∈ Z.F.O w := by
  have := Z.F.stab w x hx
  rwa [hw] at this

theorem lat : ∃ (e : Module.Basis (Fin (n ^ 2)) E B) (N : ℕ), 0 < N ∧ ∀ x ∈ Om e, ∀ w,
    pr B w ((N : E) • x) ∈ Z.F.O w := by
  obtain ⟨e, N, h, h'⟩ := Z.F.cmp
  refine ⟨e, N, h, fun x hx w => ?_⟩
  rw [map_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  exact (h' w _).1 fun i => by rw [repr_localComponent]; exact hx i w

theorem den (y : Ad E ⊗[E] B) : ∃ M : ℕ, 0 < M ∧ ∀ w, pr B w ((M : E) • y) ∈ Z.F.O w := by
  obtain ⟨e, N, h, h'⟩ := lat Z
  obtain ⟨M, a, b⟩ := exists_nsmul_mem_adelicBasisLattice e y
  refine ⟨N * M, mul_pos h a, fun w => ?_⟩
  rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul E M]
  exact h' _ b w

theorem app (y : Ad E ⊗[E] B) {c : E} (hc : c ≠ 0) : ∃ (b : B) (o : Ad E ⊗[E] B),
    (∀ w, pr B w o ∈ Z.F.O w) ∧ (1 : Ad E) ⊗ₜ[E] b = y + c • o := by
  obtain ⟨e, N, h, h'⟩ := lat Z
  have hN : (N : E) ≠ 0 := by exact_mod_cast h.ne'
  obtain ⟨b, hb⟩ := (dense_B (E := E) (B := B)).exists_mem_open
    ((isOpen_adelicBasisLattice e).preimage (continuous_sub_right ((c * N)⁻¹ • y))) ⟨(c * N)⁻¹ • y, by simp⟩
  refine ⟨(c * N) • b, _, h' _ hb, ?_⟩
  rw [TensorProduct.tmul_smul, smul_smul, smul_sub, smul_inv_smul₀ (mul_ne_zero hc hN)]; abel

end UnitaryTraceComparison.LandherrPencil
end
section

open scoped NumberField TensorProduct ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.LandherrPencil

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}

theorem exK (x : B) : ∃ (M : Type) (_ : Field M) (_ : Algebra E M) (_ : FiniteDimensional E M)
    (ι : M →ₐ[E] B) (α : M), ι α = x ∧ Module.finrank E M = (minpoly E x).natDegree ∧
    ∀ m, ∃ p : E[X], ι m = aeval x p ∧ m = aeval α p := by
  have hint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  set p := minpoly E x with hp
  have : Fact (Irreducible p) := ⟨minpoly.irreducible hint⟩
  have hp0 : p ≠ 0 := minpoly.ne_zero hint
  let φ : AdjoinRoot p →ₐ[E] B := Ideal.Quotient.liftₐ _ (aeval x) fun a ha => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [hp]
  have hφ : φ (AdjoinRoot.root p) = x := by
    change aeval x X = x
    simp
  refine ⟨AdjoinRoot p, inferInstance, inferInstance, (AdjoinRoot.powerBasis hp0).finite, φ, _, hφ,
    (AdjoinRoot.powerBasis hp0).finrank, fun m => ?_⟩
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective m
  exact ⟨q, rfl, (AdjoinRoot.aeval_eq q).symm⟩

theorem exM {x : B} (hx : star x = x) : ∃ (M : Type) (_ : Field M) (_ : Algebra E M)
    (_ : FiniteDimensional E M) (_ : StarRing M) (_ : StarModule E M) (ι : M →ₐ[E] B) (α : M),
    ι α = x ∧ ∀ m, ι (star m) = star (ι m) := by
  obtain ⟨M, _, _, _, ι, α, h, -, h'⟩ := exK (E := E) x
  have hi : Function.Injective ι := ι.toRingHom.injective
  have : ∀ m, ∃ m', ι m' = star (ι m) := fun m => by
    obtain ⟨p, e, -⟩ := h' m
    rw [e]
    clear e
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by simp [ha, hb]⟩
    | monomial k c => exact ⟨star c • α ^ k, by simp [aeval_monomial, ← Algebra.smul_def, h, hx]⟩
  choose s hs using this
  let _ : StarRing M :=
    { star := s
      star_involutive := fun m => hi (by rw [hs, hs, star_star])
      star_mul := fun a b => hi (by simp only [map_mul, hs, star_mul])
      star_add := fun a b => hi (by simp only [map_add, hs, star_add]) }
  have hs' : ∀ m, ι (star m) = star (ι m) := hs
  exact ⟨M, _, _, ‹_›, _, ⟨fun c m => hi (by simp only [map_smul, hs', star_smul])⟩, ι, α, h, hs'⟩

variable (Z : Setup n B C S)
include Z

theorem ex_sym (hn : n.Prime) : ∃ s : B, star s = s ∧ s ∉ (algebraMap E B).range ∧
    ∀ w : Pl E, (1 : Ew E w) ⊗ₜ[E] s ∈ Z.F.O w := by
  obtain ⟨s, h1, h2⟩ : ∃ s : B, star s = s ∧ s ∉ (algebraMap E B).range := by
    by_contra! H
    obtain ⟨e, he⟩ : ∃ e : E, star e - e ≠ 0 := by
      by_contra! h
      exact IsCMField.complexConj_ne_one E (AlgEquiv.ext fun e => sub_eq_zero.1 (h e))
    have : (⊥ : Subalgebra E B) = ⊤ := eq_top_iff.2 fun b _ => by
      obtain ⟨c, hc⟩ := H (b + star b) (by simp [add_comm])
      obtain ⟨d, hd⟩ := H ((star e - e) • (b - star b)) (by simp only [star_smul, star_sub, star_star]; module)
      have : b = (2 : E)⁻¹ • (algebraMap E B c + (star e - e)⁻¹ • algebraMap E B d) := by
        rw [hc, hd, inv_smul_smul₀ he]; module
      rw [this]
      exact Subalgebra.smul_mem _ (add_mem (algebraMap_mem _ _) (Subalgebra.smul_mem _ (algebraMap_mem _ _) _)) _
    have h := Subalgebra.bot_eq_top_iff_finrank_eq_one.1 this
    rw [Z.D.dim, pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at h
    exact hn.ne_one h
  obtain ⟨M, h, h'⟩ := den Z ((1 : Ad E) ⊗ₜ[E] s)
  have hM : (M : E) ≠ 0 := by exact_mod_cast h.ne'
  refine ⟨(M : E) • s, by simp [h1], fun ⟨c, hc⟩ => h2 ⟨(M : E)⁻¹ • c, ?_⟩, fun w => ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one, smul_assoc, ← Algebra.algebraMap_eq_smul_one, hc, inv_smul_smul₀ hM]
  · have := h' w
    rwa [← TensorProduct.tmul_smul] at this

theorem sep (hn : n.Prime) (A : Arch n (E := E) B) (i : A.I) {s : B} (hs : s ∉ (algebraMap E B).range) :
    (A.ψ i s).charpoly.Separable := by
  obtain ⟨q, hq⟩ := Z.N.ex E ((1 : E) ⊗ₜ[E] s)
  have hint : IsIntegral E s := Algebra.IsIntegral.isIntegral s
  have h1 : q.natDegree = n := by
    rw [← natDegree_map (A.φ i), ← reducedCharpoly_complex Z A i hq]; simp
  have h2 := minpoly.dvd E s (aeval_reducedCharpoly₂ Z hq)
  have h3 : (minpoly E s).natDegree ∣ n ^ 2 := by
    obtain ⟨M, _, _, _, ι, α, -, h, -⟩ := exK (E := E) s
    let _ : Module M B := Module.compHom B ι.toRingHom
    have : IsScalarTower E M B := ⟨fun a b c => by
      change ι (a • b) * c = a • (ι b * c)
      rw [map_smul, smul_mul_assoc]⟩
    rw [← h, ← Z.D.dim, ← Module.finrank_mul_finrank E M B]
    exact dvd_mul_right _ _
  have h4 := natDegree_le_of_dvd h2 hq.1.ne_zero
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hn).1 h3
  have h5 : (minpoly E s).natDegree = n := by
    interval_cases k
    · exact absurd (minpoly.natDegree_eq_one_iff.1 (by simpa using e)) hs
    · simpa using e
    · have := hn.two_le
      nlinarith
  obtain rfl : q = minpoly E s := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq.1 h2 (by omega)
  rw [reducedCharpoly_complex Z A i hq]
  exact (minpoly.irreducible hint).separable.map

theorem bezout (A : Arch n (E := E) B) (i : A.I) (c h : B) (H : ∀ z : ℂ, ¬ X ^ 2 ∣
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

theorem generic (hn : n.Prime) (A : Arch n (E := E) B) (i : A.I) {s h : B} (b : B) (h1 : star s = s)
    (h2 : s ∉ (algebraMap E B).range) (hh : (A.ψ i h).PosDef) {m : ℕ} (hm : 1 < m) : ∃ k : ℕ, ∀ z : ℂ,
    ¬ X ^ 2 ∣ ((Matrix.scalar _ z + A.ψ i (star (s + ((m : E) ^ (k + 2))⁻¹ • b))) * A.ψ i h *
      (Matrix.scalar _ z + A.ψ i (s + ((m : E) ^ (k + 2))⁻¹ • b))).charpoly := by
  have : Nonempty (Fin n) := ⟨⟨0, hn.pos⟩⟩
  by_contra! H
  refine (pencil (A.ψ i b) (A.ψ i (star b)) (by rw [Matrix.IsHermitian, ← A.adj, h1]) (sep Z hn A i h2)
    hh).not_infinite (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((m : ℂ) ^ (k + 2))⁻¹)
      (fun a b e => ?_) fun k => ?_)
  · have : m ^ (a + 2) = m ^ (b + 2) := by exact_mod_cast inv_injective e
    simpa using Nat.pow_right_injective hm this
  · have e : ∀ y, A.ψ i (((m : E) ^ (k + 2))⁻¹ • y) = ((m : ℂ) ^ (k + 2))⁻¹ • A.ψ i y := fun y => by
      rw [Algebra.smul_def, map_mul, A.scal, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]; simp
    simpa only [Set.mem_ofPred_eq, star_add, star_smul, h1, star_inv₀, star_pow, star_natCast, map_add, e] using H k

end UnitaryTraceComparison.LandherrPencil
end
