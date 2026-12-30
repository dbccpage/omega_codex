import Gln.GaussianModel.ArthurParameters.Arithmetic.CMOrder
import Gln.GaussianModel.Ramanujan.Lattice.ArithmeticGroup.Krasner
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.Topology.Algebra.MvPolynomial

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Arithmetic
open Polynomial Filter Topology RamanujanBound.Arith Matrix Module
variable {p : ℕ} {O F K : Type} [NontriviallyNormedField F] [Field K] [Algebra F K]

theorem mem_range_of_commute {r : Type} [Fintype r] [DecidableEq r] (b : Basis r F K) {y : K} (gen : Algebra.adjoin F {y} = ⊤) {X}
    (h : Commute X (Algebra.leftMulMatrix b y)) : ∃ x, Algebra.leftMulMatrix b x = X := by
  have c (x : K) : Commute X (Algebra.leftMulMatrix b x) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute (R := F) (by rw [← AlgHom.map_adjoin_singleton, gen]; exact ⟨x, trivial, rfl⟩) h
  obtain ⟨f, rfl⟩ := (LinearMap.toMatrixAlgEquiv b).surjective X
  refine ⟨f 1, congrArg (LinearMap.toMatrixAlgEquiv b) (LinearMap.ext fun x => ?_)⟩
  simpa [mul_comm] using congr($((Commute.of_map (LinearMap.toMatrixAlgEquiv b).injective (y := Algebra.lmul F K x) (c x)).eq) 1).symm

variable [CompleteSpace F] [IsUltrametricDist F] [CharZero F] [FiniteDimensional F K]

open IntermediateField in
theorem exists_nearby (x : K) : ∃ ε > 0, ∀ f : F[X], f.IsMonicOfDegree (minpoly F x).natDegree →
    (∀ i, ‖f.coeff i - (minpoly F x).coeff i‖ < ε) → ∃ θ : K, minpoly F θ = f := by
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type) (_ : NormedField L) (_ : NormedAlgebra F L), IsAlgClosure F L :=
    ⟨AlgebraicClosure F, spectralNorm.normedField F _, spectralNorm.normedAlgebra F _, inferInstanceAs (IsAlgClosure F (AlgebraicClosure F))⟩
  have := IsAlgClosure.isAlgClosed F (K := L)
  let φ : K →ₐ[F] L := IsAlgClosed.lift
  have int (a : L) : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  simp only [← minpoly.algHom_eq φ φ.injective]
  set d := (minpoly F (φ x)).natDegree
  have hd : d ≠ 0 := (minpoly.natDegree_pos (int _)).ne'
  have T : Tendsto (fun ε : ℝ => ((d + 1) * ε) ^ (d : ℝ)⁻¹ * max ‖φ x‖ 1) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop (disch := positivity)) _ _ (by simp [hd])).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h, pos⟩ := ((((minpoly F (φ x)).rootSet_finite L).sdiff (t := {φ x})).eventually_all.2
    (fun a h => T.eventually_lt_const (norm_sub_pos_iff.2 (Ne.symm h.2))) |>.and self_mem_nhdsWithin).exists
  refine ⟨ε, pos, fun f m c => ?_⟩
  obtain ⟨b, hb, l⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt pos (minpoly.aeval _ (φ x)) (minpoly.monic (int _))
    m.monic m.natDegree_eq c (IsAlgClosed.splits _)
  have le : F⟮φ x⟯ ≤ F⟮b⟯ := adjoin_simple_le_iff.2 <| IsKrasner.krasner (minpoly.irreducible (int _)).separable
    (IsAlgClosed.splits _) (int b) fun a c ne => l.trans (h a ⟨(isConjRoot_iff_mem_minpoly_rootSet (int _)).1 c, ne.symm⟩)
  have dvd := minpoly.dvd F b (mem_aroots.1 hb).2
  have := adjoin.finiteDimensional (int b)
  have e := eq_of_le_of_finrank_le le (by
    rw [adjoin.finrank (int _), adjoin.finrank (int _)]; exact (natDegree_le_of_dvd dvd m.ne_zero).trans m.natDegree_eq.le)
  obtain ⟨θ, rfl⟩ : ∃ θ, φ θ = b := (adjoin_simple_le_iff (K := φ.fieldRange)).1 (e ▸ adjoin_simple_le_iff.2 ⟨x, rfl⟩)
  refine ⟨θ, (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (int _)) m.monic dvd ?_).symm⟩
  rw [← adjoin.finrank (int _), ← e, adjoin.finrank (int _), m.natDegree_eq]

omit [CompleteSpace F] [IsUltrametricDist F] [CharZero F] in
theorem continuous_charpoly {r} (i) : Continuous fun X : Matrix (Fin r) (Fin r) F => X.charpoly.coeff i := by
  have (M : Matrix (Fin r) (Fin r) F) : M.charpoly.coeff i = ((charpoly.univ F (Fin r)).coeff i).eval fun p => M p.1 p.2 := by
    rw [MvPolynomial.eval, charpoly.univ_coeff_eval₂Hom]; rfl
  simp only [this]
  exact (MvPolynomial.continuous_eval _).comp' (by fun_prop)

omit [CompleteSpace F] [IsUltrametricDist F] [CharZero F] in
theorem exists_basis {r} (L : K →ₐ[F] Matrix (Fin r) (Fin r) F) (e : finrank F K = r) : ∃ b : Basis (Fin r) F K, ∀ y, Algebra.leftMulMatrix b y = L y := by
  have : NeZero r := .of_pos (e ▸ finrank_pos)
  let f : K →ₗ[F] Fin r → F := ⟨⟨(L · *ᵥ 1), by simp [add_mulVec]⟩, by simp [smul_mulVec]⟩
  obtain ⟨b, h⟩ : ∃ b : Basis (Fin r) F K, ∀ x, b.repr x = L x *ᵥ 1 := ⟨.ofEquivFun <| f.linearEquivOfInjective
    ((injective_iff_map_eq_zero f).2 fun x z => by_contra fun ne => by simpa [f, ← map_mul, ne] using congr(L x⁻¹ *ᵥ $z)) (by simpa), fun _ => rfl⟩
  refine ⟨b, fun y => ext_iff_mulVec.2 (b.equivFun.surjective.forall.2 fun x => ?_)⟩
  rw [b.equivFun_apply, Algebra.leftMulMatrix_mulVec_repr]; simp [h]

variable (F K) in
theorem eventually_generates : ∃ (r : ℕ) (X₀ : Matrix (Fin r) (Fin r) F), ∀ᶠ X in 𝓝 X₀,
    ∃ (b : Basis (Fin r) F K) (y : K), Algebra.adjoin F {y} = ⊤ ∧ Algebra.leftMulMatrix b y = X := by
  let P := Field.powerBasisOfFiniteOfSeparable F K
  obtain ⟨ε, pos, near⟩ := exists_nearby (F := F) P.gen
  refine ⟨P.dim, Algebra.leftMulMatrix P.basis P.gen, ?_⟩
  filter_upwards [(Set.finite_Iic P.dim).eventually_all.2 fun i _ => (continuous_charpoly i).tendsto _ |>.eventually (Metric.ball_mem_nhds _ pos)] with X h
  obtain ⟨y, e⟩ := near X.charpoly ⟨by simp, X.charpoly_monic⟩ fun i => by
    obtain l | l := le_or_gt i P.dim
    · simpa only [charpoly_leftMulMatrix, dist_eq_norm] using h i l
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt] <;> simpa
  have int : IsIntegral F y := .of_finite F y
  have gen := Algebra.adjoin_eq_top_of_primitive_element int.isAlgebraic ((Field.primitive_element_iff_minpoly_natDegree_eq F y).2 (by simp [e, P.finrank]))
  obtain ⟨L, rfl⟩ : ∃ L : K →ₐ[F] _, L y = X := ⟨(PowerBasis.ofAdjoinEqTop int gen).lift X (by simpa [e] using X.aeval_self_charpoly),
    by simpa only [PowerBasis.ofAdjoinEqTop_gen] using (PowerBasis.ofAdjoinEqTop int gen).lift_gen X (by simpa [e] using X.aeval_self_charpoly)⟩
  exact (exists_basis L P.finrank).imp fun b h => ⟨y, gen, h y⟩

variable [CommRing O] [Algebra O F] (E : CMFieldOrder p O F) (K)

structure Above where
  r : ℕ
  b : Basis (Fin r) F K
  θ : Matrix (Fin r) (Fin r) E.Λ
  hermitian : θᴴ = θ
  A : Type
  [ring : CommRing A]
  j : A →+* Matrix (Fin r) (Fin r) E.Λ
  exists_eq {X} : Commute X θ → ∃ a, j a = X
  (κ κ' : A →+* K)
  map_κ (a) : Algebra.leftMulMatrix b (κ a) = (j a).map E.ι
  map_κ' (a) : Algebra.leftMulMatrix b (κ' a) = (j a)ᴴ.map E.ι
attribute [instance] Above.ring

instance [IsLocal p O F] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] [Finite (IsLocalRing.ResidueField O)] : Nonempty (Above K E) := by
  obtain ⟨r, X₀, h⟩ := eventually_generates F K
  obtain ⟨Y, b, y, gen, e⟩ := ((Function.Surjective.denseRange (f := fun Y : Fin r → Fin r → F × F => of fun a b => (Y a b).1 + (Y b a).2)
    fun X => ⟨fun a b => (X a b, 0), by ext; simp⟩).comp (.piMap fun _ => .piMap fun _ => dense_order E) (by fun_prop)).mem_nhds h
  obtain ⟨θ, herm, e⟩ : ∃ θ : Matrix _ _ E.Λ, θᴴ = θ ∧ Algebra.leftMulMatrix b y = E.ι.mapMatrix θ :=
    ⟨_, isHermitian_add_transpose_self (of Y), e.trans (by ext; simp)⟩
  have mem {X} (c : Commute X θ) := mem_range_of_commute b gen (e ▸ c.map E.ι.mapMatrix)
  let A := Subring.centralizer {θ}
  have c (a : A) : Commute a.1 θ := (a.2 θ rfl).symm
  obtain ⟨κ, u⟩ := exists_factor (f := (Algebra.leftMulMatrix b).toRingHom) (Algebra.leftMulMatrix_injective b) (E.ι.mapMatrix.comp A.subtype) fun a => mem (c a)
  have comm (a a' : A) : a * a' = a' * a := Subtype.ext <| map_injective (injective_of_algebraic E.ι) <|
    (u (a * a')).symm.trans (.trans (by rw [map_mul, mul_comm, ← map_mul]) (u (a' * a)))
  let s : A →+* A := .mk' ⟨⟨fun a => ⟨a.1ᴴ, fun _ e => by simpa [herm, show _ = θ from e] using congr($((c a).eq)ᴴ)⟩, Subtype.ext (by simp)⟩,
    fun a a' => Subtype.ext (by rw [comm a]; simp)⟩ fun _ _ => Subtype.ext (by simp)
  exact ⟨{ r, b, θ, hermitian := herm, A, ring := ⟨comm⟩, j := A.subtype, κ, κ' := κ.comp s, map_κ := u, map_κ' a := u (s a)
           exists_eq c := ⟨⟨_, fun _ e => e ▸ c.symm⟩, rfl⟩ }⟩

end ArthurParameters.Arithmetic
