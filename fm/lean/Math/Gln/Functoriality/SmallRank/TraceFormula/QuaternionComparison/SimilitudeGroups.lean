import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.Statements
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.IntegralElements
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.MinimalPolynomial
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.SimilitudeFactor
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Valuations
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
variable (d : CMQuaternionData)
def S2 (g : FiniteAdelicGL2 d.K) (ν : (RationalFiniteAdeles d.K)ˣ) : Prop :=
  QuaternionJacquetLanglands.θ d.C g * GeneralLinearGroup.scalar _ (Units.map (RationalFiniteAdeles d.K).subtype.toMonoidHom ν) = g
def G2 : Subgroup (FiniteAdelicGL2 d.K) := Subgroup.closure {g | ∃ ν, S2 d g ν}
def D2 : Subgroup (G2 d) := Subgroup.closure {g | g.1.val ∈
  Submodule.span d.K (Set.range fun x : d.Q.D => (d.Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K))}
def p2 (w : Pl d.K) : G2 d →* GLw w 2 := (SimpleTraceFormula.cp w).comp (G2 d).subtype
abbrev H2 (s : Pl d.K) : Type := (p2 d s).ker
def I2 (w : Pl d.K) (i : GLw w 2 →* G2 d) : Prop :=
  ∀ h, p2 d w (i h) = h ∧ S2 d (i h).1 1 ∧ ∀ u, u ≠ w → u ≠ conjPlace d.K w → p2 d u (i h) = 1
def IsOppositeCentralElement (w : Pl d.K) (a : ℚ) (c : G2 d) : Prop :=
  ∀ u, (p2 d u c).val = Matrix.scalar _ (if Opp d.E₀ w u then (a : Ew d.K u) else 1)
def IsGoodSimilitudeLevel (K' : Subgroup (G2 d)) (w : Pl d.K) : Prop := (∀ g ∈ K', p2 d w g ∈ KOs w 2) ∧
  (∀ i, I2 d w i → ∀ h ∈ KOs w 2, i h ∈ K') ∧ ∀ (a : ℚ) c, Valued.v (a : Ew d.K w) = 1 → IsOppositeCentralElement d w a c → c ∈ K'
def cF (u : Pl d.K) (X : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)) : Matrix (Fin 2) (Fin 2) (Ew d.K u) :=
  (X.map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K)).map (DefiniteUnitaryGroup.ev u)
def fu (u : Pl d.K) : d.F →+* Ew d.K u := (algebraMap d.K (Ew d.K u)).comp (algebraMap d.F d.K)
def reF (φ : d.K →+* ℂ) (a : d.F) : ℝ := (φ (algebraMap d.F d.K a)).re
structure SimilitudeGroupFacts : Prop where
  mem : ∀ g, g ∈ G2 d ↔ ∃ ν, S2 d g ν
  memD : ∀ g : G2 d, g ∈ D2 d ↔ ∃ (x : d.Q.Dˣ) (z : d.Kˣ) (c : ℚ), 0 < c ∧
    g.1.val = (z : d.K) • (d.Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) ∧
    algebraMap d.F d.K (d.Q.reducedNorm₂ x) * (z * star (z : d.K)) = c
  top : IsTopologicalGroup (G2 d)
  inc : ∀ w, conjPlace d.K w ≠ w → ∃ i : GLw w 2 →* G2 d, I2 d w i ∧ Continuous i ∧ Continuous (p2 d w) ∧
    (∀ h g, p2 d w g = 1 → Commute (i h) g) ∧ ∀ i', I2 d w i' → i' = i
  cz : ∀ w (a : ℚ), SplitE d.E₀ w → a ≠ 0 → conjPlace d.K w ≠ w ∧
    ∃ c, IsOppositeCentralElement d w a c ∧ c ∈ Subgroup.center (G2 d) ∧ ∀ c', IsOppositeCentralElement d w a c' → c' = c
  fin : ∀ K' : Subgroup (G2 d), IsOpen (K' : Set (G2 d)) → IsCompact (K' : Set (G2 d)) → Fin2 (D2 d) K' ∧
    ∀ᶠ w in Filter.cofinite, SplitE d.E₀ w → IsGoodSimilitudeLevel d K' w
def SimilitudeGroupFactsForAll : Prop := ∀ d, SimilitudeGroupFacts d
structure IsRamificationPair (s : Pl d.K) (φ₀ : d.K →+* ℂ) (a b : d.F) : Prop where
  neg : ∀ φ, reF d φ a < 0
  pos : 0 < reF d φ₀ b
  oth : ∀ φ, InfinitePlace.mk φ ≠ InfinitePlace.mk φ₀ → reF d φ b < 0
  anisotropicAtPair : ∀ u, u = s ∨ u = conjPlace d.K s → ∀ x : Fin 4 → Ew d.K u,
    x 0 ^ 2 - fu d u a * x 1 ^ 2 - fu d u b * x 2 ^ 2 + fu d u (a * b) * x 3 ^ 2 = 0 → x = 0
  nm : ∃ x y : FiniteAdeles₄ d.F, ∀ u, u ≠ s → u ≠ conjPlace d.K s → (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K x) u ^ 2 -
    fu d u a * (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K y) u ^ 2 = fu d u b
def QuaternionParametersExist : Prop := ∀ (d : CMQuaternionData) s φ₀, SplitE d.E₀ s → ∃ a b, IsRamificationPair d s φ₀ a b
def CMFieldEmbedding : Prop := ∀ (d : CMQuaternionData) s φ₀ a b, SplitE d.E₀ s → IsRamificationPair d s φ₀ a b → ∀ m : d.F, (∀ φ, reF d φ m < 0) →
  ¬ IsSquare (fu d s m) → ∃ x y z : d.F, a * x ^ 2 + b * y ^ 2 - a * b * z ^ 2 = m
structure InvolutiveAlgebraData (s : Pl d.K) : Type 1 where
  B : Type
  [dr : DivisionRing B]
  [al : Algebra d.K B]
  [sr : StarRing B]
  [sm : StarModule d.K B]
  [fd : FiniteDimensional d.K B]
  C : AdelicConjHermitianUnit d.K B
  hC : C.toAdConj = d.C
  I : Inf d.K B 2
  dat : PositiveInvolutionDivisionAlgebra B 2 {s, conjPlace d.K s}
  B0 : Type
  [dr0 : DivisionRing B0]
  [al0 : Algebra d.F B0]
  i : B0 →+* B
  i_alg : ∀ a, i (algebraMap d.F B0 a) = algebraMap d.K B (algebraMap d.F d.K a)
  trd : B0 →ₗ[d.F] d.F
  reducedNorm₂ : B0 →* d.F
  cay : ∀ x, x * (algebraMap d.F B0 (trd x) - x) = algebraMap d.F B0 (reducedNorm₂ x)
  reducedTraceOne : trd 1 = 2
  bar : ∀ x, star (i x) * C.b0 = C.b0 * i (algebraMap d.F B0 (trd x) - x)
  ψ : ∀ u, u ≠ s → u ≠ conjPlace d.K s → Spl B 2 u
  ι : B0 →ₗ[d.F] Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)
  ι_loc : ∀ u h h' x, ψ u h h' (1 ⊗ₜ[d.K] i x) = cF d u (ι x) ∧ (cF d u (ι x)).trace = fu d u (trd x) ∧
    (cF d u (ι x)).det = fu d u (reducedNorm₂ x)
  bas : ∃ (b : Module.Basis (Fin 4) d.F B0) (b' : Module.Basis (Fin 4) d.K B)
    (b'' : Module.Basis (Fin 4) (FiniteAdeles₄ d.F) (Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F))), ∀ n, b' n = i (b n) ∧ b'' n = ι (b n)
  pos : ∀ (φ : d.K →+* ℂ) (ψ : B →+* Matrix (Fin 2) (Fin 2) ℂ), IsArch φ ψ →
    InfinitePlace.mk φ ≠ InfinitePlace.mk (I.φ.comp (algebraMap d.K Qb)) → (ψ C.b0).PosDef
  ind : (I.ψ C.b0).det.re < 0
  det : ∀ (φ : d.K →+* ℂ) (ψ : B →+* Matrix (Fin 2) (Fin 2) ℂ), IsArch φ ψ → ∀ x,
    (ψ (i x)).det = reF d φ (reducedNorm₂ x) ∧ (ψ (i x)).trace = reF d φ (trd x)
  reducedNormPos : ∀ φ : d.K →+* ℂ, InfinitePlace.mk φ ≠ InfinitePlace.mk (I.φ.comp (algebraMap d.K Qb)) →
    ∀ x, x ≠ 0 → 0 < reF d φ (reducedNorm₂ x)
  oth : ∃ φ : d.K →+* ℂ, InfinitePlace.mk φ ≠ InfinitePlace.mk (I.φ.comp (algebraMap d.K Qb))
  neg : ∃ x, reF d (I.φ.comp (algebraMap d.K Qb)) (reducedNorm₂ x) < 0
  emb : ∀ t n : d.F, (∀ φ, reF d φ (t ^ 2 - 4 * n) < 0) → ¬ IsSquare (fu d s (t ^ 2 - 4 * n)) →
    ∃ x, trd x = t ∧ reducedNorm₂ x = n
  nrm : ∀ n : d.F, (∀ φ, 0 < reF d φ n) → ∃ x, reducedNorm₂ x = n
  sn : ∀ x ∉ (algebraMap d.F B0).range, (∀ y, Commute y x ↔ ∃ a b : d.F, y = algebraMap d.F _ a + b • x) ∧
    ¬ IsSquare (fu d s (trd x ^ 2 - 4 * reducedNorm₂ x)) ∧
    ∀ x', trd x' = trd x → reducedNorm₂ x' = reducedNorm₂ x → ∃ y : B0ˣ, x' = y * x * y⁻¹.val
attribute [instance] InvolutiveAlgebraData.dr InvolutiveAlgebraData.al InvolutiveAlgebraData.sr InvolutiveAlgebraData.sm InvolutiveAlgebraData.fd InvolutiveAlgebraData.dr0 InvolutiveAlgebraData.al0
def QuaternionAlgebraExists : Prop := ∀ (d : CMQuaternionData) s, SplitE d.E₀ s → Nonempty (InvolutiveAlgebraData d s)
variable {d} {s : Pl d.K} (A : InvolutiveAlgebraData d s)
abbrev InvolutiveAlgebraData.G : Type := TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup A.B A.C
abbrev InvolutiveAlgebraData.LocalAlgebraUnits : Type := (LocalAlgebraAt A.B s)ˣ
structure InvolutiveAlgebraData.Tr where
  eG : A.G ≃* H2 d s × A.LocalAlgebraUnits
  eΓ : G2 d ≃* H2 d s × GLw s 2
  cG : Continuous eG ∧ Continuous eG.symm
  cΓ : Continuous eΓ ∧ Continuous eΓ.symm
  G_s : ∀ δ, (eG δ).2 = UnitaryTraceComparison.prF s δ.1
  G_u : ∀ δ u h h', (p2 d u (eG δ).1.1).val = TwistedShimuraCohomology.cw (A.ψ u h h') δ
  G_ν : ∀ δ ν, TwistedShimuraCohomology.Sim A.C (A.C.b0 : A.B) δ.1 ν ↔ S2 d (eG δ).1.1.1 ν
  Γ_s : ∀ g, (eΓ g).2 = p2 d s g
  Γ_u : ∀ g u, u ≠ s → u ≠ conjPlace d.K s → p2 d u (eΓ g).1.1 = p2 d u g
  Γ_ν : ∀ g ν, S2 d g.1 ν ↔ S2 d (eΓ g).1.1.1 ν
  Γ_H : ∀ h : H2 d s, eΓ h.1 = (h, 1)
def TrEx : Prop := ∀ (d : CMQuaternionData) s (A : InvolutiveAlgebraData d s), SplitE d.E₀ s → SimilitudeGroupFacts d → Nonempty A.Tr
def InvolutiveAlgebraData.Uni : Prop := (∀ τ : TwistedShimuraCohomology.Tri A.C A.I, ∃ (τ' : TwistedShimuraCohomology.Tri A.C A.I) (γ : A.Bˣ) (lam : ℂ),
    τ'.β = A.C.b0 ∧ τ.Hom τ' γ lam 1) ∧
  ∀ δ : A.G, δ ∈ TwistedShimuraCohomology.Del A.B A.C ↔ ∃ (x : A.B0ˣ) (z : d.Kˣ) (c : ℚ), 0 < c ∧
    δ.1.val = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x) ∧ algebraMap d.F d.K (A.reducedNorm₂ x) * (z * star (z : d.K)) = c
def QuaternionAlgebraUniformity : Prop := ∀ (d : CMQuaternionData) s (A : InvolutiveAlgebraData d s), A.Uni
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open UnitarySimilitudeShimura (GLw RationalFiniteAdeles)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Cg
section cph
open WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {L : Type} [Field L] [NumberField L]
  [IsCMField L] [Algebra F L]
theorem star_algebraMap_base (a : F) : star (algebraMap F L a) = algebraMap F L a :=
  (IsCMField.complexConj_eq_self_iff L _).2 ((mem_maximalRealSubfield_iff _).2 fun φ =>
    RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap F L))) a)
theorem ov_cPl {v u} (h : PlaceLiesOverAlong₂ (algebraMap F L) v u) : PlaceLiesOverAlong₂ (algebraMap F L) v (conjPlace L u) := by
  ext a
  change IsCMField.ringOfIntegersComplexConj L (RingOfIntegers.mapRingHom _ a) ∈ u.asIdeal ↔ a ∈ v.asIdeal
  rw [← h, Ideal.mem_comap]
  exact iff_of_eq (congrArg _ (RingOfIntegers.ext (star_algebraMap_base (a : F))))
theorem adelic_conj_adeleMap (C : AdConj L) (a : FiniteAdeles₄ F) : C.c (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L a) = UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L a := by
  refine IsDedekindDomain.FiniteAdeleRing.ext _ fun u => ?_
  obtain ⟨u, rfl⟩ : ∃ t, conjPlace L t = u := ⟨_, cPl_cPl u⟩
  obtain ⟨g, hg⟩ := (ov_cPl (liesOver_placeBelow₂ (algebraMap F L) u)).ex
  rw [Ph_apply_place hg (ov_cPl (liesOver_placeBelow₂ _ u)), c_apply C rfl]
  have e2 : Ex (starRingEnd L) (cw C (rfl : conjPlace L u = _)) := ⟨continuous_localConj _ _, cw_algebraMap_eq_algebraMap_star _ _⟩
  have e3 := e2.comp (ex_algebraMap_fu (E := F) u)
  rw [show (starRingEnd L).comp (algebraMap F L) = algebraMap F L from RingHom.ext star_algebraMap_base] at e3
  exact RingHom.congr_fun (e3.uniq hg) _
end cph
section bas
variable {S R : Type} [CommRing S] [CommRing R]
theorem basis_map (f : S →+* R) (b : Module.Basis (Fin 4) S (Matrix (Fin 2) (Fin 2) S)) :
    ∃ bm : Module.Basis (Fin 4) R (Matrix (Fin 2) (Fin 2) R), ∀ n, bm n = (b n).map f := by
  let P : Matrix (Fin 4) (Fin 2 × Fin 2) S := fun n a => b n a.1 a.2
  let Q : Matrix (Fin 2 × Fin 2) (Fin 4) S := fun a n => b.repr (Matrix.single a.1 a.2 1) n
  have e1 : ∀ M : Matrix (Fin 2) (Fin 2) S, M = ∑ a : Fin 2 × Fin 2, M a.1 a.2 • Matrix.single a.1 a.2 1 := by
    intro M; ext i j
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]
  have hPQ : P * Q = 1 := by
    ext m n
    have e := congrArg (fun x => b.repr x n) (e1 (b m))
    simp only [b.repr_self, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at e
    rw [Finsupp.single_apply] at e
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact e.symm
  have hQP : Q * P = 1 := by
    ext a c
    have e := congrFun (congrFun (b.sum_repr (Matrix.single a.1 a.2 1)) c.1) c.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine e.trans ?_
    obtain ⟨a1, a2⟩ := a; obtain ⟨c1, c2⟩ := c
    simp [Matrix.single_apply, Prod.ext_iff]
  let P' := P.map f
  let Q' := Q.map f
  have h1 : P' * Q' = 1 := by rw [← Matrix.map_mul, hPQ, Matrix.map_one _ f.map_zero f.map_one]
  have h2 : Q' * P' = 1 := by rw [← Matrix.map_mul, hQP, Matrix.map_one _ f.map_zero f.map_one]
  let e : Matrix (Fin 2) (Fin 2) R ≃ₗ[R] (Fin 4 → R) :=
    { toFun := fun M => (fun a : Fin 2 × Fin 2 => M a.1 a.2) ᵥ* Q'
      invFun := fun y => Matrix.of fun i j => (y ᵥ* P') (i, j)
      map_add' := fun M N => Matrix.add_vecMul _ _ _
      map_smul' := fun c M => by change _ = c • _; rw [← Matrix.smul_vecMul]; rfl
      left_inv := fun M => by
        ext i j
        change ((fun a : Fin 2 × Fin 2 => M a.1 a.2) ᵥ* Q' ᵥ* P') (i, j) = M i j
        rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
      right_inv := fun y => by
        change (fun a : Fin 2 × Fin 2 => (y ᵥ* P') a) ᵥ* Q' = y
        rw [show (fun a : Fin 2 × Fin 2 => (y ᵥ* P') a) = y ᵥ* P' from rfl, Matrix.vecMul_vecMul, h1,
          Matrix.vecMul_one] }
  refine ⟨Module.Basis.ofEquivFun e, fun n => ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  ext i j
  change (Pi.single n 1 ᵥ* P') (i, j) = f (b n i j)
  rw [Matrix.single_one_vecMul]; rfl
end bas
section s2
variable {d : CMQuaternionData}
theorem sc_comm {R : Type} [CommRing R] (z : Rˣ) (x : GL (Fin 2) R) :
    x * GeneralLinearGroup.scalar _ z = GeneralLinearGroup.scalar _ z * x :=
  Units.ext (Matrix.scalar_commute (z : R) (fun _ => Commute.all _ _) x.val).symm.eq
abbrev nA (ν : (RationalFiniteAdeles d.K)ˣ) : (Ad d.K)ˣ := Units.map (RationalFiniteAdeles d.K).subtype.toMonoidHom ν
theorem S2_mul {g h : FiniteAdelicGL2 d.K} {ν μ : (RationalFiniteAdeles d.K)ˣ} (hg : S2 d g ν) (hh : S2 d h μ) : S2 d (g * h) (ν * μ) := by
  unfold S2 at *
  rw [map_mul (QuaternionJacquetLanglands.θ d.C), map_mul (Units.map _), map_mul (GeneralLinearGroup.scalar _)]
  calc _ = QuaternionJacquetLanglands.θ d.C g * (QuaternionJacquetLanglands.θ d.C h * GeneralLinearGroup.scalar _ (nA ν)) *
      GeneralLinearGroup.scalar _ (nA μ) := by simp only [mul_assoc]
    _ = _ := by rw [sc_comm (nA ν) (QuaternionJacquetLanglands.θ d.C h), ← mul_assoc (QuaternionJacquetLanglands.θ d.C g), hg, mul_assoc, hh]
theorem S2_inv {g : FiniteAdelicGL2 d.K} {ν : (RationalFiniteAdeles d.K)ˣ} (hg : S2 d g ν) : S2 d g⁻¹ ν⁻¹ := by
  unfold S2 at *
  rw [map_inv, map_inv, map_inv]
  conv_rhs => rw [← hg]
  rw [_root_.mul_inv_rev, ← map_inv (GeneralLinearGroup.scalar _), sc_comm]
theorem S2_uniq {g : FiniteAdelicGL2 d.K} {ν μ : (RationalFiniteAdeles d.K)ˣ} (hν : S2 d g ν) (hμ : S2 d g μ) : ν = μ := by
  unfold S2 at *
  have e := congrArg (fun x : FiniteAdelicGL2 d.K => x.val 0 0) (mul_left_cancel (hν.trans hμ.symm))
  simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at e
  exact Units.ext (Subtype.ext (by simpa using e))
theorem S2_one : S2 d 1 1 := by simp [S2]
theorem hs {R : Type} [CommRing R] (a : R) : Matrix.scalar (Fin 2) a = a • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
theorem S2_iff {g : FiniteAdelicGL2 d.K} {ν : (RationalFiniteAdeles d.K)ˣ} :
    S2 d g ν ↔ (g.val.map d.C.c).adjugate * g.val = Matrix.scalar (Fin 2) ((ν : RationalFiniteAdeles d.K) : Ad d.K) := by
  set m := GeneralLinearGroup.map d.C.c.toRingHom g
  have hm : m.val = g.val.map d.C.c := rfl
  have hθ : QuaternionJacquetLanglands.θ d.C g = GeneralLinearGroup.scalar _ (GeneralLinearGroup.det m)⁻¹ * m := rfl
  have hD : ((GeneralLinearGroup.det m : (Ad d.K)ˣ) : Ad d.K) = m.val.det := rfl
  rw [S2, hθ, ← hm, Units.ext_iff]
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar]
  set D := GeneralLinearGroup.det m
  set n := ((ν : RationalFiniteAdeles d.K) : Ad d.K)
  have hn : ((nA ν : (Ad d.K)ˣ) : Ad d.K) = n := rfl
  have hDi : ((D⁻¹ : (Ad d.K)ˣ) : Ad d.K) * m.val.det = 1 := by rw [← hD, Units.inv_mul]
  rw [hn, hs, hs]
  constructor
  · intro h
    rw [← h]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.adjugate_mul, smul_smul]
    congr 1; linear_combination n * hDi
  · intro h
    have e : n • m.val = m.val.det • g.val := by
      have := congrArg (m.val * ·) h
      simp only [← mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one] at this
      exact this.symm
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [smul_comm, e, smul_smul, hDi, one_smul]
end s2
section gam
variable {Γ H : Type} [Group Γ] [Group H] {p : Γ →* H} {i : H →* Γ}
def rG (p : Γ →* H) (i : H →* Γ) (g : Γ) : Γ := (i (p g))⁻¹ * g
variable (hI : ∀ h, p (i h) = h) (hc : ∀ h g, p g = 1 → Commute (i h) g)
include hI in
theorem p_rG_eq_one (g : Γ) : p (rG p i g) = 1 := by rw [rG, map_mul, map_inv, hI, inv_mul_cancel]
include hI hc in
theorem rG_map_mul (g g' : Γ) : rG p i (g * g') = rG p i g * rG p i g' := by
  have c := (hc (p g')⁻¹ _ (p_rG_eq_one hI g)).eq
  simp only [rG, map_mul, _root_.mul_inv_rev, map_inv] at c ⊢
  calc (i (p g'))⁻¹ * (i (p g))⁻¹ * (g * g') = (i (p g'))⁻¹ * ((i (p g))⁻¹ * g) * g' := by
        group
    _ = (i (p g))⁻¹ * g * (i (p g'))⁻¹ * g' := by rw [c]
    _ = _ := by group
def eGam : Γ ≃* p.ker × H where
  toFun g := (⟨rG p i g, p_rG_eq_one hI g⟩, p g)
  invFun x := i x.2 * x.1.1
  left_inv g := by simp [rG]
  right_inv x := by
    have e : p (i x.2 * x.1.1) = x.2 := by rw [map_mul, hI, x.1.2, mul_one]
    refine Prod.ext (Subtype.ext ?_) e
    change (i (p (i x.2 * x.1.1)))⁻¹ * (i x.2 * x.1.1) = x.1.1
    rw [e, inv_mul_cancel_left]
  map_mul' g g' := Prod.ext (Subtype.ext (rG_map_mul hI hc g g')) (map_mul _ _ _)
theorem eGam_s (g : Γ) : (eGam hI hc g).2 = p g := rfl
theorem eGam_val (g : Γ) : (eGam hI hc g).1.1 = rG p i g := rfl
theorem eGam_H (h : p.ker) : eGam hI hc h.1 = (h, 1) := by
  refine Prod.ext (Subtype.ext ?_) h.2
  rw [eGam_val, rG, h.2, map_one, inv_one, one_mul]
theorem eGam_cont [TopologicalSpace Γ] [TopologicalSpace H] [IsTopologicalGroup Γ] (ci : Continuous i)
    (cp : Continuous p) : Continuous (eGam hI hc) ∧ Continuous (eGam hI hc).symm :=
  ⟨((ci.comp cp).inv.mul continuous_id).subtype_mk _ |>.prodMk cp,
    (ci.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)⟩
end gam
section g2
variable {d : CMQuaternionData} {s : Pl d.K} {i : GLw s 2 →* G2 d} (hI : I2 d s i)
include hI
theorem p2_rG_of_ne (g : G2 d) (u : Pl d.K) (h : u ≠ s) (h' : u ≠ conjPlace d.K s) : p2 d u (rG (p2 d s) i g) = p2 d u g := by
  rw [rG, map_mul, map_inv, ((hI _).2.2 u h h'), inv_one, one_mul]
theorem S2_iff_S2_rG (g : G2 d) (ν : (RationalFiniteAdeles d.K)ˣ) : S2 d g.1 ν ↔ S2 d (rG (p2 d s) i g).1 ν := by
  have h1 := (hI (p2 d s g)).2.1
  have e : (rG (p2 d s) i g).1 = (i (p2 d s g)).1⁻¹ * g.1 := rfl
  constructor
  · intro h; rw [e]; simpa using S2_mul (S2_inv h1) h
  · intro h
    have := S2_mul h1 (e ▸ h)
    rwa [one_mul, mul_inv_cancel_left] at this
end g2
section jd
variable {d : CMQuaternionData} {s : Pl d.K} (A : InvolutiveAlgebraData d s)
structure JD where
  J : Ad d.K ⊗[d.K] A.B ≃ₗ[Ad d.K] Matrix (Fin 2) (Fin 2) (Ad d.K)
  loc : ∀ u h h' x, (J x).map (ev u) = A.ψ u h h' (pr A.B u x)
  adj : ∀ u h h' x, A.ψ u h h' (pr A.B u (dg A.C x)) = (((J x).map d.C.c).map (ev u)).adjugate
variable {A}
theorem component_smul_eq_ev_smul (u : Pl d.K) (c : Ad d.K) (x : Ad d.K ⊗[d.K] A.B) : pr A.B u (c • x) = ev u c • pr A.B u x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => rw [smul_add, map_add, map_add, h, h', smul_add]
  | tmul a b => rw [TensorProduct.smul_tmul', smul_eq_mul]; change (ev u (c * a)) ⊗ₜ b = ev u c • (ev u a ⊗ₜ b); rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
theorem adj2_add {R : Type} [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R) : (M + N).adjugate = M.adjugate + N.adjugate := by
  rw [adjugate_fin_two, adjugate_fin_two, adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
theorem adj2_smul {R : Type} [CommRing R] (a : R) (M : Matrix (Fin 2) (Fin 2) R) : (a • M).adjugate = a • M.adjugate := by
  rw [adjugate_fin_two, adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem adj2_tr {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : M.adjugate = M.trace • 1 - M := by
  rw [adjugate_fin_two, Matrix.trace_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem ind_basis {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (e : Module.Basis (Fin 4) R M)
    (P : M → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : R) x, P x → P (c • x))
    (hb : ∀ n, P (e n)) (x : M) : P x :=
  Submodule.span_induction (p := fun x _ => P x) (s := Set.range e) (fun x hx => by obtain ⟨n, rfl⟩ := hx; exact hb n) h0
    (fun x y _ _ => hadd x y) (fun c x _ => hsmul c x) (by rw [e.span_eq]; trivial)
theorem cc_eq : A.C.c = d.C.c := by rw [← A.hC]
theorem st_i (y : A.B0) : st A.C (A.i y) = A.i (algebraMap d.F A.B0 (A.trd y) - y) := by
  rw [st, mul_assoc, A.bar, ← mul_assoc, Units.inv_mul, one_mul]
theorem psi_alg (u : Pl d.K) (h : u ≠ s) (h' : u ≠ conjPlace d.K s) (t : d.F) :
    A.ψ u h h' (1 ⊗ₜ[d.K] A.i (algebraMap d.F A.B0 t)) = fu d u t • (1 : Matrix (Fin 2) (Fin 2) (Ew d.K u)) := by
  rw [A.i_alg, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
    ← algebraMap_smul (Ew d.K u), map_smul, map_one]
  rfl
theorem ps_sub (u : Pl d.K) (h : u ≠ s) (h' : u ≠ conjPlace d.K s) (a b : A.B) :
    A.ψ u h h' ((1 : Ew d.K u) ⊗ₜ[d.K] (a - b)) = A.ψ u h h' (1 ⊗ₜ a) - A.ψ u h h' (1 ⊗ₜ b) := by
  rw [TensorProduct.tmul_sub, map_sub]
theorem nonempty_adelicMatrixIsoData : Nonempty (JD A) := by
  obtain ⟨b, b', b'', hb⟩ := A.bas
  obtain ⟨bm, hbm⟩ := basis_map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) b''
  let e := b'.baseChange (Ad d.K)
  let J := e.equiv bm (Equiv.refl _)
  have hJ : ∀ n, J (e n) = (b'' n).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) := fun n => by
    rw [Module.Basis.equiv_apply, hbm]; rfl
  have he : ∀ n, e n = 1 ⊗ₜ[d.K] A.i (b n) := fun n => by
    rw [Module.Basis.baseChange_apply, (hb n).1]
  have hpr : ∀ u (z : A.B), pr A.B u (1 ⊗ₜ[d.K] z) = 1 ⊗ₜ z := fun u z => by
    change ev u 1 ⊗ₜ z = _; rw [map_one]
  refine ⟨⟨J, fun u h h' => ind_basis e _ ?_ ?_ ?_ ?_, fun u h h' => ind_basis e _ ?_ ?_ ?_ ?_⟩⟩
  · simp
  · intro x y hx hy; rw [map_add, Matrix.map_add _ (map_add _), hx, hy, map_add, map_add]
  · intro c x hx
    rw [map_smul, component_smul_eq_ev_smul, map_smul, ← hx]
    ext i j; simp
  · intro n
    rw [hJ, he, hpr, (A.ι_loc u h h' (b n)).1, (hb n).2]; rfl
  · simp
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy, map_add, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
      adj2_add]
  · intro c x hx
    rw [HilbertGaloisRepresentation.twistedAdjoint_smul A.C c x, component_smul_eq_ev_smul, map_smul (A.ψ u h h'), hx, map_smul J, ← adj2_smul, cc_eq]
    congr 1; ext i j; simp
  · intro n
    have hcF : (((b'' n).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K)).map d.C.c).map (ev u) = cF d u (A.ι (b n)) := by
      rw [(hb n).2]; ext i j; simp [cF, adelic_conj_adeleMap]
    have hd : ∀ z : A.B, pr A.B u (dg A.C (1 ⊗ₜ[d.K] z)) = (1 : Ew d.K u) ⊗ₜ st A.C z := fun z => by
      rw [dg_apply_tmul]; change ev u (A.C.c 1) ⊗ₜ _ = _; rw [map_one, map_one]; rfl
    rw [hJ, hcF, he, hd, st_i]
    rw [map_sub A.i, ps_sub, psi_alg, (A.ι_loc u h h' (b n)).1, adj2_tr, (A.ι_loc u h h' (b n)).2.1]
end jd
end Cg
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open UnitarySimilitudeShimura (GLw RationalFiniteAdeles)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Cg
section t
section lam
variable {K B : Type} [Field K] [Ring B] [Algebra K B] (f : B →ₗ[K] K)
def linearFormBaseChange (R : Type) [CommRing R] [Algebra K R] : R ⊗[K] B →ₗ[R] R :=
  (TensorProduct.AlgebraTensorModule.rid K R R).toLinearMap ∘ₗ LinearMap.baseChange R f
theorem lam_tmul {R : Type} [CommRing R] [Algebra K R] (a : R) (b : B) : linearFormBaseChange f R (a ⊗ₜ b) = f b • a := by
  simp [linearFormBaseChange]
end lam
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s}
theorem exists_f : ∃ f : A.B →ₗ[d.K] d.K, f 1 = 1 := by
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual d.K A.B, f 1 ≠ 0 := by
    by_contra h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff d.K (1 : A.B)).1 fun f => by_contra fun hf => h ⟨f, hf⟩)
  exact ⟨(f 1)⁻¹ • f, by simp [hf]⟩
theorem ev_lam (f : A.B →ₗ[d.K] d.K) (u : Pl d.K) (x : Ad d.K ⊗[d.K] A.B) :
    ev u (linearFormBaseChange f (Ad d.K) x) = linearFormBaseChange f (Ew d.K u) (pr A.B u x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | tmul a b =>
    rw [lam_tmul]
    change _ = linearFormBaseChange f (Ew d.K u) (ev u a ⊗ₜ b)
    rw [lam_tmul, map_smul]
theorem mat_ext {M N : Matrix (Fin 2) (Fin 2) (Ad d.K)} (h : ∀ u, M.map (ev u) = N.map (ev u)) : M = N := by
  exact Matrix.ext fun i j => FiniteAdeleRing.ext _ fun u => congrFun (congrFun (h u) i) j
theorem mp_mul (u : Pl d.K) (M N : Matrix (Fin 2) (Fin 2) (Ad d.K)) :
    (M * N).map (ev u) = M.map (ev u) * N.map (ev u) := Matrix.map_mul (f := (ev u).toRingHom)
theorem mp_adj (u : Pl d.K) (M : Matrix (Fin 2) (Fin 2) (Ad d.K)) : M.adjugate.map (ev u) = (M.map (ev u)).adjugate :=
  RingHom.map_adjugate (ev u).toRingHom M
theorem mp_c (C : AdConj d.K) {w u : Pl d.K} (h : conjPlace d.K w = u) (M : Matrix (Fin 2) (Fin 2) (Ad d.K)) :
    (M.map C.c).map (ev u) = (M.map (ev w)).map (cw C h) :=
  Matrix.ext fun _ _ => c_apply C h _
def eO (s : Pl d.K) : Ad d.K := 1 - singleTerm₂ s 1 - singleTerm₂ (conjPlace d.K s) 1
variable (hs : conjPlace d.K s ≠ s)
theorem ev_single_one_of_ne {u w : Pl d.K} (h : u ≠ w) : ev u (singleTerm₂ w 1) = 0 := singleAdele_apply_of_ne h 1
theorem ev_single_one_self (w : Pl d.K) : ev w (singleTerm₂ w 1) = 1 := singleAdele_apply_self w 1
theorem ev_eO_of_ne {u : Pl d.K} (h : u ≠ s) (h' : u ≠ conjPlace d.K s) : ev u (eO s) = 1 := by
  rw [eO, map_sub, map_sub, map_one, ev_single_one_of_ne h, ev_single_one_of_ne h', sub_zero, sub_zero]
include hs in
theorem ev_eO_self : ev s (eO s) = 0 := by
  rw [eO, map_sub, map_sub, map_one, ev_single_one_self, ev_single_one_of_ne hs.symm, sub_self, sub_zero]
include hs in
theorem ev_cPl_eO : ev (conjPlace d.K s) (eO s) = 0 := by
  rw [eO, map_sub, map_sub, map_one, ev_single_one_self, ev_single_one_of_ne hs, sub_zero, sub_self]
variable (D : JD A) (f : A.B →ₗ[d.K] d.K)
def T (x : Ad d.K ⊗[d.K] A.B) : Matrix (Fin 2) (Fin 2) (Ad d.K) :=
  eO s • D.J x + (singleTerm₂ (conjPlace d.K s) 1 * linearFormBaseChange f (Ad d.K) x + singleTerm₂ s 1) • 1
def T' (M : Matrix (Fin 2) (Fin 2) (Ad d.K)) : Ad d.K ⊗[d.K] A.B :=
  eO s • D.J.symm M + (singleTerm₂ (conjPlace d.K s) 1 * M 0 0 + singleTerm₂ s 1) • 1
theorem T_map (u : Pl d.K) (x : Ad d.K ⊗[d.K] A.B) : (T D f x).map (ev u) = ev u (eO s) • (D.J x).map (ev u) +
    (ev u (singleTerm₂ (conjPlace d.K s) 1) * ev u (linearFormBaseChange f (Ad d.K) x) + ev u (singleTerm₂ s 1)) • 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [T, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
    Matrix.one_apply]
  split_ifs <;> simp
theorem component_inverse_transport_eq (u : Pl d.K) (M : Matrix (Fin 2) (Fin 2) (Ad d.K)) : pr A.B u (T' D M) =
    ev u (eO s) • pr A.B u (D.J.symm M) + (ev u (singleTerm₂ (conjPlace d.K s) 1) * ev u (M 0 0) + ev u (singleTerm₂ s 1)) • 1 := by
  rw [T', map_add, component_smul_eq_ev_smul, component_smul_eq_ev_smul, map_one (pr A.B u), map_add (ev u), map_mul (ev u)]
theorem T_u {u : Pl d.K} (h : u ≠ s) (h' : u ≠ conjPlace d.K s) (x : Ad d.K ⊗[d.K] A.B) :
    (T D f x).map (ev u) = A.ψ u h h' (pr A.B u x) := by
  rw [T_map, ev_eO_of_ne h h', ev_single_one_of_ne h, ev_single_one_of_ne h', zero_mul, zero_add, zero_smul, one_smul, add_zero, D.loc u h h']
include hs in
theorem T_s (x : Ad d.K ⊗[d.K] A.B) : (T D f x).map (ev s) = 1 := by
  rw [T_map, ev_eO_self hs, ev_single_one_self, ev_single_one_of_ne hs.symm, zero_smul, zero_add, zero_mul, zero_add, one_smul]
include hs in
theorem T_c (x : Ad d.K ⊗[d.K] A.B) : (T D f x).map (ev (conjPlace d.K s)) = ev (conjPlace d.K s) (linearFormBaseChange f (Ad d.K) x) • 1 := by
  rw [T_map, ev_cPl_eO hs, ev_single_one_self, ev_single_one_of_ne hs, zero_smul, zero_add, one_mul, add_zero]
theorem T'_u {u : Pl d.K} (h : u ≠ s) (h' : u ≠ conjPlace d.K s) (M : Matrix (Fin 2) (Fin 2) (Ad d.K)) :
    A.ψ u h h' (pr A.B u (T' D M)) = M.map (ev u) := by
  rw [component_inverse_transport_eq, ev_eO_of_ne h h', ev_single_one_of_ne h, ev_single_one_of_ne h', zero_mul, zero_add, zero_smul, one_smul, add_zero, ← D.loc u h h',
    LinearEquiv.apply_symm_apply]
include hs in
theorem T'_s (M : Matrix (Fin 2) (Fin 2) (Ad d.K)) : pr A.B s (T' D M) = 1 := by
  rw [component_inverse_transport_eq, ev_eO_self hs, ev_single_one_self, ev_single_one_of_ne hs.symm, zero_smul, zero_add, zero_mul, zero_add, one_smul]
include hs in
theorem T'_c (M : Matrix (Fin 2) (Fin 2) (Ad d.K)) : pr A.B (conjPlace d.K s) (T' D M) = ev (conjPlace d.K s) (M 0 0) ⊗ₜ 1 := by
  rw [component_inverse_transport_eq, ev_cPl_eO hs, ev_single_one_self, ev_single_one_of_ne hs, zero_smul, zero_add, one_mul, add_zero, Algebra.TensorProduct.one_def,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]
def IsOneScalarTensor (x : Ad d.K ⊗[d.K] A.B) : Prop := pr A.B s x = 1 ∧ ∃ a : Ew d.K (conjPlace d.K s), pr A.B (conjPlace d.K s) x = a ⊗ₜ 1
def IsOneScalarMatrix (M : Matrix (Fin 2) (Fin 2) (Ad d.K)) : Prop :=
  M.map (ev s) = 1 ∧ ∃ a : Ew d.K (conjPlace d.K s), M.map (ev (conjPlace d.K s)) = a • 1
theorem Xs_one_element : IsOneScalarTensor (A := A) 1 := ⟨map_one _, 1, map_one _⟩
theorem Xs_mul_of_Xs {x y : Ad d.K ⊗[d.K] A.B} (hx : IsOneScalarTensor x) (hy : IsOneScalarTensor y) : IsOneScalarTensor (x * y) := by
  obtain ⟨h1, a, h2⟩ := hx
  obtain ⟨h3, b, h4⟩ := hy
  exact ⟨by rw [map_mul, h1, h3, one_mul], a * b, by rw [map_mul, h2, h4, Algebra.TensorProduct.tmul_mul_tmul, one_mul]⟩
theorem Ms_one_matrix : IsOneScalarMatrix (s := s) 1 := ⟨by simp, 1, by simp⟩
theorem Ms_mul_of_Ms {M N : Matrix (Fin 2) (Fin 2) (Ad d.K)} (hM : IsOneScalarMatrix (s := s) M) (hN : IsOneScalarMatrix (s := s) N) : IsOneScalarMatrix (s := s) (M * N) := by
  obtain ⟨h1, a, h2⟩ := hM
  obtain ⟨h3, b, h4⟩ := hN
  exact ⟨by rw [mp_mul, h1, h3, one_mul], a * b, by rw [mp_mul, h2, h4]; simp [smul_smul, mul_comm]⟩
variable {f} (hf : f 1 = 1)
include hf in
theorem lam_c {u : Pl d.K} {x : Ad d.K ⊗[d.K] A.B} {a : Ew d.K u} (h : pr A.B u x = a ⊗ₜ 1) :
    ev u (linearFormBaseChange f (Ad d.K) x) = a := by
  rw [ev_lam, h, lam_tmul, hf, one_smul]
include hs in
theorem isOneScalarMatrix_transport (x : Ad d.K ⊗[d.K] A.B) : IsOneScalarMatrix (s := s) (T D f x) := ⟨T_s hs D f x, _, T_c hs D f x⟩
include hs in
theorem isOneScalarTensor_inverse_transport (M : Matrix (Fin 2) (Fin 2) (Ad d.K)) : IsOneScalarTensor (T' D M) := ⟨T'_s hs D M, _, T'_c hs D M⟩
include hs hf in
theorem T_T' {M : Matrix (Fin 2) (Fin 2) (Ad d.K)} (hM : IsOneScalarMatrix (s := s) M) : T D f (T' D M) = M := by
  obtain ⟨h1, a, h2⟩ := hM
  refine mat_ext fun u => ?_
  by_cases h : u = s
  · subst h; rw [T_s hs, h1]
  by_cases h' : u = conjPlace d.K s
  · subst h'
    rw [T_c hs, lam_c hf (T'_c hs D M), h2]
    have := congrFun (congrFun h2 0) 0
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    rw [this]
  · rw [T_u D f h h', T'_u D h h']
include hs hf in
theorem T'_T {x : Ad d.K ⊗[d.K] A.B} (hx : IsOneScalarTensor x) : T' D (T D f x) = x := by
  obtain ⟨h1, a, h2⟩ := hx
  refine ext_localComponent₂ fun u => ?_
  by_cases h : u = s
  · subst h; rw [T'_s hs, h1]
  by_cases h' : u = conjPlace d.K s
  · subst h'
    have := congrFun (congrFun (T_c hs D f x) 0) 0
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    rw [T'_c hs, this, lam_c hf h2, h2]
  · exact (A.ψ u h h').injective (by rw [T'_u D h h', T_u D f h h'])
include hs hf in
theorem T_mul {x y : Ad d.K ⊗[d.K] A.B} (hx : IsOneScalarTensor x) (hy : IsOneScalarTensor y) : T D f (x * y) = T D f x * T D f y := by
  obtain ⟨h1, a, h2⟩ := id hx
  obtain ⟨h3, b, h4⟩ := id hy
  refine mat_ext fun u => ?_
  rw [mp_mul]
  by_cases h : u = s
  · subst h; rw [T_s hs, T_s hs, T_s hs, one_mul]
  by_cases h' : u = conjPlace d.K s
  · subst h'
    rw [T_c hs, T_c hs, T_c hs, lam_c hf h2, lam_c hf h4,
      lam_c hf (a := a * b) (by rw [map_mul, h2, h4, Algebra.TensorProduct.tmul_mul_tmul, one_mul])]
    simp [smul_smul, mul_comm]
  · rw [T_u D f h h', T_u D f h h', T_u D f h h', map_mul, map_mul]
include hs hf in
theorem T_one : T D f 1 = 1 := by
  refine mat_ext fun u => ?_
  by_cases h : u = s
  · subst h; rw [T_s hs]; simp
  by_cases h' : u = conjPlace d.K s
  · subst h'
    rw [T_c hs, lam_c hf (a := 1) (by rw [map_one]; rfl)]; simp
  · rw [T_u D f h h', map_one, map_one]; simp
include hs hf in
theorem T'_mul {M N : Matrix (Fin 2) (Fin 2) (Ad d.K)} (hM : IsOneScalarMatrix (s := s) M) (hN : IsOneScalarMatrix (s := s) N) :
    T' D (M * N) = T' D M * T' D N := by
  have hx := isOneScalarTensor_inverse_transport hs D M
  have hy := isOneScalarTensor_inverse_transport hs D N
  have := T_mul hs D hf hx hy
  rw [T_T' hs D hf hM, T_T' hs D hf hN] at this
  rw [← this, T'_T hs D hf (Xs_mul_of_Xs hx hy)]
include hs hf in
theorem T'_one : T' D 1 = 1 := by
  rw [← T_one hs D hf, T'_T hs D hf Xs_one_element]
end t
section sim
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (hs : conjPlace d.K s ≠ s) (D : JD A) {f : A.B →ₗ[d.K] d.K} (hf : f 1 = 1)
include hf in
theorem local_tmul_one_inj {u : Pl d.K} {a b : Ew d.K u} : a ⊗ₜ[d.K] (1 : A.B) = b ⊗ₜ 1 ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg (linearFormBaseChange f (Ew d.K u)) h
  rwa [lam_tmul, lam_tmul, hf, one_smul, one_smul] at this
theorem smul_one_matrix_inj {u : Pl d.K} {a b : Ew d.K u} :
    a • (1 : Matrix (Fin 2) (Fin 2) (Ew d.K u)) = b • 1 ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa using congrFun (congrFun h 0) 0
theorem psi_sc (u : Pl d.K) (h : u ≠ s) (h' : u ≠ conjPlace d.K s) (a : Ew d.K u) :
    A.ψ u h h' (a ⊗ₜ[d.K] (1 : A.B)) = a • 1 := by
  rw [show a ⊗ₜ[d.K] (1 : A.B) = a • (1 : LocalAlgebraAt A.B u) by
    rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_one]
theorem component_conj_involution_eq_one {x : Ad d.K ⊗[d.K] A.B} (h : pr A.B s x = 1) : pr A.B (conjPlace d.K s) (dg A.C x) = 1 := by
  rw [pr_dag_twisted A.C rfl, h, localDagger_one_t]
theorem component_involution_eq_conj_tmul_one {x : Ad d.K ⊗[d.K] A.B} {a : Ew d.K (conjPlace d.K s)} (h : pr A.B (conjPlace d.K s) x = a ⊗ₜ 1) :
    pr A.B s (dg A.C x) = cw d.C (cPl_cPl s) a ⊗ₜ 1 := by
  rw [pr_dag_twisted A.C (cPl_cPl s), h, localDagger_tmul_t, A.hC]
  congr 1
  exact st_one A.C
theorem sc_map (u : Pl d.K) (n : Ad d.K) : (Matrix.scalar (Fin 2) n).map (ev u) = ev u n • 1 := by
  rw [Cg.hs]; refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp
include hs hf in
theorem involution_mul_eq_iff_adjugate_mul_eq_scalar {x : Ad d.K ⊗[d.K] A.B} (hx : IsOneScalarTensor x) (n : Ad d.K) : dg A.C x * x = n ⊗ₜ 1 ↔
    ((T D f x).map d.C.c).adjugate * T D f x = Matrix.scalar (Fin 2) n := by
  obtain ⟨h1, a, h2⟩ := id hx
  have key : ∀ u, pr A.B u (dg A.C x * x) = ev u n ⊗ₜ 1 ↔
      (((T D f x).map d.C.c).adjugate * T D f x).map (ev u) = ev u n • 1 := fun u => by
    rw [mp_mul, mp_adj, map_mul]
    by_cases h : u = s
    · subst h
      rw [mp_c d.C (cPl_cPl _), T_c hs, lam_c hf h2, T_s hs, component_involution_eq_conj_tmul_one h2, h1, mul_one, mul_one, local_tmul_one_inj hf]
      have e : (a • (1 : Matrix (Fin 2) (Fin 2) (Ew d.K (conjPlace d.K u)))).map (cw d.C (cPl_cPl u)) =
          cw d.C (cPl_cPl u) a • (1 : Matrix (Fin 2) (Fin 2) (Ew d.K u)) := by
        refine Matrix.ext fun i j => ?_
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [e, adj2_smul, Matrix.adjugate_one, smul_one_matrix_inj]
    by_cases h' : u = conjPlace d.K s
    · subst h'
      rw [mp_c d.C rfl, T_s hs, T_c hs, lam_c hf h2, component_conj_involution_eq_one h1, h2, one_mul, local_tmul_one_inj hf,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.adjugate_one, one_mul, smul_one_matrix_inj]
    · have hw : conjPlace d.K (conjPlace d.K u) = u := cPl_cPl u
      have h1' : conjPlace d.K u ≠ s := fun e => h' (by rw [← e, hw])
      have h2' : conjPlace d.K u ≠ conjPlace d.K s := fun e => h (cPl_inj e)
      rw [mp_c d.C hw, T_u D f h1' h2', ← D.loc _ h1' h2', ← mp_c d.C hw, ← D.adj u h h', T_u D f h h',
        ← map_mul (A.ψ u h h'), ← psi_sc (A := A) u h h', (A.ψ u h h').injective.eq_iff]
  refine ⟨fun h => mat_ext fun u => ?_, fun h => ext_localComponent₂ fun u => ?_⟩
  · rw [sc_map]; exact (key u).1 (by rw [h]; rfl)
  · rw [(key u).2 (by rw [h, sc_map])]; rfl
variable (A) in
abbrev pS : A.G →* A.LocalAlgebraUnits := (UnitaryTraceComparison.prF s).comp (TwistedShimuraCohomology.GUs A.B A.C).subtype
variable (A) in
abbrev TrivialComponentSubgroup₃ : Subgroup A.G := (pS A).ker
theorem component_eq_one_of_Lg (δ : TrivialComponentSubgroup₃ A) : pr A.B s δ.1.1.val = 1 := congrArg Units.val δ.2
theorem Xs_of_Lg (δ : TrivialComponentSubgroup₃ A) : IsOneScalarTensor (A := A) δ.1.1.val := by
  obtain ⟨ν, hν⟩ := δ.1.2
  have h1 := component_eq_one_of_Lg δ
  have e := congrArg (pr A.B (conjPlace d.K s)) (TwistedShimuraCohomology.auxiliary_characterisation.1 hν)
  rw [map_mul, component_conj_involution_eq_one h1, one_mul] at e
  exact ⟨h1, _, e⟩
theorem isOneScalarMatrix_of_H2 (K : SimilitudeGroupFacts d) (h : H2 d s) : IsOneScalarMatrix (s := s) h.1.1.val := by
  obtain ⟨ν, hν⟩ := (K.mem _).1 h.1.2
  have h1 : h.1.1.val.map (ev s) = 1 := congrArg Units.val h.2
  have e := congrArg (Matrix.map · (ev (conjPlace d.K s))) (S2_iff.1 hν)
  simp only [mp_mul, mp_adj, sc_map] at e
  rw [mp_c d.C rfl, h1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.adjugate_one, one_mul] at e
  exact ⟨h1, _, e⟩
end sim
end Cg
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open UnitarySimilitudeShimura (GLw RationalFiniteAdeles)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Cg
section tl
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (hs : conjPlace d.K s ≠ s) (D : JD A) {f : A.B →ₗ[d.K] d.K} (hf : f 1 = 1)
  (K : SimilitudeGroupFacts d)
def tU (δ : TrivialComponentSubgroup₃ A) : FiniteAdelicGL2 d.K where
  val := T D f δ.1.1.val
  inv := T D f (δ⁻¹).1.1.val
  val_inv := by
    rw [← T_mul hs D hf (Xs_of_Lg δ) (Xs_of_Lg δ⁻¹)]
    change T D f (δ.1.1.val * (δ.1.1)⁻¹.val) = 1
    rw [Units.mul_inv, T_one hs D hf]
  inv_val := by
    rw [← T_mul hs D hf (Xs_of_Lg δ⁻¹) (Xs_of_Lg δ)]
    change T D f ((δ.1.1)⁻¹.val * δ.1.1.val) = 1
    rw [Units.inv_mul, T_one hs D hf]
theorem sim_iff_S2_tU (δ : TrivialComponentSubgroup₃ A) (ν : (RationalFiniteAdeles d.K)ˣ) :
    TwistedShimuraCohomology.Sim A.C (A.C.b0 : A.B) δ.1.1 ν ↔ S2 d (tU hs D hf δ) ν := by
  rw [TwistedShimuraCohomology.auxiliary_characterisation, involution_mul_eq_iff_adjugate_mul_eq_scalar hs D hf (Xs_of_Lg δ), S2_iff]; rfl
def transferToMatrixGroup (δ : TrivialComponentSubgroup₃ A) : H2 d s :=
  ⟨⟨tU hs D hf δ, by
    obtain ⟨ν, hν⟩ := δ.1.2
    exact Subgroup.subset_closure ⟨ν, (sim_iff_S2_tU hs D hf δ ν).1 hν⟩⟩, Units.ext (T_s hs D f _)⟩
def uT (h : H2 d s) : (Ad d.K ⊗[d.K] A.B)ˣ where
  val := T' D h.1.1.val
  inv := T' D (h⁻¹).1.1.val
  val_inv := by
    rw [← T'_mul hs D hf (isOneScalarMatrix_of_H2 K h) (isOneScalarMatrix_of_H2 K h⁻¹)]
    change T' D (h.1.1.val * (h.1.1)⁻¹.val) = 1
    rw [Units.mul_inv, T'_one hs D hf]
  inv_val := by
    rw [← T'_mul hs D hf (isOneScalarMatrix_of_H2 K h⁻¹) (isOneScalarMatrix_of_H2 K h)]
    change T' D ((h.1.1)⁻¹.val * h.1.1.val) = 1
    rw [Units.inv_mul, T'_one hs D hf]
def tL' (h : H2 d s) : TrivialComponentSubgroup₃ A :=
  ⟨⟨uT hs D hf K h, by
    obtain ⟨ν, hν⟩ := (K.mem _).1 h.1.2
    refine ⟨ν, TwistedShimuraCohomology.auxiliary_characterisation.2 ((involution_mul_eq_iff_adjugate_mul_eq_scalar hs D hf (isOneScalarTensor_inverse_transport hs D h.1.1.val) _).2 ?_)⟩
    rw [T_T' hs D hf (isOneScalarMatrix_of_H2 K h)]
    exact S2_iff.1 hν⟩, Units.ext (T'_s hs D _)⟩
def TrivialAtPlaceEquiv : TrivialComponentSubgroup₃ A ≃* H2 d s where
  toFun := transferToMatrixGroup hs D hf
  invFun := tL' hs D hf K
  left_inv δ := Subtype.ext (Subtype.ext (Units.ext (T'_T hs D hf (Xs_of_Lg δ))))
  right_inv h := Subtype.ext (Subtype.ext (Units.ext (T_T' hs D hf (isOneScalarMatrix_of_H2 K h))))
  map_mul' δ ε := Subtype.ext (Subtype.ext (Units.ext (T_mul hs D hf (Xs_of_Lg δ) (Xs_of_Lg ε))))
theorem TL_val_eq_T (δ : TrivialComponentSubgroup₃ A) : (TrivialAtPlaceEquiv hs D hf K δ).1.1.val = T D f δ.1.1.val := rfl
theorem cT : Continuous (T D f) := by
  have : IsModuleTopology (Ad d.K) (Ad d.K ⊗[d.K] A.B) := ⟨rfl⟩
  have : IsModuleTopology (Ad d.K) (Matrix (Fin 2) (Fin 2) (Ad d.K)) :=
    inferInstanceAs (IsModuleTopology (Ad d.K) (Fin 2 → Fin 2 → Ad d.K))
  have cJ := IsModuleTopology.continuous_of_linearMap D.J.toLinearMap
  have cl := IsModuleTopology.continuous_of_linearMap (linearFormBaseChange f (Ad d.K))
  change Continuous fun x => eO s • D.J x + (singleTerm₂ (conjPlace d.K s) 1 * linearFormBaseChange f (Ad d.K) x + singleTerm₂ s 1) •
    (1 : Matrix (Fin 2) (Fin 2) (Ad d.K))
  exact (Continuous.smul (M := Ad d.K) continuous_const cJ).add
    (Continuous.smul (M := Ad d.K) ((continuous_const.mul cl).add continuous_const) continuous_const)
theorem cT' : Continuous (T' D) := by
  have : IsModuleTopology (Ad d.K) (Ad d.K ⊗[d.K] A.B) := ⟨rfl⟩
  have : IsModuleTopology (Ad d.K) (Matrix (Fin 2) (Fin 2) (Ad d.K)) :=
    inferInstanceAs (IsModuleTopology (Ad d.K) (Fin 2 → Fin 2 → Ad d.K))
  have cJ := IsModuleTopology.continuous_of_linearMap D.J.symm.toLinearMap
  have c0 : Continuous fun M : Matrix (Fin 2) (Fin 2) (Ad d.K) => M 0 0 := continuous_id.matrix_elem 0 0
  change Continuous fun M => eO s • D.J.symm M + (singleTerm₂ (conjPlace d.K s) 1 * M 0 0 + singleTerm₂ s 1) •
    (1 : Ad d.K ⊗[d.K] A.B)
  have c1 : Continuous fun M : Matrix (Fin 2) (Fin 2) (Ad d.K) => singleTerm₂ (conjPlace d.K s) 1 * M 0 0 + singleTerm₂ s 1 :=
    (continuous_const.mul c0).add continuous_const
  have c2 := IsModuleTopology.continuous_of_linearMap
    (LinearMap.toSpanSingleton (Ad d.K) (Ad d.K ⊗[d.K] A.B) 1)
  exact (Continuous.smul (M := Ad d.K) continuous_const cJ).add (c2.comp c1)
theorem continuous_TL_and_symm : Continuous (TrivialAtPlaceEquiv hs D hf K) ∧ Continuous (TrivialAtPlaceEquiv hs D hf K).symm := by
  have hv : Continuous fun δ : TrivialComponentSubgroup₃ A => δ.1.1 := continuous_subtype_val.comp continuous_subtype_val
  have hw : Continuous fun h : H2 d s => h.1.1 := continuous_subtype_val.comp continuous_subtype_val
  have a1 : Continuous (tU hs D hf) := Units.continuous_iff.2
    ⟨(cT D).comp (Units.continuous_val.comp hv), (cT D).comp (Units.continuous_coe_inv.comp hv)⟩
  have a2 : Continuous (uT hs D hf K) := Units.continuous_iff.2
    ⟨(cT' D).comp (Units.continuous_val.comp hw), (cT' D).comp (Units.continuous_coe_inv.comp hw)⟩
  exact ⟨(a1.subtype_mk _).subtype_mk _, (a2.subtype_mk _).subtype_mk _⟩
end tl
section gs
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s}
theorem sim_j (g : GAt A.C) : TwistedShimuraCohomology.Sim A.C (A.C.b0 : A.B) g.1 1 := TwistedShimuraCohomology.auxiliary_characterisation.2 (by
  have e : dg A.C g.1.val * g.1.val = 1 := g.2
  rw [e]; rfl)
variable (A) in
def jG : GAt A.C →* A.G where
  toFun g := ⟨g.1, 1, sim_j g⟩
  map_one' := rfl
  map_mul' _ _ := rfl
theorem continuous_jG : Continuous (jG A) := continuous_subtype_val.subtype_mk _
theorem tgG : IsTopologicalGroup A.G := by
  have : IsModuleTopology (Ad d.K) (Ad d.K ⊗[d.K] A.B) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing (Ad d.K) (Ad d.K ⊗[d.K] A.B)
  infer_instance
theorem pS_cont : Continuous (pS A) := (UnitaryTraceComparison.AdelicTopologyLemmas.unitsProj_continuous s).comp continuous_subtype_val
variable {ι : A.LocalAlgebraUnits →* GAt A.C} (hp : ∀ x, twistedProjAtPlace A.C s (ι x) = x) 
  (hv : ∀ x u, u ≠ s → u ≠ conjPlace d.K s → pr A.B u (ι x).1.1 = 1)
include hp in
theorem pS_jG_eq (a : A.LocalAlgebraUnits) : pS A (jG A (ι a)) = a := hp a
include hv in
theorem commute_jG_of_pS_eq_one (a : A.LocalAlgebraUnits) (δ : A.G) (hδ : pS A δ = 1) : Commute (jG A (ι a)) δ := by
  obtain ⟨h1, b, h2⟩ := Xs_of_Lg (⟨δ, hδ⟩ : TrivialComponentSubgroup₃ A)
  replace h1 : pr A.B s δ.1.val = 1 := h1
  replace h2 : pr A.B (conjPlace d.K s) δ.1.val = b ⊗ₜ 1 := h2
  refine Subtype.ext (Units.ext (ext_localComponent₂ fun u => ?_))
  change pr A.B u ((ι a).1.1 * δ.1.val) = pr A.B u (δ.1.val * (ι a).1.1)
  rw [map_mul, map_mul]
  by_cases h : u = s
  · subst h; rw [h1, mul_one, one_mul]
  by_cases h' : u = conjPlace d.K s
  · subst h'; rw [h2, _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup.central_comm]
  · rw [hv a u h h', one_mul, mul_one]
abbrev iB (ι : A.LocalAlgebraUnits →* GAt A.C) : A.LocalAlgebraUnits →* A.G := (jG A).comp ι
theorem rest_sim (δ : A.G) (ν : (RationalFiniteAdeles d.K)ˣ) : TwistedShimuraCohomology.Sim A.C (A.C.b0 : A.B) δ.1 ν ↔
    TwistedShimuraCohomology.Sim A.C (A.C.b0 : A.B) (rG (pS A) (iB ι) δ).1 ν := by
  have h1 := sim_j (ι (pS A δ))
  have e : (rG (pS A) (iB ι) δ).1 = (ι (pS A δ)).1⁻¹ * δ.1 := rfl
  constructor
  · intro h; rw [e]; simpa using h1.inv.mul h
  · intro h
    have := h1.mul (e ▸ h)
    rwa [one_mul, mul_inv_cancel_left] at this
include hv in
theorem component_rG_eq_of_ne (δ : A.G) {u : Pl d.K} (h : u ≠ s) (h' : u ≠ conjPlace d.K s) :
    pr A.B u (rG (pS A) (iB ι) δ).1.val = pr A.B u δ.1.val := by
  rw [rG, ← map_inv]
  change pr A.B u ((ι (pS A δ)⁻¹).1.1 * δ.1.val) = _
  rw [map_mul, hv _ u h h', one_mul]
end gs
end Cg
open Cg in
theorem trEx : TrEx := by
  intro d s A hS K
  obtain ⟨D⟩ := nonempty_adelicMatrixIsoData (A := A)
  obtain ⟨f, hf⟩ := exists_f (A := A)
  have hs := (K.cz s 1 hS one_ne_zero).1
  obtain ⟨i, hI, ci, cp, hc, -⟩ := K.inc s hs
  obtain ⟨ι, cι, -, hp, hv'⟩ := exists_iota_t A.C hs
  have hv : ∀ x u, u ≠ s → u ≠ conjPlace d.K s → pr A.B u (ι x).1.1 = 1 := fun x u h h' => by
    rw [hv']; exact localInclusion_ne_twisted A.C h h' x
  have := K.top
  have := tgG (A := A)
  have hI' : ∀ h, p2 d s (i h) = h := fun h => (hI h).1
  have hJ : ∀ a, pS A (iB ι a) = a := pS_jG_eq hp
  have hc' : ∀ a δ, pS A δ = 1 → Commute (iB ι a) δ := commute_jG_of_pS_eq_one hv
  have cB := eGam_cont hJ hc' (continuous_jG.comp cι) pS_cont
  have cL := continuous_TL_and_symm hs D hf K
  refine ⟨{ eG := (eGam hJ hc').trans (MulEquiv.prodCongr (TrivialAtPlaceEquiv hs D hf K) (MulEquiv.refl _))
            eΓ := eGam hI' hc
            cG := ⟨(cL.1.prodMap continuous_id).comp cB.1, cB.2.comp (cL.2.prodMap continuous_id)⟩
            cΓ := eGam_cont hI' hc ci cp
            G_s := fun δ => rfl
            G_u := fun δ u h h' => ?_
            G_ν := fun δ ν => ?_
            Γ_s := fun g => rfl
            Γ_u := fun g u h h' => p2_rG_of_ne hI g u h h'
            Γ_ν := fun g ν => S2_iff_S2_rG hI g ν
            Γ_H := eGam_H hI' hc }⟩
  · have e := T_u D f h h' (rG (pS A) (iB ι) δ).1.val
    rw [component_rG_eq_of_ne hv δ h h'] at e
    exact e
  · exact (rest_sim δ ν).trans (sim_iff_S2_tU hs D hf (eGam hJ hc' δ).1 ν)
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] (C : AdelicConjHermitianUnit k B) (I : Inf k B 2) {w : Pl k} (v : Over k w)
def DominantEigenlineElements : Set (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) := {γ | ∃ (g : Bˣ) (t n : k) (lam : Qb) (u : (ClosureValuationRing v.P)ˣ) (y : Fin 2 → ℂ),
  UnitaryTraceComparison.rationalToFiniteAdelicUnits g = γ.1 ∧ minpoly k (g : B) = X ^ 2 - Polynomial.C t * X + Polynomial.C n ∧
  w.valuation k n < w.valuation k t ^ 2 ∧ aeval lam (minpoly k (g : B)) = 0 ∧ lam = t * ClosureValuationRing.toQ v.P u ∧
  I.ψ g *ᵥ y = I.φ lam • y ∧ 0 < (star y ⬝ᵥ (I.ψ C.b0 *ᵥ y)).re}
end
def Dom {E : Type} [Field E] [NumberField E] {w : Pl E} (g : Matrix (Fin 2) (Fin 2) (Ew E w)) : Prop :=
  Valued.v g.det < Valued.v g.trace ^ 2
def B2R : Prop := ∀ (d : CMQuaternionData) (s : Pl d.K) (A : InvolutiveAlgebraData d s) (T : TwistedShimuraCohomology.Tower A.C A.I) (K : Subgroup A.G) (w : Pl d.K)
  (ψ : Spl A.B 2 w) (M : TwistedShimuraCohomology.Model T d.E₀ K ψ) (v : Over d.K w), A.Uni → T.sm K → SplitE d.E₀ w →
  TwistedShimuraCohomology.GoodAt d.E₀ K ψ →
  (∀ γ ∈ DominantEigenlineElements A.C A.I v, ∀ x, ∀ t ∈ TwistedShimuraCohomology.Del A.B A.C, t * γ = γ * t → x⁻¹ * t * x ∈ K → t = 1) ∧
  ∀ f F, TwistedShimuraCohomology.Ext K ψ f F → (∀ g, F g ≠ 0 → Dom (TwistedShimuraCohomology.cw ψ g)) ∧ ∃ (J : Type) (j : J → A.G × A.G),
    Reps (TwistedShimuraCohomology.Del A.B A.C) (TwistedShimuraCohomology.TwistedLineStabiliser K ψ) (DominantEigenlineElements A.C A.I v) {g | F g ≠ 0} j ∧
    (Finite J → M.twistedOrdinaryFixedPointCount v f = ∑ᶠ α, F (j α).2)
def FreeCountLevelChange : Prop := ∀ (Γ : Type) [Group Γ] (Δ K K₂ : Subgroup Γ) (E U U₂ : Set Γ), E ⊆ Δ →
  (∀ γ ∈ E, ∀ g ∈ Δ, g * γ * g⁻¹ ∈ E) → K₂ ≤ K → (K₂.subgroupOf K).FiniteIndex → U ⊆ U₂ →
  (∀ g ∈ U, ∀ c ∈ K, c⁻¹ * g * c ∈ U) → (∀ g ∈ U₂, ∀ c ∈ K₂, c⁻¹ * g * c ∈ U₂) →
  (∀ γ ∈ E, ∀ x, ∀ t ∈ Δ, t * γ = γ * t → x⁻¹ * t * x ∈ K → t = 1) →
  (∃ (J₂ : Type) (j₂ : J₂ → Γ × Γ), Reps Δ K₂ E U₂ j₂) ∧
  ∀ (J J₂ : Type) (j : J → Γ × Γ) (j₂ : J₂ → Γ × Γ), Reps Δ K E U j → Reps Δ K₂ E U₂ j₂ → Finite J₂ →
    Finite J ∧ ∀ φ : Γ → ℂ, (∀ g, ∀ c ∈ K, φ (c⁻¹ * g * c) = φ g) → (∀ g, φ g ≠ 0 → g ∈ U) →
      ∑ᶠ α, φ (j₂ α).2 = ((K₂.subgroupOf K).index : ℂ) * ∑ᶠ α, φ (j α).2
variable (d : CMQuaternionData) (s : Pl d.K)
def HasTraceDetAway (X : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)) (t n : d.F) : Prop := ∀ u, u ≠ s → u ≠ conjPlace d.K s →
  (cF d u X).trace = fu d u t ∧ (cF d u X).det = fu d u n
def Tor (X : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)) (T : FiniteAdelicGL2 d.K) (ν : (Ad d.K)ˣ) : Prop := ∀ u, u ≠ s → u ≠ conjPlace d.K s →
  Commute (SimpleTraceFormula.cp u T).val (cF d u X) ∧ SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C T * GeneralLinearGroup.scalar _ ν) = SimpleTraceFormula.cp u T
def rationalUnitsToIdeles : d.Fˣ →* (Ad d.K)ˣ := Units.map ((algebraMap d.K (Ad d.K)).comp (algebraMap d.F d.K)).toMonoidHom
def aA : (FiniteAdeles₄ d.F)ˣ →* (Ad d.K)ˣ := Units.map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K).toMonoidHom
def AdelicConjugacy : Prop := ∀ (d : CMQuaternionData) s X Y t n, t ^ 2 - 4 * n ≠ 0 → HasTraceDetAway d s X t n → HasTraceDetAway d s Y t n →
  ∃ y : FiniteAdelicGL2 d.F, ∀ u, u ≠ s → u ≠ conjPlace d.K s → cF d u y.val * cF d u X = cF d u Y * cF d u y.val
def IdeleNormDecomposition : Prop := ∀ (d : CMQuaternionData) s X t n (y : (FiniteAdeles₄ d.F)ˣ), SplitE d.E₀ s → HasTraceDetAway d s X t n →
  ¬ IsSquare (fu d s (t ^ 2 - 4 * n)) → ∃ (a : d.Fˣ) (T : FiniteAdelicGL2 d.K), (∀ φ, 0 < reF d φ a) ∧
    Tor d s X T (rationalUnitsToIdeles d a * aA d y)
def TorusHassePrinciple : Prop := ∀ (d : CMQuaternionData) s X t n (a : d.Fˣ) (ν : (RationalFiniteAdeles d.K)ˣ) T, SplitE d.E₀ s → HasTraceDetAway d s X t n →
  (∀ φ, reF d φ (t ^ 2 - 4 * n) < 0) → ¬ IsSquare (fu d s (t ^ 2 - 4 * n)) → (∀ φ, 0 < reF d φ a) →
  Tor d s X T (rationalUnitsToIdeles d a * Units.map (RationalFiniteAdeles d.K).subtype.toMonoidHom ν) →
  ∃ (α β : d.K) (c : ℚ), 0 < c ∧ star α * β = star β * α ∧
    star α * α + algebraMap d.F d.K t * (star β * α) + algebraMap d.F d.K n * (star β * β) =
      c * algebraMap d.F d.K a
variable {d s} {A : InvolutiveAlgebraData d s} (t : A.Tr)
abbrev InvolutiveAlgebraData.Tr.Δ : Subgroup (H2 d s × A.LocalAlgebraUnits) := (TwistedShimuraCohomology.Del A.B A.C).map t.eG.toMonoidHom
abbrev InvolutiveAlgebraData.Tr.Δ' : Subgroup (H2 d s × GLw s 2) := (D2 d).map t.eΓ.toMonoidHom
variable {w : Pl d.K} (v : Over d.K w)
abbrev InvolutiveAlgebraData.Tr.E : Set (H2 d s × A.LocalAlgebraUnits) := t.eG '' DominantEigenlineElements A.C A.I v
def InvolutiveAlgebraData.Tr.R (γ : H2 d s × A.LocalAlgebraUnits) (γ' : H2 d s × GLw s 2) : Prop := γ ∈ t.E v ∧ γ' ∈ t.Δ' ∧
  (∃ (x : A.B0ˣ) (x' : d.Q.Dˣ) (z : d.Kˣ), (t.eG.symm γ).1.val = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x) ∧
    (t.eΓ.symm γ').1.val = (z : d.K) • (d.Q.ι x').map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) ∧
    A.trd x = d.Q.trd x' ∧ A.reducedNorm₂ x = d.Q.reducedNorm₂ x') ∧ ∃ η : H2 d s, γ.1 = η * γ'.1 * η⁻¹
def InvolutiveAlgebraData.Tr.Z (ζ : d.Kˣ) (z : H2 d s × A.LocalAlgebraUnits) (z' : H2 d s × GLw s 2) : Prop := (ζ : d.K) * star (ζ : d.K) = 1 ∧
  (t.eG.symm z).1.val = 1 ⊗ₜ[d.K] algebraMap d.K A.B ζ ∧
  (t.eΓ.symm z').1.val = Matrix.scalar _ (algebraMap d.K (Ad d.K) ζ)
def ForAllTransferData (P : ∀ (d : CMQuaternionData) (s : Pl d.K) (A : InvolutiveAlgebraData d s) (_ : A.Tr) (w : Pl d.K), Over d.K w → Prop) : Prop :=
  ∀ (d : CMQuaternionData) s (A : InvolutiveAlgebraData d s) (t : A.Tr) w (v : Over d.K w), SplitE d.E₀ s → w ≠ s → w ≠ conjPlace d.K s → SimilitudeGroupFacts d → A.Uni →
    P d s A t w v
def MEx : Prop := ForAllTransferData fun _ _ _ t _ v => ∀ γ ∈ t.E v, ∃ γ', t.R v γ γ'
def EllipticClassesAreMatched : Prop := ForAllTransferData fun d _ _ t w v => ∀ γ' ∈ t.Δ', Dom (p2 d w γ'.1.1).val →
  γ'.2.val.charpoly.Separable ∧ (SimpleTraceFormula.Ell γ'.2 → ∃ γ, t.R v γ γ')
def MatchedConjugateIffConjugate : Prop := ForAllTransferData fun _ _ _ t _ v => ∀ γ γ' γ₂ γ₂', t.R v γ γ' → t.R v γ₂ γ₂' →
  ((∃ g ∈ t.Δ, γ₂ = g * γ * g⁻¹) ↔ ∃ g ∈ t.Δ', γ₂' = g * γ' * g⁻¹)
def MatchedCentralizerProperties : Prop := ForAllTransferData fun _ _ _ t _ v => (∀ γ ∈ t.E v, ∀ g ∈ t.Δ, g * γ * g⁻¹ ∈ t.E v) ∧
  (∀ γ γ', t.R v γ γ' → DefiniteUnitaryGroup.Match γ'.2 γ.2 ∧ ∀ g ∈ t.Δ', t.R v γ (g * γ' * g⁻¹)) ∧ ∀ ζ z z', t.Z ζ z z' →
    (z ∈ t.Δ ∧ z ∈ Subgroup.center _) ∧ (z' ∈ t.Δ' ∧ z' ∈ Subgroup.center _ ∧ z'.1 = z.1) ∧
    ∀ γ γ', t.R v γ γ' → ∃ (η : _) (j : ↥(t.Δ ⊓ Subgroup.centralizer {γ}) ≃* ↥(t.Δ' ⊓ Subgroup.centralizer {γ'})),
      γ.1 = η * γ'.1 * η⁻¹ ∧ (∀ y, y.1.1 = η * (j y).1.1 * η⁻¹) ∧ ∀ y, y.1 = z → (j y).1 = z'
def ZEx : Prop := ∀ (d : CMQuaternionData) s (A : InvolutiveAlgebraData d s) (t : A.Tr) (KH : Subgroup (H2 d s)) (J : Subgroup A.LocalAlgebraUnits)
  (K' : Subgroup (GLw s 2)), SplitE d.E₀ s → SimilitudeGroupFacts d → IsOpen (KH : Set (H2 d s)) → IsOpen (J : Set A.LocalAlgebraUnits) →
  IsOpen (K' : Set (GLw s 2)) → ∃ (ζ : d.Kˣ) (z : _) (z' : _) (u : (Ew d.K s)ˣ), t.Z ζ z z' ∧ z.1 ∈ KH ∧
    ‖(u : Ew d.K s)‖ < 1 ∧ z.2 = scD s (LocalAlgebraAt A.B s) u ∧ z'.2 = scG s u ∧ ∃ a ∈ J, ∃ b ∈ K', ∃ h : ℕ,
      scD s (LocalAlgebraAt A.B s) u = scD s (LocalAlgebraAt A.B s) (SymplecticTransfer.unif s) ^ h * a ∧ scG s u = scG s (SymplecticTransfer.unif s) ^ h * b
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.PairConjugacyRelation
section
variable {Γ : Type} [Group Γ] {Δ K K₂ : Subgroup Γ} {E U U₂ : Set Γ}
def PairOrbitRel (Δ L : Subgroup Γ) (p q : Γ × Γ) : Prop :=
  ∃ γ ∈ Δ, ∃ c ∈ L, q.1 = γ * p.1 * c ∧ q.2 = c⁻¹ * p.2 * c
theorem PairOrbitRel.symm {L : Subgroup Γ} {p q : Γ × Γ} (h : PairOrbitRel Δ L p q) : PairOrbitRel Δ L q p := by
  obtain ⟨γ, hγ, c, hc, h1, h2⟩ := h
  refine ⟨γ⁻¹, Δ.inv_mem hγ, c⁻¹, L.inv_mem hc, ?_, ?_⟩
  · rw [h1]; group
  · rw [h2]; group
theorem PairOrbitRel.trans {L : Subgroup Γ} {p q r : Γ × Γ} (h : PairOrbitRel Δ L p q) (h' : PairOrbitRel Δ L q r) : PairOrbitRel Δ L p r := by
  obtain ⟨γ, hγ, c, hc, h1, h2⟩ := h
  obtain ⟨γ', hγ', c', hc', h1', h2'⟩ := h'
  refine ⟨γ' * γ, Δ.mul_mem hγ' hγ, c * c', L.mul_mem hc hc', ?_, ?_⟩
  · rw [h1', h1]; group
  · rw [h2', h2]; group
theorem PairOrbitRel.mono {L L' : Subgroup Γ} (hL : L ≤ L') {p q : Γ × Γ} (h : PairOrbitRel Δ L p q) : PairOrbitRel Δ L' p q := by
  obtain ⟨γ, hγ, c, hc, h1⟩ := h
  exact ⟨γ, hγ, c, hL hc, h1⟩
def ConjugationPairs (E U : Set Γ) : Set (Γ × Γ) := {p | p.1 * p.2 * p.1⁻¹ ∈ E ∧ p.2 ∈ U}
theorem mem_Pr_of_Rl (hE : ∀ γ ∈ E, ∀ g ∈ Δ, g * γ * g⁻¹ ∈ E) {L : Subgroup Γ}
    (hU : ∀ g ∈ U, ∀ c ∈ L, c⁻¹ * g * c ∈ U) {p q : Γ × Γ} (h : PairOrbitRel Δ L p q) (hp : p ∈ ConjugationPairs E U) : q ∈ ConjugationPairs E U := by
  obtain ⟨γ, hγ, c, hc, h1, h2⟩ := h
  refine ⟨?_, by rw [h2]; exact hU _ hp.2 c hc⟩
  have := hE _ hp.1 γ hγ
  rw [h1, h2]
  convert this using 1
  group
theorem eq_one_of_fixes_pair (hf : ∀ γ ∈ E, ∀ x, ∀ t ∈ Δ, t * γ = γ * t → x⁻¹ * t * x ∈ K → t = 1)
    {p : Γ × Γ} (hp : p.1 * p.2 * p.1⁻¹ ∈ E) {γ c : Γ} (hγ : γ ∈ Δ) (hc : c ∈ K) (h1 : p.1 = γ * p.1 * c)
    (h2 : p.2 = c⁻¹ * p.2 * c) : γ = 1 ∧ c = 1 := by
  have hc' : c = p.1⁻¹ * γ⁻¹ * p.1 := by
    have : γ⁻¹ * p.1 = p.1 * c := by
      rw [inv_mul_eq_iff_eq_mul]
      rw [mul_assoc] at h1
      exact h1
    rw [mul_assoc, this]; group
  have hcm : p.2 * c = c * p.2 := by
    conv_rhs => rw [h2]
    group
  have ht : γ⁻¹ = 1 := by
    refine hf _ hp p.1 _ (Δ.inv_mem hγ) ?_ (by rw [← hc']; exact hc)
    have e : γ⁻¹ = p.1 * c * p.1⁻¹ := by rw [hc']; group
    rw [e]
    calc p.1 * c * p.1⁻¹ * (p.1 * p.2 * p.1⁻¹) = p.1 * (c * p.2) * p.1⁻¹ := by group
      _ = p.1 * (p.2 * c) * p.1⁻¹ := by rw [hcm]
      _ = _ := by group
  have hg : γ = 1 := inv_eq_one.1 ht
  refine ⟨hg, ?_⟩
  rw [hc', ht]; group
end
section
variable {Γ : Type} [Group Γ] {Δ K K₂ : Subgroup Γ} {E U U₂ : Set Γ}
theorem reps_ex : ∃ (J₂ : Type) (j₂ : J₂ → Γ × Γ), Reps Δ K₂ E U₂ j₂ := by
  let r : Setoid (ConjugationPairs E U₂) := ⟨fun p q => PairOrbitRel Δ K₂ p.1 q.1,
    ⟨fun p => ⟨1, Δ.one_mem, 1, K₂.one_mem, by simp, by simp⟩, PairOrbitRel.symm, PairOrbitRel.trans⟩⟩
  refine ⟨Quotient r, fun a => (Quotient.out a).1, ⟨fun a => (Quotient.out a).2, fun x g h1 h2 => ?_, ?_⟩⟩
  · let p : ConjugationPairs E U₂ := ⟨(x, g), h1, h2⟩
    have : r.r (Quotient.out (Quotient.mk r p)) p := Quotient.exact (Quotient.out_eq _)
    obtain ⟨γ, hγ, c, hc, e1, e2⟩ := this
    exact ⟨Quotient.mk r p, γ, hγ, c, hc, e1, e2⟩
  · intro a a' γ hγ c hc h1 h2
    rw [← Quotient.out_eq a, ← Quotient.out_eq a']
    exact Quotient.sound ⟨γ, hγ, c, hc, h1, h2⟩
variable {J J₂ : Type} {j : J → Γ × Γ} {j₂ : J₂ → Γ × Γ}
theorem reps_count (hE : ∀ γ ∈ E, ∀ g ∈ Δ, g * γ * g⁻¹ ∈ E) (hK : K₂ ≤ K)
    (hi : (K₂.subgroupOf K).FiniteIndex) (hUU : U ⊆ U₂) (hU : ∀ g ∈ U, ∀ c ∈ K, c⁻¹ * g * c ∈ U)
    (hf : ∀ γ ∈ E, ∀ x, ∀ t ∈ Δ, t * γ = γ * t → x⁻¹ * t * x ∈ K → t = 1)
    (h : Reps Δ K E U j) (h₂ : Reps Δ K₂ E U₂ j₂) [Finite J₂] :
    Finite J ∧ ∀ φ : Γ → ℂ, (∀ g, ∀ c ∈ K, φ (c⁻¹ * g * c) = φ g) → (∀ g, φ g ≠ 0 → g ∈ U) →
      ∑ᶠ α, φ (j₂ α).2 = ((K₂.subgroupOf K).index : ℂ) * ∑ᶠ α, φ (j α).2 := by
  set Q := K ⧸ K₂.subgroupOf K
  have hQ : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let P : J × Q → Γ × Γ := fun a => ((j a.1).1 * (a.2.out : K), ((a.2.out : K) : Γ)⁻¹ * (j a.1).2 * (a.2.out : K))
  have hrl : ∀ a, PairOrbitRel Δ K (j a.1) (P a) := fun a => ⟨1, Δ.one_mem, _, (a.2.out).2, by simp [P], rfl⟩
  have hP : ∀ a, P a ∈ ConjugationPairs E U := fun a => mem_Pr_of_Rl hE hU (hrl a) (h.mem a.1)
  have hex : ∀ a, ∃ b, PairOrbitRel Δ K₂ (j₂ b) (P a) := fun a => by
    obtain ⟨b, γ, hγ, c, hc, e1, e2⟩ := h₂.surj (P a).1 (P a).2 (hP a).1 (hUU (hP a).2)
    exact ⟨b, γ, hγ, c, hc, e1, e2⟩
  choose f hfr using hex
  have uj : ∀ {a a'}, PairOrbitRel Δ K (j a) (j a') → a = a' := fun {a a'} ⟨γ, hγ, c, hc, e1, e2⟩ => h.uniq a a' γ hγ c hc e1 e2
  have uj₂ : ∀ {a a'}, PairOrbitRel Δ K₂ (j₂ a) (j₂ a') → a = a' := fun {a a'} ⟨γ, hγ, c, hc, e1, e2⟩ =>
    h₂.uniq a a' γ hγ c hc e1 e2
  have finj : Function.Injective f := by
    rintro ⟨α, q⟩ ⟨α', q'⟩ e
    have r1 : PairOrbitRel Δ K₂ (P (α, q)) (P (α', q')) := (hfr (α, q)).symm.trans (e ▸ hfr (α', q'))
    have r2 : PairOrbitRel Δ K (j α) (j α') := ((hrl (α, q)).trans (r1.mono hK)).trans (hrl (α', q')).symm
    obtain rfl := uj r2
    obtain ⟨γ, hγ, c, hc, e1, e2⟩ := r1
    simp only [P] at e1 e2
    have := eq_one_of_fixes_pair (K := K) hf (h.mem α).1 hγ
      (c := (q.out : Γ) * c * ((q'.out : K) : Γ)⁻¹) (K.mul_mem (K.mul_mem q.out.2 (hK hc)) (K.inv_mem q'.out.2))
      (by
        have : (j α).1 = γ * (j α).1 * (q.out : Γ) * c * ((q'.out : K) : Γ)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq]; rw [e1]; group
        exact this.trans (by group))
      (by
        have : (j α).2 = (q'.out : Γ) * (c⁻¹ * (((q.out : K) : Γ)⁻¹ * (j α).2 * q.out) * c) * ((q'.out : K) : Γ)⁻¹ := by
          rw [← e2]; group
        conv_lhs => rw [this]
        group)
    have h3 : ((q'.out : K) : Γ) = q.out * c := by
      have := this.2
      rw [mul_inv_eq_one] at this
      exact this.symm
    have : q' = q := by
      rw [← QuotientGroup.out_eq' q', ← QuotientGroup.out_eq' q]
      refine (QuotientGroup.eq.2 ?_).symm
      have : ((q.out⁻¹ * q'.out : K) : Γ) = c := by
        push_cast; rw [h3]; group
      rw [Subgroup.mem_subgroupOf, this]; exact hc
    rw [this]
  have frange : ∀ b, (j₂ b).2 ∈ U → ∃ a, f a = b := by
    intro b hb
    have hp : j₂ b ∈ ConjugationPairs E U := ⟨(h₂.mem b).1, hb⟩
    obtain ⟨α, γ, hγ, c, hc, e1, e2⟩ := h.surj _ _ hp.1 hp.2
    let q : Q := QuotientGroup.mk (⟨c, hc⟩ : K)
    refine ⟨(α, q), uj₂ ((hfr (α, q)).trans ?_)⟩
    have hk : (((q.out)⁻¹ * (⟨c, hc⟩ : K) : K) : Γ) ∈ K₂ :=
      Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' q))
    refine ⟨γ, hγ, _, hk, ?_, ?_⟩
    · rw [e1]; simp only [P]; push_cast; group
    · rw [e2]; simp only [P]; push_cast; group
  have hJ : Finite J := by
    have : Finite (J × Q) := Finite.of_injective f finj
    exact Finite.of_injective (fun α => (α, (QuotientGroup.mk 1 : Q))) fun a b e => (Prod.ext_iff.1 e).1
  refine ⟨hJ, fun φ hφ hs => ?_⟩
  have hv : ∀ a, φ (j₂ (f a)).2 = φ (j a.1).2 := fun a => by
    obtain ⟨γ, hγ, c, hc, -, e2⟩ := hfr a
    have h1 : φ (P a).2 = φ (j₂ (f a)).2 := by rw [e2]; exact hφ _ c (hK hc)
    exact h1.symm.trans (hφ _ _ (a.2.out).2)
  have := Fintype.ofFinite J
  have := Fintype.ofFinite J₂
  have := Fintype.ofFinite Q
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have e1 : ∑ b, φ (j₂ b).2 = ∑ b ∈ Finset.univ.image f, φ (j₂ b).2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_).symm
    by_contra h0
    obtain ⟨a, rfl⟩ := frange b (hs _ h0)
    exact hb (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [e1, Finset.sum_image fun a _ b _ e => finj e]
  simp only [hv]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Q]
end
theorem _root_.HilbertGaloisRepresentation.rl : FreeCountLevelChange := by
  intro Γ _ Δ K K₂ E U U₂ hS hE hK hi hUU hU hU₂ hf
  refine ⟨reps_ex, fun J J₂ j j₂ h h₂ hJ => reps_count hE hK hi hUU hU hf h h₂⟩
end HilbertGaloisRepresentation.PairConjugacyRelation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace HermitianFormLemmas

theorem hermitian_re_neg_of_orthogonal_pos_of_det_neg (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : Hᴴ = H) (hd : H.det.re < 0) (y z : Fin 2 → ℂ)
    (hy : 0 < (star y ⬝ᵥ (H *ᵥ y)).re) (hz : z ≠ 0) (h0 : star y ⬝ᵥ (H *ᵥ z) = 0) :
    (star z ⬝ᵥ (H *ᵥ z)).re < 0 := by
  set P : Matrix (Fin 2) (Fin 2) ℂ := (Matrix.of ![y, z])ᵀ with hP
  have ent : ∀ i j, (Pᴴ * H * P) i j = star (![y, z] i) ⬝ᵥ (H *ᵥ ![y, z] j) := by
    intro i j
    simp only [hP, Matrix.mul_apply, dotProduct, mulVec, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Pi.star_apply, mul_assoc]
    exact Finset.sum_comm
  have hG : (Pᴴ * H * P).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH,
      Matrix.mul_assoc]
  have g01 : (Pᴴ * H * P) 0 1 = 0 := by rw [ent]; exact h0
  have g10 : (Pᴴ * H * P) 1 0 = 0 := by rw [← hG.apply 1 0, g01, star_zero]
  have r0 : ((Pᴴ * H * P) 0 0).im = 0 := by
    have := hG.apply 0 0; rw [Complex.star_def] at this; exact Complex.conj_eq_iff_im.1 this
  have r1 : ((Pᴴ * H * P) 1 1).im = 0 := by
    have := hG.apply 1 1; rw [Complex.star_def] at this; exact Complex.conj_eq_iff_im.1 this
  have hdet : (Pᴴ * H * P).det = star P.det * H.det * P.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hP0 : P.det ≠ 0 := by
    intro e
    obtain ⟨u, hu, hu0⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 e
    have hu' : u 0 • y + u 1 • z = 0 := by
      ext i; have := congrFun hu0 i
      simp only [hP, mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using this
    have e1 : star y ⬝ᵥ (H *ᵥ (u 0 • y + u 1 • z)) = u 0 * (star y ⬝ᵥ (H *ᵥ y)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        dotProduct_smul, h0, smul_zero, add_zero, smul_eq_mul]
    rw [hu', Matrix.mulVec_zero, dotProduct_zero] at e1
    have hy0 : star y ⬝ᵥ (H *ᵥ y) ≠ 0 := fun h => by rw [h] at hy; simp at hy
    have hu00 : u 0 = 0 := (mul_eq_zero.1 e1.symm).resolve_right hy0
    rw [hu00, zero_smul, zero_add] at hu'
    have hu1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> simp [hu00, h1])
    exact hz (by simpa [hu1] using hu')
  have key := congrArg Complex.re hdet
  rw [Matrix.det_fin_two (Pᴴ * H * P), g01, g10, mul_zero, sub_zero] at key
  simp only [ent] at key r0 r1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at key r0 r1
  have hn : 0 < Complex.normSq P.det := Complex.normSq_pos.2 hP0
  have e2 : (star P.det * H.det * P.det).re = Complex.normSq P.det * H.det.re := by
    rw [mul_comm (star P.det), mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    simp [Complex.mul_re, mul_comm]
  rw [e2, Complex.mul_re, r0, zero_mul, sub_zero] at key
  have : (star y ⬝ᵥ (H *ᵥ y)).re * (star z ⬝ᵥ (H *ᵥ z)).re < 0 := by
    rw [key]; exact mul_neg_of_pos_of_neg hn hd
  exact neg_of_mul_neg_right this hy.le

section
variable {d : CMQuaternionData} {s : Pl d.K} (A : InvolutiveAlgebraData d s)

theorem hyp : TwistedShimuraCohomology.Hyp d.K d.E₀ A.B 2 A.C {s, conjPlace d.K s} := ⟨d.base, by norm_num, A.dat, d.unr⟩

theorem inc_inj : Function.Injective (Algebra.TensorProduct.includeRight (R := d.K) (A := Ad d.K) (B := A.B)) := by
  have : Nontrivial (Ad d.K) := by
    obtain ⟨𝔭, h𝔭⟩ := Ideal.exists_maximal (𝓞 d.K)
    exact (ev (⟨𝔭, h𝔭.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField h𝔭
      (RingOfIntegers.not_isField d.K)⟩ : Pl d.K)).toRingHom.domain_nontrivial
  exact Algebra.TensorProduct.includeRight_injective (algebraMap d.K (Ad d.K)).injective

variable {A} in
theorem ratF_injective₂ {g h : A.Bˣ} (e : (UnitaryTraceComparison.rationalToFiniteAdelicUnits g : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B) = UnitaryTraceComparison.rationalToFiniteAdelicUnits h) : g = h :=
  Units.ext (inc_inj A (congrArg Units.val e))

def tri0 (y : Fin 2 → ℂ) (hy : 0 < (star y ⬝ᵥ (A.I.ψ A.C.b0 *ᵥ y)).re) (x : A.G) : TwistedShimuraCohomology.Tri A.C A.I where
  β := A.C.b0
  v := y
  x := x.1
  herm := A.C.herm
  line := hy
  perp := fun z hz h0 => hermitian_re_neg_of_orthogonal_pos_of_det_neg (A.I.ψ A.C.b0) (by rw [← A.I.arch.2, A.C.herm]) A.ind y z hy hz h0
  defn := A.pos
  sim := x.2

variable {A} in
theorem del_form (hU : A.Uni) {t : A.G} (ht : t ∈ TwistedShimuraCohomology.Del A.B A.C) : ∃ h : A.Bˣ, UnitaryTraceComparison.rationalToFiniteAdelicUnits h = t.1 ∧
    ∃ c : ℚ, 0 < c ∧ (A.C.b0 : A.B) = algebraMap d.K A.B c * (star (h : A.B) * A.C.b0 * h) := by
  obtain ⟨h, hh⟩ := Subgroup.mem_subgroupOf.1 ht
  obtain ⟨x, z, c, hc, hv, hn⟩ := (hU.2 t).1 ht
  refine ⟨h, hh, c⁻¹, inv_pos.2 hc, ?_⟩
  have e : (h : A.B) = (z : d.K) • A.i x := inc_inj A (by have := congrArg Units.val hh; rw [hv] at this; exact this)
  have key : star (A.i x) * A.C.b0 * A.i x = A.C.b0 * algebraMap d.K A.B (algebraMap d.F d.K (A.reducedNorm₂ x)) := by
    rw [A.bar, mul_assoc, ← map_mul, ← A.i_alg, ← A.cay x]
    congr 2
    rw [sub_mul, mul_sub, Algebra.commutes]
  have hc0 : (c : d.K) ≠ 0 := by exact_mod_cast hc.ne'
  have hs : star (h : A.B) * A.C.b0 * h =
      A.C.b0 * algebraMap d.K A.B (star (z : d.K) * z * algebraMap d.F d.K (A.reducedNorm₂ x)) := by
    rw [e, star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, key, Algebra.smul_def,
      ← mul_assoc, Algebra.commutes, mul_assoc, ← map_mul]
  have hX : star (z : d.K) * z * algebraMap d.F d.K (A.reducedNorm₂ x) = c := by rw [← hn]; ring
  rw [hs, ← mul_assoc, Algebra.commutes, mul_assoc, ← map_mul, hX,
    show ((c⁻¹ : ℚ) : d.K) * (c : d.K) = 1 by push_cast; field_simp, map_one, mul_one]

theorem del_of {γ : A.Bˣ} {δ : A.G} (e : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ = δ.1) : δ ∈ TwistedShimuraCohomology.Del A.B A.C :=
  Subgroup.mem_subgroupOf.2 ⟨γ, e⟩

end

section
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} {T : TwistedShimuraCohomology.Tower A.C A.I} {K : Subgroup A.G} {w : Pl d.K}
  {ψ : Spl A.B 2 w} (M : TwistedShimuraCohomology.Model T d.E₀ K ψ) (v : Over d.K w)

def Rel (δ : A.G) (p : T.Pt) (x : A.G) : Prop := M.Ig v p p ∧ ∃ (τ : TwistedShimuraCohomology.Tri A.C A.I) (γ : A.Bˣ) (lam : Qb),
  T.Un p τ ∧ τ.β = A.C.b0 ∧ τ.x = x.1 ∧ τ.Hom τ γ (A.I.φ lam) δ.1

theorem component_rational_eq_one_tmul (γ : A.Bˣ) : pr A.B w ((UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B).val) = (1 : Ew d.K w) ⊗ₜ[d.K] (γ : A.B) := by
  show pr A.B w (1 ⊗ₜ (γ : A.B)) = _
  simp [pr, ev]

theorem root_of (hR : TwistedShimuraCohomology.LocalRootEigenvalues.Root) {γ : A.Bˣ} {X : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B} {δ : A.G}
    (e : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * X = X * δ.1) (hsl : TwistedShimuraCohomology.Slope ψ δ) : (minpoly d.K (γ : A.B)).natDegree = 2 ∧
    ∃! lam : Qb, aeval lam (minpoly d.K (γ : A.B)) = 0 ∧ ∀ a : d.K,
      Valued.v (algebraMap d.K (Ew d.K w) a) = Valued.v (TwistedShimuraCohomology.cw ψ δ 0 0) →
        ∃ u : (ClosureValuationRing v.P)ˣ, lam = a * ClosureValuationRing.toQ v.P u := by
  have e' := congrArg (fun z : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B => ψ (pr A.B w z.val)) e
  simp only [Units.val_mul, map_mul, component_rational_eq_one_tmul] at e'
  refine hR d.K d.E₀ A.B 2 A.C _ (hyp A) w ψ v γ (ψ (pr A.B w X.val)) (TwistedShimuraCohomology.cw ψ δ) ?_ e' hsl.1 hsl.2
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact (Units.map ((ψ : LocalAlgebraAt A.B w ≃ₐ[Ew d.K w] _).toRingEquiv.toRingHom.comp
    (pr A.B w).toRingHom).toMonoidHom X).isUnit

theorem rel_ex (hU : A.Uni) (hEig : TwistedShimuraCohomology.LocalRootEigenvalues.Eig) (hRt : TwistedShimuraCohomology.LocalRootEigenvalues.Root) {p : T.Pt} {δ : A.G} (hp : M.Ig v p p)
    (hδ : T.act p δ = p) (hsl : TwistedShimuraCohomology.Slope ψ δ) : ∃ x, Rel M v δ p x := by
  obtain ⟨τ0, hU0⟩ := T.un_ex p
  obtain ⟨τ, γ0, lam0, hβ, hh0⟩ := hU.1 τ0
  have hUτ := T.hom_property p τ0 τ γ0 lam0 hU0 hh0
  obtain ⟨γ, lam', hh⟩ := (T.un_iff p τ p τ δ hUτ hUτ).1 hδ.symm
  have hv0 : τ.v ≠ 0 := fun e => by have := τ.line; rw [e] at this; simp at this
  obtain ⟨hdeg, -⟩ := root_of v hRt hh.2.2 hsl
  obtain ⟨lam, -, rfl⟩ := (hEig d.K d.E₀ A.B 2 A.C _ (hyp A) A.I γ hdeg).1 lam' τ.v hv0 hh.2.1
  have hx : τ.x ∈ TwistedShimuraCohomology.GUs A.B A.C := by
    obtain ⟨ν, hν⟩ := τ.sim; rw [hβ] at hν; exact ⟨ν, hν⟩
  exact ⟨⟨τ.x, hx⟩, hp, τ, γ, lam, hUτ, hβ, rfl, hh⟩

variable {M v}
theorem rel_act (hinP : ∀ m : A.G, m ∈ TwistedShimuraCohomology.MM (C := A.C) ψ → TwistedShimuraCohomology.InP ψ m) {δ : A.G} {p : T.Pt} {x : A.G}
    (h : Rel M v δ p x) {a : A.G} (ha : a ∈ TwistedShimuraCohomology.MM (C := A.C) ψ) :
    Rel M v (a⁻¹ * δ * a) (T.act p a) (x * a) := by
  obtain ⟨hp, τ, γ, lam, hU, hβ, hx, hh⟩ := h
  have hsa : ∃ ν, TwistedShimuraCohomology.Sim A.C (τ.β : A.B) (τ.x * a.1) ν := by
    obtain ⟨ν, h1⟩ := τ.sim
    obtain ⟨ν', h2⟩ := a.2
    exact ⟨ν * ν', h1.mul h2⟩
  let τa : TwistedShimuraCohomology.Tri A.C A.I := { τ with x := τ.x * a.1, sim := hsa }
  obtain ⟨τ'', hu⟩ := T.un_ex (T.act p a)
  obtain ⟨g, μ, hg⟩ := (T.un_iff (T.act p a) τ'' p τ a hu hU).1 rfl
  have hUa : T.Un (T.act p a) τa := T.hom_property (T.act p a) τ'' τa g μ hu
    ⟨hg.1, hg.2.1, by rw [hg.2.2]; show τ.x * a.1 = τ.x * a.1 * 1; rw [mul_one]⟩
  refine ⟨M.ig_act v p p a hp (hinP a ha), τa, γ, lam, hUa, hβ, ?_, ⟨hh.1, hh.2.1, ?_⟩⟩
  · show τ.x * a.1 = (x * a).1; rw [hx]; rfl
  · show UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * (τ.x * a.1) = τ.x * a.1 * (a⁻¹ * δ * a).1
    rw [← mul_assoc, hh.2.2]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
end

end HermitianFormLemmas
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace HermitianFormLemmas

theorem quad {k : Type} [Field k] {q : k[X]} (hm : q.Monic) (hd : q.natDegree = 2) :
    ∃ t n : k, q = X ^ 2 - Polynomial.C t * X + Polynomial.C n := by
  refine ⟨-q.coeff 1, q.coeff 0, ?_⟩
  conv_lhs => rw [hm.as_sum, hd]
  simp [Finset.sum_range_succ]
  ring

section
variable {E : Type} [Field E] [NumberField E] {w : Pl E}
theorem vv (a : E) : Valued.v (algebraMap E (Ew E w) a) = w.valuation E a :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w a

theorem tr_v (D : Matrix (Fin 2) (Fin 2) (Ew E w)) (h0 : D 1 0 = 0) (h1 : Valued.v (D 1 1) < Valued.v (D 0 0)) :
    Valued.v D.trace = Valued.v (D 0 0) ∧ Valued.v D.det < Valued.v D.trace ^ 2 := by
  have ht : Valued.v D.trace = Valued.v (D 0 0) := by
    rw [Matrix.trace_fin_two]; exact Valuation.map_add_eq_of_lt_left _ h1
  refine ⟨ht, ?_⟩
  have hpos : 0 < Valued.v (D 0 0) := lt_of_le_of_lt zero_le h1
  rw [ht, Matrix.det_fin_two, h0, mul_zero, sub_zero, map_mul, sq]
  exact mul_lt_mul_of_pos_left h1 hpos
end

section
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} {T : TwistedShimuraCohomology.Tower A.C A.I} {K : Subgroup A.G} {w : Pl d.K}
  {ψ : Spl A.B 2 w} (M : TwistedShimuraCohomology.Model T d.E₀ K ψ) (v : Over d.K w)

theorem dom_slope {δ : A.G} (hsl : TwistedShimuraCohomology.Slope ψ δ) : Dom (TwistedShimuraCohomology.cw ψ δ) :=
  (tr_v _ (hsl.1 1 one_ne_zero) (hsl.2 1 1 one_ne_zero one_ne_zero)).2

theorem corner {γ : A.Bˣ} {Z : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B} {δ : A.G} (e : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * Z = Z * δ.1) (hsl : TwistedShimuraCohomology.Slope ψ δ)
    {t n : d.K} (hq : minpoly d.K (γ : A.B) = X ^ 2 - Polynomial.C t * X + Polynomial.C n) :
    Valued.v (algebraMap d.K (Ew d.K w) t) = Valued.v (TwistedShimuraCohomology.cw ψ δ 0 0) ∧
      w.valuation d.K n < w.valuation d.K t ^ 2 := by
  have e' := congrArg (fun z : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B => ψ (pr A.B w z.val)) e
  simp only [Units.val_mul, map_mul, component_rational_eq_one_tmul] at e'
  have hu : IsUnit (ψ (pr A.B w Z.val)).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact (Units.map ((ψ : LocalAlgebraAt A.B w ≃ₐ[Ew d.K w] _).toRingEquiv.toRingHom.comp
      (pr A.B w).toRingHom).toMonoidHom Z).isUnit
  obtain ⟨-, hm⟩ := UnitarySimilitudeShimura.SlopeMinimalPolynomial.deg (E := d.K) (L := Ew d.K w) (n := 1) Valued.v ψ (γ : A.B) _ (TwistedShimuraCohomology.cw ψ δ) hu e'
    hsl.1 hsl.2
  rw [hq, Matrix.charpoly_fin_two] at hm
  have c1 := congrArg (fun p => p.coeff 1) hm
  have c0 := congrArg (fun p => p.coeff 0) hm
  simp [Polynomial.coeff_X, Polynomial.coeff_C] at c1 c0
  obtain ⟨t1, t2⟩ := tr_v (TwistedShimuraCohomology.cw ψ δ) (hsl.1 1 one_ne_zero) (hsl.2 1 1 one_ne_zero one_ne_zero)
  refine ⟨by rw [c1, t1], ?_⟩
  rw [← vv, ← vv, c1, c0]; exact t2

theorem conj_mem_Eset_of_rel (hEig : TwistedShimuraCohomology.LocalRootEigenvalues.Eig) (hRt : TwistedShimuraCohomology.LocalRootEigenvalues.Root) {δ : A.G} {p : T.Pt} {x : A.G} (h : Rel M v δ p x)
    (hsl : TwistedShimuraCohomology.Slope ψ δ) : x * δ * x⁻¹ ∈ DominantEigenlineElements A.C A.I v := by
  obtain ⟨hp, τ, γ, lam, hU, hβ, hx, hh⟩ := h
  have e : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x.1 = x.1 * δ.1 := by rw [← hx]; exact hh.2.2
  obtain ⟨hdeg, -⟩ := root_of v hRt e hsl
  have hv0 : τ.v ≠ 0 := fun e => by have := τ.line; rw [e] at this; simp at this
  obtain ⟨lam', hr, hφ⟩ := (hEig d.K d.E₀ A.B 2 A.C _ (hyp A) A.I γ hdeg).1 _ τ.v hv0 hh.2.1
  obtain rfl := A.I.φ.injective hφ
  obtain ⟨t, n, hq⟩ := quad (minpoly.monic (Algebra.IsIntegral.isIntegral (R := d.K) (γ : A.B))) hdeg
  obtain ⟨c1, c2⟩ := corner e hsl hq
  obtain ⟨u, hu⟩ := (M.lie v p τ γ lam δ hU hh hsl).1 (M.igusa_standard_line v p p hp).1 t c1
  refine ⟨γ, t, n, lam, u, τ.v, ?_, hq, c2, hr, hu, hh.2.1, ?_⟩
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rw [← e]; group
  · rw [← hβ]; exact τ.line

theorem rel_back (hU : A.Uni) (hRt : TwistedShimuraCohomology.LocalRootEigenvalues.Root) (h1 : TwistedShimuraCohomology.TwistedActsTriviallyOnIgusa ψ d.E₀ (1 : A.G)) {x δ : A.G}
    (hx : x * δ * x⁻¹ ∈ DominantEigenlineElements A.C A.I v) (hsl : TwistedShimuraCohomology.Slope ψ δ) : ∃ p, T.act p δ = p ∧ Rel M v δ p x := by
  obtain ⟨g, t, n, lam, u, y, hg, hq, hval, hroot, hlam, hey, hpos⟩ := hx
  have e : UnitaryTraceComparison.rationalToFiniteAdelicUnits g * x.1 = x.1 * δ.1 := by
    rw [hg]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  obtain ⟨h, hh, c, hc, hb⟩ := del_form hU (del_of A hg)
  obtain rfl := ratF_injective₂ (hh.trans hg.symm)
  let τ := tri0 A y hpos x
  have hom : τ.Hom τ h (A.I.φ lam) δ.1 := ⟨⟨c, hc, hb⟩, hey, e⟩
  obtain ⟨hdeg, -⟩ := root_of v hRt e hsl
  obtain ⟨p, hUp⟩ := T.cmPoint_algebraic τ h (A.I.φ lam) δ.1 hom hdeg
  have hfix : p = T.act p δ := (T.un_iff p τ p τ δ hUp hUp).2 ⟨h, _, hom⟩
  have hok : ∀ a : d.K, Valued.v (algebraMap d.K (Ew d.K w) a) = Valued.v (TwistedShimuraCohomology.cw ψ δ 0 0) →
      ∃ u' : (ClosureValuationRing v.P)ˣ, lam = a * ClosureValuationRing.toQ v.P u' := by
    intro a ha
    have hw : w.valuation d.K a = w.valuation d.K t := by
      rw [← vv, ← vv, ha, (corner e hsl hq).1]
    have ht0 : w.valuation d.K t ≠ 0 := fun h0 => by
      rw [h0] at hval; simp at hval
    have ha0 : a ≠ 0 := fun h0 => ht0 (by rw [← hw, h0, map_zero])
    have hc1 : w.valuation d.K (t / a) = 1 := by rw [map_div₀, hw, div_self ht0]
    obtain ⟨z, hz, -, hu1⟩ := UnitarySimilitudeShimura.IntegralAtPlaceElements.exists_closureValuationRing_of_valuation_le_one v (t / a) hc1.le
    refine ⟨(hu1 hc1).unit * u, ?_⟩
    have ht : t = a * (t / a) := by field_simp
    have ht' := congrArg (fun z : d.K => (z : Qb)) ht
    simp only [IntermediateField.coe_mul] at ht'
    rw [hlam, Units.val_mul, map_mul, IsUnit.unit_spec, hz, ← mul_assoc, ← ht']
  have hW := (M.lie v p τ h lam δ hUp hom hsl).2 hok
  have hIg : M.Ig v p p := by have := M.ig_N v p 1 hW h1; rwa [T.act_one] at this
  exact ⟨p, hfix.symm, hIg, τ, h, lam, hUp, rfl, rfl, hom⟩

end
end HermitianFormLemmas
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.PairConjugacyRelation
section
variable {k : Type} [Field k] [NumberField k]
open UnitarySimilitudeShimura.Ex in
theorem exists_pow_mem_WM (c : (Ad k)ˣ) (h : ∀ v, Valued.v ((c : Ad k) v) = 1) {M : ℕ} (hM : 0 < M) :
    ∃ m, 0 < m ∧ c ^ m ∈ WM k M := by
  have hc : (c : Ad k) ∈ finiteIntegralAdeles k := fun v => (h v).le
  have hci : ((c⁻¹ : (Ad k)ˣ) : Ad k) ∈ finiteIntegralAdeles k := fun v => by
    have e : (c : Ad k) v * ((c⁻¹ : (Ad k)ˣ) : Ad k) v = 1 := by rw [← ad_mul, Units.mul_inv]; rfl
    have := congrArg Valued.v e
    rw [map_mul, h, one_mul, map_one] at this
    exact this.le
  have hp : ∀ i : ℕ, ((c ^ i : (Ad k)ˣ) : Ad k) ∈ finiteIntegralAdeles k := fun i => by
    rw [Units.val_pow_eq_pow_val]; exact pow_mem hc i
  have hneg : ∀ x y, x ∈ IntegralMultiples k M → y ∈ IntegralMultiples k M → x - y ∈ IntegralMultiples k M := fun x y hx hy v => by
    rw [ad_sub]
    exact (Valuation.map_sub _ _ _).trans (max_le (hx v) (hy v))
  obtain ⟨t, -, ht⟩ := (hat_cpt (E := k)).elim_nhds_subcover (fun x => {y | y - x ∈ IntegralMultiples k M}) fun x _ =>
    (((isOpen_OM hM).preimage (continuous_id.sub continuous_const)).mem_nhds (by simpa using zero_mem_OM))
  have hch : ∀ i : ℕ, ∃ x : t, ((c ^ i : (Ad k)ˣ) : Ad k) - x ∈ IntegralMultiples k M := fun i => by
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht (hp i))
    exact ⟨⟨x, hx⟩, hy⟩
  choose f hf using hch
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ i j : ℕ, i < j → f i = f j → ∃ m, 0 < m ∧ c ^ m ∈ WM k M := fun i j hij e => by
    have h1 := hneg _ _ (hf j) (hf i)
    rw [e, sub_sub_sub_cancel_right] at h1
    have h2 : ((c ^ (j - i) : (Ad k)ˣ) : Ad k) - 1 ∈ IntegralMultiples k M := by
      have := mul_mem_OM h1 (pow_mem hci i)
      have e1 : ((c ^ j : (Ad k)ˣ) : Ad k) = ((c ^ (j - i) : (Ad k)ˣ) : Ad k) * ((c ^ i : (Ad k)ˣ) : Ad k) := by
        rw [← Units.val_mul, ← pow_add, Nat.sub_add_cancel hij.le]
      have e2 : ((c ^ i : (Ad k)ˣ) : Ad k) * ((c⁻¹ : (Ad k)ˣ) : Ad k) ^ i = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
      rw [e1, sub_mul, mul_assoc, e2, mul_one] at this
      exact this
    refine ⟨j - i, Nat.sub_pos_of_lt hij, h2, ?_⟩
    have e3 : (((c ^ (j - i))⁻¹ : (Ad k)ˣ) : Ad k) - 1 =
        (0 - (((c ^ (j - i) : (Ad k)ˣ) : Ad k) - 1)) * (((c ^ (j - i))⁻¹ : (Ad k)ˣ) : Ad k) := by
      have : ((c ^ (j - i) : (Ad k)ˣ) : Ad k) * (((c ^ (j - i))⁻¹ : (Ad k)ˣ) : Ad k) = 1 := Units.mul_inv _
      linear_combination this
    rw [e3]
    refine mul_mem_OM (hneg _ _ zero_mem_OM h2) ?_
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem hci _
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact key i j h' e
  · exact key j i h' e.symm
theorem exists_pow_mem_open_of_valuation_eq_one (V : Subgroup (Ad k)ˣ) (hV : (V : Set (Ad k)ˣ) ∈ 𝓝 1) (c : (Ad k)ˣ)
    (h : ∀ v, Valued.v ((c : Ad k) v) = 1) : ∃ m, 0 < m ∧ c ^ m ∈ V := by
  obtain ⟨M, hM, hs⟩ := UnitarySimilitudeShimura.Ex.nb1 hV
  obtain ⟨m, hm, hc⟩ := exists_pow_mem_WM c h hM
  exact ⟨m, hm, hs hc⟩
theorem ex_pi (s : Pl k) : ∃ π : 𝓞 k, π ≠ 0 ∧ π ∈ s.asIdeal ∧ ∀ u : Pl k, u ≠ s → π ∉ u.asIdeal := by
  have hI : s.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 k)) := mem_nonZeroDivisors_of_ne_zero s.ne_bot
  set h := Fintype.card (ClassGroup (𝓞 k))
  have hh : h ≠ 0 := Fintype.card_ne_zero
  have hJ : s.asIdeal ^ h ∈ nonZeroDivisors (Ideal (𝓞 k)) := pow_mem hI h
  have hp : (s.asIdeal ^ h).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff hJ]
    have : (⟨s.asIdeal ^ h, hJ⟩ : nonZeroDivisors (Ideal (𝓞 k))) = ⟨s.asIdeal, hI⟩ ^ h := rfl
    rw [this, map_pow, pow_card_eq_one]
  obtain ⟨π, hπ⟩ := hp.principal
  change s.asIdeal ^ h = Ideal.span {π} at hπ
  have mem : π ∈ s.asIdeal ^ h := by rw [hπ]; exact Ideal.mem_span_singleton_self π
  refine ⟨π, ?_, Ideal.pow_le_self hh mem, fun u hu hm => hu ?_⟩
  · rintro rfl
    rw [Ideal.span_singleton_zero] at hπ
    exact s.ne_bot ((pow_eq_zero_iff hh).1 hπ)
  · have h1 : s.asIdeal ^ h ≤ u.asIdeal := by rw [hπ, Ideal.span_singleton_le_iff_mem]; exact hm
    have h2 : s.asIdeal ≤ u.asIdeal := u.isPrime.le_of_pow_le h1
    exact (HeightOneSpectrum.ext (s.isMaximal.eq_of_le u.isPrime.ne_top h2)).symm
end
section
variable {k : Type} [Field k] [NumberField k]
theorem valuation_lt_one_iff_mem_asIdeal₂ (u : Pl k) (π : 𝓞 k) : Valued.v (algebraMap k (Ew k u) π) < 1 ↔ π ∈ u.asIdeal := by
  rw [show algebraMap k (Ew k u) π = ((π : k) : u.adicCompletion k) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact HeightOneSpectrum.valuation_lt_one_iff_mem u π
theorem valuation_eq_one_iff_not_mem (u : Pl k) (π : 𝓞 k) : Valued.v (algebraMap k (Ew k u) π) = 1 ↔ π ∉ u.asIdeal := by
  rw [← valuation_lt_one_iff_mem_asIdeal₂]
  have : Valued.v (algebraMap k (Ew k u) π) ≤ 1 := by
    rw [show algebraMap k (Ew k u) π = ((π : k) : u.adicCompletion k) from rfl,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact HeightOneSpectrum.valuation_le_one u π
  exact ⟨fun h => by rw [h]; exact lt_irrefl _, fun h => le_antisymm this (not_lt.1 h)⟩
theorem loc_dec (s : Pl k) (x : (Ew k s)ˣ) (hx : Valued.v (x : Ew k s) < 1) :
    ∃ h : ℕ, 0 < h ∧ ∃ ε : (Ew k s)ˣ, Valued.v (ε : Ew k s) = 1 ∧ x = SymplecticTransfer.unif s ^ h * ε := by
  have hu : Valued.v ((SymplecticTransfer.unif s : (Ew k s)ˣ) : Ew k s) = WithZero.exp (-1) := by
    have h0 : Valued.v ((SymplecticTransfer.unif s : (Ew k s)ˣ) : Ew k s) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
    have e := SymplecticTransfer.norm_of_val s (WithZero.exp_log h0).symm
    rw [SymplecticTransfer.norm_unif, ← zpow_neg_one] at e
    have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ s) (SymplecticTransfer.one_lt_residueCard₇ s).ne' e
    rw [← WithZero.exp_log h0, ← this]
  have h0 : Valued.v (x : Ew k s) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
  set l := WithZero.log (Valued.v (x : Ew k s))
  have hl : Valued.v (x : Ew k s) = WithZero.exp l := (WithZero.exp_log h0).symm
  have hneg : l < 0 := by
    rw [hl, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hx; exact hx
  refine ⟨(-l).toNat, by omega, x * (SymplecticTransfer.unif s ^ (-l).toNat)⁻¹, ?_, by rw [mul_left_comm, mul_inv_cancel, mul_one]⟩
  rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, Units.val_pow_eq_pow_val, map_pow, hu, hl,
    ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_zero]
  congr 1
  have : ((-l).toNat : ℤ) = -l := Int.toNat_of_nonneg (by omega)
  rw [nsmul_eq_mul, this]; ring
end
section
variable {k : Type} [Field k] [NumberField k] [IsCMField k]
theorem v_conj (C : AdConj k) (a : k) (w : Pl k) :
    Valued.v (algebraMap k (Ew k (conjPlace k w)) (star a)) = Valued.v (algebraMap k (Ew k w) a) := by
  have := C.val (algebraMap k (Ad k) a) w
  rw [C.ext] at this
  exact this
theorem ex_z (C : AdConj k) (s : Pl k) (hs : conjPlace k s ≠ s) : ∃ ζ : kˣ, (ζ : k) * star (ζ : k) = 1 ∧
    Valued.v (algebraMap k (Ew k s) ζ) < 1 ∧
    ∀ u, u ≠ s → u ≠ conjPlace k s → Valued.v (algebraMap k (Ew k u) ζ) = 1 := by
  obtain ⟨π, h0, hs1, hu⟩ := ex_pi s
  have p0 : (π : k) ≠ 0 := by exact_mod_cast h0
  have p1 : star (π : k) ≠ 0 := star_ne_zero.2 p0
  have vc : ∀ u, Valued.v (algebraMap k (Ew k u) (star (π : k))) = Valued.v (algebraMap k (Ew k (conjPlace k u)) π) :=
    fun u => by rw [← v_conj C _ (conjPlace k u), cPl_cPl]
  refine ⟨Units.mk0 (π / star (π : k)) (div_ne_zero p0 p1), ?_, ?_, fun u h1 h2 => ?_⟩
  · simp only [Units.val_mk0, star_div₀, star_star]
    field_simp
  · simp only [Units.val_mk0, map_div₀, vc]
    have a1 := (valuation_lt_one_iff_mem_asIdeal₂ s π).2 hs1
    have a2 := (valuation_eq_one_iff_not_mem (conjPlace k s) π).2 (hu _ hs)
    rw [a2, div_one]; exact a1
  · simp only [Units.val_mk0, map_div₀, vc]
    rw [(valuation_eq_one_iff_not_mem u π).2 (hu u h1), (valuation_eq_one_iff_not_mem (conjPlace k u) π).2 (hu _ fun e => h2 (by rw [← e, cPl_cPl])), div_one]
end
end HilbertGaloisRepresentation.PairConjugacyRelation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder Topology
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.PairConjugacyRelation
variable {d : CMQuaternionData} {s : Pl d.K} (A : InvolutiveAlgebraData d s)
def zB : d.Kˣ →* UnitaryTraceComparison.FiniteAdelicUnits d.K A.B := UnitaryTraceComparison.rationalToFiniteAdelicUnits.comp (Units.map (algebraMap d.K A.B).toMonoidHom)
theorem zB_val_eq_one_tmul (ζ : d.Kˣ) : (zB A ζ).val = 1 ⊗ₜ[d.K] algebraMap d.K A.B ζ := rfl
theorem sim_z (ζ : d.Kˣ) (h : (ζ : d.K) * star (ζ : d.K) = 1) : TwistedShimuraCohomology.Sim A.C (A.C.b0 : A.B) (zB A ζ) 1 := by
  rw [TwistedShimuraCohomology.Sim, zB_val_eq_one_tmul, dagger_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    one_mul, ← algebraMap_star_comm, ← Algebra.commutes, ← mul_assoc, ← map_mul, h, map_one, one_mul]
  rfl
theorem component_zB_eq_algebraMap (u : Pl d.K) (ζ : d.Kˣ) : DefiniteUnitaryGroup.pr A.B u (zB A ζ).val =
    algebraMap (Ew d.K u) (LocalAlgebraAt A.B u) (algebraMap d.K (Ew d.K u) ζ) := by
  rw [zB_val_eq_one_tmul, DefiniteUnitaryGroup.pr, Algebra.TensorProduct.algebraMap_apply]
  simp only [AlgHom.coe_id, Algebra.TensorProduct.map_tmul, map_one, id_eq, Algebra.algebraMap_self, RingHom.id_apply]
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul _).symm
variable (d) in
def rationalScalarGL : d.Kˣ →* FiniteAdelicGL2 d.K := (GeneralLinearGroup.scalar (Fin 2)).comp (Units.map (algebraMap d.K (Ad d.K)).toMonoidHom)
theorem eq_of_components_eq {g g' : FiniteAdelicGL2 d.K} (h : ∀ u, SimpleTraceFormula.cp u g = SimpleTraceFormula.cp u g') : g = g' := by
  refine Units.ext (Matrix.ext fun i j => FiniteAdeleRing.ext (R := 𝓞 d.K) d.K fun u => ?_)
  exact congrArg (fun x : GLw u 2 => x.val i j) (h u)
theorem val_component_scalar (u : Pl d.K) (c : (Ad d.K)ˣ) : (SimpleTraceFormula.cp u (GeneralLinearGroup.scalar (Fin 2) c)).val =
    Matrix.scalar _ ((c : Ad d.K) u) := by
  refine Matrix.ext fun i j => ?_
  change ((Matrix.scalar (Fin 2) (c : Ad d.K)) i j) u = _
  rcases eq_or_ne i j with rfl | hij
  · simp [Matrix.scalar_apply]
  · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
    rfl
theorem th_z (ζ : d.Kˣ) (h : (ζ : d.K) * star (ζ : d.K) = 1) : QuaternionJacquetLanglands.θ d.C (rationalScalarGL d ζ) = rationalScalarGL d ζ := by
  set a := algebraMap d.K (Ad d.K) ζ with ha
  set w := d.C.c a with hw
  have hwa : w * a = 1 := by
    rw [hw, ha, d.C.ext]
    change algebraMap d.K (Ad d.K) (star (ζ : d.K)) * _ = 1
    rw [← map_mul, mul_comm, h, map_one]
  have hm : (GeneralLinearGroup.map d.C.c.toRingHom (rationalScalarGL d ζ)).val = Matrix.scalar (Fin 2) w := by
    refine Matrix.ext fun i j => ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [rationalScalarGL, GeneralLinearGroup.map, Matrix.scalar_apply, hw, ha]
    · simp [rationalScalarGL, GeneralLinearGroup.map, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
  have hd : ((GeneralLinearGroup.det (GeneralLinearGroup.map d.C.c.toRingHom (rationalScalarGL d ζ))) : (Ad d.K)ˣ).val = w ^ 2 := by
    change (GeneralLinearGroup.map d.C.c.toRingHom (rationalScalarGL d ζ)).val.det = _
    rw [hm, Matrix.det_fin_two]
    simp [Matrix.scalar_apply]
    ring
  have hi : (((GeneralLinearGroup.det (GeneralLinearGroup.map d.C.c.toRingHom (rationalScalarGL d ζ)))⁻¹ : (Ad d.K)ˣ) : Ad d.K) = a ^ 2 :=
    Units.inv_eq_of_mul_eq_one_left (by rw [hd, ← mul_pow, mul_comm, hwa, one_pow])
  apply Units.ext
  change (Matrix.scalar (Fin 2) _) * (GeneralLinearGroup.map d.C.c.toRingHom (rationalScalarGL d ζ)).val = Matrix.scalar (Fin 2) a
  rw [hi, hm, ← map_mul]
  congr 1
  linear_combination a * hwa
theorem component_conj_map_conj_eq_one {a : FiniteAdelicGL2 d.K} (ha : SimpleTraceFormula.cp s a = 1) :
    SimpleTraceFormula.cp (conjPlace d.K s) (GeneralLinearGroup.map d.C.c.toRingHom a) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  have e : (a.val i j) s = (1 : Matrix (Fin 2) (Fin 2) (Ew d.K s)) i j :=
    congrArg (fun x : GLw s 2 => x.val i j) ha
  set o : Ad d.K := (1 : Matrix (Fin 2) (Fin 2) (Ad d.K)) i j with ho
  have ho1 : o s = (1 : Matrix (Fin 2) (Fin 2) (Ew d.K s)) i j := by
    rcases eq_or_ne i j with rfl | hij
    · simp [ho]; rfl
    · simp [ho, Matrix.one_apply_ne hij]; rfl
  have hx : (a.val i j - o) s = 0 := by rw [ad_sub, e, ho1, sub_self]
  have hv := d.C.val (a.val i j - o) s
  rw [hx, map_zero] at hv
  have h0 := (Valuation.zero_iff _).1 hv
  rw [map_sub, ad_sub, sub_eq_zero] at h0
  change (d.C.c (a.val i j)) (conjPlace d.K s) = (1 : Matrix (Fin 2) (Fin 2) (Ew d.K (conjPlace d.K s))) i j
  rw [h0]
  rcases eq_or_ne i j with rfl | hij
  · simp [ho]; rfl
  · simp [ho, Matrix.one_apply_ne hij]; rfl
theorem inv_apply_eq_one_of_apply_eq_one {D : (Ad d.K)ˣ} {u : Pl d.K} (h : (D : Ad d.K) u = 1) : ((D⁻¹ : (Ad d.K)ˣ) : Ad d.K) u = 1 := by
  have e : (D : Ad d.K) u * ((D⁻¹ : (Ad d.K)ˣ) : Ad d.K) u = 1 := by rw [← ad_mul, Units.mul_inv]; rfl
  rwa [h, one_mul] at e
theorem th_c {a : FiniteAdelicGL2 d.K} (ha : SimpleTraceFormula.cp s a = 1) (hθ : QuaternionJacquetLanglands.θ d.C a = a) : SimpleTraceFormula.cp (conjPlace d.K s) a = 1 := by
  have h1 := component_conj_map_conj_eq_one ha
  set b := GeneralLinearGroup.map d.C.c.toRingHom a with hb
  have hD : ((GeneralLinearGroup.det b : (Ad d.K)ˣ) : Ad d.K) (conjPlace d.K s) = 1 := by
    have := congrArg (fun x : GLw (conjPlace d.K s) 2 => x.val.det) h1
    simp only [Units.val_one, Matrix.det_one] at this
    rw [← this]
    exact RingHom.map_det (AutomorphicRepresentationsGL.ev (conjPlace d.K s)) b.val
  have e : SimpleTraceFormula.cp (conjPlace d.K s) (GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det b)⁻¹) = 1 := by
    refine Units.ext ?_
    rw [val_component_scalar, inv_apply_eq_one_of_apply_eq_one hD]
    simp
  rw [← hθ]
  change SimpleTraceFormula.cp (conjPlace d.K s) (GeneralLinearGroup.scalar _ (GeneralLinearGroup.det b)⁻¹ * b) = 1
  rw [map_mul, e, h1, one_mul]
def dZ (ζ : d.Kˣ) (h : (ζ : d.K) * star (ζ : d.K) = 1) : A.G := ⟨zB A ζ, 1, sim_z A ζ h⟩
theorem eta_eq (t : A.Tr) (ζ : d.Kˣ) (h : (ζ : d.K) * star (ζ : d.K) = 1) (c : (Ad d.K)ˣ)
    (hc : ∀ u, u ≠ s → u ≠ conjPlace d.K s → (c : Ad d.K) u = algebraMap d.K (Ew d.K u) ζ) (h1 : (c : Ad d.K) s = 1)
    (h2 : (c : Ad d.K) (conjPlace d.K s) = 1) :
    (t.eG (dZ A ζ h)).1.1.1 = GeneralLinearGroup.scalar (Fin 2) c := by
  have hS : S2 d (t.eG (dZ A ζ h)).1.1.1 1 := (t.G_ν _ 1).1 (sim_z A ζ h)
  have hθ : QuaternionJacquetLanglands.θ d.C (t.eG (dZ A ζ h)).1.1.1 = (t.eG (dZ A ζ h)).1.1.1 := by
    have := hS
    rw [S2, map_one, map_one, mul_one] at this
    exact this
  have hs : SimpleTraceFormula.cp s (t.eG (dZ A ζ h)).1.1.1 = 1 := (t.eG (dZ A ζ h)).1.2
  have hs' := th_c hs hθ
  refine eq_of_components_eq fun u => Units.ext ?_
  rw [val_component_scalar]
  by_cases e1 : u = s
  · subst e1; rw [hs, h1]; simp
  by_cases e2 : u = conjPlace d.K s
  · subst e2; rw [hs', h2]; simp
  rw [hc u e1 e2]
  have := t.G_u (dZ A ζ h) u e1 e2
  refine this.trans ?_
  change A.ψ u e1 e2 (DefiniteUnitaryGroup.pr A.B u (zB A ζ).val) = _
  rw [component_zB_eq_algebraMap, AlgEquiv.commutes]
  rfl
end HilbertGaloisRepresentation.PairConjugacyRelation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder Topology
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.PairConjugacyRelation
variable {d : CMQuaternionData} {s : Pl d.K} (A : InvolutiveAlgebraData d s)
theorem sc_cont (R : Type) [CommRing R] [TopologicalSpace R] :
    Continuous (GeneralLinearGroup.scalar (Fin 2) : Rˣ → GL (Fin 2) R) := by
  refine Continuous.units_map _ ?_
  refine continuous_matrix fun i j => ?_
  rcases eq_or_ne i j with rfl | hij
  · simpa [Matrix.scalar_apply] using continuous_id'
  · simpa [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij] using continuous_const
theorem continuous_scD : Continuous (scD s (LocalAlgebraAt A.B s)) := by
  refine Continuous.units_map _ ?_
  have : ContinuousSMul (Ew d.K s) (LocalAlgebraAt A.B s) := ModuleTopology.continuousSMul _ _
  have h : Continuous fun r : Ew d.K s => r • (1 : LocalAlgebraAt A.B s) :=
    continuous_smul.comp (Continuous.prodMk continuous_id continuous_const)
  convert h using 2
  exact Algebra.algebraMap_eq_smul_one _
theorem continuous_scG : Continuous (scG s) := sc_cont _
def evU (s : Pl d.K) : (Ad d.K)ˣ →* (Ew d.K s)ˣ := Units.map (DefiniteUnitaryGroup.ev s).toRingHom.toMonoidHom
theorem continuous_evU₂ : Continuous (evU s) := by
  refine Continuous.units_map _ ?_
  exact RestrictedProduct.continuous_eval s
theorem prF_zB_eq_scD (ζ : d.Kˣ) : UnitaryTraceComparison.prF s (zB A ζ) =
    scD s (LocalAlgebraAt A.B s) (Units.map (algebraMap d.K (Ew d.K s)).toMonoidHom ζ) :=
  Units.ext (component_zB_eq_algebraMap A s ζ)
theorem p2_s (g : G2 d) (ζ : d.Kˣ) (h : g.1 = rationalScalarGL d ζ) :
    p2 d s g = scG s (Units.map (algebraMap d.K (Ew d.K s)).toMonoidHom ζ) := by
  refine Units.ext ?_
  change (SimpleTraceFormula.cp s g.1).val = _
  rw [h]
  exact val_component_scalar s _
theorem _root_.HilbertGaloisRepresentation.centralExistence_holds : ZEx := by
  intro d s A t KH J K' hsE hk oKH oJ oK
  have hs : conjPlace d.K s ≠ s := fun e => by
    obtain ⟨x, hx, -, hn⟩ := hsE
    exact hn (by rw [e]; exact hx)
  obtain ⟨ζ₀, hz, hv, hu⟩ := ex_z d.C s hs
  set u₀ : (Ew d.K s)ˣ := Units.map (algebraMap d.K (Ew d.K s)).toMonoidHom ζ₀ with hu₀
  obtain ⟨h₀, hh₀, ε₀, hε, he⟩ := loc_dec s u₀ hv
  obtain ⟨c₁, hc₁⟩ := AutomorphyLiftingStatement.exists_unit (E := d.K) (fun u => if u = s ∨ u = conjPlace d.K s then 1 else
    algebraMap d.K (Ew d.K u) ζ₀) (fun u => by
      split_ifs
      · exact one_ne_zero
      · exact (_root_.map_ne_zero _).2 ζ₀.ne_zero)
    (Filter.Eventually.of_forall fun u => by
      split_ifs with h
      · exact map_one _
      · exact hu u (fun e => h (.inl e)) (fun e => h (.inr e)))
  obtain ⟨c₂, hc₂⟩ := AutomorphyLiftingStatement.exists_unit (E := d.K) (fun u => if h : u = s then h ▸ (ε₀ : Ew d.K s) else 1)
    (fun u => by
      split_ifs with h
      · subst h; exact ε₀.ne_zero
      · exact one_ne_zero)
    (Filter.Eventually.of_forall fun u => by
      split_ifs with h
      · subst h; exact hε
      · exact map_one _)
  have v₁ : ∀ v, Valued.v ((c₁ : Ad d.K) v) = 1 := fun u => by
    rw [hc₁]
    split_ifs with h
    · exact map_one _
    · exact hu u (fun e => h (.inl e)) (fun e => h (.inr e))
  have v₂ : ∀ v, Valued.v ((c₂ : Ad d.K) v) = 1 := fun u => by
    rw [hc₂]
    split_ifs with h
    · subst h; exact hε
    · exact map_one _
  obtain ⟨T₁, oT₁, e₁⟩ := isOpen_induced_iff.1 oKH
  obtain ⟨T₂, oT₂, e₂⟩ := isOpen_induced_iff.1 oT₁
  have mem : ∀ η : H2 d s, η ∈ KH ↔ η.1.1 ∈ T₂ := fun η => by
    change η ∈ (KH : Set (H2 d s)) ↔ _
    rw [← e₁, ← e₂]
    rfl
  have n₁ : (GeneralLinearGroup.scalar (Fin 2) : (Ad d.K)ˣ → GL (Fin 2) (Ad d.K)) ⁻¹' T₂ ∈ 𝓝 (1 : (Ad d.K)ˣ) :=
    (oT₂.preimage (sc_cont _)).mem_nhds (by
      have := (mem 1).1 KH.one_mem
      simpa using this)
  have n₂ : {x : (Ad d.K)ˣ | scD s (LocalAlgebraAt A.B s) (evU s x) ∈ J ∧ scG s (evU s x) ∈ K'} ∈ 𝓝 (1 : (Ad d.K)ˣ) :=
    ((oJ.preimage ((continuous_scD A).comp continuous_evU₂)).inter (oK.preimage ((continuous_scG).comp continuous_evU₂))).mem_nhds (by
      simp [J.one_mem, K'.one_mem])
  obtain ⟨M₁, hM₁, s₁⟩ := UnitarySimilitudeShimura.Ex.nb1 n₁
  obtain ⟨M₂, hM₂, s₂⟩ := UnitarySimilitudeShimura.Ex.nb1 n₂
  obtain ⟨m₁, hm₁, w₁⟩ := exists_pow_mem_WM c₁ v₁ hM₁
  obtain ⟨m₂, hm₂, w₂⟩ := exists_pow_mem_WM c₂ v₂ hM₂
  set m := m₁ * m₂ with hm
  have hm0 : 0 < m := Nat.mul_pos hm₁ hm₂
  have x₁ : c₁ ^ m ∈ UnitarySimilitudeShimura.Ex.WM d.K M₁ := by rw [hm, pow_mul]; exact pow_mem w₁ _
  have x₂ : c₂ ^ m ∈ UnitarySimilitudeShimura.Ex.WM d.K M₂ := by rw [hm, mul_comm, pow_mul]; exact pow_mem w₂ _
  have hg₀ : rationalScalarGL d ζ₀ ∈ G2 d := (hk.mem _).2 ⟨1, by
    rw [S2, map_one, map_one, mul_one, th_z ζ₀ hz]⟩
  let δ₀ := dZ A ζ₀ hz
  let g₀ : G2 d := ⟨rationalScalarGL d ζ₀, hg₀⟩
  have hδ : (δ₀ ^ m).1 = zB A (ζ₀ ^ m) := by rw [map_pow]; rfl
  have hg : (g₀ ^ m).1 = rationalScalarGL d (ζ₀ ^ m) := by rw [map_pow]; rfl
  have hev : evU s c₂ = ε₀ := Units.ext (by
    change (c₂ : Ad d.K) s = _
    rw [hc₂]; simp)
  have hdec : u₀ ^ m = SymplecticTransfer.unif s ^ (h₀ * m) * evU s (c₂ ^ m) := by
    rw [map_pow, hev, he, mul_pow, ← pow_mul]
  refine ⟨ζ₀ ^ m, t.eG (δ₀ ^ m), t.eΓ (g₀ ^ m), u₀ ^ m, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, _, (s₂ x₂).1, _, (s₂ x₂).2,
    h₀ * m, ?_, ?_⟩
  · rw [Units.val_pow_eq_pow_val, star_pow, ← mul_pow, hz, one_pow]
  · rw [MulEquiv.symm_apply_apply, hδ]; rfl
  · rw [MulEquiv.symm_apply_apply, hg]; rfl
  · rw [map_pow, Prod.pow_fst, mem]
    have := eta_eq A t ζ₀ hz c₁ (fun u a b => by rw [hc₁, if_neg (by tauto)]) (by rw [hc₁]; simp) (by rw [hc₁]; simp)
    have h3 := s₁ x₁
    rw [Set.mem_preimage, map_pow, ← this] at h3
    exact h3
  · refine Valued.toNormedField.norm_lt_one_iff.2 ?_
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_one₀ zero_le hv hm0.ne'
  · rw [t.G_s, hδ, prF_zB_eq_scD, map_pow]
  · rw [t.Γ_s, p2_s _ _ hg, map_pow]
  · rw [hdec, map_mul, map_pow]
  · rw [hdec, map_mul, map_pow]
end HilbertGaloisRepresentation.PairConjugacyRelation
end
end
section
open scoped NumberField Matrix ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.TwoByTwoMatrixLemmas
section mat
variable {R : Type} [Field R] {M : Matrix (Fin 2) (Fin 2) R}

lemma trace_sq_sub_four_mul_det_fin_two (M : Matrix (Fin 2) (Fin 2) R) :
    M.trace ^ 2 - 4 * M.det = (M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0) := by
  rw [trace_fin_two, det_fin_two]; ring

lemma comm2 (hd : M.trace ^ 2 - 4 * M.det ≠ 0) {τ : Matrix (Fin 2) (Fin 2) R} (h : Commute τ M) :
    ∃ α β : R, τ = scalar (Fin 2) α + β • M := by
  rw [trace_sq_sub_four_mul_det_fin_two] at hd
  have e := fun i j => congrFun (congrFun h.eq i) j
  simp only [mul_apply, Fin.sum_univ_two] at e
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  set β := ((M 0 0 - M 1 1) * (τ 0 0 - τ 1 1) + 2 * (M 0 1 * τ 1 0) + 2 * (M 1 0 * τ 0 1)) /
    ((M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0)) with hβ
  have key : β * ((M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0)) =
      (M 0 0 - M 1 1) * (τ 0 0 - τ 1 1) + 2 * (M 0 1 * τ 1 0) + 2 * (M 1 0 * τ 0 1) := div_mul_cancel₀ _ hd
  refine ⟨τ 1 1 - β * M 1 1, β, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> apply mul_right_cancel₀ hd
  · linear_combination 2 * M 1 0 * e01 - 2 * M 0 1 * e10 - (M 0 0 - M 1 1) * key
  · linear_combination (-(M 0 0 - M 1 1)) * e01 + 2 * M 0 1 * e00 - M 0 1 * key
  · linear_combination (M 0 0 - M 1 1) * e10 - 2 * M 1 0 * e00 - M 1 0 * key

lemma indep2 (hd : M.trace ^ 2 - 4 * M.det ≠ 0) {u v : R} (h : scalar (Fin 2) u + v • M = 0) :
    u = 0 ∧ v = 0 := by
  rw [trace_sq_sub_four_mul_det_fin_two] at hd
  have e := fun i j => congrFun (congrFun h i) j
  have e00 : u + v * M 0 0 = 0 := by simpa using e 0 0
  have e11 : u + v * M 1 1 = 0 := by simpa using e 1 1
  have e01 : v * M 0 1 = 0 := by simpa using e 0 1
  have e10 : v * M 1 0 = 0 := by simpa using e 1 0
  have hv : v = 0 := by
    by_contra hv
    refine hd ?_
    rw [(mul_eq_zero.1 e01).resolve_left hv, (mul_eq_zero.1 e10).resolve_left hv,
      show M 0 0 = M 1 1 from mul_left_cancel₀ hv (by linear_combination e00 - e11)]
    ring
  exact ⟨by simpa [hv] using e00, hv⟩

lemma det_lin (α β : R) : (scalar (Fin 2) α + β • M).det = α ^ 2 + α * β * M.trace + β ^ 2 * M.det := by
  simp [det_fin_two, trace_fin_two]; ring
end mat

theorem tor_mat {d : CMQuaternionData} {w : Pl d.K} (hw : conjPlace d.K w = w) (T : FiniteAdelicGL2 d.K) (z : (Ad d.K)ˣ)
    (h : SimpleTraceFormula.cp w (QuaternionJacquetLanglands.θ d.C T * GeneralLinearGroup.scalar _ z) = SimpleTraceFormula.cp w T) :
    IsUnit ((SimpleTraceFormula.cp w T).val.map (cw d.C hw)).det ∧
    (z : Ad d.K) w • ((SimpleTraceFormula.cp w T).val.map (cw d.C hw)) = ((SimpleTraceFormula.cp w T).val.map (cw d.C hw)).det • (SimpleTraceFormula.cp w T).val := by
  have h2 := congrArg Units.val h
  simp [QuaternionJacquetLanglands.θ, SimpleTraceFormula.cp] at h2
  have hY : (T : Matrix (Fin 2) (Fin 2) (Ad d.K)).map (AutomorphicRepresentationsGL.ev w ∘ d.C.c) = ((SimpleTraceFormula.cp w T).val.map (cw d.C hw)) :=
    Matrix.ext fun i j => c_apply d.C hw _
  have hD : AutomorphicRepresentationsGL.ev w ((T : Matrix (Fin 2) (Fin 2) (Ad d.K)).map d.C.c).det =
      ((SimpleTraceFormula.cp w T).val.map (cw d.C hw)).det := by
    rw [RingHom.map_det, ← hY]; rfl
  have hu : IsUnit ((SimpleTraceFormula.cp w T).val.map (cw d.C hw)).det := by
    rw [← hD]
    refine IsUnit.map _ ?_
    rw [show ((T : Matrix (Fin 2) (Fin 2) (Ad d.K)).map d.C.c) = d.C.c.toRingHom.mapMatrix T from rfl,
      ← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 T.isUnit).map _
  refine ⟨hu, ?_⟩
  rw [hD, hY] at h2
  set Y := (SimpleTraceFormula.cp w T).val.map (cw d.C hw)
  set D := Y.det
  have e : diagonal (fun _ : Fin 2 => D) * (diagonal fun _ : Fin 2 => D)⁻¹ = 1 :=
    mul_nonsing_inv _ (by simpa using hu.pow 2)
  rw [smul_eq_mul_diagonal, smul_eq_diagonal_mul, show (SimpleTraceFormula.cp w T).val =
    (T : Matrix (Fin 2) (Fin 2) (Ad d.K)).map (AutomorphicRepresentationsGL.ev w) from rfl, ← h2, ← mul_assoc, ← mul_assoc, e, one_mul]
  rfl

theorem loc {d : CMQuaternionData} {s : Pl d.K} {X t n} {T : FiniteAdelicGL2 d.K} {z : (Ad d.K)ˣ} (hs : SplitE d.E₀ s) (hX : HasTraceDetAway d s X t n)
    (hd : t ^ 2 - 4 * n ≠ 0) (hT : Tor d s X T z) {w : Pl d.K} (hw : conjPlace d.K w = w) :
    ∃ p, fm (cw d.C hw) (algebraMap d.F d.K t) (algebraMap d.F d.K n) p = (z : Ad d.K) w ∧
      fc (cw d.C hw) p = 0 := by
  have hs' : conjPlace d.K s ≠ s := by
    obtain ⟨x, hx, -, hx'⟩ := hs
    intro e; rw [e] at hx'; exact hx' hx
  have h1 : w ≠ s := by rintro rfl; exact hs' hw
  have h2 : w ≠ conjPlace d.K s := by rintro rfl; exact hs' (by rw [cPl_cPl] at hw; exact hw.symm)
  obtain ⟨hc, hm⟩ := hT w h1 h2
  obtain ⟨htr, hdt⟩ := hX w h1 h2
  set M := cF d w X
  have hdisc : M.trace ^ 2 - 4 * M.det ≠ 0 := by
    rw [htr, hdt]; simpa [map_sub, map_pow, map_mul, map_ofNat] using (map_ne_zero (fu d w)).2 hd
  obtain ⟨α, β, hτ⟩ := comm2 hdisc hc
  have hM : ∀ i j, cw d.C hw (M i j) = M i j := fun i j =>
    (c_apply d.C hw _).symm.trans (congrArg (· w) (Cg.adelic_conj_adeleMap d.C _))
  obtain ⟨hu, E⟩ := tor_mat hw T z hm
  rw [hτ] at E hu
  have hY : (scalar (Fin 2) α + β • M).map (cw d.C hw) = scalar (Fin 2) (cw d.C hw α) + cw d.C hw β • M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hM]
  rw [hY, det_lin, htr, hdt] at E hu
  set u := (z : Ad d.K) w
  set D := cw d.C hw α ^ 2 + cw d.C hw α * cw d.C hw β * fu d w t + cw d.C hw β ^ 2 * fu d w n with hDd
  have E' : scalar (Fin 2) (u * cw d.C hw α - D * α) + (u * cw d.C hw β - D * β) • M = 0 := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun E i) j
    fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (zero_ne_one (α := Fin 2)),
      Matrix.diagonal_apply_ne _ (one_ne_zero (α := Fin 2)), Fin.zero_eta, Fin.mk_one] at this ⊢ <;>
    linear_combination this
  obtain ⟨e1, e2⟩ := indep2 hdisc E'
  have u0 : u ≠ 0 := (z.isUnit.map (AutomorphicRepresentationsGL.ev w)).ne_zero
  refine ⟨(α, β), mul_left_cancel₀ hu.ne_zero ?_, mul_left_cancel₀ u0 ?_⟩
  · simp only [fm]
    rw [show algebraMap d.K (Ew d.K w) (algebraMap d.F d.K t) = fu d w t from rfl,
      show algebraMap d.K (Ew d.K w) (algebraMap d.F d.K n) = fu d w n from rfl]
    linear_combination (-(cw d.C hw α + fu d w t * cw d.C hw β)) * e1 - fu d w n * cw d.C hw β * e2 - u * hDd
  · simp only [fc]
    linear_combination β * e1 - α * e2
end HilbertGaloisRepresentation.TwoByTwoMatrixLemmas
namespace HilbertGaloisRepresentation
theorem nrm2 : TorusHassePrinciple := by
  intro d s X t n a ν T hs hX hneg hd hpos hT
  obtain ⟨q, q0, hq⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.exists_rat_valuation_eq_rationalFiniteAdeles_unit ν
  have hd0 : t ^ 2 - 4 * n ≠ 0 := fun h => hd (by rw [h, map_zero]; exact ⟨0, by simp⟩)
  have hdK : ¬ IsSquare ((algebraMap d.F d.K t) ^ 2 - 4 * algebraMap d.F d.K n) := fun ⟨r, hr⟩ =>
    hd ⟨algebraMap d.K _ r, by
      rw [← map_mul, ← hr]; simp [fu, map_sub, map_pow, map_mul, map_ofNat]⟩
  have sa := Cg.star_algebraMap_base (L := d.K) (a : d.F)
  have hc : ((|q| : ℚ) : d.K) ≠ 0 := by exact_mod_cast abs_ne_zero.2 q0
  have hp : ∀ φ : d.K →+* ℂ, 0 < φ (((|q| : ℚ) : d.K) * algebraMap d.F d.K a) := fun φ => by
    have him : (φ (algebraMap d.F d.K a)).im = 0 := by
      have : φ (star (algebraMap d.F d.K a)) = _ := IsCMField.complexEmbedding_complexConj d.K φ _
      rw [sa] at this
      exact Complex.conj_eq_iff_im.1 this.symm
    have hre : 0 < (φ (algebraMap d.F d.K a)).re := hpos φ
    rw [map_mul, map_ratCast, Complex.lt_def]
    simp [him]
    exact mul_pos (abs_pos.2 (by exact_mod_cast q0)) hre
  have hl : ∀ w : Pl d.K, conjPlace d.K w = w → ∃ (cw : Ew d.K w →+* Ew d.K w) (p : Ew d.K w × Ew d.K w),
      (∀ x, Valued.v (cw x) = Valued.v x) ∧
      (∀ b : d.K, cw (algebraMap d.K _ b) = algebraMap d.K _ (star b)) ∧
      Valued.v (TwoByTwoMatrixLemmas.fm cw (algebraMap d.F d.K t) (algebraMap d.F d.K n) p) =
        w.valuation d.K (((|q| : ℚ) : d.K) * algebraMap d.F d.K a) ∧ TwoByTwoMatrixLemmas.fc cw p = 0 := fun w hw => by
    obtain ⟨p, e1, e2⟩ := TwoByTwoMatrixLemmas.loc hs hX hd0 hT hw
    refine ⟨cw d.C hw, p, valuation_localConj _ _, cw_algebraMap_eq_algebraMap_star _ _, ?_, e2⟩
    rw [e1]
    change Valued.v (algebraMap d.K (Ew d.K w) (algebraMap d.F d.K a) * (((ν : RationalFiniteAdeles d.K) : Ad d.K) w)) = _
    have e : w.valuation d.K ((|q| : ℚ) : d.K) = w.valuation d.K (q : d.K) := by
      rcases abs_choice q with h | h <;> rw [h]
      rw [Rat.cast_neg, Valuation.map_neg]
    have e' : Valued.v (q : Ew d.K w) = w.valuation d.K (q : d.K) := by
      rw [← v_alg]; exact congrArg _ (map_ratCast (algebraMap d.K (Ew d.K w)) q).symm
    rw [map_mul, hq w, v_alg, map_mul, e, e', mul_comm]
  obtain ⟨α, β, h1, h2⟩ := TwoByTwoMatrixLemmas.hasse2 (K := d.K) d.unr (Cg.star_algebraMap_base t) (Cg.star_algebraMap_base n) hdK
    (a := ((|q| : ℚ) : d.K) * algebraMap d.F d.K a) (by rw [star_mul', star_ratCast, sa])
    (mul_ne_zero hc ((map_ne_zero _).2 a.ne_zero)) hp hl
  exact ⟨α, β, |q|, abs_pos.2 q0, h1, h2⟩
end HilbertGaloisRepresentation
end
end
