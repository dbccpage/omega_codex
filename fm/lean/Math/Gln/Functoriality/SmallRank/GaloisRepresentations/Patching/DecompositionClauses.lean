import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.HeckeOperatorTransport
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdeleInclusion
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.BallsAndConductor
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CommonEigenfunctional
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.PrimeNumberTheorems
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.EulerProductComparison
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystemExistence
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.PoleOrder
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.WeightsAndPlaces
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.UnramifiedEulerFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DensityOfFrobenii
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.GaloisFromLocalComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.SymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.NumberFieldTransport
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.RankTwoProducts
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.GL3Pieri
import Gln.Functoriality.SmallRank.Statements.Ramanujan.SymmetricExteriorSquareAsai
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.ExactLifts
import Gln.Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.SignOfPole
section
open scoped Matrix Classical NumberField
open NumberField
open QuaternionJacquetLanglands (Quat U2 IntegralUnitaryLevel pw productLevelSubgroup bc)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP reE ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryAdelicDecomposition
variable {K L : CharactersWithLocalConditions.Fld} [NumberField K] [IsTotallyReal K] [NumberField L] [IsCMField L] [Algebra K L]
theorem exists_real_place_embedding_eq (φ : K →+* ℝ) : ∃ w : RP K, reE w = φ := by
  have h : ComplexEmbedding.IsReal (Complex.ofRealHom.comp φ) := by ext x; simp
  refine ⟨⟨InfinitePlace.mk _, InfinitePlace.isReal_mk_iff.2 h⟩, ?_⟩
  ext x
  apply Complex.ofReal_injective
  rw [reE, InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal h]; rfl
instance nontrivialFiniteAdeles {F : Type} [Field F] [NumberField F] : Nontrivial (FiniteAdeles₄ F) := by
  obtain ⟨v⟩ : Nonempty (AdelicSymplecticBasics.Pl F) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩⟩
  exact (ev v).domain_nontrivial
theorem mem_productLevelSubgroup_iff_and {F : Type} [Field F] [NumberField F] {J : ∀ v : AdelicSymplecticBasics.Pl F, Subgroup (AutomorphicComparison.GLv (Fin 2) v)} {g : QuaternionJacquetLanglands.FiniteAdelicGL2 F} :
    g ∈ productLevelSubgroup J ↔ ∀ v, SimpleTraceFormula.cp v g ∈ J v ∧ SimpleTraceFormula.cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := by
  simp [productLevelSubgroup, Subgroup.mem_iInf, Subgroup.mem_inf]
theorem pos_of (hA : QuaternionJacquetLanglands.Alg) (hE : QuaternionJacquetLanglands.CMExtensionsEmbedInQuaternion) (Q : Quat K) (a : K) : (a ≠ 0 ∧ ∀ φ : K →+* ℝ, 0 < φ a) ↔
    ∃ d : Q.Dˣ, (Q.u d).val.det = algebraMap K (FiniteAdeles₄ K) a := by
  obtain ⟨-, hd, -, hal, -⟩ := hA K Q
  constructor
  · rintro ⟨ha, hp⟩
    obtain ⟨d, -, hn⟩ := hE K Q 0 a fun w => by
      have := hp (reE w); simp only [map_sub, map_pow, map_mul, map_zero, map_ofNat]; linarith
    have h0 : d ≠ 0 := by rintro rfl; apply ha; rw [← hn]; simpa using (hal 0).2
    exact ⟨Units.mk0 d h0, by rw [← hn]; exact (hd d).2.1⟩
  · rintro ⟨d, e⟩
    have ea : a = Q.reducedNorm₂ d := (algebraMap K (FiniteAdeles₄ K)).injective (e.symm.trans (hd d).2.1)
    refine ⟨fun h => ?_, fun φ => ?_⟩
    · have := (Matrix.GeneralLinearGroup.det (Q.u d)).isUnit
      rw [Matrix.GeneralLinearGroup.val_det_apply, e, h, map_zero] at this
      exact not_isUnit_zero this
    · obtain ⟨w, rfl⟩ := exists_real_place_embedding_eq φ
      rw [ea, ((hd d).2.2.2.2.1 w).1]
      exact lt_of_le_of_ne Quaternion.normSq_nonneg
        (Ne.symm (Quaternion.normSq_ne_zero.2 (Units.map (Q.φ w).toMonoidHom d).ne_zero))
variable (C : AutomorphyLiftingStatement.AdConj L) (halg : ∀ a : K, ((algebraMap K L a : L) : CharactersWithLocalConditions.Qb) = a)
  (fr : Module.finrank K L = 2) (unr : UnitarySimilitudeShimura.Unr L)
include halg fr unr
theorem int_of (hH : QuaternionJacquetLanglands.AdelicHilbert90) (Q : Quat K) : ∀ g ∈ IntegralUnitaryLevel C, ∃ d ∈ productLevelSubgroup fun v : TameTaylorWilesSystems.Pl K => SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ∃ z,
    g.1 = bc K L d * sc z ∧ ∀ w : TameTaylorWilesSystems.Pl L, Valued.v (z.val w) = 1 := by
  intro g hg
  obtain ⟨-, -, -, -, -, -, -, hall, -⟩ := hH K L C Q halg fr
  obtain ⟨d, z, e, hi⟩ := hall g
  have hk : ∀ w, pw C w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := fun w => (mem_productLevelSubgroup_iff_and.1 (Subgroup.mem_subgroupOf.1 hg) w).1
  have hv := fun v => hi v fun w _ => ⟨hk w, unr w⟩
  refine ⟨d, mem_productLevelSubgroup_iff_and.2 fun v => ⟨(hv v).1, (hv v).1⟩, z, e, fun w => ?_⟩
  obtain ⟨v, hov⟩ := WeilDeligneTheory.A.exists_place_below₄ (algebraMap K L) w
  exact (hv v).2 w hov
theorem unit_of (hn : QuaternionJacquetLanglands.UNm) (Q : Quat K) : ∀ t : (FiniteAdeles₄ K)ˣ, (∀ v : TameTaylorWilesSystems.Pl K, Valued.v (t.val v) = 1) → ∃ z : (FiniteAdeles₄ L)ˣ,
    (∀ w : TameTaylorWilesSystems.Pl L, Valued.v (z.val w) = 1) ∧ UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L t.val = z.val * C.c z.val := fun t ht =>
  let ⟨z, hz, e⟩ := hn K L C Q halg fr unr t ht
  ⟨z, hz, congrArg Units.val e⟩
end UnitaryAdelicDecomposition
end RankTwoModularityLifting
end
end
section
open scoped Matrix Classical NumberField
open NumberField
noncomputable section
namespace RankTwoModularityLifting
theorem decOf (hn : QuaternionJacquetLanglands.UNm) : T.DecOf := fun hH hA hE hP hG K L _ _ _ _ hKL Q C => by
  obtain ⟨tr, fr, unr⟩ := UnitaryAdelicDecomposition.kl_facts hKL
  have := tr
  obtain ⟨-, -, hinj, hfix, -, -, -, hall, hrat, -⟩ := hH K L C Q hKL.alg fr
  obtain ⟨-, hd, -⟩ := hA K Q
  exact ⟨⟨hfix, hinj, fun g => let ⟨d, z, e, _⟩ := hall g; ⟨d, z, e⟩,
      UnitaryAdelicDecomposition.int_of C hKL.alg fr unr hH Q, UnitaryAdelicDecomposition.unit_of C hKL.alg fr unr hn Q, hrat,
      UnitaryAdelicDecomposition.pos_of hA hE Q, fun d => ⟨Q.reducedNorm₂ d, (hd d).2.1⟩⟩,
    ⟨fun f hf h0 => let ⟨σ, p, hσ, hp, _, hpf⟩ := hP K Q f hf h0; ⟨σ, hσ, p, hpf, hp⟩,
      fun σ v ρ hσ hl => ((hG K Q σ hσ).2.1 v ρ hl).1,
      fun σ ρ J hσ hl hJ hf => ((hG K Q σ hσ).2.2 J ρ hJ hl).2 hf⟩⟩
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
namespace LevelSphericalPrincipalSeries
theorem mem_lev {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
    (D : Fac F L T a Γ U) {Q : Finset (TameTaylorWilesSystems.Pl L)} {b : TameTaylorWilesSystems.Pl L → Fin a → ℕ} {g : Γ} :
    g ∈ D.lev Q b ↔ g ∈ U ∧ ∀ w ∈ Q, D.p w g ∈ Par w (b w) := by
  simp [Fac.lev, Subgroup.mem_inf, Subgroup.mem_iInf]

section forms
variable {Γ : Type} [Group Γ] {θ : Γ →* ℂˣ} {f : Γ → ℂ}

theorem eq_c (hf : f ∈ Submodule.span ℂ {fun g => ((θ g : ℂˣ) : ℂ)}) : ∃ c : ℂ, f = fun g => c * (θ g : ℂ) := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
  exact ⟨c, rfl⟩

theorem th_eq (hf : f ∈ Submodule.span ℂ {fun g => ((θ g : ℂˣ) : ℂ)}) (h0 : f ≠ 0) {u : Γ} {m : ℂ}
    (h : ∀ x, f (x * u) = m * f x) : (θ u : ℂ) = m := by
  obtain ⟨c, rfl⟩ := eq_c hf
  have hc : c ≠ 0 := fun e => h0 (by funext g; simp [e])
  have := h 1
  simp only [one_mul, map_one, Units.val_one, mul_one] at this
  exact mul_left_cancel₀ hc (this.trans (mul_comm _ _))

theorem tr_eq {a : ℕ} {L : Fld} [NumberField L] {U : Subgroup Γ} (D : Fac (PolarisedDeformation.kp L) L ∅ a Γ U) (w : TameTaylorWilesSystems.Pl L)
    (hf : f ∈ Submodule.span ℂ {fun g => ((θ g : ℂˣ) : ℂ)}) (h : Gv w a) :
    tr D w h f = (θ (D.i w h) : ℂ) • f := by
  obtain ⟨c, rfl⟩ := eq_c hf
  funext x
  show c * (θ (x * D.i w h) : ℂ) = (θ (D.i w h) : ℂ) * (c * (θ x : ℂ))
  rw [map_mul, Units.val_mul]; ring
end forms

section hk
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem iso_eq {M : Type} [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ (Gv v a) M}
    {U : Subgroup (Gv v a)} {ψ : Gv v a → ℂ} {f : M} (hf : f ∈ Iso ρ U ψ) {u : Gv v a} (hu : u ∈ U) :
    ρ u f = ψ u • f := by
  have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hf u) hu
  simpa [sub_eq_zero] using this

theorem hecke_eig₂ {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (Gv v a) M)
    {U V : Subgroup (Gv v a)} {ψ : Gv v a → ℂ} {g : Gv v a} (e : Gv v a →* ℂˣ) {f : M}
    (hρ : ∀ h, ρ h f = (e h : ℂ) • f) (hψ : ∀ u ∈ U, ψ u = e u) (hF : Finite (U ⧸ cap U V g)) :
    hkR ρ U V ψ g f = ((Nat.card (U ⧸ cap U V g) : ℂ) * e g) • f := by
  have := Fintype.ofFinite (U ⧸ cap U V g)
  have key : ∀ c : U ⧸ cap U V g, (ψ ((c.out : U)⁻¹).val • ρ ((c.out : U) * g)) f = (e g : ℂ) • f := by
    intro c
    rw [LinearMap.smul_apply, hρ, hψ _ ((c.out : U)⁻¹).2, smul_smul, ← Units.val_mul, ← map_mul]
    simp
  rw [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_congr rfl fun c _ => key c, Finset.sum_const,
    Finset.card_univ, Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

theorem card_quotient_cap_eq_one_of_central {G : Type} [Group G] (U : Subgroup G) {g : G} (hg : ∀ h, g * h = h * g) :
    Nat.card (U ⧸ cap U U g) = 1 := by
  have : cap U U g = ⊤ := eq_top_iff.2 fun x _ => by
    rw [cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨x, x.2, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; rw [hg, mul_inv_cancel_right]⟩
  rw [this]; exact Subgroup.index_top

theorem diagonalPowerOnSet_commute_of_empty_or_univ (ϖ : (Fv v)ˣ) {S : Finset (Fin a)} (hS : S = ∅ ∨ S = Finset.univ) (h : Gv v a) :
    diagonalPowerOnSet ϖ S * h = h * diagonalPowerOnSet ϖ S := by
  refine Units.ext ?_
  ext i j
  rcases hS with rfl | rfl <;> simp [diagonalPowerOnSet, uniformiserDiagonal₂, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem det_diagonal_units_fin_two (d : Fin 2 → (Fv v)ˣ) : Matrix.GeneralLinearGroup.det (ParahoricBlocks.dgU d) = d 0 * d 1 :=
  Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, ParahoricBlocks.localDiagonal_val, Matrix.det_diagonal, Fin.prod_univ_two])

theorem det_d0 (ϖ : (Fv v)ˣ) : Matrix.GeneralLinearGroup.det (diagonalPowerOnSet ϖ (firstS 2 0)) = 1 :=
  Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, diagonalPowerOnSet, uniformiserDiagonal₂, Matrix.det_diagonal, Fin.prod_univ_two, firstS])
theorem det_d1 (ϖ : (Fv v)ˣ) : Matrix.GeneralLinearGroup.det (diagonalPowerOnSet ϖ (firstS 2 1)) = ϖ :=
  Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, diagonalPowerOnSet, uniformiserDiagonal₂, Matrix.det_diagonal, Fin.prod_univ_two, firstS])
theorem det_d2 (ϖ : (Fv v)ˣ) : Matrix.GeneralLinearGroup.det (diagonalPowerOnSet ϖ (firstS 2 2)) = ϖ ^ 2 :=
  Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, diagonalPowerOnSet, uniformiserDiagonal₂, Matrix.det_diagonal, Fin.prod_univ_two, firstS, sq])
theorem det_diagonalPowerOnSet_univ (ϖ : (Fv v)ˣ) : Matrix.GeneralLinearGroup.det (diagonalPowerOnSet ϖ (Finset.univ : Finset (Fin 2))) = ϖ ^ 2 :=
  Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, diagonalPowerOnSet, uniformiserDiagonal₂, Matrix.det_diagonal, Fin.prod_univ_two, sq])
end hk

section eps
variable {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb}

theorem q_ne (w : TameTaylorWilesSystems.Pl L) : ((Ideal.absNorm w.asIdeal : ℕ) : Ql l) ≠ 0 :=
  Nat.cast_ne_zero.2 (fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem eps_unif (h : Ov w P) (hl : (l : Zb) ∉ P) {g : G} {ϖ : (Fv w)ˣ} (hr : rc w P g = ϖ) (hϖ : Unif ϖ) :
    eps l g = ((Ideal.absNorm w.asIdeal : ℕ) : Ql l)⁻¹ := by
  have hW := ParahoricReciprocityLemmas.mem_of_ne h (g := g) (by rw [hr]; exact ϖ.ne_zero)
  have h1 := ParahoricReciprocityLemmas.val_rc h hW
  rw [hr, hϖ] at h1
  have h2 : WeilDeligneTheory.deg L P g = -1 := (WithZero.exp_injective h1).symm
  have h3 := AutomorphicRepresentationsGL.La.eps_W (l := l) (ParahoricReciprocityLemmas.pt h) hl hW
  rw [h3]
  show ((GaloisComparison.qq L P : ℕ) : Ql l) ^ WeilDeligneTheory.deg L P g = _
  rw [h2, ClassFieldsTheory.R.residueCard_eq_absNorm₄ h.2, zpow_neg_one]

theorem uinv (u : (Ol l)ˣ) : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l)⁻¹ :=
  eq_inv_of_mul_eq_one_left (congrArg (fun x : Ol l => (x : Ql l)) u.inv_mul)
end eps
end LevelSphericalPrincipalSeries
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
namespace LevelSphericalPrincipalSeries
variable {l : ℕ} [Fact l.Prime] (ϑ : G → (Ol l)ˣ)

def RR : Rep 2 (Ol l) := TensorProductLifting.dg ![fun g => ϑ g * (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g)⁻¹, ϑ]

theorem gen_R (g : G) : (gen (RR ϑ) g).val =
    Matrix.diagonal ![((ϑ g : Ol l) : Ql l) * (eps l g)⁻¹, ((ϑ g : Ol l) : Ql l)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RR, gen, TensorProductLifting.dg, uinv, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]

theorem tr_R (g : G) : (gen (RR ϑ) g).val.trace =
    ((ϑ g : Ol l) : Ql l) * (eps l g)⁻¹ + ((ϑ g : Ol l) : Ql l) := by
  rw [gen_R, Matrix.trace_diagonal, Fin.sum_univ_two]; rfl

theorem det_R (g : G) : (gen (RR ϑ) g).val.det =
    ((ϑ g : Ol l) : Ql l) * (eps l g)⁻¹ * ((ϑ g : Ol l) : Ql l) := by
  rw [gen_R, Matrix.det_diagonal, Fin.prod_univ_two]; rfl

variable {ϑ} in
theorem R_one {g : G} (h1 : ϑ g = 1) (h2 : eps l g = 1) : RR ϑ g = 1 := by
  have e : WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g = 1 := Units.ext (Subtype.ext (by rw [WeilDeligneTheory.A.coe_integralCyclotomicCharacter, h2]; rfl))
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RR, TensorProductLifting.dg, h1, e]

variable {ϑ} in
theorem rep_R {H : Subgroup G} (h : IsRep H (PolarisedDeformation.c1 ϑ)) : IsRep H (RR ϑ) :=
  TensorProductLifting.isRep_diagonalCharacters_iff.2 (Fin.forall_fin_two.2 ⟨WeilDeligneTheory.A.isWeilCharacter_mul (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 h) (WeilDeligneTheory.A.isWeilCharacter_inv WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter), WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 h⟩)

theorem eps_inv (g : G) : eps l g⁻¹ = (eps l g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← B.eps_mul, inv_mul_cancel]; exact GaloisComparison.eps_one l)

theorem eps_conj (s g : G) : eps l (s * g * s⁻¹) = eps l g := by
  rw [B.eps_mul, B.eps_mul, eps_inv, mul_comm (eps l s), mul_assoc, mul_inv_cancel₀ (eps_ne s), mul_one]

variable {ϑ} in
theorem pol_R {F L : Fld} (h : IsRep (Gal L) (PolarisedDeformation.c1 ϑ))
    (hp : ∀ s ∈ Gal F, s ∉ Gal L → ∀ g ∈ Gal L, ϑ (s * g * s⁻¹) * ϑ g = 1) :
    PolarisedDeformation.Pol F L (eps l) (gen (RR ϑ)) := by
  intro s hs hsL g hg
  have hh := (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 h).1
  have h1 : ϑ 1 = 1 := by
    have := hh 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this; exact (mul_eq_left.1 this.symm)
  have h2 : ϑ g⁻¹ = (ϑ g)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← hh _ (inv_mem hg) _ hg, inv_mul_cancel, h1])
  have h3 : ϑ (s * g * s⁻¹) = (ϑ g)⁻¹ := eq_inv_of_mul_eq_one_left (hp s hs hsL g hg)
  have e0 : eps l g ≠ 0 := eps_ne g
  rw [tr_R, tr_R, eps_conj, eps_inv, h2, h3, inv_inv]
  simp only [Nat.add_one_sub_one, pow_one, show 2 - 1 = 1 from rfl]
  field_simp
  ring

theorem not_irr (H : Subgroup G) : ¬ Irr H (gen (RR ϑ)) := by
  intro h
  have := h (LinearMap.ker (LinearMap.proj (R := Ql l) (φ := fun _ : Fin 2 => Ql l) 0)) (fun g _ v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    simp only [LinearMap.proj_apply] at hv ⊢
    rw [gen_R, Matrix.mulVec_diagonal, hv, mul_zero])
  rcases this with e | e
  · have : (Pi.single 1 1 : Fin 2 → Ql l) ∈ LinearMap.ker (LinearMap.proj (R := Ql l) (φ := fun _ : Fin 2 => Ql l) 0) := by
      simp
    rw [e, Submodule.mem_bot] at this
    simpa using congrFun this 1
  · have : (Pi.single 0 1 : Fin 2 → Ql l) ∈ LinearMap.ker (LinearMap.proj (R := Ql l) (φ := fun _ : Fin 2 => Ql l) 0) := by
      rw [e]; trivial
    simp at this

section lo
variable {ϑ} {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} {ι : Ql l ≃+* ℂ} {c : (Fv w)ˣ →* ℂˣ}

theorem exists_unit_of_mem_inertia (hϑ : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ t : (Fv w)ˣ, rc w P g = t → ι (ϑ g : Ol l) = c t) (h : Ov w P) {g : G}
    (hg : g ∈ Ine P ⊓ Gal L) : ∃ t : (Fv w)ˣ, (t : Fv w) = rc w P g ∧ Valued.v (t : Fv w) = 1 ∧
      ι (ϑ g : Ol l) = c t := by
  have h1 := (T.rc L w P h).1 g hg
  have n0 : rc w P g ≠ 0 := fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
  exact ⟨Units.mk0 _ n0, rfl, h1, hϑ g ((WeilDeligneTheory.weil.le (ParahoricReciprocityLemmas.pt h)).2 ((WeilDeligneTheory.weil.le (ParahoricReciprocityLemmas.pt h)).1 hg)) _ rfl⟩

theorem unram_R (hϑ : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ t : (Fv w)ˣ, rc w P g = t → ι (ϑ g : Ol l) = c t) (h : Ov w P)
    (hl : (l : Zb) ∉ P) (hc : ∀ t : (Fv w)ˣ, Valued.v (t : Fv w) = 1 → c t = 1) : Unram L P (RR ϑ) := fun g hg => by
  obtain ⟨t, -, ht, e⟩ := exists_unit_of_mem_inertia hϑ h hg
  rw [hc t ht, Units.val_one, ← map_one ι] at e
  exact R_one (Units.ext (Subtype.ext (ι.injective e))) (B.cyclotomicChar_eq_one_of_mem_inertia h.1 hl hg.1)

theorem c_unif (hc : ∀ t : (Fv w)ˣ, Valued.v (t : Fv w) = 1 → c t = 1) {s t : (Fv w)ˣ} (hs : Unif s) (ht : Unif t) :
    c s = c t := by
  have : c (s⁻¹ * t) = 1 := hc _ (by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, show Valued.v (t : Fv w) = Valued.v (s : Fv w) from ht.trans hs.symm,
      inv_mul_cancel₀ ((Valuation.ne_zero_iff _).2 s.ne_zero)])
  rwa [map_mul, map_inv, inv_mul_eq_one] at this
end lo
end LevelSphericalPrincipalSeries
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
namespace LevelSphericalPrincipalSeries
variable {l : ℕ} [Fact l.Prime] {ϑ : G → (Ol l)ˣ} {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb}
  {ι : Ql l ≃+* ℂ} {c : (Fv w)ˣ →* ℂˣ} {Γ : Type} [Group Γ] {U : Subgroup Γ} {D : Fac (PolarisedDeformation.kp L) L ∅ 2 Γ U}
  {θ : Γ →* ℂˣ}

theorem sph_R (hn : T.Cnt) (hϑ : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ t : (Fv w)ˣ, rc w P g = t → ι (ϑ g : Ol l) = c t)
    (h : Ov w P) (hl : (l : Zb) ∉ P) (hA : ∀ k, θ (D.i w k) = c (Matrix.GeneralLinearGroup.det k))
    {W : Submodule ℂ (Γ → ℂ)} (hW : W ≤ Submodule.span ℂ {fun g => ((θ g : ℂˣ) : ℂ)})
    (hne : W ⊓ Iso (tr D w) (Kx w 2) 1 ≠ ⊥) : Unram L P (RR ϑ) ∧
    ∀ ϖ φ, Unif ϖ → IsFrob L P φ → ∀ f ∈ W ⊓ Iso (tr D w) (Kx w 2) 1,
      hkR (tr D w) (Kx w 2) (Kx w 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) f = ι (gen (RR ϑ) φ⁻¹).val.trace • f ∧
      (Ideal.absNorm w.asIdeal : ℂ) ^ (2 * (2 - 1) / 2) • tr D w (diagonalPowerOnSet ϖ Finset.univ) f =
        ι (gen (RR ϑ) φ⁻¹).val.det • f := by
  obtain ⟨f0, h0, hf0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hK : ∀ k ∈ Kx w 2, (θ (D.i w k) : ℂ) = 1 := fun k hk => by
    have e := iso_eq h0.2 hk
    rw [tr_eq D w (hW h0.1)] at e
    exact smul_left_injective ℂ hf0 (e.trans (by simp))
  have hc : ∀ t : (Fv w)ˣ, Valued.v (t : Fv w) = 1 → c t = 1 := fun t ht => by
    have m : ParahoricBlocks.dgU ![t, 1] ∈ Kx w 2 := IwahoriLevelPoints₂.iwahoriSubgroup_le_parahoric w monotone_const (ParahoricBlocks.localDiagonal_mem_iwahoriSubgroup finIdx (fun i => by
      fin_cases i <;> simp [ht]))
    have e := hK _ m
    rw [hA, det_diagonal_units_fin_two] at e
    exact Units.ext (by simpa using e)
  refine ⟨unram_R hϑ h hl hc, fun ϖ φ hϖ hφ f hf => ?_⟩
  have hv := (T.rc L w P h).2.2.2 φ hφ
  have n0 : rc w P φ⁻¹ ≠ 0 := fun e => by rw [e, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
  have ht : Unif (Units.mk0 _ n0) := hv
  have hr : rc w P φ⁻¹ = (Units.mk0 _ n0 : (Fv w)ˣ) := rfl
  have e0 : ι (ϑ φ⁻¹ : Ol l) = c ϖ := (hϑ φ⁻¹ ((WeilDeligneTheory.weil.le (ParahoricReciprocityLemmas.pt h)).2 (inv_mem (ParahoricReciprocityLemmas.frob_mem h hφ))) _ hr).trans
    (congrArg _ (c_unif hc ht hϖ))
  have ee := eps_unif (l := l) h hl hr ht
  have hf' := hW hf.1
  have hq : ι ((Ideal.absNorm w.asIdeal : ℕ) : Ql l) = (Ideal.absNorm w.asIdeal : ℂ) := map_natCast ι _
  constructor
  · rw [hecke_eig₂ (ψ := (1 : Gv w 2 → ℂ)) (tr D w) (θ.comp (D.i w)) (fun k => tr_eq D w hf' k) (fun u hu => (hK u hu).symm)
      (Nat.finite_of_card_ne_zero (by rw [(hn L w ϖ hϖ).1]; omega)), (hn L w ϖ hϖ).1, tr_R, ee, inv_inv,
      map_add, map_mul, e0, hq, MonoidHom.comp_apply, hA, det_d1]
    push_cast; ring_nf
  · rw [tr_eq D w hf', hA, det_diagonalPowerOnSet_univ, det_R, ee, inv_inv, map_mul, map_mul, e0, hq, smul_smul]
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, pow_one, map_pow, Units.val_pow_eq_pow_val]
    ring_nf

theorem ps_R (hn : T.Cnt) (hϑ : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ t : (Fv w)ˣ, rc w P g = t → ι (ϑ g : Ol l) = c t)
    (h : Ov w P) (hl : (l : Zb) ∉ P) (hA : ∀ k, θ (D.i w k) = c (Matrix.GeneralLinearGroup.det k))
    {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) {χ : Fin 2 → Fv w → ℂ} (h1 : ∀ i, χ i 1 = 1) {f : Γ → ℂ}
    (hf : f ∈ Submodule.span ℂ {fun g => ((θ g : ℂˣ) : ℂ)}) (h0 : f ≠ 0)
    (hI : f ∈ Iso (tr D w) (IwahoriSubgroup₃ w 2) (chB w (fun i => i.val) χ)) {u : ℕ → ℂ}
    (hu : ∀ j ≤ 2, u j ≠ 0 ∧ hkR (tr D w) (IwahoriSubgroup₃ w 2) (IwahoriSubgroup₃ w 2) (chB w (fun i => i.val) χ) (diagonalPowerOnSet ϖ (firstS 2 j)) f = u j • f) :
    PSg w P (RR ϑ) ϖ (fun i y => ι.symm (χ i y))
      fun i => ι.symm ((Ideal.absNorm w.asIdeal : ℂ) ^ i.val * u (i + 1) / u i) := by
  have hI' : ∀ k ∈ IwahoriSubgroup₃ w 2, (θ (D.i w k) : ℂ) = chB w (fun i => i.val) χ k := fun k hk => by
    have e := iso_eq hI hk
    rw [tr_eq D w hf] at e
    exact smul_left_injective ℂ h0 e
  have hd : ∀ d : Fin 2 → (Fv w)ˣ, (∀ i, Valued.v (d i : Fv w) = 1) → (c (d 0 * d 1) : ℂ) = χ 0 (d 0) * χ 1 (d 1) :=
    fun d hd => by
      have e := hI' _ (ParahoricBlocks.localDiagonal_mem_iwahoriSubgroup finIdx hd)
      rwa [hA, det_diagonal_units_fin_two, ParahoricBlocks.blockCharacter_localDiagonal, Fin.prod_univ_two] at e
  have hc : ∀ (i : Fin 2) (t : (Fv w)ˣ), Valued.v (t : Fv w) = 1 → χ i t = c t := fun i t ht => by
    fin_cases i
    · have e := hd ![t, 1] (fun i => by fin_cases i <;> simp [ht])
      simpa [h1] using e.symm
    · have e := hd ![1, t] (fun i => by fin_cases i <;> simp [ht])
      simpa [h1] using e.symm
  have key : ∀ j ≤ 2, u j = (Nat.card (IwahoriSubgroup₃ w 2 ⧸ cap (IwahoriSubgroup₃ w 2) (IwahoriSubgroup₃ w 2) (diagonalPowerOnSet ϖ (firstS 2 j))) : ℂ) *
      (c (Matrix.GeneralLinearGroup.det (diagonalPowerOnSet ϖ (firstS 2 j))) : ℂ) := fun j hj => by
    have e := (hu j hj).2.symm.trans (hecke_eig₂ (tr D w) (θ.comp (D.i w)) (fun k => tr_eq D w hf k)
      (fun u hu => (hI' u hu).symm) (finIdx _ w 2 _ _ _).1)
    rw [MonoidHom.comp_apply, hA] at e
    exact smul_left_injective ℂ h0 e
  have u0 : u 0 = 1 := by
    rw [key 0 (by omega), card_quotient_cap_eq_one_of_central _ fun k => diagonalPowerOnSet_commute_of_empty_or_univ ϖ (Or.inl (by ext i; simp [firstS])) k, det_d0]; simp
  have u1 : u 1 = (Ideal.absNorm w.asIdeal : ℂ) * c ϖ := by
    rw [key 1 (by omega), (hn L w ϖ hϖ).2, det_d1]
  have u2 : u 2 = (c ϖ : ℂ) ^ 2 := by
    rw [key 2 (by omega), card_quotient_cap_eq_one_of_central _ fun k => diagonalPowerOnSet_commute_of_empty_or_univ ϖ (Or.inr (by ext i; simp [firstS]; omega)) k, det_d2]; simp
  have cj1 : ∀ g, (cj 1 (gen (RR ϑ)) g).val = (gen (RR ϑ) g).val := fun g => by simp [cj]
  have hq : ι ((Ideal.absNorm w.asIdeal : ℕ) : Ql l) = (Ideal.absNorm w.asIdeal : ℂ) := map_natCast ι _
  have q0 : (Ideal.absNorm w.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have c0 : (c ϖ : ℂ) ≠ 0 := (c ϖ).ne_zero
  refine ⟨1, fun g hg => ?_, fun g hg hr => ?_⟩
  · obtain ⟨t, tr', ht, e⟩ := exists_unit_of_mem_inertia hϑ h hg
    rw [cj1, gen_R, B.cyclotomicChar_eq_one_of_mem_inertia h.1 hl hg.1, inv_one, mul_one]
    congr 1
    funext i
    rw [← tr']
    show _ = ι.symm (χ i (t : Fv w))
    rw [hc i t ht, ← e, ι.symm_apply_apply]
    fin_cases i <;> rfl
  · have e := hϑ g hg ϖ hr
    have ee := eps_unif (l := l) h hl hr hϖ
    simp only [cj1, gen_R, ee, inv_inv]
    refine ⟨Matrix.blockTriangular_diagonal _, fun i => ?_, fun i j ⟨y, _, hy⟩ => ?_⟩
    · rw [Matrix.diagonal_apply_eq]
      apply ι.symm.symm.injective
      fin_cases i
      · simp [e, u0, u1, hq, mul_comm]
      · simp [e, u1, u2, hq]; field_simp
    · exact Matrix.diagonal_apply_ne _ fun e' => hy (by rw [e'])
end LevelSphericalPrincipalSeries
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting

theorem gal1 (hd : T.OneDimConstituentHeckeCharacter) (hc : T.Ch) (hn : T.Cnt) : T.Gal1 := by
  intro hH hS K L _ _ _ _ hKL Q C 𝒟 l _ ι x θ hDec hθ hV hyp207
  obtain ⟨χ, hAnti, hA, hB⟩ := hd hH hS K L hKL Q C θ hDec hθ
  obtain ⟨ϑ, hrep, hloc, polarization_condition⟩ := hc l ι L C χ hKL.fd hAnti
  have dd := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict L hKL.fd
  have hne : ∀ w : TameTaylorWilesSystems.Pl L, Gd (PolarisedDeformation.kp L) ∅ w → conjPlace L w ≠ w := fun w hw => by
    obtain ⟨P, hP⟩ := dd.2.2.1 w
    exact (dd.2.2.2.2.1 w P hP).1 (hw P hP).2
  have hAw : ∀ w, Gd (PolarisedDeformation.kp L) ∅ w → ∀ h, θ (𝒟.D.i w h) = χ.loc w (Matrix.GeneralLinearGroup.det h) :=
    fun w hw => hA w _ (hne w hw) (𝒟.hi w hw)
  refine ⟨LevelSphericalPrincipalSeries.RR ϑ, ⟨LevelSphericalPrincipalSeries.rep_R hrep, LevelSphericalPrincipalSeries.pol_R hrep polarization_condition, ?_, ?_, ?_⟩, LevelSphericalPrincipalSeries.not_irr ϑ _⟩
  · intro P hP hl hs
    obtain ⟨w, hw⟩ : ∃ w : TameTaylorWilesSystems.Pl L, Ov w P := ⟨_, (dd.2.1 _ P).2 ⟨hP, rfl⟩⟩
    have hcw : conjPlace L w = w := by_contra fun e => hs ((dd.2.2.2.2.1 w P hw).2 e)
    refine LevelSphericalPrincipalSeries.unram_R (hloc w P hw) hw hl (hB w fun u hu => ?_)
    obtain ⟨S, b, χ', hAd, -, hO⟩ := hyp207
    obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff _).1 hO
    obtain ⟨-, hf2⟩ := hf.2
    have hp1 : ∀ w' ∈ S, 𝒟.D.p w' u = 1 := fun w' hw' => by
      have h1 := hne w' (hAd.1 w' hw').1
      have h2 : w' ≠ w := fun e => h1 (by rw [e, hcw])
      rw [𝒟.hp]
      exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hu.2 w') ⟨h2, by rwa [hcw]⟩
    have hlev : u ∈ 𝒟.D.lev S b := (LevelSphericalPrincipalSeries.mem_lev _).2 ⟨hu.1, fun w' hw' => by rw [hp1 w' hw']; exact one_mem _⟩
    exact Units.ext (LevelSphericalPrincipalSeries.th_eq (hV hf.1) h0 (m := 1) fun y => by
      refine (hf2 u hlev y).trans ?_
      rw [Finset.prod_eq_one]
      intro w' hw'
      exact (congrArg (chB w' (b w') (χ' w')) (hp1 w' hw')).trans (SphericalAtGoodPlaces.blockChar_apply_one (hAd.1 w' hw').2.2.2))
  · intro w P hg hw hl hne'
    exact LevelSphericalPrincipalSeries.sph_R hn (hloc w P hw) hw hl (hAw w hg) hV hne'
  · intro w P ϖ b hb χ' u hg hw hl hϖ _ ht _ _ f hf h0 hu
    exact LevelSphericalPrincipalSeries.ps_R hn (hloc w P hw) hw hl (hAw w hg) hϖ (fun i => (ht _).1) (hV hf.1) h0 hf.2 hu
end RankTwoModularityLifting
end
end
section
open NumberField Filter Topology Set Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace ZetaPlaceCount
open AutomorphicRepresentationsGL hiding WBC
def HasNonvanishingContinuationAt (F : Type) [Field F] [NumberField F] (S : Finset (RamanujanSelberg.Pl F)) : Prop := ∃ f : ℂ → ℂ,
  (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ f s ∧ f s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
    HasProd (fun v : {v // v ∉ S} => (((({1} : Multiset ℂ)).map fun a => 1 - a * (PlaceNorm₃ F v.1 : ℂ) ^ (-s)).prod)⁻¹) (f s / (s - 1) ^ 1)
theorem zeta_fld (k : CharactersWithLocalConditions.Fld) [NumberField k] (S : Finset (RamanujanSelberg.Pl k)) : HasNonvanishingContinuationAt k S := by
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  obtain ⟨f, L, df, -, hL, nz, e⟩ := (RankinSelbergTheory.Main.part k 1 1 (Hecke.one k).cusp (Hecke.one k).cusp S (fun _ _ => 1) (fun _ _ => 1)
    one_pos one_pos AutomorphicTensorProduct.one_unit AutomorphicTensorProduct.one_unit (fun v _ => AutomorphicTensorProduct.one_hecke AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds v) (fun v _ => AutomorphicTensorProduct.one_hecke AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds v)).2 0
    ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero, Hecke.one_dual]⟩
  refine ⟨f, fun s hs => ⟨df.analyticAt s, nz s hs⟩, fun s hs => ?_⟩
  have hs1 : s - 1 ≠ 0 := fun h => by
    have : s = 1 := by linear_combination h
    simp [this] at hs
  have e1 : f s / (s - 1) ^ 1 = L s := by
    rw [e s hs]; simp; field_simp
  rw [e1]
  convert hL s hs using 2 with v
  simp [RankinSelbergTheory.eul, PlaceNorm₃, SymplecticTransfer.qv]
theorem nice_tr {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] (e : F ≃+* K)
    (h : ∀ S, HasNonvanishingContinuationAt K S) (S : Finset (RamanujanSelberg.Pl F)) : HasNonvanishingContinuationAt F S := by
  let E : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl K := ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv e)
  have hN : ∀ v, PlaceNorm₃ K (E v) = PlaceNorm₃ F v := fun v => ArtinSatoTate.Tr.norm_tr e rfl
  obtain ⟨f, a, b⟩ := h (S.map E.toEmbedding)
  refine ⟨f, a, fun s hs => ?_⟩
  let E' : {v // v ∉ S} ≃ {v // v ∉ S.map E.toEmbedding} := E.subtypeEquiv fun v => by simp
  convert E'.hasProd_iff.2 (b s hs) using 2 with v
  simp only [Function.comp_apply]
  have : ((E' v : {v // v ∉ S.map E.toEmbedding}) : RamanujanSelberg.Pl K) = E v.1 := rfl
  rw [this, hN]
theorem zeta_all (F : Type) [Field F] [NumberField F] (S : Finset (RamanujanSelberg.Pl F)) : HasNonvanishingContinuationAt F S := by
  let φ : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let k : CharactersWithLocalConditions.Fld := φ.fieldRange
  let g0 : F →+* k :=
    { toFun := fun x => ⟨φ x, AlgHom.mem_fieldRange.2 ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y => Subtype.ext (map_mul φ x y)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y => Subtype.ext (map_add φ x y) }
  let e : F ≃ₐ[ℚ] k := AlgEquiv.ofBijective g0.toRatAlgHom ⟨g0.injective, by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    exact ⟨x, rfl⟩⟩
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := e.toLinearEquiv.finiteDimensional }
  exact nice_tr e.toRingEquiv (zeta_fld k) S
end ZetaPlaceCount
end CyclicBaseChange
end
end
section
open NumberField Filter Topology Set Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open ZetaPlaceCount
theorem zetaN : DedekindZetaSimplePoleNonvanishing := fun F _ _ => Eventually.of_forall (zeta_all F)
theorem plN : PlN := fun F _ _ => ⟨primePow F, fun X v => mem_placesOfNormLe F X v, Module.finrank ℚ F, fun n X =>
  card_le F n _ fun v hv => (Finset.mem_filter.1 hv).2⟩
theorem pNT (h1 : PlN) (h2 : DedekindZetaSimplePoleNonvanishing) (h3 : LogWeightedPrimeNumberTheorem) (h4 : LogWeightRemoval) : TraceMeanPrimeNumberTheorem := by
  intro F _ _
  have n := h1 F
  have z := h2 F
  have bd1 : BdC (fun _ : RamanujanSelberg.Pl F => ({1} : Multiset ℂ)) := ⟨1, Eventually.of_forall fun v => by simp⟩
  have t1 := h3 _ (PlaceNorm₃ F) (PlacesOfNormLe F) _ 1 n z bd1 z
  have t2 : Tendsto (fun X : ℕ => (∑ v ∈ PlacesOfNormLe F X, Real.log (PlaceNorm₃ F v)) / X) atTop (𝓝 1) := by
    have e : ∀ X : ℕ, (((∑ v ∈ PlacesOfNormLe F X, Real.log (PlaceNorm₃ F v)) / X : ℝ) : ℂ) =
        (∑ v ∈ PlacesOfNormLe F X, ({1} : Multiset ℂ).sum * Real.log (PlaceNorm₃ F v)) / X := fun X => by
      push_cast; simp
    have t3 := (Complex.continuous_re.tendsto _).comp t1
    have e2 : (fun X : ℕ => (∑ v ∈ PlacesOfNormLe F X, Real.log (PlaceNorm₃ F v)) / X) = Complex.re ∘ fun X : ℕ =>
        (∑ v ∈ PlacesOfNormLe F X, ({1} : Multiset ℂ).sum * Real.log (PlaceNorm₃ F v)) / X := by
      funext X
      simp only [Function.comp]
      rw [← e X, Complex.ofReal_re]
    rw [e2]
    convert t3 using 2
    simp
  obtain ⟨a1, a2⟩ := h4 _ _ _ n t2
  refine ⟨a1, ?_, ?_⟩
  · have l0 : Tendsto (fun X : ℕ => Real.log X / X) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      · filter_upwards [eventually_ge_atTop 2] with X hX
        have : (2 : ℝ) ≤ X := by exact_mod_cast hX
        exact div_pos (Real.log_pos (by linarith)) (by linarith)
    have l1 := a1.pos_mul_atTop zero_lt_one l0.inv_tendsto_nhdsGT_zero
    refine tendsto_natCast_atTop_iff.1 (l1.congr' ?_)
    filter_upwards [eventually_ge_atTop 2] with X hX
    have h2' : (2 : ℝ) ≤ X := by exact_mod_cast hX
    have hl : Real.log X ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hx : (X : ℝ) ≠ 0 := by linarith
    simp only [Pi.inv_apply]
    field_simp
  · rintro c m ⟨k, hc⟩ nc
    refine a2 _ k _ (hc.mono fun v hv => ?_) (h3 _ (PlaceNorm₃ F) (PlacesOfNormLe F) c m n z ⟨k, hc⟩ nc)
    calc ‖(c v).sum‖ ≤ ((c v).map norm).sum := norm_multiset_sum_le _
      _ ≤ ((c v).map norm).card • (1 : ℝ) := Multiset.sum_le_card_nsmul _ _ fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
        exact hv.2 a ha
      _ ≤ k := by
        simpa using (by exact_mod_cast hv.1 : ((c v).card : ℝ) ≤ k)
end CyclicBaseChange
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace SphericalDualEulerFactor
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
variable {k : Fld} [NumberField k]

theorem ev_sph {n : ℕ} (a : Cusp k (Fin n)) : ∀ᶠ v in cofinite, (a.loc v).Sph := by
  obtain ⟨S, α, h⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat a
  exact S.finite_toSet.eventually_cofinite_notMem.mono fun v hv => (h v (by simpa using hv)).1

theorem ex_dual (A : UC k) : ∃ B : UC k, ∀ᶠ v in cofinite, RamanujanSelberg.sat B v = (RamanujanSelberg.sat A v).map (·⁻¹) := by
  obtain ⟨⟨n, a⟩, hn, ha⟩ := A
  replace hn : 0 < n := hn
  refine ⟨⟨⟨n, a.dual⟩, hn, (LocalCoefficients.cusps k n a).2.2.2.2.2.1 ha⟩, ?_⟩
  filter_upwards [ev_sph a] with v s
  exact (BaseChangeAndInduction.UnitarityOfLifts.sat_dual AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds a hn ha v s).2

theorem ex_cc (A : UC k) : ∃ B : UC k, ∀ᶠ v in cofinite, RamanujanSelberg.sat B v = {(RamanujanSelberg.sat A v).prod} := by
  obtain ⟨⟨n, a⟩, hn, ha⟩ := A
  replace hn : 0 < n := hn
  obtain ⟨ω, hω⟩ := a.exists_cc
  let B : UC k := ⟨⟨1, ω.cusp⟩, one_pos, TotallyRealAndCMFunctoriality.cc_unitary ha hω⟩
  refine ⟨B, ?_⟩
  filter_upwards [ev_sph a, ev_sph ω.cusp, ArtinSatoTate.Wt.sa_card AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds B] with v s s' c
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 c.1
  have hz' : AutomorphicTensorProduct.sat (ω.cusp.loc v) = {z} := hz
  have e1 := PolarisedDeformation.kj.prod_sat AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds a hn hω s
  have e2 := PolarisedDeformation.kj.prod_sat AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds ω.cusp one_pos (Cusp.IsChar.isCentralCharacter_of_isChar rfl) s'
  rw [hz', Multiset.prod_singleton] at e2
  change AutomorphicTensorProduct.sat (ω.cusp.loc v) = {(AutomorphicTensorProduct.sat (a.loc v)).prod}
  rw [hz', e1, e2]

theorem two_le (v : RamanujanSelberg.Pl k) : 2 ≤ PlaceNorm₃ k v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  show 2 ≤ Ideal.absNorm v.asIdeal
  omega

theorem ex_over (p : ℕ) (hp : p.Prime) : ∃ v : RamanujanSelberg.Pl k, p ∣ PlaceNorm₃ k v := by
  have hm : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
  have hk : RingHom.ker (algebraMap ℤ (𝓞 k)) ≤ Ideal.span {(p : ℤ)} := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ (𝓞 k))]
    exact bot_le
  obtain ⟨Q, hQ, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 k) _ hk
  have hpQ : (p : 𝓞 k) ∈ Q := by
    have : (p : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 k)) := by
      rw [e]; exact Ideal.mem_span_singleton_self _
    simpa using this
  have hb : Q ≠ ⊥ := by
    rintro rfl
    have : (p : 𝓞 k) = 0 := by simpa using hpQ
    exact hp.ne_zero (by exact_mod_cast this)
  let v : RamanujanSelberg.Pl k := ⟨Q, hQ.isPrime, hb⟩
  refine ⟨v, ?_⟩
  by_contra hd
  have hc : IsCoprime (p : ℤ) (PlaceNorm₃ k v : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)
  obtain ⟨x, y, hxy⟩ := hc
  have hN : ((PlaceNorm₃ k v : ℕ) : 𝓞 k) ∈ Q := Ideal.absNorm_mem Q
  have : (1 : 𝓞 k) ∈ Q := by
    have h := congrArg (algebraMap ℤ (𝓞 k)) hxy
    simp only [map_add, map_mul, map_natCast, map_one] at h
    rw [← h]
    exact Q.add_mem (Q.mul_mem_left _ hpQ) (Q.mul_mem_left _ hN)
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 this)

theorem ex_place {F : Set (RamanujanSelberg.Pl k)} (hF : F.Finite) (B : Finset ℕ) :
    ∃ (v : RamanujanSelberg.Pl k) (p : ℕ), v ∉ F ∧ p.Prime ∧ p ∣ PlaceNorm₃ k v ∧ p ∉ B := by
  let C : Finset ℕ := B ∪ hF.toFinset.biUnion fun v => (PlaceNorm₃ k v).primeFactors
  obtain ⟨p, hC, hp⟩ := Nat.exists_infinite_primes (C.sup id + 1)
  have hpC : p ∉ C := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  obtain ⟨v, hv⟩ := ex_over (k := k) p hp
  refine ⟨v, p, fun hvF => hpC (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hF.mem_toFinset.2 hvF,
    Nat.mem_primeFactors.2 ⟨hp, hv, by have := two_le v; omega⟩⟩)), hp, hv, fun h => hpC (Finset.mem_union_left _ h)⟩

theorem t_zero {P : RamanujanSelberg.Pl k → Prop} (hP : ∀ᶠ v in cofinite, P v) {t : ℝ}
    (h : ∀ v, P v → ((PlaceNorm₃ k v : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I)) = 1) : t = 0 := by
  have hF : {v | ¬ P v}.Finite := hP
  obtain ⟨v₁, p₁, h1, -, -, -⟩ := ex_place hF ∅
  obtain ⟨v₂, p, h2, pp, pd, pB⟩ := ex_place hF (PlaceNorm₃ k v₁).primeFactors
  exact ArtinSatoTate.UnramifiedEulerFactors.t_zero (two_le v₁) (two_le v₂) pp pd
    (fun hd => pB (Nat.mem_primeFactors.2 ⟨pp, hd, by have := two_le v₁; omega⟩))
    (h v₁ (not_not.1 h1)) (h v₂ (not_not.1 h2))

theorem not_dual_trivial_of_satake_roots_of_unity {n : ℕ} (a : Cusp k (Fin n)) (ha : a.Unitary)
    (h1 : ¬ ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (a.loc v) = {1}) {r : ℕ} (hr : 0 < r)
    (h2 : ∀ᶠ v in cofinite, ∀ z ∈ AutomorphicTensorProduct.sat (a.loc v), z ^ r = 1) (t : ℝ) :
    ¬ RankinSelbergTheory.Du a (Hecke.one k).cusp t := by
  rintro ⟨rfl, e⟩
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have key : ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (a.loc v) = {((PlaceNorm₃ k v : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)} := by
    filter_upwards [ev_sph a] with v s
    have d := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds a one_pos ha v s).2
    have o := AutomorphicTensorProduct.one_sat (k := k) AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds v
    have w := (BaseChangeAndInduction.UnitarityOfLifts.sat_twAbs AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds (Hecke.one k).cusp one_pos (UC.one k).2.2 v o.1
      (t * Complex.I)).2
    rw [e, d, o.2, Multiset.map_singleton, one_mul] at w
    obtain ⟨z, hz, hz'⟩ := Multiset.map_eq_singleton.1 w
    rw [hz]
    have q : ((SymplecticTransfer.qv v : ℝ) : ℂ) = ((PlaceNorm₃ k v : ℕ) : ℂ) := ArtinSatoTate.PoleOrder₂.q_eq v
    rw [show z = ((PlaceNorm₃ k v : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) by
      rw [← inv_inv z, hz', q, Complex.cpow_neg, inv_inv]]
  have t0 : (r : ℝ) * t = 0 := by
    refine t_zero (key.and h2) fun v hv => ?_
    have h3 := hv.2 _ (by rw [hv.1]; exact Multiset.mem_singleton_self _)
    rw [← Complex.cpow_nat_mul] at h3
    rw [Complex.cpow_neg]
    have : (((r : ℝ) * t : ℝ) : ℂ) * Complex.I = (r : ℂ) * ((t : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, h3, inv_one]
  have t1 : t = 0 := by
    rcases mul_eq_zero.1 t0 with h | h
    · exact absurd (by exact_mod_cast h) hr.ne'
    · exact h
  subst t1
  exact h1 (key.mono fun v hv => by simpa using hv)

theorem eul_one {n : ℕ} (α : Fin n → ℂ) (x : ℂ) :
    RankinSelbergTheory.eul α (fun _ : Fin 1 => (1 : ℂ)) x = ((ms α).map fun a => 1 - a * x).prod := by
  simp [RankinSelbergTheory.eul, Finset.prod, Function.comp_def]

theorem nice_of {n : ℕ} (a : Cusp k (Fin n)) (hn : 0 < n) (ha : a.Unitary)
    (nd : ∀ t, ¬ RankinSelbergTheory.Du a (Hecke.one k).cusp t) :
    Nice (PlaceNorm₃ k) (fun v => AutomorphicTensorProduct.sat (a.loc v)) 0 := by
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  obtain ⟨S₁, α, h1⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat a
  filter_upwards [eventually_ge_atTop S₁] with S hS
  have s1 := RankinSelbergTheory.GammaVerticalStrips.sat_mono h1 hS
  have s2 : RankinSelbergTheory.Sat (Hecke.one k).cusp S (fun _ _ => 1) := fun v _ => AutomorphicTensorProduct.one_hecke AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds v
  obtain ⟨L, dL, -, hL, nz⟩ := (RankinSelbergTheory.Main.part _ n 1 a (Hecke.one k).cusp S α _ hn one_pos ha (UC.one _).2.2 s1 s2).1 nd
  refine ⟨L, fun s hs => ⟨dL.analyticAt s, nz s hs⟩, fun s hs => ?_⟩
  have := hL s hs
  simp only [pow_zero, div_one]
  convert this using 2 with v
  rw [eul_one, AutomorphicTensorProduct.sat_of_hecke (s1 v.1 v.2), ArtinSatoTate.PoleOrder₂.q_eq]
  rfl
end SphericalDualEulerFactor
end CyclicBaseChange
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
theorem opsK : UnitaryCuspidalCalculusOfPair := by
  intro hP k _
  refine ⟨fun S T S' T' e => hP k S T S' T' e, ⟨(ArtinSatoTate.wtE.2 k).2.2.1, fun A => ⟨SphericalDualEulerFactor.ex_dual A, SphericalDualEulerFactor.ex_cc A⟩⟩, ?_⟩
  rintro ⟨⟨n, a⟩, hn, ha⟩ h
  replace hn : 0 < n := hn
  refine SphericalDualEulerFactor.nice_of a hn ha ?_
  rcases h with h | ⟨h1, r, hr, h2⟩
  · rintro t ⟨rfl, -⟩
    exact absurd h (by simp)
  · exact SphericalDualEulerFactor.not_dual_trivial_of_satake_roots_of_unity a ha h1 hr h2
end CyclicBaseChange
end
end
section

namespace RankTwoModularityLifting
structure In : Prop where
  gj : QuaternionJacquetLanglands.QuaternionToGL2Transfer
  ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer
  basicHypotheses₂ : HilbertGaloisRepresentation.A.AllAdelicUnitaryGroupFacts
  nd : HilbertGaloisRepresentation.A.NotDet
  gal : HilbertGaloisRepresentation.A.UnitaryGaloisCompatibilityAwayFromL
  cris : HilbertGaloisRepresentation.A.UnitaryGaloisRepCrystalline
theorem qDec : QDec := decOf QuaternionJacquetLanglands.U.uNm QuaternionJacquetLanglands.U.hil QuaternionJacquetLanglands.U.alg QuaternionJacquetLanglands.U.emb QuaternionJacquetLanglands.U.proj QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization
theorem uGal (h : In) : UnitaryDatumGaloisRepsExist :=
  uGalOf (gal1 oneDimConstituent_heckeCharacter ch cnt) (galois_of_localComponents loc2 gl2_generic_or_trivial_on_sl2) oneDimRestriction_characters lCof crisOf BaseChangeAndInduction.Main.glob QuaternionJacquetLanglands.U.exQ QuaternionJacquetLanglands.U.uDat QuaternionJacquetLanglands.U.uSoft QuaternionJacquetLanglands.U.hil QuaternionJacquetLanglands.U.uRes
    QuaternionJacquetLanglands.U.one qDec h.basicHypotheses₂ h.nd h.gal h.cris
theorem lift2 (h : In) : TotallyRealModularity.Lift2 :=
  rankTwoLifting_of liftMain mono qDec (uGal h) d1 (d2 loc2 cnt) (u1 loci) (u2' QuaternionJacquetLanglands.U.quadraticCharacterUnramified_holds QuaternionJacquetLanglands.U.hil)
    (u3 loci QuaternionJacquetLanglands.U.hil QuaternionJacquetLanglands.U.alg) u4 pick cgOf notE dict BaseChangeAndInduction.Main.glob TotallyRealModularity.cc h.ji h.gj QuaternionJacquetLanglands.U.one
end RankTwoModularityLifting
end
section
open NumberField
namespace CyclicBaseChange
theorem pnt : TraceMeanPrimeNumberTheorem := pNT plN zetaN (logWeightedPrimeNumberTheorem_of_cheb_logD ArtinSatoTate.wiener_ikehara_chebyshev cheb eulerProductLogDerivExtension_holds) unl
theorem primeIdealThm : PrimeIdeal := fun F _ _ => (placeCountRealVersusNatural_holds plN F).2.2 pnt
theorem temperedCalculus_of_totallyReal_or_CM (k : CharactersWithLocalConditions.Fld) [NumberField k] (h : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) : TemperedCalculus k := by
  have O : TotallyRealFunctoriality.FunctorialityClauseHypotheses := (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).op4.op3.op2
  obtain ⟨a, b, c⟩ := opsK (ArtinSatoTate.pair ArtinSatoTate.poleOrd) k
  exact ⟨temperedTensorOfInputs_holds LocalLanglandsCorrespondence.Top.tensor.1 LocalLanglandsCorrespondence.Top.tensor.2 (CMBaseChange.uni O.core.gl) (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds O.core.gl) (fun F _ _ => (RamanujanSelberg.representation_clauses_hold F).1) k h,
    a, ⟨_, b.1⟩, b.2, c, fun π hn => (RamanujanSelberg.b3 RamanujanSelberg.parU RamanujanSelberg.jacB).1 k π (O.tensorSymmetricClause_cmField k π h hn)⟩
theorem sysEx : SysEx := fun F _ _ h => by
  obtain ⟨k, _, t, ⟨σ⟩⟩ := modQ RamanujanSelberg.main F h
  exact sysOf RamanujanSelberg.dnF RamanujanSelberg.up RamanujanSelberg.rkL F (temperedCalculusTransport_holds RamanujanSelberg.tr k F σ (temperedCalculus_of_totallyReal_or_CM k t))
theorem gl2 : Trichotomy ∧ SatoTateGL2 := satoTateTrichotomyGL2Reduction_holds sysEx basic (systemTrichotomyOfFusionGraph_holds fusionGraphTrichotomy_holds basic) (sTS pnt plN placeCountRealVersusNatural_holds weylCriterionDensity_holds weylCriterionEven_holds basic)
theorem trichotomy : Trichotomy := gl2.1
theorem satoTate2 : SatoTateGL2 := gl2.2
end CyclicBaseChange
end
section
open NumberField Filter
namespace CyclicBaseChange
theorem sym2_three (x y z : ℂ) : sym2 {x, y, z} = {x * x, x * y, x * z, y * y, y * z, z * z} := by
  have e : ({x, y, z} : Multiset ℂ).powersetCard 2 = {{x, y}, {x, z}, {y, z}} := by
    simp [Multiset.insert_eq_cons, Multiset.powersetCard_cons, Multiset.powersetCard_one, ← Multiset.cons_zero,
      Multiset.cons_swap]
  rw [sym2, exteriorSquareProducts, e]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, sq]
  simp only [← Multiset.singleton_add]
  abel
theorem sym2L_of_symmetricSquareAdjointLiftsGL3 (h : SymmetricSquareAdjointLiftsGL3) : SymmetricSquareLiftGL3Exists := fun F _ _ t f hn hu => by
  obtain ⟨S, -, u, s, -⟩ := (h F t f hn).1
  refine ⟨S, u, hu.mono fun v ⟨a, ha⟩ => ?_⟩
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.1 (ha.1.trans hn)
  obtain ⟨b, hb, rfl⟩ := s v _ ha
  refine ⟨x, y, z, ha, ?_⟩
  rw [(pieri 0 0 x y z).2.2.2.2.2.2.2.1]
  convert hb using 1
  exact (sym2_three x y z).symm
theorem gl3 (h : SymmetricSquareAdjointLiftsGL3) : LevelStep ∧ SymmetricCubeLiftGL3 ∧ SatoTateDichotomyGL3 :=
  satoTateGL3Reduction_holds sysEx basic pieri (systemLevelInductionOfBasedRing_holds basedRingLevelInduction_holds pieri basic) (sym2L_of_symmetricSquareAdjointLiftsGL3 h) pnt plN placeCountRealVersusNatural_holds (weyl3A pieri schurCharacterOrthogonalityGL3_holds dense3)
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem forallTotallyRealOrCM_exactCalculus (t : A.TensorProductExists₃) (d : A.Dua) : ForallTotallyRealOrCM fun F _ _ => ExactCalculus F := xEx t d RamanujanSelberg.tr modQ RamanujanSelberg.main temperedCalculus_of_totallyReal_or_CM temperedCalculusTransport_holds
theorem exact23 (t : A.TensorProductExists₃) (d : A.Dua) : SymExact ∧ LiftExact :=
  ⟨symmetricPowerExactnessReduction_holds (forallTotallyRealOrCM_exactCalculus t d) RamanujanSelberg.dnF RamanujanSelberg.up RamanujanSelberg.rkL, schurLiftExactnessReduction_holds (forallTotallyRealOrCM_exactCalculus t d) RamanujanSelberg.dnF RamanujanSelberg.up RamanujanSelberg.upS' RamanujanSelberg.rkL pieri pieriA⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem exactAll : SymExact ∧ LiftExact := exact23 (A.tensorProductExists_of_hypotheses (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh)) A.dual_cusp_form_properties
theorem symExact : SymExact := exactAll.1
theorem liftExact : LiftExact := exactAll.2
theorem exclusiveThm : Exclusive := exclusive sysEx basic
end CyclicBaseChange
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg CuspFormTheorems
namespace CuspidalAdjointLift
variable {F : Type} [Field F] [NumberField F]
theorem cuspLift (hF : IsTotallyReal F ∨ IsCMField F) {f f' g₀ : Form F} (hn : f.n = 3) (n' : f'.n = f.n)
    (s' : ∀ v a, Sat v f.φ a → Sat v f'.φ a) (he : Eig f)
    (hg : ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g₀.φ (CuspFormTheorems.ad a)) : CuspLift f' 1 1 := by
  obtain ⟨𝒮⟩ := sysEx F hF
  have tf : f'.IsTemperedAtAlmostAllPlaces := 𝒮.tmp f' (by omega) (he.mono fun v ⟨a, p⟩ => ⟨a, s' v a p⟩)
  obtain ⟨A, -, As, -⟩ := 𝒮.dn f' tf
  have tg : g₀.IsTemperedAtAlmostAllPlaces := by
    filter_upwards [hg, tf] with v ⟨a, p, q⟩ ⟨a', p', u⟩
    obtain rfl : a = a' := (As v a (s' v a p)).symm.trans (As v a' p')
    refine ⟨_, q, fun w hw => ?_⟩
    obtain ⟨z, hz, hw'⟩ := Multiset.mem_bind.1 (Multiset.mem_of_mem_erase hw)
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hw'
    simp [u z hz, u y hy]
  obtain ⟨B, -, Bs, -⟩ := 𝒮.dn g₀ tg
  have hψ : 𝒮.rk (𝒮.det A) = 1 := ((basic F 𝒮).2.2.2.2.1 A).2.1
  obtain ⟨C, -, Cs⟩ := SatoTateGLThree.twist basic 𝒮 hψ (c := fun v => (𝒮.sa A v).prod) (𝒮.det_sa A) B 1
  obtain ⟨g, -, gs, -⟩ := 𝒮.up C
  refine ⟨g, ?_⟩
  filter_upwards [hg, gs, Cs, tf] with v ⟨a, p, q⟩ e1 e2 ⟨a', p', u⟩
  obtain rfl : a = a' := (As v a (s' v a p)).symm.trans (As v a' p')
  have sA := As v a (s' v a p)
  have sB := Bs v _ q
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.1 (p.1.trans hn)
  have nz : ∀ w ∈ ({x, y, z} : Multiset ℂ), w ≠ 0 := fun w hw h0 => by
    have := u w hw
    simp [h0] at this
  refine ⟨x, y, z, s' v _ p, ?_⟩
  rw [← ad_mul (nz x (by simp)) (nz y (by simp)) (nz z (by simp))]
  rw [e2, sA, sB] at e1
  exact e1
end CuspidalAdjointLift
theorem cuspForm_theorem_nine_of_symmetric_powers (h : SymmetricSquareAdjointLiftsGL3) (h3 : SymmetricCubeLiftGL3) (hl : LiftExact) : CuspFormTheorems.T9 := by
  intro F _ _ hF f hn he
  have hF' : IsTotallyReal F ∨ IsCMField F := hF
  obtain ⟨π, f', n', s', i'⟩ := ex_full f
  have hn' : f'.n = 3 := n'.trans hn
  have S : Same f f' := he.mono fun v ⟨a, p⟩ => ⟨a, p, s' v a p⟩
  have key : ∀ τ l, InfOf f τ l → HasInfinitesimalCharacter τ f'.φ l := by
    rintro τ l ⟨g₀, S₀, I₀⟩
    rw [inf_same S₀ I₀ S (i' τ)]
    exact i' τ
  obtain ⟨⟨S1, r1, u1, a1, b1⟩, ⟨S2, r2, u2, a2, b2⟩, -, -⟩ := h F hF' f' hn'
  refine ⟨⟨S1, r1, u1, fun v a ha => ?_, fun τ l hl' => ?_⟩, ⟨S2, r2, u2, fun v a ha => ?_, fun τ l hl' => ?_⟩, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := a1 v a (s' v a ha)
    rwa [CuspidalAdjointLift.sym2_eq]
  · obtain ⟨m, hm, rfl⟩ := b1 τ l (key τ l hl')
    rwa [CuspidalAdjointLift.symmetricSquareSums_eq]
  · obtain ⟨b, hb, e⟩ := a2 v a (s' v a ha)
    rwa [CuspidalAdjointLift.ad_of e]
  · obtain ⟨m, hm, e⟩ := b2 τ l (key τ l hl')
    rwa [CuspidalAdjointLift.adjointSums_eq_of_add_zero e]
  · rintro ⟨g₀, -, hg⟩
    have cl := CuspidalAdjointLift.cuspLift hF' hn n' s' he hg
    have hu : Unr f' := he.mono fun v ⟨a, p⟩ => ⟨a, s' v a p⟩
    obtain ⟨T, -, Ts, Ti⟩ := hl F hF' f' hn' 3 (h3 F hF' f' hn' hu cl) 3 0 (by norm_num)
    have := UnitaryStrongMultiplicityOne.neBot (F := F)
    obtain ⟨v, a, p⟩ := he.exists
    obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.1 (p.1.trans hn)
    have c := CuspidalAdjointLift.rank_of (Ts v x y z (s' v _ p))
    rw [← CuspidalAdjointLift.sym3_eq] at c
    refine ⟨T, ?_, fun v α β γ ha => ?_, fun τ α β γ hi => ?_⟩
    · rw [← c]; rfl
    · rw [CuspidalAdjointLift.sym3_eq]; exact Ts v _ _ _ (s' v _ ha)
    · rw [CuspidalAdjointLift.symmetricCubeSums_eq_gl3IrreducibleWeights]; exact Ti τ _ _ _ (key τ _ hi)
end CyclicBaseChange
end
end
