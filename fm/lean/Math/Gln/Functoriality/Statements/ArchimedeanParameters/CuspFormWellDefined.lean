import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.ArchimedeanExactness.TransportStatement
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.InfinitesimalCharacters
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
section
open NumberField Complex Filter Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.ReciprocityPlaceSetup
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open AutomorphicRepComparison (IsFiniteVectorModuleOf famC InfPar MatchI atK)
open AdmissibleField.In (atEm)
open CharactersWithLocalConditions (Fld)
open RamanujanSelberg (GK GLFin IsAdelicModelComparison)
open RamanujanSelberg.AdelicModelIsomorphism (real_unique complex_unique no_real_complex jInf_conj)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem real_iff {k : Fld} [NumberField k] (σ : k ≃+* F) (τ : F →+* ℂ) :
    ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := by
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    ext x
    exact congrArg (fun f : F →+* ℂ => f (σ x)) h
  · intro h
    ext x
    have := congrArg (fun f : k →+* ℂ => f (σ.symm x)) h
    simpa using this

theorem uniq (π π' : Cusp F (Fin n)) (n0 : 0 < n)
    (h : ∀ᶠ v in cofinite, RamanujanSelberg.satR π v = RamanujanSelberg.satR π' v) : π = π' := by
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one F 1 1 (fun _ => n) (fun _ => n) (fun _ => π) (fun _ => π') (fun _ => n0) (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll F n π).unr, (LocalHarmonicAnalysis.flathAll F n π').unr] with v e a b
    obtain ⟨-, l, s, t⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F n π v
    obtain ⟨-, l', s', t'⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F n π' v
    obtain ⟨α, p⟩ := s.1 (a _ l)
    obtain ⟨α', p'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => p, fun _ => p', by simp only [← t α p, ← t' α' p', e]⟩)
  obtain ⟨_, u⟩ := k 0
  exact LocalHarmonicAnalysis.multiplicityOne₄ F n _ _ u

theorem setup (hd : AutomorphicRepComparison.ArchimedeanDictionary) (hm : FieldModelsExist) (ht : TrS) (ρ : AutomorphicRepresentation.Rep F n) (hc : ρ.Cuspidal) (hu : ρ.Unitary) :
    ∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* F) (e : RamanujanSelberg.G F n ≃ₜ* GK F n) (π : Cusp F (Fin n)) (π' : Cusp k (Fin n)),
      IsAdelicModelComparison e ∧ π.Unitary ∧ (∀ v a, ρ.HasSatakeParameters v a ↔ (π.loc v).Sph ∧ RamanujanSelberg.satR π v = a) ∧
      (∀ τ a, ρ.RecAt τ a ↔ InfPar (τ.comp σ.toRingHom) a (famC π')) ∧
      MatchI σ (famC π') π.parR π.parC ∧ ∀ t, (atEm (famC π') t).card = n := by
  obtain ⟨k, hk, ⟨σ⟩⟩ := hm.1 F
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
  obtain ⟨π, hO⟩ := AutomorphicRepComparison.dnR F n e he ρ hc
  obtain ⟨-, -, hU, -, -, hS, -⟩ := AutomorphicRepComparison.ofR F n e he hc.1 ρ π hO
  obtain ⟨π', hπ'⟩ := (ht k F σ n).1 π
  obtain ⟨m1, m2⟩ := hd.tr k F σ n π' π hπ'
  exact ⟨k, hk, σ, e, π, π', he, hU.1 hu, hS,
    fun τ a => hd.rc AutomorphicRepComparison.e0 AutomorphicRepComparison.e2 AutomorphicRepComparison.ofR k F σ n e ρ π π' τ a hc.1 he hO hπ', m1, m2⟩

theorem cusp_parameter_at_embedding_eq_parE (π : Cusp F (Fin n)) (τ : F →+* ℂ) : atK π.parR π.parC τ = π.parameterAtEmbedding τ := by
  unfold atK Cusp.parameterAtEmbedding
  split_ifs <;> rfl

theorem par_small (π : Cusp F (Fin n)) (n0 : 0 < n) (hU : π.Unitary) (τ : F →+* ℂ) : ∀ a ∈ π.parameterAtEmbedding τ, |a.2.re| < 1 / 2 := by
  obtain ⟨h1, h2⟩ := RankinSelbergTheory.Main.ms F n π n0 hU
  have c1 := fun w => h1 w _ ((LocalHarmonicAnalysis.parR_iff π w _).2 rfl)
  have c2 := fun w => h2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl)
  unfold Cusp.parameterAtEmbedding
  split_ifs with h h'
  · exact AutomorphicRepresentationsGL.ArchimedeanBaseChange.abs_re_lt_half_of_restrictReal (c1 _)
  · exact c2 _
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact c2 _ b hb

theorem parE_re_eq_zero_of_parR_of_parC (π : Cusp F (Fin n)) (h1 : ∀ w, ∀ a ∈ π.parR w, a.2 = 0) (h2 : ∀ w, ∀ a ∈ π.parC w, a.2.re = 0)
    (τ : F →+* ℂ) : ∀ a ∈ π.parameterAtEmbedding τ, a.2.re = 0 := by
  unfold Cusp.parameterAtEmbedding
  split_ifs with h h'
  · exact (TotallyRealAndCMFunctoriality.restrictRealComplex_re_eq_zero_iff _).2 (h1 _)
  · exact h2 _
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact h2 _ b hb

theorem inf_of (f : RamanujanSelberg.Form F) (π : Cusp F (Fin f.n)) (hs : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (RamanujanSelberg.satR π v))
    {τ : F →+* ℂ} {m : Multiset ℂ} (hi : RamanujanSelberg.HasInfinitesimalCharacter τ f.φ m) : m = π.inf τ := by
  obtain ⟨π₁, -, hL⟩ := RamanujanSelberg.down F f
  have u : π₁ = π := uniq π₁ π f.pos (by
    filter_upwards [hs] with v h
    exact ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F f.n f.φ π₁ v hL).1 _ h).2)
  rw [← u]
  exact (hL.2 τ m hi).symm

theorem inf_map (π : Cusp F (Fin n)) {τ : F →+* ℂ} {l : Fin n → ℤ} {u : Fin n → ℂ}
    (h : π.parameterAtEmbedding τ = Finset.univ.val.map fun i => (l i, u i)) : π.inf τ = Finset.univ.val.map fun a => u a + l a / 2 := by
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, h, pz, Multiset.map_map]
  rfl

end ArchimedeanWeilGroup.ReciprocityPlaceSetup
end
end
section
open NumberField Complex Filter Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.ReciprocityRepEigenvalues
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open RamanujanSelberg (GK GLFin IsAdelicModelComparison)
open RamanujanSelberg.AdelicModelIsomorphism (real_unique complex_unique no_real_complex jInf_conj)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem eig {e : RamanujanSelberg.G F n ≃ₜ* GK F n} {φ : RamanujanSelberg.G F n → ℂ} (h0 : φ ≠ 0) {s : RamanujanSelberg.G F n} {t : GK F n} {c d : ℂ} (hs : e s = t)
    (h1 : SymplecticTransfer.rt t (fun g => φ (e.symm g)) = d • fun g => φ (e.symm g)) (h2 : ∀ g, φ (g * s) = c * φ g) : c = d := by
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 h0
  have := congrFun h1 (e g)
  simp only [SymplecticTransfer.rt, Pi.smul_apply, smul_eq_mul, ← hs, ← map_mul, ContinuousMulEquiv.symm_apply_apply] at this
  rw [h2] at this
  exact mul_right_cancel₀ hg this

theorem isReal_of {τ : F →+* ℂ} (E : (InfinitePlace.mk τ).Completion ≃+* ℝ) : (InfinitePlace.mk τ).IsReal := by
  by_contra h
  exact no_real_complex E (ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.1 h))

theorem not_real_of {τ : F →+* ℂ} (E : (InfinitePlace.mk τ).Completion ≃+* ℂ) : ¬ (InfinitePlace.mk τ).IsReal :=
  fun h => no_real_complex (ringEquivRealOfIsReal h) E

theorem det_R (hc : ArchimedeanWeilGroup.CenInf) (hM : CyclicBaseChange.V.Mem) (f : RamanujanSelberg.Form F) {e : RamanujanSelberg.G F f.n ≃ₜ* GK F f.n} (he : IsAdelicModelComparison e) (π : Cusp F (Fin f.n))
    (hU : π.Unitary) (hs : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (RamanujanSelberg.satR π v)) {τ : F →+* ℂ} (E : (InfinitePlace.mk τ).Completion ≃+* ℝ)
    (x : (Quaternion ℝ)ˣ) (hx : ArchimedeanWeilGroup.InC x ∨ ArchimedeanWeilGroup.InJ x) (y : ℝˣ) (c : ℂ)
    (hy : y.val = x.val.re ^ 2 + x.val.imI ^ 2 - x.val.imJ ^ 2 - x.val.imK ^ 2)
    (hg : ∀ g, f.φ (g * RamanujanSelberg.infinitePlaceEmbedding _ E (RamanujanSelberg.blockScalarDiagonal f.n y)) = c * f.φ g) :
    c = ArchimedeanWeilGroup.realParameterDet (π.parR ⟨_, isReal_of E⟩) x := by
  have hr := isReal_of E
  obtain rfl : E = ringEquivRealOfIsReal hr := real_unique _ _
  have hm := hM F f.n π f.φ e f.pos hU he f.cusp hs
  have h1 := (hc F f.n π f.pos).1 ⟨_, hr⟩ x y hx hy _ hm
  obtain ⟨-, -, h3, -⟩ := RamanujanSelberg.isoB F f.n e he
  exact eig f.cusp.ne (h3 ⟨_, hr⟩ _) h1 hg

theorem chC_neg (l : ℤ) (u : ℂ) {z : ℂ} (hz : z ≠ 0) : ArchimedeanLanglandsParameter.complexQuasiCharacter (-l) u z = ArchimedeanLanglandsParameter.complexQuasiCharacter l u (star z) := by
  have n0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have : (z / ‖z‖)⁻¹ = star z / ‖z‖ := by
    rw [inv_div, div_eq_div_iff hz n0, ← sq, ← Complex.conj_mul' z]
    simp [mul_comm]
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, _root_.zpow_neg, ← _root_.inv_zpow, this, RCLike.star_def, Complex.norm_conj]

theorem cj_dia_apply_star (y : ℂˣ) : RamanujanSelberg.cj n (RamanujanSelberg.blockScalarDiagonal n y) = RamanujanSelberg.blockScalarDiagonal n (star y) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  by_cases h : a = b
  · subst h
    simp [RamanujanSelberg.cj, RamanujanSelberg.blockScalarDiagonal, diagonal]
  · simp [RamanujanSelberg.cj, RamanujanSelberg.blockScalarDiagonal, diagonal, h]

theorem det_C (hc : ArchimedeanWeilGroup.CenInf) (hM : CyclicBaseChange.V.Mem) (f : RamanujanSelberg.Form F) {e : RamanujanSelberg.G F f.n ≃ₜ* GK F f.n} (he : IsAdelicModelComparison e) (π : Cusp F (Fin f.n))
    (hU : π.Unitary) (hs : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (RamanujanSelberg.satR π v)) {τ : F →+* ℂ} (E : (InfinitePlace.mk τ).Completion ≃+* ℂ)
    (cE : Continuous E) (hE : ∀ x : F, E (algebraMap F _ x) = τ x)
    (x : (Quaternion ℝ)ˣ) (y : ℂˣ) (c : ℂ) (hx : x.val = y.val)
    (hg : ∀ g, f.φ (g * RamanujanSelberg.infinitePlaceEmbedding _ E (RamanujanSelberg.blockScalarDiagonal f.n y)) = c * f.φ g) :
    c = ArchimedeanWeilGroup.complexParameterDet (π.parameterAtEmbedding τ) x := by
  have hr := not_real_of E
  have hC := not_isReal_iff_isComplex.1 hr
  have hm := hM F f.n π f.φ e f.pos hU he f.cusp hs
  obtain ⟨-, -, -, h3, -⟩ := RamanujanSelberg.isoB F f.n e he
  have cE0 : Continuous (ringEquivComplexOfIsComplex hC) := (isometryEquivComplexOfIsComplex hC).continuous
  have e0 : ∀ x : F, ringEquivComplexOfIsComplex hC (algebraMap F _ x) = (InfinitePlace.mk τ).embedding x := fun a => extensionEmbedding_coe _ _
  have hxy : (⟨x.val.re, x.val.imI⟩ : ℂ) = y := Complex.ext (by rw [hx]; simp) (by rw [hx]; simp)
  by_cases h : τ = (InfinitePlace.mk τ).embedding
  · obtain rfl : E = ringEquivComplexOfIsComplex hC := complex_unique _ _ _ cE cE0 fun a => by rw [hE, e0, ← h]
    have h1 := (hc F f.n π f.pos).2 ⟨_, hC⟩ x y hx _ hm
    rw [Cusp.parameterAtEmbedding, dif_neg hr, if_pos h]
    exact eig f.cusp.ne (h3 ⟨_, hC⟩ _) h1 hg
  · have hτ : (InfinitePlace.mk τ).embedding = ComplexEmbedding.conjugate τ :=
      (InfinitePlace.embedding_mk_eq τ).resolve_left fun q => h q.symm
    obtain rfl : E = (ringEquivComplexOfIsComplex hC).trans starRingAut := complex_unique _ _ _ cE (Complex.continuous_conj.comp cE0) fun a => by
      rw [hE]
      show τ a = starRingEnd ℂ (ringEquivComplexOfIsComplex hC (algebraMap F _ a))
      rw [e0, hτ]
      simp [ComplexEmbedding.conjugate_coe_eq]
    have hg' : ∀ g, f.φ (g * RamanujanSelberg.infinitePlaceEmbedding _ (ringEquivComplexOfIsComplex hC) (RamanujanSelberg.blockScalarDiagonal f.n (star y))) = c * f.φ g := fun g => by
      rw [← cj_dia_apply_star, ← jInf_conj]; exact hg g
    have h1 := (hc F f.n π f.pos).2 ⟨_, hC⟩ (ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star y)) (star y) rfl _ hm
    have := eig f.cusp.ne (h3 ⟨_, hC⟩ _) h1 hg'
    rw [this, Cusp.parameterAtEmbedding, dif_neg hr, if_neg h]
    simp only [ArchimedeanWeilGroup.complexParameterDet, Multiset.map_map, Function.comp]
    have hz : (⟨(ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star y)).val.re, (ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star y)).val.imI⟩ : ℂ) = star (y : ℂ) :=
      Complex.ext (by simp) (by simp)
    simp only [hxy, hz]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    exact (chC_neg _ _ y.ne_zero).symm
end ArchimedeanWeilGroup.ReciprocityRepEigenvalues
end
end
