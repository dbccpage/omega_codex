import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Gln.Functoriality.SmallRank.LFunctions.Hecke.GaussianTheta
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfGlobalField
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
section
open NumberField Filter Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Cv
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl supp Cu)
def IsUnitaryLocalCharacter {x : Pt} (χ : Chr x) : Prop := ∀ z, ‖(χ z : ℂ)‖ = 1
def CogdellPiatetskiShapiroConverseUnitary : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (S : Finset (AutomorphicTensorProduct.Pl k)) (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (φ : CD S (n + 1))
  (ω : Hecke k) (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)) (x₀ : ℝ), 2 ≤ n → S.Nonempty → UH ω →
  (∀ v ∉ S, IrrM (ψv v) (φ.D v) ∧ IsUnitaryLocalCharacter (ccM ((φ.D v).bind supp))) → TotallyRealFunctoriality.WhittakerFamily ω 𝒲 → TotallyRealFunctoriality.IsNiceForAllTwists t φ 𝒲 x₀ →
  ∃ A : Isob k, rank A = n + 1 ∧ ∀ v ∉ S, isobaricSupport A v = (φ.D v).bind supp
def CogdellPiatetskiShapiroRankTwoUnitary : Prop := ∀ (k : Fld) [NumberField k] (S : Finset (AutomorphicTensorProduct.Pl k)) (φ : CD S 2) (ω : Hecke k) (α x₀ : ℝ)
  (𝒲R : RP k → Set (GL (Fin 2) ℝ → ℂ)) (𝒲C : CP k → Set (GL (Fin 2) ℂ → ℂ)) γR γC, S.Nonempty → 0 ≤ α → α < 1 / 2 → UH ω →
  (∀ v ∉ S, IrrM (ψv v) (φ.D v) ∧ IsUnitaryLocalCharacter (ccM ((φ.D v).bind supp))) →
  (∀ w, LocW (ω.re w) α (𝒲R w) ∧ ∀ e (t : ℝ), FEk α (𝒲R w) (chR e (t * I)) (chR e (-(t * I))) (γR w e t)) →
  (∀ w, LocW (ω.co w) α (𝒲C w) ∧ ∀ l (t : ℝ), FEk α (𝒲C w) (chC l (t * I)) (chC (-l) (-(t * I))) (γC w l t)) →
  Nice2 φ α x₀ γR γC → ∃ A : Isob k, rank A = 2 ∧ ∀ v ∉ S, isobaricSupport A v = (φ.D v).bind supp
abbrev LocalParameterFamily (K : Fld) [NumberField K] : Type := ∀ v : AutomorphicTensorProduct.Pl K, Par (ptV K v)
def HasUnitaryDeterminant {x : Pt} (φ : Par x) : Prop := (φ.map fun a => ((locOf x).dim a.1 : ℝ) * a.2).sum = 0
def IsPar {K : Fld} [NumberField K] (m : ℕ) (Θ : PrimeIndexedFunctionSystem) (φ : LocalParameterFamily K) : Prop :=
  (∀ v, LocalLanglandsCorrespondence.SmP (φ v) ∧ HasUnitaryDeterminant (φ v) ∧ parameterDim (l := locOf _) (φ v) = m ∧ chP _ (φ v) = Θ (ptV K v).P) ∧ ∀ᶠ v in cofinite, Unr (l := locOf _) (φ v)
def CvP : Prop := Cyc fun K K₁ _ _ p _ _ _ C => ∀ (F : Fld) [NumberField F] (h : F ≤ K) (S : CF K) (S₁ : Isob K₁) (Θ : PrimeIndexedFunctionSystem),
  Adm K → S.f.Unitary → AutomorphicTensorProduct.Unit S₁ → WBC C.le {S} S₁ → IsFlatSystem F K K₁ S₁ Θ → ∃ φ : LocalParameterFamily K, IsPar S.rk Θ φ ∧
    (∀ v, SplitIn C.le v → φ v = S.f.par (ptV K v)) ∧ (S.rk = 1 → ∀ ω : Hecke K, S = cf ω.cusp one_pos → ∀ v, ∃ χ : Chr (ptV K v),
      Continuous χ ∧ IsUnitaryLocalCharacter χ ∧ φ v = parameterOfQuasicharacter _ χ ∧ χ ^ p = lch ω v ^ p)
def IsLocalDatumOfParameter (x : Pt) (ψ : AddChar x.K Circle) (φ : Par x) (D : Multiset (Cl x)) : Prop := AllClassesGenericPosDim ψ D ∧ rk D = parameterDim (l := locOf x) φ ∧ IrrM ψ D ∧
  AllCuspidal (D.bind supp) ∧ ((D.bind supp).map (LocalLanglandsCorrespondence.wc x)).sum = chP x φ ∧ (HasUnitaryDeterminant φ → IsUnitaryLocalCharacter (ccM (D.bind supp))) ∧
  (Unr (l := locOf x) φ → ∀ a ∈ D, ∃ z : ℂ, |z.re| ≤ 1 ∧ a = BaseChangeAndInduction.ch (nu x z)) ∧
  ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n → ρ.Good → Generic ρ ψ → (∀ a ∈ rec' x _ ρ, a.2 = 0) → ∀ (P Pd : Cl x → Polynomial ℂ) (ε : Cl x → ℂ → ℂ),
    (∀ a ∈ D, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ a.out.2 ψ (P a) (Pd a) (ε a)) → ∀ s : ℂ,
      (D.map fun a => evq x.v (P a) s).prod = ParameterLFactorInv (l := locOf x) (tenP (rec' x _ ρ) φ) s ∧
      (D.map fun a => evq x.v (Pd a) s).prod = ParameterLFactorInv (l := locOf x) (dualP (tenP (rec' x _ ρ) φ)) s ∧
      (D.map fun a => ε a s).prod = epsPsi x ψ (tenP (l := locOf x) (rec' x _ ρ) φ) s
def SmallParameterDatumExists : Prop := ∀ (x : Pt) (ψ : AddChar x.K Circle) (φ : Par x), GoodPsi x ψ → LocalLanglandsCorrespondence.SmP φ → ∃ D, IsLocalDatumOfParameter x ψ φ D
def TpE {K : Fld} [NumberField K] (σ : CF K) : Prop := CMBaseChange.IsTemperedAlmostEverywhere₃ {σ} ∧ TotallyRealFunctoriality.TpA σ.f ∧ ∀ v, ∀ a ∈ σ.f.par (ptV K v), a.2 = 0
def TpS : Prop := ∀ (K : Fld) [NumberField K], Adm K → IsTotallyComplex K → ∃ (N : Fld) (_ : NumberField N), K ≤ N ∧
  ∀ (p : AutomorphicTensorProduct.Pl UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0) (σ : CF K), SplitIn (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le N) p → σ.f.Unitary → (∀ w, und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) w = p → Cu (localComponentClass σ.f w)) → TpE σ
def LocalFactorInductivity : Prop := ForallFieldExtensions fun F K _ _ h => ∃ lam : AutomorphicTensorProduct.Pl F → ℂ, (∀ v, lam v ≠ 0) ∧ (∀ᶠ v in cofinite, lam v = 1) ∧ ∀ (φ : LocalParameterFamily K) (m : ℕ) v,
  (∀ w, parameterDim (l := locOf _) (φ w) = m) → dualP (l := locOf _) (indFin h φ v) = indFin h (fun w => dualP (l := locOf _) (φ w)) v ∧ ∀ s,
    ParameterLFactorInv (l := locOf _) (indFin h φ v) s = ∏ w ∈ ov h v, ParameterLFactorInv (l := locOf _) (φ w) s ∧
    epsPsi _ (ψv v) (indFin h φ v) s = lam v ^ m * ∏ w ∈ ov h v, epsPsi _ (ψv w) (φ w) s
section
variable {K : Fld} [NumberField K]
def tp (σ : CF K) (φ : LocalParameterFamily K) : LocalParameterFamily K := fun v => tenP (l := locOf _) (σ.f.par (ptV K v)) (φ v)
def gI {m n : ℕ} (l : CP K → Fin m → ℤ) (z : CP K → Fin m → ℂ) (l' : CP K → Fin n → ℤ) (z' : CP K → Fin n → ℂ) (s : ℂ) : ℂ :=
  ∏ w, ∏ i, ∏ j, gC (l w i + l' w j) (z w i + z' w j) s
def IsEntireWithFunctionalEquation₂ (ψ : LocalParameterFamily K) (c : ℂ) (g : ℂ → ℂ) : Prop := ∃ E Ed : ℂ → ℂ, Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly Ed ∧
  (∀ s : ℂ, 2 ≤ s.re → HasProd (fun v => (ParameterLFactorInv (l := locOf _) (ψ v) s)⁻¹) (E s) ∧
    HasProd (fun v => (ParameterLFactorInv (l := locOf _) (dualP (ψ v)) s)⁻¹) (Ed s)) ∧
  (∀ᶠ v in cofinite, ∀ s, epsPsi _ (ψv v) (ψ v) s = 1) ∧ MeromorphicEq E fun s => c * g s * (∏ᶠ v, epsPsi _ (ψv v) (ψ v) s) * Ed (1 - s)
end
def GlobalFunctionalEquationOfPair : Prop := ForallFieldExtensions fun F K _ _ h => IsTotallyComplex F → ∀ n : ℕ, ∃ c : ℂ, c ≠ 0 ∧ ∀ (S σ : CF K) (Θ : PrimeIndexedFunctionSystem) (φ : LocalParameterFamily K) e u l z e' u' l' z',
  S.rk * σ.rk = n → S.f.Unitary → σ.f.Unitary → IsCharacterSystem K S.rk Θ → IsPar S.rk Θ φ → TpE σ → RealizesInducedTensor F h S Θ σ →
  RankinSelbergTheory.Ind S.f e u l z → RankinSelbergTheory.Ind σ.f e' u' l' z' →
  (∃ v, SplitIn h v ∧ ∀ w, und h w = v → ∀ a ∈ tp σ φ w, ¬ IsUnramifiedIrreducible a.1.1) → IsEntireWithFunctionalEquation₂ (tp σ φ) c (gI l z l' z')
def MonomialLocalFactor : Prop := ∀ (K : Fld) [NumberField K] (u : AutomorphicTensorProduct.Pl K) (φ : Par (ptV K u)), Unr (l := locOf _) φ →
  (∀ (n : ℕ) (t : SimpleTraceFormula.SimpleSupercuspidalType u n), 2 ≤ n → ∃ (c : ℂ) (f : ℤ), c ≠ 0 ∧ ∀ (ρ : Rp (GLv (Fin n) u)) (l : ℂ), ρ.Good → t.In ρ l →
    (∀ a ∈ tenP (l := locOf _) (rec' (ptV K u) _ ρ) φ, ¬ IsUnramifiedIrreducible a.1.1) ∧
    ∀ s, epsPsi _ (ψv u) (tenP (l := locOf _) (rec' (ptV K u) _ ρ) φ) s = c * (l * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f) ∧
  (∀ lam : Chr (ptV K u), Continuous lam → (∃ y : (ptV K u).Kˣ, ‖(y : (ptV K u).K)‖ = 1 ∧ lam y ≠ 1) → ∃ (c : ℂ) (f : ℤ), c ≠ 0 ∧
    ∀ μ : Chr (ptV K u), Continuous μ → (∀ y : (ptV K u).Kˣ, ‖(y : (ptV K u).K)‖ = 1 → μ y = 1) →
      (∀ a ∈ tenP (l := locOf _) (parameterOfQuasicharacter _ (lam * μ)) φ, ¬ IsUnramifiedIrreducible a.1.1) ∧
      ∀ s, epsPsi _ (ψv u) (tenP (l := locOf _) (parameterOfQuasicharacter _ (lam * μ)) φ) s = c * ((μ (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f) ∧
  ∀ ψ : Par (ptV K u), (∀ a ∈ ψ, ¬ IsUnramifiedIrreducible a.1.1) → ∀ s, ParameterLFactorInv (l := locOf _) ψ s = 1 ∧ ParameterLFactorInv (l := locOf _) (dualP ψ) s = 1
def SupportsToSystems : Prop := ∀ (K : Fld) [NumberField K] (m : ℕ) (Θ : PrimeIndexedFunctionSystem) (φ : LocalParameterFamily K) (A : Isob K) (v : AutomorphicTensorProduct.Pl K) (D : Multiset (Cl (ptV K v))),
  IsCharacterSystem K m Θ → IsPar m Θ φ → IsLocalDatumOfParameter _ (ψv v) (φ v) D → isobaricSupport A v = D.bind supp → ∀ P hP, (PolarisedDeformation.pt K P hP).v = v → wS A P = Θ P
def ConverseRankGeThree : Prop := CvS fun F K _ _ h _ S Θ => 3 ≤ S.rk →
  (∀ σ : CF K, σ.f.Unitary → σ.rk + 1 = S.rk → CMBaseChange.IsTemperedAlmostEverywhere₃ {σ} → RealizesInducedTensor F h S Θ σ) → ∀ T : Finset (AutomorphicTensorProduct.Pl K), IsAutomorphicAwayFrom Θ T
def ConverseRankTwo : Prop := CvS fun F K _ _ h _ S Θ => S.rk = 2 →
  (∀ σ : CF K, σ.f.Unitary → σ.rk + 1 = S.rk → CMBaseChange.IsTemperedAlmostEverywhere₃ {σ} → RealizesInducedTensor F h S Θ σ) → ∀ T : Finset (AutomorphicTensorProduct.Pl K), IsAutomorphicAwayFrom Θ T
section
variable {K : Fld} [NumberField K]
structure D1 (K : Fld) [NumberField K] where
  p : ℕ
  U : Finset (AutomorphicTensorProduct.Pl K)
  ω : Hecke K
  χ : ∀ v : AutomorphicTensorProduct.Pl K, Chr (ptV K v)
  lam : Hecke K
  pp : p.Prime
  tc : IsTotallyComplex K
  uh : UH ω
  ne : U.Nonempty
  loc : ∀ v, Continuous (χ v) ∧ IsUnitaryLocalCharacter (χ v) ∧ χ v ^ p = lch ω v ^ p
  unr : ∀ᶠ v in cofinite, ∀ y : (ptV K v).Kˣ, ‖(y : (ptV K v).K)‖ = 1 → χ v y = 1
  atU : ∀ u ∈ U, χ u = lch ω u ∧ ω.Unr u ∧ ¬ lam.Unr u
  fin : Fin0 lam ∧ UH lam
  nice : ∃ c : ℂ, c ≠ 0 ∧ ∀ (μ : Hecke K) e t l r e' t' l' r', G0 p μ → (∀ u ∈ U, μ.Unr u) → AtInf ω e t l r → AtInf μ e' t' l' r' →
    IsEntireWithFunctionalEquation₂ (fun v => parameterOfQuasicharacter _ (χ v * lch lam v * lch μ v)) c fun s => ∏ w, gC (l w + l' w) (((r w + r' w : ℝ) : ℂ) * I) s
def un (v : AutomorphicTensorProduct.Pl K) (a : Kˣ) : (ptV K v).Kˣ := Units.map (AdelicSymplecticBasics.toV v).toMonoidHom a
def D1.val (D : D1 K) (a : Kˣ) : ℂ := ∏ᶠ v, ((D.χ v / lch D.ω v) (un v a) : ℂ)
def complexPlaceEmbedding (w : CP K) (a : K) : ℂ := coE w a
def D1.Test (D : D1 K) (Φ : CP K → ℂ → ℂ) : Prop := ∀ w, ContDiff ℝ (⊤ : ℕ∞) (Φ w) ∧ HasCompactSupport (Φ w) ∧ 0 ∉ tsupport (Φ w) ∧
  ∀ (ζ : ℂˣ) x, ζ ^ D.p = 1 → Φ w (ζ * x) * (D.ω.co w ζ : ℂ) = Φ w x
def ComplexFourierTransform (f : ℂ → ℂ) (y : ℂ) : ℂ := ∫ x : ℂ, f x * cexp (2 * Real.pi * I * (2 * (x * y).re : ℝ))
def nr (v : AutomorphicTensorProduct.Pl K) (a : K) : ℝ := ‖AdelicSymplecticBasics.toV v a‖
def D1.SummationFormula (D : D1 K) : Prop := ∀ Φ : CP K → ℂ → ℂ, D.Test Φ → ∃ (M k : ℕ) (C : ℝ) (ε ε' : ℤˣ), 0 < M ∧ ∀ N : ℕ, 0 < N → (∀ u ∈ D.U, nr u (N : K) = 1) →
  ∃ B : K → ℂ, (∀ b, ‖B b‖ ≤ C / (N : ℝ) ^ Module.finrank ℚ K ∧ (B b ≠ 0 → IsIntegral ℤ ((N * M : ℕ) * b))) ∧
    ∀ r : Kˣ, (∀ u ∈ D.U, nr u ((r : K) - 1) ≤ (SymplecticTransfer.qv u)⁻¹ ^ k) →
      (∑' a : {a : Kˣ // (∀ u ∈ D.U, nr u (a : K) = 1) ∧ ∀ v ∉ D.U, nr v ((a : K) - (r : K)) ≤ nr v (N : K)},
          (∏ w, Φ w (complexPlaceEmbedding w (a.1 : K))) * D.val a.1 * ∏ u ∈ D.U, ((lch D.lam u (un u a.1))⁻¹ : ℂˣ)) =
        ∑' b : K, B b * (∏ w, ComplexFourierTransform (Φ w) (((ε : ℤ) : ℂ) * complexPlaceEmbedding w b)) * cexp (2 * Real.pi * I * (ε' : ℤ) * ∑ w, (2 * (complexPlaceEmbedding w ((r : K) * b)).re : ℝ))
end
def G1A : Prop := ∀ (K : Fld) [NumberField K] (D : D1 K), D.SummationFormula
def G1B : Prop := ∀ (K : Fld) [NumberField K] (D : D1 K), D.SummationFormula → ∃ ω' : Hecke K, ∀ v ∉ D.U, lch ω' v = D.χ v
end SolubleTowers.Cv
end
end
section
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical FourierTransform SchwartzMap ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Cv.E
open AutomorphicRepresentationsGL
theorem complexFourierTransform_eq (f : ℂ → ℂ) (y : ℂ) : ComplexFourierTransform f y = 𝓕 f (-(2 * conj y)) := by
  rw [ComplexFourierTransform, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : -(inner ℝ x (-(2 * conj y))) = 2 * (x * y).re := by
    simp [Complex.inner]; ring
  simp only [e, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [mul_comm]; congr 2; push_cast; ring
theorem FC_rapid_decay_of_smooth_compactSupport {f : ℂ → ℂ} (h1 : ContDiff ℝ (⊤ : ℕ∞) f) (h2 : HasCompactSupport f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, (1 + ‖y‖) ^ n * ‖ComplexFourierTransform f y‖ ≤ C := by
  let g : 𝓢(ℂ, ℂ) := h2.toSchwartzMap h1
  let G : 𝓢(ℂ, ℂ) := 𝓕 g
  refine ⟨2 ^ n * ((Finset.Iic (n, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ)) G, by positivity, fun y => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (n, 0)) le_rfl le_rfl G (-(2 * conj y))
  have e : ComplexFourierTransform f y = G (-(2 * conj y)) := by
    rw [complexFourierTransform_eq]; rfl
  rw [norm_iteratedFDeriv_zero, ← e] at h
  refine le_trans ?_ h
  have : ‖-(2 * conj y)‖ = 2 * ‖y‖ := by simp
  rw [this]
  gcongr
  linarith [norm_nonneg y]
variable {K : CharactersWithLocalConditions.Fld} [NumberField K]
section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable (s : Finset (CP K)) (hs : ∀ w, w ∈ s)
include hs
theorem mix_le (tc : IsTotallyComplex K) (x : K) : ‖mixedEmbedding K x‖ ≤ ∏ w ∈ s, (1 + ‖complexPlaceEmbedding w x‖) := by
  have pos : 0 ≤ ∏ w ∈ s, (1 + ‖complexPlaceEmbedding w x‖) := Finset.prod_nonneg fun _ _ => by positivity
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg pos).2 fun w => absurd w.2 ?_) ((pi_norm_le_iff_of_nonneg pos).2 fun w => ?_)
  · exact InfinitePlace.not_isReal_iff_isComplex.2 (tc.isComplex w.1)
  · have e : (mixedEmbedding K x).2 w = complexPlaceEmbedding w x := rfl
    rw [e]
    have h : ∏ w' ∈ s, (if w' = w then 1 + ‖complexPlaceEmbedding w x‖ else 1) ≤ ∏ w' ∈ s, (1 + ‖complexPlaceEmbedding w' x‖) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by split_ifs <;> positivity) fun w' _ => ?_
      split_ifs with c
      · rw [c]
      · linarith [norm_nonneg (complexPlaceEmbedding w' x)]
    simp only [Finset.prod_ite_eq', hs, if_true] at h
    linarith
theorem summable_norm_mul_prod_FC (tc : IsTotallyComplex K) {Φ : CP K → ℂ → ℂ}
    (h : ∀ w, ContDiff ℝ (⊤ : ℕ∞) (Φ w) ∧ HasCompactSupport (Φ w)) (B : K → ℂ) (C0 : ℝ) (D : ℕ) (D0 : 0 < D)
    (hB : ∀ b, ‖B b‖ ≤ C0) (hI : ∀ b, B b ≠ 0 → IsIntegral ℤ ((D : K) * b)) (ε : ℤˣ) :
    Summable fun b : K => ‖B b * ∏ w ∈ s, ComplexFourierTransform (Φ w) (((ε : ℤ) : ℂ) * complexPlaceEmbedding w b)‖ := by
  have good : ClassFieldsTheory.Th.Good B := ⟨⟨D, D0, fun x hx => ⟨⟨_, hI x hx⟩, rfl⟩⟩, C0, hB⟩
  set n : ℕ := Module.finrank ℚ K + 1 with hn
  have hb : (Module.finrank ℚ K : ℝ) < (n : ℝ) := by rw [hn]; push_cast; linarith
  choose C C0' hC using fun w => FC_rapid_decay_of_smooth_compactSupport (h w).1 (h w).2 n
  have key : ∀ x : K, x ≠ 0 → ‖B x * ∏ w ∈ s, ComplexFourierTransform (Φ w) (((ε : ℤ) : ℂ) * complexPlaceEmbedding w x)‖ ≤
      (∏ w ∈ s, C w) * (‖B x‖ * ‖mixedEmbedding K x‖ ^ (-(n : ℝ))) := fun x hx => by
    have m0 : 0 < ‖mixedEmbedding K x‖ := norm_pos_iff.2 ((map_ne_zero _).2 hx)
    have e1 : ∀ w, ‖((ε : ℤ) : ℂ) * complexPlaceEmbedding w x‖ = ‖complexPlaceEmbedding w x‖ := fun w => by
      rw [norm_mul]
      have : ‖((ε : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or ε with e | e <;> simp [e]
      rw [this, one_mul]
    have e2 : (∏ w ∈ s, (1 + ‖complexPlaceEmbedding w x‖)) ^ n * ‖∏ w ∈ s, ComplexFourierTransform (Φ w) (((ε : ℤ) : ℂ) * complexPlaceEmbedding w x)‖ ≤ ∏ w ∈ s, C w := by
      rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => ?_
      have := hC w (((ε : ℤ) : ℂ) * complexPlaceEmbedding w x)
      rwa [e1] at this
    have e3 : ‖mixedEmbedding K x‖ ^ n * ‖∏ w ∈ s, ComplexFourierTransform (Φ w) (((ε : ℤ) : ℂ) * complexPlaceEmbedding w x)‖ ≤ ∏ w ∈ s, C w :=
      le_trans (by gcongr; exact mix_le s hs tc x) e2
    rw [Real.rpow_neg m0.le, Real.rpow_natCast, norm_mul]
    have e4 : ‖∏ w ∈ s, ComplexFourierTransform (Φ w) (((ε : ℤ) : ℂ) * complexPlaceEmbedding w x)‖ ≤ (∏ w ∈ s, C w) * (‖mixedEmbedding K x‖ ^ n)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact e3
    calc _ ≤ ‖B x‖ * ((∏ w ∈ s, C w) * (‖mixedEmbedding K x‖ ^ n)⁻¹) := by gcongr
      _ = _ := by ring
  refine Summable.of_norm_bounded_eventually ((good.sum hb).mul_left (∏ w ∈ s, C w)) ?_
  filter_upwards [(Set.finite_singleton (0 : K)).eventually_cofinite_notMem] with x hx
  rw [norm_norm]
  exact key x hx
end
theorem bump_ex (p : ℕ) [NeZero p] (c : ℂˣ →* ℂˣ) : ∃ Φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ HasCompactSupport Φ ∧ 0 ∉ tsupport Φ ∧
    (∀ (ζ : ℂˣ) x, ζ ^ p = 1 → Φ (ζ * x) * (c ζ : ℂ) = Φ x) ∧ Φ 1 = 1 ∧ ∀ x, Φ x ≠ 0 → ‖x‖ ≤ 2 := by
  letI : Fintype (rootsOfUnity p ℂ) := Fintype.ofFinite _
  let f : rootsOfUnity p ℂ → ℝ := fun ζ => if ζ = 1 then 1 / 2 else min (1 / 2) ‖((ζ : ℂˣ) : ℂ) - 1‖
  obtain ⟨ζ₀, hζ₀⟩ := Finite.exists_min f
  have f0 : ∀ ζ, 0 < f ζ := fun ζ => by
    simp only [f]
    split_ifs with h
    · norm_num
    · refine lt_min (by norm_num) (norm_pos_iff.2 (sub_ne_zero.2 fun e => h ?_))
      exact Subtype.ext (Units.ext e)
  have f1 : ∀ ζ, f ζ ≤ 1 / 2 := fun ζ => by
    simp only [f]
    split_ifs with h
    · exact le_rfl
    · exact min_le_left _ _
  set δ := f ζ₀ with hδ
  have δ0 : 0 < δ := f0 ζ₀
  have δ1 : δ ≤ 1 / 2 := f1 ζ₀
  have δ2 : ∀ ζ : rootsOfUnity p ℂ, ζ ≠ 1 → δ ≤ ‖((ζ : ℂˣ) : ℂ) - 1‖ := fun ζ h => by
    have := hζ₀ ζ
    simp only [f, if_neg h] at this
    exact this.trans (min_le_right _ _)
  let β : ContDiffBump (1 : ℂ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let Φ : ℂ → ℂ := fun x => ∑ ζ : rootsOfUnity p ℂ, ((c ζ : ℂˣ) : ℂ) * (β (((ζ : ℂˣ) : ℂ) * x) : ℂ)
  have nz : ∀ ζ : rootsOfUnity p ℂ, ‖((ζ : ℂˣ) : ℂ)‖ = 1 := fun ζ =>
    Complex.norm_eq_one_of_pow_eq_one (by rw [← Units.val_pow_eq_pow_val, (_root_.mem_rootsOfUnity _ _).1 ζ.2, Units.val_one]) (NeZero.ne p)
  have hne : ∀ x, Φ x ≠ 0 → ∃ ζ : rootsOfUnity p ℂ, ‖((ζ : ℂˣ) : ℂ) * x - 1‖ < δ := fun x hx => by
    obtain ⟨ζ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    refine ⟨ζ, ?_⟩
    have : β (((ζ : ℂˣ) : ℂ) * x) ≠ 0 := fun e => h (by simp [e])
    have m : ((ζ : ℂˣ) : ℂ) * x ∈ Function.support β := this
    rw [β.support_eq] at m
    simpa [dist_eq_norm] using m
  have hb : ∀ x, Φ x ≠ 0 → ‖x‖ ≤ 2 := fun x hx => by
    obtain ⟨ζ, h⟩ := hne x hx
    have e : ‖((ζ : ℂˣ) : ℂ) * x‖ = ‖x‖ := by rw [norm_mul, nz, one_mul]
    have := norm_sub_norm_le (((ζ : ℂˣ) : ℂ) * x) 1
    rw [e, norm_one] at this
    linarith
  refine ⟨Φ, ContDiff.sum fun ζ _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (β.contDiff.comp (contDiff_const.mul contDiff_id))), ?_, ?_, ?_, ?_, hb⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2) fun x hx => ?_
    simpa using hb x hx
  · rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    by_contra c'
    obtain ⟨ζ, h⟩ := hne x c'
    have e : ‖((ζ : ℂˣ) : ℂ) * x‖ = ‖x‖ := by rw [norm_mul, nz, one_mul]
    have h2 := norm_sub_norm_le 1 (((ζ : ℂˣ) : ℂ) * x)
    rw [e, norm_one, norm_sub_rev] at h2
    have : ‖x‖ < 1 / 2 := by simpa using hx
    linarith
  · intro ξ x hξ
    let ξ' : rootsOfUnity p ℂ := ⟨ξ, (_root_.mem_rootsOfUnity _ _).2 hξ⟩
    simp only [Φ, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight ξ') _ _ fun ζ => ?_
    have e1 : (((ζ * ξ' : rootsOfUnity p ℂ) : ℂˣ) : ℂ) = ((ζ : ℂˣ) : ℂ) * ξ := rfl
    have e2 : c ((ζ * ξ' : rootsOfUnity p ℂ) : ℂˣ) = c ζ * c ξ := map_mul _ _ _
    simp only [Equiv.coe_mulRight, e1, e2, Units.val_mul]
    rw [mul_assoc (((ζ : ℂˣ) : ℂ))]
    ring
  · simp only [Φ]
    rw [Finset.sum_eq_single 1]
    · have : β 1 = 1 := β.one_of_mem_closedBall (by simp [β]; positivity)
      simp [this]
    · intro ζ _ h
      have : β ((ζ : ℂˣ) : ℂ) = 0 := by
        refine Function.notMem_support.1 fun m => ?_
        rw [β.support_eq] at m
        have : ‖((ζ : ℂˣ) : ℂ) - 1‖ < δ := by simpa [dist_eq_norm] using m
        exact absurd this (not_lt.2 (δ2 ζ h))
      simp [this]
    · simp
end SolubleTowers.Cv.E
end
end
section
open NumberField Filter Topology WithZero IsDedekindDomain
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Cv.E
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions
variable {K : CharactersWithLocalConditions.Fld} [NumberField K]
lemma le_exp_neg_one {a : WithZero (Multiplicative ℤ)} (h : a < 1) : a ≤ exp (-1 : ℤ) := by
  obtain rfl | h0 := eq_or_ne a 0
  · simp
  rw [← exp_log h0] at h ⊢
  rw [← exp_zero, exp_lt_exp] at h
  exact exp_le_exp.2 (by omega)
lemma nr_le_one (v : AdelicSymplecticBasics.Pl K) (x : K) : nr v x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  show ‖AdelicSymplecticBasics.toV v x‖ ≤ 1 ↔ _
  rw [Valued.toNormedField.norm_le_one_iff]
  show Valued.v (algebraMap K (FinitePlaceCompletion v) x) ≤ 1 ↔ _
  rw [val_alg]
lemma nr_mul (v : AdelicSymplecticBasics.Pl K) (x y : K) : nr v (x * y) = nr v x * nr v y := by
  simp [nr, map_mul]
lemma nr_pos (v : AdelicSymplecticBasics.Pl K) {x : K} (h : x ≠ 0) : 0 < nr v x := by
  simp [nr, h]
theorem mem_O (x : K) (h : ∀ v, nr v x ≤ 1) : ∃ y : 𝓞 K, (y : K) = x := by
  obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x fun v => (nr_le_one v x).1 (h v)
  exact ⟨y, hy⟩
theorem eq_of_close (tc : IsTotallyComplex K) {N : ℕ} (hN : 4 < N) {a r : K} (h1 : ∀ v, nr v (a - r) ≤ nr v (N : K))
    (h2 : ∀ w, ‖complexPlaceEmbedding w a - complexPlaceEmbedding w r‖ ≤ 4) : a = r := by
  have N0 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨y, hy⟩ := mem_O ((a - r) / (N : K)) fun v => by
    have e : nr v (a - r) = nr v ((a - r) / (N : K)) * nr v (N : K) := by
      rw [← nr_mul, div_mul_cancel₀ _ N0]
    have := h1 v
    rw [e] at this
    exact (mul_le_iff_le_one_left (nr_pos v N0)).1 this
  by_contra hne
  have y0 : y ≠ 0 := by
    rintro rfl
    have : (a - r) / (N : K) = 0 := by rw [← hy]; simp
    rw [div_eq_zero_iff, or_iff_left N0, sub_eq_zero] at this
    exact hne this
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have lt : ∀ z : InfinitePlace K, z (y : K) < 1 := fun z => by
    let w : CP K := ⟨z, tc.isComplex z⟩
    have e1 : z (y : K) = ‖complexPlaceEmbedding w (y : K)‖ := (InfinitePlace.norm_embedding_eq z _).symm
    have e2 : complexPlaceEmbedding w (y : K) = (complexPlaceEmbedding w a - complexPlaceEmbedding w r) / N := by
      rw [hy]; simp [complexPlaceEmbedding, map_sub, map_div₀]
    have N1 : (4 : ℝ) < N := by exact_mod_cast hN
    rw [e1, e2, norm_div, Complex.norm_natCast, div_lt_one (by linarith)]
    exact lt_of_le_of_lt (h2 w) N1
  exact absurd (InfinitePlace.one_le_of_lt_one (w := w₀) y0 fun z _ => lt z) (not_le.2 (lt w₀))
section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
theorem cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : CP K → ℂ, ∃ c : 𝓞 K, ∀ w, ‖y w - complexPlaceEmbedding w (c : K)‖ ≤ C := by
  let b := mixedEmbedding.latticeBasis K
  refine ⟨∑ i, ‖b i‖, by positivity, fun y => ?_⟩
  let Y : mixedEmbedding.mixedSpace K := (0, y)
  have h := ZSpan.norm_fract_le b Y
  obtain ⟨c, hc⟩ := (mixedEmbedding.mem_span_latticeBasis K).1 (ZSpan.floor b Y).2
  refine ⟨c, fun w => le_trans ?_ h⟩
  have e : (ZSpan.fract b Y).2 w = y w - complexPlaceEmbedding w (c : K) := by
    have : ZSpan.fract b Y = Y - mixedEmbedding K (c : K) := by
      rw [ZSpan.fract]
      exact congrArg (Y - ·) hc.symm
    rw [this]; rfl
  rw [← e]
  exact (norm_le_pi_norm (ZSpan.fract b Y).2 w).trans (by rw [Prod.norm_def]; exact le_max_right _ _)
end
theorem near (U : Finset (AdelicSymplecticBasics.Pl K)) {k : ℕ} (hk : 0 < k) (z : CP K → ℂ) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ s : K, (∀ u ∈ U, u.valuation K s = 1 ∧ u.valuation K (s - 1) ≤ exp (-(k : ℤ))) ∧ ∀ w, ‖complexPlaceEmbedding w s - z w‖ < δ := by
  obtain ⟨C, C0, hC⟩ := cover (K := K)
  let M₀ : ℕ := ∏ u ∈ U, Ideal.absNorm u.asIdeal
  have M0 : 0 < M₀ := Finset.prod_pos fun v _ => Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  let m : ℕ := M₀ ^ k
  have m0 : 0 < m := pow_pos M0 k
  obtain ⟨j, hj⟩ := exists_nat_gt (C / δ)
  let n : ℕ := 1 + m * j
  have n0 : 0 < n := by simp [n]
  have mK : (m : K) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  have nK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
  obtain ⟨c, hc⟩ := hC fun w => ((n : ℂ) / m) * (z w - 1)
  refine ⟨1 + (m : K) / n * c, fun u hu => ?_, fun w => ?_⟩
  · have hM : u.valuation K (M₀ : K) ≤ exp (-1 : ℤ) := by
      refine le_exp_neg_one ?_
      rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_lt_one_iff_mem]
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : AdelicSymplecticBasics.Pl K => Ideal.absNorm v.asIdeal) hu
      simp only [M₀, hc]; push_cast
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have hm : u.valuation K (m : K) ≤ exp (-(k : ℤ)) := by
      simp only [m, Nat.cast_pow, map_pow]
      refine (pow_le_pow_left' hM k).trans (le_of_eq ?_)
      rw [← WithZero.exp_nsmul]; simp
    have e1 : exp (-(k : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [← exp_zero, exp_lt_exp]; omega
    have hI : ∀ a : 𝓞 K, u.valuation K (a : K) ≤ 1 := fun a => HeightOneSpectrum.valuation_le_one u a
    have hN : ∀ a : ℕ, u.valuation K (a : K) ≤ 1 := fun a => by
      have := hI (a : 𝓞 K)
      simpa using this
    have hn : u.valuation K (n : K) = 1 := by
      simp only [n]
      push_cast
      refine Valuation.map_one_add_of_lt _ ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hN j)) (hm.trans_lt e1)
    have hx : u.valuation K ((m : K) / n * c) ≤ exp (-(k : ℤ)) := by
      rw [map_mul, map_div₀, hn, div_one]
      exact (mul_le_of_le_one_right' (hI c)).trans hm
    refine ⟨Valuation.map_one_add_of_lt _ (hx.trans_lt e1), ?_⟩
    rwa [add_sub_cancel_left]
  · have mC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
    have nC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
    have e : complexPlaceEmbedding w (1 + (m : K) / n * c) - z w = -(((m : ℂ) / n) * (((n : ℂ) / m) * (z w - 1) - complexPlaceEmbedding w (c : K))) := by
      simp only [complexPlaceEmbedding, map_add, map_one, map_mul, map_div₀, map_natCast]
      field_simp
      ring
    have mR : (0 : ℝ) < m := by exact_mod_cast m0
    have nR : (0 : ℝ) < n := by exact_mod_cast n0
    rw [e, norm_neg, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have h3 := hc w
    have h4 : (m : ℝ) * C < δ * n := by
      have : C < δ * j := by rwa [div_lt_iff₀' δ0] at hj
      have e5 : (n : ℝ) = 1 + m * j := by simp [n]
      rw [e5]
      nlinarith
    calc (m : ℝ) / n * _ ≤ (m : ℝ) / n * C := by gcongr
      _ = m * C / n := by ring
      _ < δ := by rwa [div_lt_iff₀ nR]
end SolubleTowers.Cv.E
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open NumberField Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace SolubleTowers.CvP
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
theorem avg_hom {U R : Type} [Group U] [Ring R] (f : U →* R) (V : Subgroup U) [Fintype (U ⧸ V)] (hV : ∀ u ∈ V, f u = 1) (u : U) :
    f u * ∑ q : U ⧸ V, f q.out = ∑ q : U ⧸ V, f q.out := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm u) _ _ fun q => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul V (u * q.out)
  have : (MulAction.toPerm u q : U ⧸ V) = QuotientGroup.mk (u * q.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [this, e, map_mul, map_mul, hV _ h.2, mul_one]
variable {x : Pt} {U : Subgroup G}
def IsIrreducibleCharTrivialOn (x : Pt) (U : Subgroup G) (θ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (ρ : x.W →* Mat n ℂ), Irred ρ ∧ θ = WeilDeligneTheory.ch ρ ∧ ∀ u : x.W, (u : G) ∈ U → ρ u = 1
theorem IsIrreducibleCharTrivialOn.val {θ : G → ℂ} (hU : U ≤ LocalInertiaGroup x.k x.P) (h : IsIrreducibleCharTrivialOn x U θ) {u : G} (hu : u ∈ U) (g : G) : θ (g * u) = θ g := by
  obtain ⟨n, ρ, -, e, h⟩ := h
  have hW : U ≤ x.W := hU.trans (weil.le x).1
  by_cases hg : g ∈ x.W
  · rw [e, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ (mul_mem hg (hW hu)), subgroupExtendByZero_of_mem₂ _ hg]
    exact congrArg Matrix.trace ((map_mul ρ ⟨g, hg⟩ ⟨u, hW hu⟩).trans (by rw [h ⟨u, hW hu⟩ hu, mul_one]))
  · rw [e, WeilDeligneTheory.ch, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ fun m => hg ((Subgroup.mul_mem_cancel_right _ (hW hu)).1 m)]
theorem irr_avg (hU : U ≤ LocalInertiaGroup x.k x.P) (hn : ∀ w ∈ x.W, ∀ u ∈ U, w⁻¹ * u * w ∈ U) (a : BoundedIrreducibleWeilCharacter x.k x.P) :
    ∃ V : Subgroup U, V.FiniteIndex ∧ ∀ V' ≤ V, ∀ [Fintype (U ⧸ V')], ¬ IsIrreducibleCharTrivialOn x U a.1 → ∀ g, ∑ q : U ⧸ V', a.1 (g * q.out) = 0 := by
  obtain ⟨n, ρ, ⟨N, fd, hN⟩, ir, -, e⟩ := a.2
  have hW : U ≤ x.W := hU.trans (weil.le x).1
  haveI := gal_fi fd
  refine ⟨(Gal N).subgroupOf U, inferInstance, fun V' hV _ nt g => ?_⟩
  let f : U →* Mat n ℂ := ρ.comp (Subgroup.inclusion hW)
  have av := avg_hom f V' fun u hu => hN _ (hU u.2) (hV hu)
  let I : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {v | ∀ u : U, f u *ᵥ v = v}
      add_mem' := fun {a b} ha hb u => by rw [Matrix.mulVec_add, ha, hb]
      zero_mem' := fun u => Matrix.mulVec_zero _
      smul_mem' := fun c v hv u => by rw [Matrix.mulVec_smul, hv] }
  rcases ir.2 I (fun w v hv u => by
    have := hv ⟨_, hn w w.2 u u.2⟩
    conv_rhs => rw [← this]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    show ρ _ * ρ _ = ρ _ * ρ _
    rw [← map_mul, ← map_mul]; congr 1; ext1; simp [mul_assoc]) with h | h
  · have E : ∑ q : U ⧸ V', f q.out = 0 := ext_mv fun v => by
      rw [Matrix.zero_mulVec]
      refine (Submodule.mem_bot ℂ).1 (h ▸ fun u => ?_)
      rw [Matrix.mulVec_mulVec, av]
    by_cases hg : g ∈ x.W
    · have : ∀ u : U, a.1 (g * u) = (ρ ⟨g, hg⟩ * f u).trace := fun u => by
        rw [e, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ (mul_mem hg (hW u.2))]
        exact congrArg Matrix.trace (map_mul ρ ⟨g, hg⟩ ⟨u, hW u.2⟩)
      simp only [this]
      rw [← Matrix.trace_sum, ← Finset.mul_sum, E, mul_zero, Matrix.trace_zero]
    · exact Finset.sum_eq_zero fun q _ => a.not_mem fun m => hg ((Subgroup.mul_mem_cancel_right _ (hW q.out.2)).1 m)
  · refine (nt ⟨n, ρ, ir, e, fun u hu => ext_mv fun v => ?_⟩).elim
    rw [Matrix.one_mulVec]; exact (show v ∈ I from h ▸ Submodule.mem_top) ⟨u, hu⟩
theorem seg_I (a : IrrF x × ℝ) {u : G} (hu : u ∈ LocalInertiaGroup x.k x.P) (g : G) :
    (a.1.1.1 * seg x a.1.2 a.2) (g * u) = a.1.1.1 (g * u) * seg x a.1.2 a.2 g := by
  have m := (weil.le x).1 hu
  by_cases hg : g ∈ x.W
  · simp only [Pi.mul_apply, seg, Finset.sum_apply, nrm, weil.mul x g hg u m, (weil.ker x u m).1.2 hu, add_zero]
  · rw [Pi.mul_apply, a.1.1.not_mem fun h => hg ((Subgroup.mul_mem_cancel_right _ m).1 h), zero_mul, zero_mul]
theorem par_avg (hU : U ≤ LocalInertiaGroup x.k x.P) (hn : ∀ w ∈ x.W, ∀ u ∈ U, w⁻¹ * u * w ∈ U) (φ : Par x) :
    ∃ V : Subgroup U, V.FiniteIndex ∧ ∀ V' ≤ V, ∀ [Fintype (U ⧸ V')], ∀ g, ∑ q : U ⧸ V', chP x φ (g * q.out) =
      Fintype.card (U ⧸ V') * chP x (φ.filter fun a => IsIrreducibleCharTrivialOn x U a.1.1.1) g := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨⊤, inferInstance, fun _ _ _ _ => by simp [chP]⟩
  | cons a φ ih =>
    obtain ⟨V, f, h⟩ := ih
    obtain ⟨V₁, f₁, h₁⟩ := irr_avg hU hn a.1.1
    refine ⟨V ⊓ V₁, inferInstance, fun V' hV _ g => ?_⟩
    have c : ∀ φ : Par x, ∀ g, chP x (a ::ₘ φ) g = (a.1.1.1 * seg x a.1.2 a.2) g + chP x φ g := fun φ g => by
      rw [chP, Multiset.map_cons, Multiset.sum_cons]; rfl
    simp only [c, Finset.sum_add_distrib, h V' (hV.trans inf_le_left)]
    simp only [fun q : U ⧸ V' => seg_I a (hU q.out.2) g]
    by_cases t : IsIrreducibleCharTrivialOn x U a.1.1.1
    · rw [Multiset.filter_cons_of_pos (p := fun a : (locOf x).Irr × ℝ => IsIrreducibleCharTrivialOn x U a.1.1.1) _ t, c, mul_add]
      simp only [fun q : U ⧸ V' => t.val hU q.out.2 g]
      simp
    · rw [Multiset.filter_cons_of_neg (p := fun a : (locOf x).Irr × ℝ => IsIrreducibleCharTrivialOn x U a.1.1.1) _ t, ← Finset.sum_mul, h₁ V' (hV.trans inf_le_right) t]; simp
end SolubleTowers.CvP
end
end
section
open NumberField Filter Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SmallParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem parameter_character_bind {x : Pt} {α : Type*} (A : Multiset α) (f : α → Par x) : chP x (A.bind f) = (A.map fun a => chP x (f a)).sum := by
  simp [chP, Multiset.map_bind, Multiset.sum_bind]
theorem wI_eq_sum_wc_supI (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {K : Fld} [NumberField K] (A : Isob K) (v : AutomorphicTensorProduct.Pl K) :
    LocalLanglandsCorrespondence.wI (ptV K v) A = ((isobaricSupport A v).map (LocalLanglandsCorrespondence.wc _)).sum := by
  unfold LocalLanglandsCorrespondence.wI LocalLanglandsCorrespondence.parI
  refine (parameter_character_bind (x := ptV K v) A _).trans ?_
  rw [isobaricSupport, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg _ (Multiset.map_congr rfl fun π _ => ?_)
  exact LocalLanglandsCorrespondence.recs.paramChar_rec_eq_sum_support Z (I.glob K _ π.f v π.2).1
theorem supportsToSystems_holds (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (W : WsA) : SupportsToSystems := fun K _ m Θ φ A v D hS hΦ hD hs P hP hv => by
  have h1 : (ptV K v).P.IsMaximal := (ptV K v).max
  have h0 : wS A (ptV K v).P = Θ (ptV K v).P := by
    rw [wS, dif_pos h1, ← (hΦ.1 v).2.2.2]
    refine (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point (ptV K v) A).trans ?_
    rw [wI_eq_sum_wc_supI I Z, hs]
    exact hD.2.2.2.2.1
  obtain ⟨s, hs', rfl⟩ := trans_primes K _ P (((ptV K v).ov).trans (congrArg _ hv.symm |>.trans (PolarisedDeformation.pt K P hP).ov.symm))
  funext g
  have a := (W K A A).1.2.2 s hs' (ptV K v).P (s⁻¹ * g * s)
  have b := hS.2.2 s hs' (ptV K v).P (s⁻¹ * g * s)
  have e : s * (s⁻¹ * g * s) * s⁻¹ = g := by group
  rw [e] at a b
  rw [a, b, h0]
end SolubleTowers.SmallParameters
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace SolubleTowers.CvP
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
variable {F K N : Fld} [NumberField F] [NumberField K] {ψ : Gal K →* ℂˣ} {P : Ideal Zb}
theorem cS_mem (hP : P.IsMaximal) {g : G} (hg : g ∈ WW K P) :
    cS K ψ P g = ψ ⟨g, LocalLanglandsCorrespondence.ga.W_le_gal (PolarisedDeformation.pt K P hP) hg⟩ := by
  rw [cS, if_pos hP, restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, subgroupExtendByZero_of_mem₂]
theorem cS_not (hP : P.IsMaximal) {g : G} (hg : g ∉ WW K P) : cS K ψ P g = 0 := by
  rw [cS, if_pos hP, restrictConjCharacter_of_not_mem hg]
theorem cS_mul (hP : P.IsMaximal) {u : G} (hu : u ∈ LocalInertiaGroup K P) (g : G) : cS K ψ P (g * u) = cS K ψ P g * ψ ⟨u, hu.2⟩ := by
  have m : u ∈ WW K P := (weil.le (PolarisedDeformation.pt K P hP)).1 hu
  by_cases hg : g ∈ WW K P
  · rw [cS_mem hP hg, cS_mem hP (mul_mem hg m), ← Units.val_mul, ← map_mul]; rfl
  · rw [cS_not hP hg, cS_not hP fun h => hg ((Subgroup.mul_mem_cancel_right _ m).1 h), zero_mul]
theorem mx (hP : P.IsMaximal) (s : G) : (s • P).IsMaximal := by
  haveI := hP; exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
theorem ind_avg {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (h : F ≤ K) (L : Lvl F K N) (f : HasFiniteLevel₅ ψ) (hP : P.IsMaximal) (D : Deep F N ψ P) (S : IsCharacterSystem K m Θ)
    (A : LevAt F N Θ P) : ∃ V : Subgroup (Ine P ⊓ Gal N : Subgroup G), V.FiniteIndex ∧ ∀ V' ≤ V, ∀ [Fintype (_ ⧸ V')], ∀ g ∈ WW K P,
      ∑ q : _ ⧸ V', (IndS F K (Θ * cS K ψ) P * cS K ψ⁻¹ P) (g * q.out) = Fintype.card (_ ⧸ V') * Θ P g := by
  obtain ⟨M₀, fd, hM⟩ := f
  obtain ⟨M, c, d, e, -⟩ := exists_normal_gal_le_gal fd fd
  haveI := gal_fi c
  haveI := gal_fi (N := K) inferInstance
  haveI : Fintype (Gal F ⧸ (Gal K).subgroupOf (Gal F)) := Fintype.ofFinite _
  set U : Subgroup G := Ine P ⊓ Gal N with hU
  refine ⟨(Gal M).subgroupOf U, inferInstance, fun V' hV _ g hg => ?_⟩
  have cN : ∀ t ∈ Gal F, ∀ u ∈ U, t⁻¹ * u * t ∈ Gal N := fun t ht u hu => by
    simpa using L.2.1.2 t⁻¹ (inv_mem ht) u hu.2
  have cK : ∀ t ∈ Gal F, ∀ u ∈ U, t⁻¹ * u * t ∈ Gal K := fun t ht u hu => Gal_anti L.2.2 (cN t ht u hu)
  have cI : ∀ t : G, ∀ u ∈ U, t⁻¹ * u * t ∈ Ine (t⁻¹ • P) := fun t u hu => mem_Ine_smul.2 (by simpa [mul_assoc] using hu.1)
  have uK : U ≤ Gal K := fun u hu => Gal_anti L.2.2 hu.2
  let χ : ∀ t ∈ Gal F, U →* ℂ := fun t ht =>
    (Units.coeHom ℂ).comp (ψ.comp (cjH t U (Gal K) (cK t ht)) * ψ⁻¹.comp (Subgroup.inclusion uK))
  have term : ∀ t (ht : t ∈ Gal F) (u : U), (Θ * cS K ψ) (t⁻¹ • P) (t⁻¹ * (g * u) * t) * cS K ψ⁻¹ P (g * u) =
      (Θ * cS K ψ) (t⁻¹ • P) (t⁻¹ * g * t) * cS K ψ⁻¹ P g * χ t ht u := fun t ht u => by
    rw [show t⁻¹ * (g * u) * t = t⁻¹ * g * t * (t⁻¹ * u * t) by group]
    simp only [Pi.mul_apply]
    rw [A t⁻¹ (inv_mem ht) _ ⟨cI t u u.2, cN t ht u u.2⟩, cS_mul (mx hP _) ⟨cI t u u.2, cK t ht u u.2⟩,
      cS_mul hP ⟨u.2.1, uK u.2⟩]
    rw [show χ t ht u = ψ ⟨_, cK t ht u u.2⟩ * ψ⁻¹ ⟨u, uK u.2⟩ from rfl]
    ring
  simp only [Pi.mul_apply (IndS _ _ _ _), IndS, finsum_eq_sum_of_fintype, Finset.sum_mul]
  simp only [fun t : Gal F ⧸ (Gal K).subgroupOf (Gal F) => term t.out t.out.2]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single (QuotientGroup.mk 1) (fun t _ ht => ?_) (by simp)]
  · obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul ((Gal K).subgroupOf (Gal F)) 1
    have m : (((QuotientGroup.mk 1 : Gal F ⧸ (Gal K).subgroupOf (Gal F)).out : Gal F) : G) ∈ Gal K := by
      rw [hk, one_mul]; exact k.2
    generalize (QuotientGroup.mk 1 : Gal F ⧸ (Gal K).subgroupOf (Gal F)).out = t at m
    have cj : ∀ a : Gal K, ∀ hh, ψ ⟨(t : G)⁻¹ * a * t, hh⟩ = ψ a := fun a hh => by
      rw [show (⟨(t : G)⁻¹ * a * t, hh⟩ : Gal K) = ⟨t, m⟩⁻¹ * a * ⟨t, m⟩ from rfl, map_mul, map_mul, map_inv,
        inv_mul_cancel_comm]
    have : ∀ u, χ t t.2 u = 1 := fun u => by
      show ((ψ _ * (ψ _)⁻¹ : ℂˣ) : ℂ) = 1
      rw [show ψ (cjH t U (Gal K) (cK t t.2) u) = _ from cj ⟨u, uK u.2⟩ _]
      exact congrArg Units.val (mul_inv_cancel _)
    simp only [this, Pi.mul_apply]
    have e1 := S.2.2 _ (inv_mem m) P g
    rw [inv_inv] at e1
    have w : (t : G)⁻¹ * g * t ∈ WW K ((t : G)⁻¹ • P) :=
      (weil.conj (PolarisedDeformation.pt K P hP) _ _ (inv_mem m)).1.2 (by
        show _ ∈ WW K P
        simpa [mul_assoc] using hg)
    rw [e1, cS_mem (mx hP _) w, cS_mem hP hg, cj ⟨g, LocalLanglandsCorrespondence.ga.W_le_gal (PolarisedDeformation.pt K P hP) hg⟩]
    simp [mul_comm]
  · have nt : (t.out : G)⁻¹ * 1 ∉ Gal K := fun m => ht (by
      rw [← QuotientGroup.out_eq' t]; exact QuotientGroup.eq.2 m)
    obtain ⟨u, hu, ne⟩ := D _ t.out.2 1 (one_mem _) nt
    have av := avg_hom (χ _ t.out.2) V' (fun u hu => by
      show ((ψ _ * (ψ _)⁻¹ : ℂˣ) : ℂ) = 1
      rw [hM _ (e (by simpa [cjH] using d.conj_mem _ (hV hu) (t.out : G)⁻¹)), hM (Subgroup.inclusion uK u) (e (hV hu))]; simp) ⟨u, hu⟩
    have n1 : χ _ t.out.2 ⟨u, hu⟩ ≠ 1 := fun e => ne (by
      have e' : ((ψ _ * (ψ _)⁻¹ : ℂˣ) : ℂ) = 1 := e
      rw [inv_one, one_mul, mul_one, subgroupExtendByZero_of_mem₂ _ (cK _ t.out.2 u hu), subgroupExtendByZero_of_mem₂ _ (uK hu)]
      exact congrArg Units.val (mul_inv_eq_one.1 (Units.val_eq_one.1 e')))
    rw [(mul_left_eq_self₀.1 av).resolve_left n1, mul_zero]
theorem segment_zero_eq_one (x : Pt) : seg x 0 (0 : ℝ) = 1 := by simp [seg]
theorem par_cS (f : HasFiniteLevel₅ ψ) (x : Pt) (e : x.k = K) (i : LocalLanglandsCorrespondence.IC x 1 (cS K ψ x.P)) :
    ∃ φ : Par x, (∀ a ∈ φ, a.2 = 0) ∧ chP x φ = cS K ψ x.P := by
  subst e
  obtain ⟨ρ, s, e⟩ := i
  obtain ⟨M, fd, hM⟩ := f
  haveI := gal_fi fd
  haveI : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal M).subgroupOf _) hM
  have b : IsSmoothCharacterBounded True x.k x.P 1 (cS x.k ψ x.P) := ⟨ρ, s, fun _ => ⟨1, fun g i j => by
    have := congrFun e g
    rw [cS_mem x.max g.2, WeilDeligneTheory.ch, subgroupExtendByZero_coe, Matrix.trace_fin_one] at this
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← this]
    refine (Complex.norm_eq_one_of_pow_eq_one ?_ (Subgroup.FiniteIndex.index_ne_zero (H := ψ.ker))).le
    rw [← Units.val_pow_eq_pow_val, ← map_pow, show ψ _ = 1 from ψ.ker.pow_index_mem _]; rfl⟩, e⟩
  refine ⟨{((⟨_, b.isIrr⟩, 0), 0)}, fun a ha => by rw [Multiset.mem_singleton.1 ha], ?_⟩
  rw [chP, Multiset.map_singleton, Multiset.sum_singleton, segment_zero_eq_one, mul_one]
theorem smallParameter_of_unitary (U : LocalLanglandsCorrespondence.UnitaryCuspidalParameters) (Z : SupercuspidalCorrespondenceExists) (x : Pt) {A : Isob x.k} (u : AutomorphicTensorProduct.Unit A) : LocalLanglandsCorrespondence.SmP (LocalLanglandsCorrespondence.parI x A) := by
  obtain ⟨k, fd, v, P, m, ov⟩ := x
  haveI : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨a, b⟩ := weil.mv (ptV k v) ⟨k, fd, v, P, m, ov⟩ le_rfl ov
  generalize mv _ _ = s at a b
  obtain rfl : P = _ := b
  exact (LocalLanglandsCorrespondence.rect.isobaricParam_smul_prime Z (ptV k v) m ov a A) ▸ LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.smooth_parameter_restrict (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.smooth_parI U Z u v)
theorem isobaric_system_at_point (x : Pt) (A : Isob x.k) : wS A x.P = chP x (LocalLanglandsCorrespondence.parI x A) := by
  rw [wS, dif_pos x.max]; exact LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point x A
theorem small (U : LocalLanglandsCorrespondence.UnitaryCuspidalParameters) (Z : SupercuspidalCorrespondenceExists) (hS : SyA) (hD : DeepEx) (h : F ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (S : IsCharacterSystem K m Θ)
    (Y : ∀ ψ : Gal K →* ℂˣ, HasFiniteLevel₅ ψ → ∃ y : Isob F, AutomorphicTensorProduct.Unit y ∧ wS y = IndS F K (Θ * cS K ψ)) (v : AutomorphicTensorProduct.Pl K) :
    ∃ φ : Par (ptV K v), LocalLanglandsCorrespondence.SmP φ ∧ chP _ φ = Θ (ptV K v).P := by
  set x := ptV K v with hx
  have hP := x.max
  obtain ⟨N, L, -, A⟩ := ((hS F K h m m Θ Θ).1 S).2.2.2.1 x.P hP K inferInstance
  obtain ⟨ψ, f, D⟩ := hD F K h N {x.P} L (by simpa using hP)
  obtain ⟨y, uy, ey⟩ := Y ψ f
  have f' : HasFiniteLevel₅ ψ⁻¹ := f.imp fun _ H => ⟨H.1, fun g hg => by rw [MonoidHom.inv_apply, H.2 g hg, inv_one]⟩
  have pe : PolarisedDeformation.pt K x.P hP = x := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.pt_eq x
  obtain ⟨c, c0, ce⟩ := par_cS f' x rfl (pe ▸ ((hS F K h m m Θ Θ).2.2.1 _ f').1 _ hP)
  have o : Ov (PolarisedDeformation.pt F x.P hP) x 1 := ⟨h, one_mem _, (one_smul _ _).symm⟩
  let φ : Par x := tenP (l := locOf x) c (resP _ x 1 (LocalLanglandsCorrespondence.parI (PolarisedDeformation.pt F x.P hP) y))
  have sm : LocalLanglandsCorrespondence.SmP φ := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.smP_tenP c0 (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.smooth_parameter_restrict (smallParameter_of_unitary U Z _ uy))
  have ch : ∀ g ∈ x.W, chP x φ g = (IndS F K (Θ * cS K ψ) x.P * cS K ψ⁻¹ x.P) g := fun g hg => by
    rw [LocalLanglandsCorrespondence.recs.chP_tenP, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over o, ce, ← isobaric_system_at_point, Pi.mul_apply, restrictConjCharacter_of_mem hg, ← ey, mul_comm, inv_one, one_mul, mul_one]; rfl
  have hU : Ine x.P ⊓ Gal N ≤ LocalInertiaGroup x.k x.P := inf_le_inf_left _ (Gal_anti L.2.2)
  obtain ⟨V, fV, hV⟩ := par_avg hU (fun w hw u hu => ⟨by
    have := mem_Dec.1 ((weil.le x).2 hw).1
    show _ ∈ Ine x.P
    rw [← mem_Ine_smul, this]; exact hu.1, by
    simpa using L.2.1.2 w⁻¹ (inv_mem (Gal_anti h (LocalLanglandsCorrespondence.ga.W_le_gal x hw))) u hu.2⟩) φ
  obtain ⟨V₁, fV₁, hV₁⟩ := ind_avg h L f hP (D _ (Finset.mem_singleton_self _)) S A
  haveI : Fintype (_ ⧸ V ⊓ V₁) := Fintype.ofFinite _
  refine ⟨φ.filter fun a => IsIrreducibleCharTrivialOn x (Ine x.P ⊓ Gal N) a.1.1.1, fun a ha => sm a (Multiset.mem_of_mem_filter ha), funext fun g => ?_⟩
  by_cases hg : g ∈ x.W
  · refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := _ ⧸ V ⊓ V₁))) ?_
    rw [← hV _ inf_le_left, ← hV₁ _ inf_le_right g hg]
    exact Finset.sum_congr rfl fun q _ => ch _ (mul_mem hg ((weil.le x).1 (hU q.out.2)))
  · rw [LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_eq_zero_of_not_mem _ hg, LocalLanglandsCorrespondence.ga.isWeilChar_eq_zero_of_not_mem (S.1 _ hP) hg]
end SolubleTowers.CvP
end
end
