import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelFunctionalEquation.TwistCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelFunctionalEquationTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LocalLevelBound GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem det_detEmbedding (g : G k n) : GeneralLinearGroup.det (GeneralLinearForms.Proofs₂.TwistsOfForms.dt g) = GeneralLinearGroup.det g :=
  Units.ext (by simp [GeneralLinearForms.Proofs₂.TwistsOfForms.dt, GeneralLinearForms.Proofs₂.TwistsOfForms.sc])

theorem twist_eq_twist_comp_det (χ : (Ad k)ˣ →* ℂ) (φ : G k n → ℂ) : tx χ φ = GeneralLinearForms.Proofs₂.TwistsOfForms.tw φ (fun g : G k 1 => χ (GeneralLinearGroup.det g)) := by
  funext g; simp only [tx, GeneralLinearForms.Proofs₂.TwistsOfForms.tw, det_detEmbedding]

theorem chi_cont (hB : ConverseTheoremPreliminaries.St_base) {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) : Continuous fun g : G k n => χ (GeneralLinearGroup.det g) := by
  have h := ((GeneralLinearForms.Proofs₂.IdeleClassCharacterCuspForm.main hB k χ hχ).1.cont).comp (GeneralLinearForms.Proofs₂.TwistsOfForms.continuous_dt₂ (A := Ad k) (n := n))
  have e : (fun g : G k n => χ (GeneralLinearGroup.det g)) = (fun g : G k 1 => χ (GeneralLinearGroup.det g)) ∘ GeneralLinearForms.Proofs₂.TwistsOfForms.dt := by
    funext g; simp only [Function.comp, det_detEmbedding]
  rw [e]; exact h

def CharacterCompDet (hB : ConverseTheoremPreliminaries.St_base) {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) : AdelicBoundedContinuous k n :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun g : G k n => χ (GeneralLinearGroup.det g)) (chi_cont hB hχ) 1 fun _ => (hχ.abs _).le

theorem TX_mul_star_eq_one (hB : ConverseTheoremPreliminaries.St_base) {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) : (CharacterCompDet hB hχ : AdelicBoundedContinuous k n) * star (CharacterCompDet hB hχ) = 1 := by
  ext g
  show χ (GeneralLinearGroup.det g) * conj (χ (GeneralLinearGroup.det g)) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ.abs]; simp

def mR (Y : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n := (ContinuousLinearMap.mul ℂ (AdelicBoundedContinuous k n)).flip Y

theorem mulRight_boundedContinuous_apply (Y v : AdelicBoundedContinuous k n) : mR Y v = v * Y := rfl

theorem coe_mul_characterCompDet (hB : ConverseTheoremPreliminaries.St_base) {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) (v : AdelicBoundedContinuous k n) : ((v * CharacterCompDet hB hχ : AdelicBoundedContinuous k n) : G k n → ℂ) = tx χ v := rfl

section
variable (hB : ConverseTheoremPreliminaries.St_base) {S : Finset (Pl k)} {N a : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ} (hD : MatrixZetaIntegrals.TwistingDatum S N a χ)
include hB hD

theorem rightTranslate_mul_characterCompDet (v : AdelicBoundedContinuous k n) (x : GL (Fin n) (EE k)) : RightTranslationOperator₂ (jE x) (v * CharacterCompDet hB hD.ch) = RightTranslationOperator₂ (jE x) v * CharacterCompDet hB hD.ch := by
  ext g
  show v (g * jE x) * χ (GeneralLinearGroup.det (g * jE x)) = v (g * jE x) * χ (GeneralLinearGroup.det g)
  rw [char_det_mul_jE hB hD]

theorem Rt_jE_mul_star_TX (v : AdelicBoundedContinuous k n) (x : GL (Fin n) (EE k)) : RightTranslationOperator₂ (jE x) (v * star (CharacterCompDet hB hD.ch)) = RightTranslationOperator₂ (jE x) v * star (CharacterCompDet hB hD.ch) := by
  ext g
  show v (g * jE x) * conj (χ (GeneralLinearGroup.det (g * jE x))) = v (g * jE x) * conj (χ (GeneralLinearGroup.det g))
  rw [char_det_mul_jE hB hD]

theorem smooth_mul_characterCompDet (v : AdelicBoundedContinuous k n) (h : RankinSelbergDefinitions.IsSmoothVector₃ v) : RankinSelbergDefinitions.IsSmoothVector₃ (v * CharacterCompDet hB hD.ch) := by
  have e : orb (v * CharacterCompDet hB hD.ch) = fun y => mR (CharacterCompDet hB hD.ch) (orb v y) := by
    funext y
    simp only [orb, mulRight_boundedContinuous_apply]
    split_ifs with hy
    · exact rightTranslate_mul_characterCompDet hB hD v _
    · rw [zero_mul]
  rw [RankinSelbergDefinitions.IsSmoothVector₃, e]
  exact (((mR (CharacterCompDet hB hD.ch)).restrictScalars ℝ).contDiff).comp_contDiffOn h

variable [IsTotallyReal k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ))

theorem lie_twist (i : k →+* ℂ) (X : Matrix (Fin n) (Fin n) ℝ) (f : G k n → ℂ) : lie (jA A i) X (tx χ f) = tx χ (lie (jA A i) X f) := by
  funext g
  simp only [lie, tx, jA, MonoidHom.comp_apply, char_det_mul_jE hB hD]
  exact deriv_mul_const_field _

theorem archVectorFieldWord_twist (w : List ((k →+* ℂ) × Fin n × Fin n × Bool)) (f : G k n → ℂ) : archVectorFieldWord A w (tx χ f) = tx χ (archVectorFieldWord A w f) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [archVectorFieldWord, List.foldr_cons] at ih ⊢
    rw [ih, lie_twist hB hD]

theorem archSmooth_twist (f : G k n → ℂ) (h : IsSmoothAtInfinity₄ A f) : IsSmoothAtInfinity₄ A (tx χ f) := by
  intro w
  obtain ⟨h1, ⟨C, h2⟩, h3⟩ := h w
  rw [archVectorFieldWord_twist hB hD]
  refine ⟨h1.mul (chi_cont hB hD.ch), ⟨C, fun g => ?_⟩, fun i g => ?_⟩
  · rw [tx, norm_mul, hD.ch.abs, mul_one]; exact h2 g
  · obtain ⟨Φ, c, e⟩ := h3 i g
    refine ⟨fun x => Φ x * χ (GeneralLinearGroup.det g), c.mul contDiffOn_const, fun y => ?_⟩
    simp only [tx]
    rw [e y]
    simp only [jA, MonoidHom.comp_apply, char_det_mul_jE hB hD]
end

end GeneralLinearForms.Proofs₂.LevelFunctionalEquationTwist
