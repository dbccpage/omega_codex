import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.LocalLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

def cj (ψ : AdelicBoundedContinuous k m) : AdelicBoundedContinuous k m := star ψ
theorem conjFun_apply (ψ : AdelicBoundedContinuous k m) (g : G k m) : cj ψ g = conj (ψ g) := rfl
theorem coe_conjFun (ψ : AdelicBoundedContinuous k m) : ⇑(cj ψ) = fun g => conj (ψ g) := rfl

theorem int_mul [IsFiniteMeasure (mu0 k m)] (φ ψ : AdelicBoundedContinuous k m) : Integrable (fun g => φ g * conj (ψ g)) (mu0 k m) :=
  (φ * cj ψ).integrable _

variable (E : Submodule ℂ (AdelicBoundedContinuous k m)) (M : (Ad k)ˣ)

theorem ex_form [IsFiniteMeasure (mu0 k m)] : ∃ b : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ, ∀ φ ψ, b φ ψ = ∫ g, φ.1 g * conj (ψ.1 g) ∂mu0 k m := by
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun φ ψ => ∫ g, φ.1 g * conj (ψ.1 g) ∂mu0 k m) ?_ ?_ ?_ ?_,
    fun _ _ => rfl⟩
  · intro a b c
    simp only [Submodule.coe_add, BoundedContinuousFunction.coe_add, Pi.add_apply, add_mul]
    exact integral_add (int_mul _ _) (int_mul _ _)
  · intro c a b
    simp only [Submodule.coe_smul, BoundedContinuousFunction.coe_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul _ _
  · intro a b c
    simp only [Submodule.coe_add, BoundedContinuousFunction.coe_add, Pi.add_apply, map_add, mul_add]
    exact integral_add (int_mul _ _) (int_mul _ _)
  · intro c a b
    simp only [Submodule.coe_smul, BoundedContinuousFunction.coe_smul, smul_eq_mul, map_mul]
    rw [← integral_const_mul]
    congr 1; funext g; ring

def IsCentralTranslation (T : Module.End ℂ E) : Prop := ∃ z : (Ad k)ˣ, ∀ φ : E, (T φ).1 = RightTranslationOperator₂ (blockScalarDiagonal m z) φ.1
def IsHeckeOperator₂ (T : Module.End ℂ E) : Prop := ∃ (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ), ‖pv v M.val‖ = 1 ∧ Unif v ϖ ∧ i ≤ m ∧
  ∀ φ : E, ⇑(T φ).1 = hecke v (blockScalarDiagonal i ϖ) φ.1

structure Hy : Prop where
  vm : ∀ φ ∈ E, IsBoundedCuspidalOfLevel M φ
  ez : ∀ φ ∈ E, ∀ z, RightTranslationOperator₂ (blockScalarDiagonal m z) φ ∈ E
  eh : ∀ φ ∈ E, ∀ v ϖ, ‖pv v M.val‖ = 1 → Unif v ϖ → ∀ i ≤ m, ∃ ψ ∈ E, ⇑ψ = hecke v (blockScalarDiagonal i ϖ) φ

variable {E M}

theorem exZ (H : Hy E M) (z : (Ad k)ˣ) : ∃ T : Module.End ℂ E, ∀ φ : E, (T φ).1 = RightTranslationOperator₂ (blockScalarDiagonal m z) φ.1 :=
  ⟨(RightTranslationOperator₂ (blockScalarDiagonal m z)).toLinearMap.restrict fun φ hφ => H.ez φ hφ z, fun _ => rfl⟩

theorem exH (H : Hy E M) (hcos : St_cos) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (hM : ‖pv v M.val‖ = 1) (hϖ : Unif v ϖ)
    (hi : i ≤ m) : ∃ T : Module.End ℂ E, ∀ φ : E, ⇑(T φ).1 = hecke v (blockScalarDiagonal i ϖ) φ.1 := by
  refine ⟨(hop hcos v i ϖ hϖ hi).toLinearMap.restrict fun φ hφ => ?_, fun φ => coe_hop_eq_hecke hcos v i ϖ hϖ hi φ.1⟩
  obtain ⟨ψ, hψ, e⟩ := H.eh φ hφ v ϖ hM hϖ i hi
  have : hop hcos v i ϖ hϖ hi φ = ψ := DFunLike.coe_injective (by rw [coe_hop_eq_hecke, e])
  exact this ▸ hψ

theorem commute_centralTranslation_centralTranslation {S T : Module.End ℂ E} (hS : IsCentralTranslation E S) (hT : IsCentralTranslation E T) : Commute S T := by
  obtain ⟨z, hS⟩ := hS
  obtain ⟨z', hT⟩ := hT
  refine LinearMap.ext fun φ => Subtype.ext (DFunLike.coe_injective (funext fun g => ?_))
  show (S (T φ)).1 g = (T (S φ)).1 g
  rw [hS (T φ), hT φ, hT (S φ), hS φ]
  simp only [rightTranslate_apply₅]
  rw [mul_assoc, mul_assoc, GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃]

theorem commute_centralTranslation_heckeOperator {S T : Module.End ℂ E} (hS : IsCentralTranslation E S) (hT : IsHeckeOperator₂ E M T) : Commute S T := by
  obtain ⟨z, hS⟩ := hS
  obtain ⟨v, ϖ, i, -, -, -, hT⟩ := hT
  refine LinearMap.ext fun φ => Subtype.ext (DFunLike.coe_injective (funext fun g => ?_))
  show (S (T φ)).1 g = (T (S φ)).1 g
  rw [hS (T φ), rightTranslate_apply₅, hT φ, hT (S φ), hS φ]
  exact (hecke_cen v _ _ _ (GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃ z) g).symm

theorem commute_heckeOperator_heckeOperator (H : Hy E M) (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (hcos : St_cos) (hcm : SphericalHeckeGeneratorsCommute) {S T : Module.End ℂ E}
    (hS : IsHeckeOperator₂ E M S) (hT : IsHeckeOperator₂ E M T) : Commute S T := by
  obtain ⟨v, ϖ, i, hM, hϖ, hi, hS⟩ := hS
  obtain ⟨w, ϖ', j, hM', hϖ', hj, hT⟩ := hT
  refine LinearMap.ext fun φ => Subtype.ext (DFunLike.coe_injective ?_)
  show ⇑(S (T φ)).1 = ⇑(T (S φ)).1
  rw [hS (T φ), hT φ, hT (S φ), hS φ]
  by_cases hw : w = v
  · subst hw
    have hK := level_invariant_maximalCompact B C w M hM φ.1 (H.vm _ φ.2).2.2
    have a1 := hcm k m w ϖ j φ.1 hϖ hj hK
    have a2 := hcm k m w ϖ i φ.1 hϖ hi hK
    have a3 := hcm k m w ϖ j _ hϖ hj a2.1
    rw [a1.2.1 ϖ' hϖ', a3.2.1 ϖ' hϖ']
    exact a2.2.2 j hj
  · exact hecke_comm hcos C hw i j ϖ ϖ' hϖ hϖ' hi hj _

theorem conjFun_invariant_of_heckeStable (H : Hy E M) (ψ : E) : IsInvariantRationalUnipotentFromRow m (cj ψ.1) ∧ IsPositiveScalarInvariant (cj ψ.1) :=
  ⟨fun γ g hγ => congrArg conj ((H.vm _ ψ.2).1.1 γ g hγ), fun x g => congrArg conj ((H.vm _ ψ.2).2.1 x g)⟩

theorem adj_z [IsFiniteMeasure (mu0 k m)] (H : Hy E M) (hm : 0 < m) (hsa : ConvolutionPairingAdjoint) {T : Module.End ℂ E} (hT : IsCentralTranslation E T) :
    ∃ S, IsCentralTranslation E S ∧ ∃ S', IsCentralTranslation E S' ∧ ∀ x y : E, ∫ g, (T x).1 g * conj (y.1 g) ∂mu0 k m =
      ∫ g, x.1 g * conj ((S (S' y)).1 g) ∂mu0 k m := by
  obtain ⟨z, hT⟩ := hT
  obtain ⟨S, hS⟩ := exZ H z⁻¹
  obtain ⟨S', hS'⟩ := exZ H 1
  refine ⟨S, ⟨_, hS⟩, S', ⟨_, hS'⟩, fun x y => ?_⟩
  have hx := H.vm _ x.2
  have := (hsa k m x.1 (cj (S (S' y)).1) hm x.1.continuous hx.1.1 hx.2.1 (x.1.integrable _) (conjFun_invariant_of_heckeStable H _).1 (conjFun_invariant_of_heckeStable H _).2).1
    (blockScalarDiagonal m z)
  refine Eq.trans ?_ this
  congr 1; funext g
  rw [hT x, rightTranslate_apply₅, conjFun_apply, hS, hS', rightTranslate_apply₅, rightTranslate_apply₅, GeneralLinearForms.Proofs₂.TwistCentralCharacter.dia_one_eq_one, mul_one, mul_assoc,
    ← GeneralLinearForms.Proofs₂.TwistCentralCharacter.partialScalar_mul₆, mul_inv_cancel, GeneralLinearForms.Proofs₂.TwistCentralCharacter.dia_one_eq_one, mul_one]

theorem adj_h (H : Hy E M) (hm : 0 < m) (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (hcos : St_cos) (had : HeckeOperatorTranspose) {T : Module.End ℂ E}
    (hT : IsHeckeOperator₂ E M T) : ∃ S, IsCentralTranslation E S ∧ ∃ S', IsHeckeOperator₂ E M S' ∧ ∀ x y : E, ∫ g, (T x).1 g * conj (y.1 g) ∂mu0 k m =
      ∫ g, x.1 g * conj ((S (S' y)).1 g) ∂mu0 k m := by
  obtain ⟨v, ϖ, i, hM, hϖ, hi, hT⟩ := hT
  obtain ⟨z, hz⟩ := idele B C v ϖ⁻¹
  obtain ⟨S, hS⟩ := exZ H z
  obtain ⟨S', hS'⟩ := exH H hcos v ϖ (m - i) hM hϖ (Nat.sub_le _ _)
  refine ⟨S, ⟨_, hS⟩, S', ⟨v, ϖ, m - i, hM, hϖ, Nat.sub_le _ _, hS'⟩, fun x y => ?_⟩
  have hx := H.vm _ x.2
  have := had k m v ϖ i x.1 (cj y.1) hm hϖ hi hx.1.1 hx.2.1 (conjFun_invariant_of_heckeStable H _).1 (conjFun_invariant_of_heckeStable H _).2 fun u hu g =>
    ⟨level_invariant_maximalCompact B C v M hM x.1 hx.2.2 u hu g, congrArg conj (level_invariant_maximalCompact B C v M hM y.1 (H.vm _ y.2).2.2 u hu g)⟩
  rw [hT x]
  refine this.trans ?_
  congr 1; funext g
  rw [coe_conjFun, hecke_conj hcos v _ ϖ hϖ (Nat.sub_le _ _), hS, rightTranslate_apply₅, hS', hz]

theorem pos [IsFiniteMeasure (mu0 k m)] (H : Hy E M) (hm : 0 < m) (hsa : ConvolutionPairingAdjoint) (x : E)
    (h : ∫ g, x.1 g * conj (x.1 g) ∂mu0 k m = 0) : x = 0 := by
  have hx := H.vm _ x.2
  have e : (fun g => x.1 g * conj (x.1 g)) = fun g => (((‖x.1 g‖ ^ 2 : ℝ)) : ℂ) := by
    funext g; rw [Complex.mul_conj']; push_cast; rfl
  rw [e, integral_complex_ofReal, ofReal_eq_zero] at h
  exact Subtype.ext ((hsa k m x.1 x.1 hm x.1.continuous hx.1.1 hx.2.1 (x.1.integrable _) hx.1.1 hx.2.1).2.1 h)

end GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan
