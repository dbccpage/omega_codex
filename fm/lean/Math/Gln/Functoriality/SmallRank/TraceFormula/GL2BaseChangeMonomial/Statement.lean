import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
section defs
variable {K : Type} [Field K] [NumberField K] {j k : ℕ} {v : Pl K}
def nrm (l : Fin j → Fv K v) (a : Fin j → (Fv K v)ˣ) : X (Fv K v) j := mk (diagonal l) (fun i => a i) 1
def IsInNormShell (L A : Fin j → ℝ) (l : Fin j → Fv K v) (a : Fin j → (Fv K v)ˣ) : Prop := ∀ i, ‖l i‖ = L i ∧ ‖(a i).val‖ = A i
def IsDistinctPositive (L : Fin j → ℝ) : Prop := Function.Injective L ∧ ∀ i, 0 < L i
def IsRapidChain (ε : ℝ) (L A : Fin j → ℝ) : Prop := 0 < ε ∧ ε < 1 ∧ (∀ i, 0 < L i ∧ 0 < A i) ∧
  ∀ i i', i < i' → A i ≤ ε * A i' ∧ L i' * A i' ≤ ε * (L i * A i)
def IsTrivialNearOne (ρ : (Fv K v)ˣ →* ℂˣ) (ε : ℝ) : Prop := ∀ x : (Fv K v)ˣ, ‖x.val - 1‖ ≤ ε → ρ x = 1
abbrev hK (v : Pl K) (j : ℕ) : Measure (GLv (Fin j) v) := SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin j))
def IsMonomialOnShell (C : UnitaryIdeleCharacterPair K) (ρ : (Fv K v)ˣ →* ℂˣ) (L A : Fin j → ℝ) (κ : ℂ) (g : X (Fv K v) j → ℂ) : Prop := SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g ∧
  (∀ p, g p ≠ 0 → ∃ l a x, IsInNormShell L A l a ∧ p = act x (nrm l a)) ∧
  ∀ l a, IsInNormShell L A l a → localOrbitalIntegral C (hK v j) g (nrm l a) = κ * ∏ i, (ρ (a i) : ℂ)
def IsChainMonomial (C : UnitaryIdeleCharacterPair K) (η : (Fv K v)ˣ →* ℂˣ) (g : X (Fv K v) j → ℂ) : Prop := ∃ ε L A κ, IsTrivialNearOne η ε ∧ IsRapidChain ε L A ∧ IsMonomialOnShell C η L A κ g
def IsStandardSupportPoint (L Z Z' : Fin j → ℝ) (p : X (Fv K v) j) (z : (Fin j → (Fv K v)ˣ) × (Fin j → (Fv K v)ˣ)) : Prop :=
  ∃ x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j), ∃ l : Fin j → Fv K v, (∀ i, ‖l i‖ = L i ∧ ‖(z.1 i).val‖ = Z i ∧ ‖(z.2 i).val‖ = Z' i) ∧
    p = act x (mk (diagonal l) (fun i => z.1 i) fun i => z.2 i)
def std (ρ : (Fv K v)ˣ →* ℂˣ) (L Z Z' : Fin j → ℝ) (p : X (Fv K v) j) : ℂ :=
  if h : ∃ z, IsStandardSupportPoint L Z Z' p z then ∏ i, (ρ (h.choose.1 i * h.choose.2 i) : ℂ) else 0
def Val (v : Pl K) (Z : Fin j → ℝ) : Prop := ∀ i, ∃ x : (Fv K v)ˣ, ‖x.val‖ = Z i
def io (g : X (Fv K v) j → ℂ) (p : X (Fv K v) j) : ℂ := if (mt p).det ≠ 0 then g (mk (mt p)⁻¹ (rw p) (cl p)) else 0
def Inv (g : X (Fv K v) j → ℂ) : Prop := ∀ p, g p ≠ 0 → (mt p).det ≠ 0
def DeterminantShellIntegral (C : UnitaryIdeleCharacterPair K) (Δ : (GLv (Fin k) v × GLv (Fin k) v → ℂ) →ₗ[ℂ] ℂ) (r : ℝ) (F : YL v k → ℂ) : ℂ :=
  intN fun x : GLv (Fin k) v => intN fun y : GLv (Fin k) v => if ‖x.val.det‖ * ‖y.val.det‖ = r then
    (C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) * C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det y)) : ℂ) *
      Δ fun a => F (x⁻¹ * a.1 * inverseTransposeLocal y, x⁻¹ * a.2 * inverseTransposeLocal y, eL _ k ᵥ* x.val, eL _ k ᵥ* y.val) else 0
end defs
def ForAllFinitePlaces (P : ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (j : ℕ), Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (j : ℕ), P K v j
def Rel {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K} (ε : ℝ) (l : Fin (j + 1) → Fv K v) (a : Fin (j + 1) → (Fv K v)ˣ)
    (d e : (Fv K v)ˣ) (l' : Fin j → Fv K v) (a' : Fin j → (Fv K v)ˣ) : Prop := (∃ x, act x (nrm l a) = yd d e (nrm l' a')) ∧
  (∀ i, ‖(a' i * a i.castSucc / d ^ 2).val - 1‖ ≤ ε) ∧ ‖(e / a (Fin.last j)).val - 1‖ ≤ ε ∧ ‖d.val‖ = ‖l 0 * (a 0).val‖
def ShD : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ ε (L A : Fin (j + 1) → ℝ) l a (d e : (Fv K v)ˣ), IsRapidChain ε L A → IsInNormShell L A l a →
  d.val = d1 (nrm l a) → e.val = d2 (nrm l a) → ∃ l' a', (∀ i : Fin j, ‖l' i‖ = L i.succ * A i.succ / A i.castSucc) ∧ Rel ε l a d e l' a'
def ShU : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ ε (L A : Fin (j + 1) → ℝ) (d e : (Fv K v)ˣ) l' a', IsRapidChain ε L A → ‖d.val‖ = L 0 * A 0 →
  ‖e.val‖ = A (Fin.last j) → IsInNormShell (fun i : Fin j => L i.succ * A i.succ / A i.castSucc) (fun i => (L 0 * A 0) ^ 2 / A i.castSucc) l' a' →
  ∃ l a, IsInNormShell L A l a ∧ Rel ε l a d e l' a'
def ShN : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ ε (L A : Fin (j + 1) → ℝ) (l : Fin (j + 1) → Fv K v) a, IsRapidChain ε L A → IsInNormShell L A l a →
  ‖d1 (nrm l a)‖ = L 0 * A 0 ∧ ‖d2 (nrm l a)‖ = A (Fin.last j)
def RegularSupportOrbitalEquivalence : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ (C : UnitaryIdeleCharacterPair K) (g : X (Fv K v) j → ℂ), SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g → (∀ p, g p ≠ 0 → Reg p) →
  (∀ p, Reg p → localOrbitalIntegral C (hK v j) g p = 0) → EqL C g 0
def MonomialEquality : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ (C : UnitaryIdeleCharacterPair K) ρ (L A : Fin j → ℝ) κ (g g' : X (Fv K v) j → ℂ), IsDistinctPositive L →
  IsMonomialOnShell C ρ L A κ g → IsMonomialOnShell C ρ L A κ g' → EqL C g g'
def StandardModelProperties : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ (C : UnitaryIdeleCharacterPair K) (ρ : (Fv K v)ˣ →* ℂˣ) (L Z Z' : Fin j → ℝ), Continuous ρ → IsDistinctPositive L →
  (∀ p z, IsStandardSupportPoint L Z Z' p z → std ρ L Z Z' p = ∏ i, (ρ (z.1 i * z.2 i) : ℂ)) ∧ IsRegularSplitEquivariant ρ (std ρ L Z Z') ∧
  (Val v Z → ∃ κ ≠ 0, IsMonomialOnShell C ρ L (Z * Z') κ (std ρ L Z Z')) ∧
  io (std ρ L Z Z') = std ρ (fun i => (L i.rev)⁻¹) (fun i => Z i.rev) fun i => Z' i.rev
def StandardModelFourierGaussSum : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ ρ : (Fv K v)ˣ →* ℂˣ, Ram ρ → ∃ R : (Fv K v)ˣ, ∀ (c : (Fv K v)ˣ) (L Z Z' : Fin j → ℝ),
  IsDistinctPositive L → Val v Z → Val v Z' → ∃ κ : ℂ, LocalPartialFourier c.val (std ρ L Z Z') =
    κ • std ρ⁻¹ L (fun i => ‖R.val‖ / (‖c.val‖ * Z' i)) fun i => ‖R.val‖ / (‖c.val‖ * Z i)
def FlE : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ (C : UnitaryIdeleCharacterPair K) (g g' : X (Fv K v) j → ℂ),
  (SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g → EqL C g g ∧ ∀ c : (Fv K v)ˣ, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (LocalPartialFourier c.val g) ∧ (Inv g → Inv (LocalPartialFourier c.val g)) ∧ ∀ κ : ℂ, LocalPartialFourier c.val (κ • g) = κ • LocalPartialFourier c.val g) ∧
  (EqL C g g' → EqL C g' g ∧ (∀ g'', EqL C g' g'' → EqL C g g'') ∧ (∀ κ : ℂ, EqL C (κ • g) (κ • g')) ∧
    (∀ c : (Fv K v)ˣ, EqL C (LocalPartialFourier c.val g) (LocalPartialFourier c.val g')) ∧ (Inv g → Inv g' → EqL C.dual (io g) (io g')))
def LocalLiftDuality : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ (C : UnitaryIdeleCharacterPair K) (g : X (Fv K v) j → ℂ), SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g → Inv g →
  SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (lift g) ∧ redL C (lift g) = g ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (Fdv (lift g)) ∧ (∀ x, Fdv (lift g) x ≠ 0 → x.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)) ∧
    Inv (redL C.dual (Fdv (lift g))) ∧ EqL C.dual (redL C.dual (Fdv (lift g))) (io (LocalPartialFourier 1 g))
def MonomialDescent : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ (C : UnitaryIdeleCharacterPair K) η ε (L A : Fin (j + 1) → ℝ) κ (g : X (Fv K v) (j + 1) → ℂ) ν d e,
  IsTrivialNearOne η ε → IsRapidChain ε L A → IsMonomialOnShell C η L A κ g → IsLocalSectionMeasure ν → (localDescent C ν d e g ≠ 0 → ‖d.val‖ = L 0 * A 0 ∧ ‖e.val‖ = A (Fin.last j)) ∧
  ∃ κ', IsMonomialOnShell C η⁻¹ (fun i : Fin j => L i.succ * A i.succ / A i.castSucc) (fun i => (L 0 * A 0) ^ 2 / A i.castSucc) κ' (localDescent C ν d e g)
def JEq : Prop := ForAllFinitePlaces fun K _ _ v k => ∀ (C : UnitaryIdeleCharacterPair K) b Δ r, IsFourfoldUnipotentEquivariant b Δ →
  (∀ F : YL v k → ℂ, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ F → (∀ x, F x ≠ 0 → x.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k)) → DeterminantShellIntegral C Δ r F = DeterminantShellIntegral C Δ r (lift (redL C F))) ∧
  ∀ g g' : X (Fv K v) k → ℂ, Inv g → Inv g' → EqL C g g' → DeterminantShellIntegral C Δ r (lift g) = DeterminantShellIntegral C Δ r (lift g')
def LocalRecursion : Prop := ForAllFinitePlaces fun K _ _ v j => ∃ ν : Measure (GLv (Fin (j + 1)) v), IsLocalSectionMeasure ν ∧ ∀ (C : UnitaryIdeleCharacterPair K) (g : X (Fv K v) (j + 1) → ℂ) b Δ,
  SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g → Inv g → (∀ p, g p ≠ 0 → d1 p ≠ 0 ∧ d2 p ≠ 0) → IsFourfoldUnipotentEquivariant b Δ → ∃ (s : Finset ((Fv K v)ˣ × (Fv K v)ˣ)) (σ : (Fv K v)ˣ)
    (Δ' : (Fv K v)ˣ × (Fv K v)ˣ → (GLv (Fin j) v × GLv (Fin j) v → ℂ) →ₗ[ℂ] ℂ), ‖σ.val‖ = 1 ∧ (∀ d, IsFourfoldUnipotentEquivariant b (Δ' d)) ∧
    (∀ d e, Inv (localDescent C ν d e g)) ∧
    ∀ r, DeterminantShellIntegral C Δ r (lift g) = ∑ d ∈ s, DeterminantShellIntegral C (Δ' d) (r / ‖d.2.val‖) (lift (LocalPartialFourier (σ * d.1⁻¹).val (localDescent C ν d.1 d.2 g)))
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.MonomialDataInduction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem dis {ε} {L A : Fin j → ℝ} (h : IsRapidChain ε L A) : IsDistinctPositive L := by
  obtain ⟨e0, e1, p, c⟩ := h
  have lt : ∀ i i', i < i' → L i' < L i := fun i i' hi => by
    obtain ⟨a, b⟩ := c i i' hi
    have h1 : L i' * A i' ≤ ε * (L i * (ε * A i')) := b.trans (by gcongr; exact (p i).1.le)
    have h2 : ε * (L i * (ε * A i')) < L i * A i' := by
      have : ε * ε < 1 := by nlinarith
      have := mul_pos (p i).1 (p i').2
      nlinarith
    exact lt_of_mul_lt_mul_right (h1.trans_lt h2) (p i').2.le
  refine ⟨fun a b e => ?_, fun i => (p i).1⟩
  rcases lt_trichotomy a b with h | h | h
  · exact absurd e (lt a b h).ne'
  · exact h
  · exact absurd e (lt b a h).ne
theorem locallyConstantCompactSupport_zero₃ {α : Type} [TopologicalSpace α] : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (0 : α → ℂ) := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
theorem locallyConstantCompact_smul {α : Type} [TopologicalSpace α] (c : ℂ) {g : α → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (c • g) :=
  ⟨h.1.comp (c * ·), h.2.smul_left (f := fun _ => c)⟩
theorem isMonomialOnShell_smul {C : UnitaryIdeleCharacterPair K} {ρ} {L A : Fin j → ℝ} {κ} {g : X (Fv K v) j → ℂ} (c : ℂ) (h : IsMonomialOnShell C ρ L A κ g) :
    IsMonomialOnShell C ρ L A (c * κ) (c • g) :=
  ⟨locallyConstantCompact_smul c h.1, fun p hp => h.2.1 p fun e => hp (by simp [e]), fun l a s => by
    rw [mul_assoc, ← h.2.2 l a s]; simp only [localOrbitalIntegral, Pi.smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul _ _⟩
theorem isMonomialOnShell_zero (C : UnitaryIdeleCharacterPair K) (ρ) (L A : Fin j → ℝ) : IsMonomialOnShell C ρ L A 0 (0 : X (Fv K v) j → ℂ) :=
  ⟨locallyConstantCompactSupport_zero₃, fun p hp => absurd rfl hp, fun l a s => by simp [localOrbitalIntegral]⟩
theorem slc_const_smul {ρ} {g : X (Fv K v) j → ℂ} (c : ℂ) (h : IsRegularSplitEquivariant ρ g) : IsRegularSplitEquivariant ρ (c • g) :=
  ⟨locallyConstantCompact_smul c h.1, fun p hp => h.2.1 p fun e => hp (by simp [e]), fun p t a b d => by
    obtain ⟨x, y⟩ := h.2.2 p t a b d
    simp only [Pi.smul_apply, smul_eq_mul, x, y]; constructor <;> ring⟩
theorem val1 : Val v (1 : Fin j → ℝ) := fun _ => ⟨1, by simp⟩
theorem ram_inv {η : (Fv K v)ˣ →* ℂˣ} (h : Ram η) : Ram η⁻¹ :=
  ⟨h.1.inv, fun x => by simp [h.2.1 x], by
    obtain ⟨x, a, b⟩ := h.2.2
    exact ⟨x, a, by simpa using b⟩⟩
theorem isTrivialNearOne_inv {η : (Fv K v)ˣ →* ℂˣ} {ε} (h : IsTrivialNearOne η ε) : IsTrivialNearOne η⁻¹ ε := fun x hx => by simp [h x hx]
theorem matrixPart_mk₂ {A : Type} [CommRing A] (g : Matrix (Fin j) (Fin j) A) (x y) : mt (mk g x y) = g := rfl
theorem rw_mk {A : Type} [CommRing A] (g : Matrix (Fin j) (Fin j) A) (x y) : rw (mk g x y) = x := rfl
theorem cl_mk {A : Type} [CommRing A] (g : Matrix (Fin j) (Fin j) A) (x y) : cl (mk g x y) = y := rfl
theorem det_act (x : GL (Fin j) (Fv K v)) (p : X (Fv K v) j) : (mt (act x p)).det = (mt p).det := by
  rw [act, matrixPart_mk₂, det_mul, det_mul, mul_right_comm, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one, one_mul]
theorem d_act (x : GL (Fin j) (Fv K v)) (p : X (Fv K v) j) : d1 (act x p) = d1 p ∧ d2 (act x p) = d2 p := by
  have e : x.val * (x⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  constructor
  · simp only [d1, act, matrixPart_mk₂, rw_mk, cl_mk, mulVec_mulVec, ← dotProduct_mulVec]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, e, Matrix.mul_one, ← Matrix.mul_assoc x.val, e, Matrix.one_mul]
  · simp only [d2, act, rw_mk, cl_mk, ← dotProduct_mulVec, mulVec_mulVec, e, one_mulVec]
theorem invertibleSupport_of_isMonomialOnShell {C : UnitaryIdeleCharacterPair K} {ρ} {L A : Fin j → ℝ} {κ} {g : X (Fv K v) j → ℂ} (d : IsDistinctPositive L) (h : IsMonomialOnShell C ρ L A κ g) : Inv g := fun p hp => by
  obtain ⟨l, a, x, s, rfl⟩ := h.2.1 p hp
  rw [det_act, nrm, matrixPart_mk₂, det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ e => by have := (s i).1; rw [e, norm_zero] at this; exact (d.2 i).ne this
theorem isMonomialOnShell_congr {C : UnitaryIdeleCharacterPair K} {ρ} {L A A' : Fin j → ℝ} {κ} {g : X (Fv K v) j → ℂ} (h : IsMonomialOnShell C ρ L A κ g) (e : A = A') :
    IsMonomialOnShell C ρ L A' κ g := e ▸ h
theorem toStd (hM : MonomialEquality) (hS : StandardModelProperties) (hF : FlE) {C : UnitaryIdeleCharacterPair K} {ρ : (Fv K v)ˣ →* ℂˣ} {L A : Fin j → ℝ} {κ} {g : X (Fv K v) j → ℂ}
    (c : Continuous ρ) (d : IsDistinctPositive L) (h : IsMonomialOnShell C ρ L A κ g) : g = 0 ∨ (Val v A ∧ ∃ κ' : ℂ, EqL C g (κ' • std ρ L A 1)) := by
  by_cases e : g = 0
  · exact .inl e
  obtain ⟨p, hp⟩ := Function.ne_iff.1 e
  obtain ⟨l, a, x, s, -⟩ := h.2.1 p hp
  have vA : Val v A := fun i => ⟨a i, (s i).2⟩
  obtain ⟨κ₀, n, m⟩ := (hS K v j C ρ L A 1 c d).2.2.1 vA
  rw [mul_one] at m
  have := isMonomialOnShell_smul (κ / κ₀) m
  rw [div_mul_cancel₀ _ n] at this
  exact .inr ⟨vA, _, hM K v j C ρ L A κ _ _ d h this⟩
theorem fourier_monomial_data (hM : MonomialEquality) (hS : StandardModelProperties) (hG : StandardModelFourierGaussSum) (hF : FlE) {ρ : (Fv K v)ˣ →* ℂˣ} (r : Ram ρ) (j : ℕ) : ∃ R : ℝ, 0 < R ∧
    ∀ (C : UnitaryIdeleCharacterPair K) (L A : Fin j → ℝ) κ (g : X (Fv K v) j → ℂ), IsDistinctPositive L → IsMonomialOnShell C ρ L A κ g → ∃ g', EqL C g g' ∧ IsRegularSplitEquivariant ρ g' ∧ Inv g' ∧
      ∀ c : (Fv K v)ˣ, (∃ κ', IsMonomialOnShell C ρ⁻¹ L (fun i => R ^ 2 / (‖c.val‖ ^ 2 * A i)) κ' (LocalPartialFourier c.val g')) ∧
        (c = 1 → ∃ κ', IsMonomialOnShell C.dual ρ⁻¹ (fun i => (L i.rev)⁻¹) (fun i => R ^ 2 / A i.rev) κ' (io (LocalPartialFourier c.val g'))) := by
  obtain ⟨R, hR⟩ := hG K v j ρ r
  have R0 : 0 < ‖R.val‖ := norm_pos_iff.2 R.ne_zero
  refine ⟨‖R.val‖, R0, fun C L A κ g d h => ?_⟩
  have f0 : ∀ c : (Fv K v)ˣ, LocalPartialFourier c.val (0 : X (Fv K v) j → ℂ) = 0 := fun c => by
    simpa using (((hF K v j C 0 0).1 locallyConstantCompactSupport_zero₃).2 c).2.2 0
  rcases toStd hM hS hF r.1 d h with rfl | ⟨vA, κ', e⟩
  · refine ⟨0, ((hF K v j C 0 0).1 locallyConstantCompactSupport_zero₃).1, by simpa using slc_const_smul 0 (hS K v j C ρ L A 1 r.1 d).2.1, fun p hp => absurd rfl hp,
      fun c => ⟨⟨0, by rw [f0]; exact isMonomialOnShell_zero _ _ _ _⟩, fun _ => ⟨0, ?_⟩⟩⟩
    have : io (0 : X (Fv K v) j → ℂ) = 0 := by funext p; simp [io]
    rw [f0, this]; exact isMonomialOnShell_zero _ _ _ _
  have S := hS K v j C ρ L A 1 r.1 d
  obtain ⟨κ₀, -, m⟩ := S.2.2.1 vA
  refine ⟨_, e, slc_const_smul _ S.2.1, invertibleSupport_of_isMonomialOnShell d (isMonomialOnShell_smul κ' m), fun c => ?_⟩
  obtain ⟨κ₁, e₁⟩ := hR c L A 1 d vA val1
  have c0 : 0 < ‖c.val‖ := norm_pos_iff.2 c.ne_zero
  have vz : Val v fun i : Fin j => ‖R.val‖ / (‖c.val‖ * (1 : Fin j → ℝ) i) := fun i => ⟨R / c, by simp⟩
  rw [(((hF K v j C _ 0).1 S.2.1.1).2 c).2.2, e₁, smul_smul]
  have S' := fun C => hS K v j C ρ⁻¹ L (fun i => ‖R.val‖ / (‖c.val‖ * (1 : Fin j → ℝ) i)) (fun i => ‖R.val‖ / (‖c.val‖ * A i))
    (ram_inv r).1 d
  constructor
  · obtain ⟨κ₂, -, m₂⟩ := (S' C).2.2.1 vz
    refine ⟨_, isMonomialOnShell_congr (isMonomialOnShell_smul _ m₂) ?_⟩
    funext i; simp only [Pi.mul_apply, Pi.one_apply]; ring
  · rintro rfl
    have i1 : ∀ (a : ℂ) (f : X (Fv K v) j → ℂ), io (a • f) = a • io f := fun a f => by
      funext p; simp only [io, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    rw [i1, (S' C).2.2.2]
    have d' : IsDistinctPositive fun i : Fin j => (L i.rev)⁻¹ :=
      ⟨fun a b h => Fin.rev_injective (d.1 (inv_injective h)), fun i => inv_pos.2 (d.2 _)⟩
    obtain ⟨κ₂, -, m₂⟩ := (hS K v j C.dual ρ⁻¹ _ _ (fun i => ‖R.val‖ / (‖(1 : (Fv K v)ˣ).val‖ * A i.rev)) (ram_inv r).1 d').2.2.1
      (fun i => vz i.rev)
    refine ⟨_, isMonomialOnShell_congr (isMonomialOnShell_smul _ m₂) ?_⟩
    funext i; simp only [Pi.mul_apply, Pi.one_apply, Units.val_one, norm_one]; ring
theorem isRapidChain_step {ε} {L A : Fin (j + 1) → ℝ} (h : IsRapidChain ε L A) {R c : ℝ} (R0 : 0 < R) (c0 : 0 < c) :
    IsRapidChain ε (fun i : Fin j => L i.succ * A i.succ / A i.castSucc) fun i => R ^ 2 / (c ^ 2 * ((L 0 * A 0) ^ 2 / A i.castSucc)) := by
  obtain ⟨e0, e1, p, k⟩ := h
  have q := mul_pos (p 0).1 (p 0).2
  set t := R ^ 2 / (c ^ 2 * (L 0 * A 0) ^ 2) with ht
  have t0 : 0 < t := by positivity
  have f : ∀ i : Fin j, R ^ 2 / (c ^ 2 * ((L 0 * A 0) ^ 2 / A i.castSucc)) = t * A i.castSucc := fun i => by
    have := (p i.castSucc).2; rw [ht]; field_simp
  have f' : ∀ i : Fin j, L i.succ * A i.succ / A i.castSucc * (t * A i.castSucc) = t * (L i.succ * A i.succ) := fun i => by
    have := (p i.castSucc).2; field_simp
  refine ⟨e0, e1, fun i => ⟨div_pos (mul_pos (p _).1 (p _).2) (p _).2, by simp only [f]; exact mul_pos t0 (p _).2⟩, fun i i' hi => ?_⟩
  simp only [f, f']
  have a := (k i.castSucc i'.castSucc (by simpa using hi)).1
  have b := (k i.succ i'.succ (by simpa using hi)).2
  constructor <;> nlinarith
theorem isRapidChain_dual {ε} {L A : Fin j → ℝ} (h : IsRapidChain ε L A) {R : ℝ} (R0 : 0 < R) :
    IsRapidChain ε (fun i => (L i.rev)⁻¹) fun i => R ^ 2 / A i.rev := by
  obtain ⟨e0, e1, p, k⟩ := h
  refine ⟨e0, e1, fun i => ⟨inv_pos.2 (p _).1, div_pos (by positivity) (p _).2⟩, fun i i' hi => ?_⟩
  obtain ⟨a, b⟩ := k i'.rev i.rev (Fin.rev_lt_rev.2 hi)
  obtain ⟨l1, a1⟩ := p i.rev
  obtain ⟨l2, a2⟩ := p i'.rev
  have R2 : 0 < R ^ 2 := by positivity
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ a1 a2]; nlinarith
  · have x : ∀ l a : ℝ, l⁻¹ * (R ^ 2 / a) = R ^ 2 / (l * a) := fun l a => by ring
    simp only [x]
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos l2 a2) (mul_pos l1 a1)]; nlinarith
end CyclicBaseChange.E.MonomialDataInduction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
def IsInvariantOnDescentOrbits {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K} (B : Set ((Fv K v)ˣ × (Fv K v)ˣ)) (h : X (Fv K v) (j + 1) → ℂ) : Prop :=
  SimpleTraceFormula.IsLocallyConstantCompactSupport₂ h ∧ Inv h ∧ (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)), ∀ p, h (act k p) = h p) ∧
  ∀ p, h p ≠ 0 → ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)), ∃ d ∈ B, ∃ q, p = act k (yd d.1 d.2 q)
def SectionMeasureInvariantModel : Prop := ForAllFinitePlaces fun K _ _ v j => ∃ ν : Measure (GLv (Fin (j + 1)) v), IsLocalSectionMeasure ν ∧ ∀ (C : UnitaryIdeleCharacterPair K) (g : X (Fv K v) (j + 1) → ℂ),
  SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g → Inv g → (∀ p, g p ≠ 0 → d1 p ≠ 0 ∧ d2 p ≠ 0) → (∀ d e, Inv (localDescent C ν d e g)) ∧
    ∃ h, IsInvariantOnDescentOrbits Set.univ h ∧ EqL C g h ∧ ∀ d e q, h (yd d e q) = localDescent C ν d e g q
def JrS : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ (h : X (Fv K v) (j + 1) → ℂ) (σ : (Fv K v)ˣ), IsInvariantOnDescentOrbits Set.univ h →
  ∃ (s : Finset ((Fv K v)ˣ × (Fv K v)ˣ)) (B : (Fv K v)ˣ × (Fv K v)ˣ → Set ((Fv K v)ˣ × (Fv K v)ˣ))
    (H : (Fv K v)ˣ × (Fv K v)ˣ → X (Fv K v) (j + 1) → ℂ), (∀ p, h p = ∑ d ∈ s, H d p) ∧ ∀ d ∈ s, IsCompact (B d) ∧ IsOpen (B d) ∧
      IsInvariantOnDescentOrbits (B d) (H d) ∧ ∀ x ∈ B d, ‖x.2.val‖ = ‖d.2.val‖ ∧
        LocalPartialFourier (σ * x.1⁻¹).val (fun q => H d (yd x.1 x.2 q)) = LocalPartialFourier (σ * d.1⁻¹).val (fun q => h (yd d.1 d.2 q))
def JrL : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ g : X (Fv K v) j → ℂ, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g → Inv g → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (lift g)
def JrE : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ (I : GLv (Fin (j + 1)) v → GLv (Fin (j + 1)) v → ℂ) (I' : GLv (Fin j) v → GLv (Fin j) v → ℂ) (m : ℤ),
  (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)), ∀ x y, I (x * k) y = I x y ∧ I x (y * k) = I x y) →
  (∀ μ μ', I (SymplecticTransfer.tμ _ v μ) (SymplecticTransfer.tμ _ v μ') ≠ 0 → μ (Fin.last j) = 0 ∧ μ' (Fin.last j) = m) →
  (∀ x y, I (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ x) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ y * SymplecticTransfer.tμ _ v (Pi.single (Fin.last j) m)) =
    (‖x.val.det‖ * ‖y.val.det‖ * SymplecticTransfer.qv v ^ (j * m) : ℝ) * I' x y) →
  (intN fun x => intN fun y => I x y) = intN fun x => intN fun y => I' x y
def SinglePieceDescent : Prop := ForAllFinitePlaces fun K _ _ v j => ∀ (C : UnitaryIdeleCharacterPair K) (b : Bool) Δ (B : Set ((Fv K v)ˣ × (Fv K v)ˣ)) (h : X (Fv K v) (j + 1) → ℂ)
  (H : X (Fv K v) j → ℂ) (e : (Fv K v)ˣ), IsFourfoldUnipotentEquivariant b Δ → IsCompact B → IsOpen B → IsInvariantOnDescentOrbits B h →
  (∀ x ∈ B, ‖x.2.val‖ = ‖e.val‖ ∧ LocalPartialFourier ((if b then 1 else -1 : (Fv K v)ˣ) * x.1⁻¹).val (fun q => h (yd x.1 x.2 q)) = H) →
  ∃ Δ' : (GLv (Fin j) v × GLv (Fin j) v → ℂ) →ₗ[ℂ] ℂ, IsFourfoldUnipotentEquivariant b Δ' ∧ ∀ r, DeterminantShellIntegral C Δ r (lift h) = DeterminantShellIntegral C Δ' (r / ‖e.val‖) (lift H)
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.StandardMonomialFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext act_one act_act)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
def ph (ρ : (Fv K v)ˣ →* ℂˣ) (Z : ℝ) (s : Fv K v) : ℂ :=
  if h : s ≠ 0 ∧ ‖s‖ = Z then (ρ (Units.mk0 s h.1) : ℂ) else 0
theorem sphereCharacter_unit (ρ : (Fv K v)ˣ →* ℂˣ) (Z : ℝ) (s : (Fv K v)ˣ) (h : ‖s.val‖ = Z) : ph ρ Z s.val = ρ s := by
  have : (s.val ≠ 0 ∧ ‖s.val‖ = Z) := ⟨s.ne_zero, h⟩
  rw [ph, dif_pos this]; congr 2; exact Units.ext rfl
theorem sphereCharacter_eq_zero (ρ : (Fv K v)ˣ →* ℂˣ) (Z : ℝ) {s : Fv K v} (h : ¬ (s ≠ 0 ∧ ‖s‖ = Z)) : ph ρ Z s = 0 := by
  rw [ph, dif_neg h]
theorem inv_val_mul (x : GL (Fin j) (Fv K v)) : (x⁻¹).val * x.val = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
theorem val_mul_inv (x : GL (Fin j) (Fv K v)) : x.val * (x⁻¹).val = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
theorem diag_of_intertw {L : Fin j → ℝ} (hL : Function.Injective L) {l l' : Fin j → Fv K v}
    (hl : ∀ i, ‖l i‖ = L i) (hl' : ∀ i, ‖l' i‖ = L i) (s : GL (Fin j) (Fv K v))
    (h : s.val * diagonal l = diagonal l' * s.val) : l' = l ∧ ∃ t : Fin j → (Fv K v)ˣ, s = SymplecticTransfer.dg t := by
  have e : ∀ a b, s.val a b * l b = l' a * s.val a b := fun a b => by
    have := congrFun (congrFun h a) b
    simpa [mul_diagonal, diagonal_mul] using this
  have col : ∀ b, ∃ a, s.val a b ≠ 0 := fun b => by
    by_contra hc
    push Not at hc
    exact RegularOrbitalIntegrals.det_ne s (Matrix.det_eq_zero_of_column_eq_zero b hc)
  have dg0 : ∀ a b, s.val a b ≠ 0 → a = b := fun a b hab => by
    have : l b = l' a := by
      have := e a b
      rw [mul_comm (l' a)] at this
      exact mul_left_cancel₀ hab this
    exact hL (by rw [← hl' a, ← this, hl b])
  have ll : l' = l := funext fun b => by
    obtain ⟨a, ha⟩ := col b
    obtain rfl := dg0 a b ha
    have := e a a
    rw [mul_comm (l' a)] at this
    exact (mul_left_cancel₀ ha this).symm
  have nz : ∀ b, s.val b b ≠ 0 := fun b => by
    obtain ⟨a, ha⟩ := col b
    obtain rfl := dg0 a b ha
    exact ha
  refine ⟨ll, fun i => Units.mk0 _ (nz i), Units.ext ?_⟩
  rw [SymplecticTransfer.diagonalGL_val]
  refine Matrix.ext fun a b => ?_
  by_cases hab : a = b
  · subst hab; simp
  · rw [diagonal_apply_ne _ hab]
    exact not_not.1 fun hc => hab (dg0 a b hc)
theorem cmp {L : Fin j → ℝ} (hL : Function.Injective L) {l l' : Fin j → Fv K v}
    (hl : ∀ i, ‖l i‖ = L i) (hl' : ∀ i, ‖l' i‖ = L i) {x y : GL (Fin j) (Fv K v)} {r c r' c' : Fin j → Fv K v}
    (h : act x (mk (diagonal l) r c) = act y (mk (diagonal l') r' c')) :
    l' = l ∧ ∃ t : Fin j → (Fv K v)ˣ, y = SymplecticTransfer.dg t * x ∧ (∀ i, r i = r' i * (t i).val) ∧ ∀ i, c' i = (t i).val * c i := by
  have h1 : (x⁻¹).val * diagonal l * x.val = (y⁻¹).val * diagonal l' * y.val := congrArg mt h
  have h2 : r ᵥ* x.val = r' ᵥ* y.val := congrArg rw h
  have h3 : (x⁻¹).val *ᵥ c = (y⁻¹).val *ᵥ c' := congrArg cl h
  have h4 : (y * x⁻¹).val * diagonal l = diagonal l' * (y * x⁻¹).val := by
    have : y.val * ((x⁻¹).val * diagonal l * x.val) * (x⁻¹).val = diagonal l' * (y.val * (x⁻¹).val) := by
      rw [h1]
      calc _ = (y.val * (y⁻¹).val) * diagonal l' * (y.val * (x⁻¹).val) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [val_mul_inv, Matrix.one_mul]
    rw [Units.val_mul, ← this]
    calc _ = y.val * (x⁻¹).val * diagonal l * ((x.val * (x⁻¹).val)) := by rw [val_mul_inv, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  obtain ⟨ll, t, ht⟩ := diag_of_intertw hL hl hl' _ h4
  have hy : y = SymplecticTransfer.dg t * x := by rw [← ht]; group
  refine ⟨ll, t, hy, fun i => ?_, fun i => ?_⟩
  · have e : r = r' ᵥ* (SymplecticTransfer.dg t).val := by
      have := congrArg (· ᵥ* (x⁻¹).val) h2
      simp only [vecMul_vecMul, val_mul_inv, vecMul_one] at this
      rw [this, hy, Units.val_mul, Matrix.mul_assoc, val_mul_inv, Matrix.mul_one]
    rw [e, SymplecticTransfer.diagonalGL_val, vecMul_diagonal]
  · have e : c' = (SymplecticTransfer.dg t).val *ᵥ c := by
      have := congrArg (y.val *ᵥ ·) h3
      simp only [mulVec_mulVec, val_mul_inv, one_mulVec] at this
      rw [← this, hy, Units.val_mul, Matrix.mul_assoc, val_mul_inv, Matrix.mul_one]
    rw [e, SymplecticTransfer.diagonalGL_val, mulVec_diagonal]
theorem std_eq (ρ : (Fv K v)ˣ →* ℂˣ) {L : Fin j → ℝ} (Z Z' : Fin j → ℝ) (hL : Function.Injective L) {l : Fin j → Fv K v}
    (hl : ∀ i, ‖l i‖ = L i) {x : GL (Fin j) (Fv K v)} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)) (r c : Fin j → Fv K v) :
    std ρ L Z Z' (act x (mk (diagonal l) r c)) = ∏ i, (ph ρ (Z i) (r i) * ph ρ (Z' i) (c i)) := by
  by_cases h : ∃ z, IsStandardSupportPoint L Z Z' (act x (mk (diagonal l) r c)) z
  · rw [std, dif_pos h]
    obtain ⟨y, hy, l', hn, e⟩ := h.choose_spec
    set z := h.choose
    obtain ⟨ll, t, ty, h1, h2⟩ := cmp hL hl (fun i => (hn i).1) e
    have ht : ∀ i, ‖(t i).val‖ = 1 := by
      refine SymplecticTransfer.diagonal_mem_integralGL_iff.1 ?_
      have : SymplecticTransfer.dg t = y * x⁻¹ := by rw [ty]; group
      rw [this]; exact mul_mem hy (inv_mem hx)
    refine Finset.prod_congr rfl fun i _ => ?_
    have r1 : r i = (z.1 i * t i).val := h1 i
    have c1 : c i = ((t i)⁻¹ * z.2 i).val := by
      rw [Units.val_mul, h2 i, ← mul_assoc, Units.inv_mul, one_mul]
    rw [r1, c1, sphereCharacter_unit ρ _ _ (by rw [Units.val_mul, norm_mul, ht, mul_one, (hn i).2.1]),
      sphereCharacter_unit ρ _ _ (by rw [Units.val_mul, norm_mul, (hn i).2.2, Units.val_inv_eq_inv_val, norm_inv, ht, inv_one, one_mul]), ← Units.val_mul, ← map_mul,
      show (z.1 i * t i) * ((t i)⁻¹ * z.2 i) = z.1 i * z.2 i by rw [mul_assoc, mul_inv_cancel_left]]
  · rw [std, dif_neg h]
    symm
    by_contra hne
    have hz : ∀ i, (r i ≠ 0 ∧ ‖r i‖ = Z i) ∧ (c i ≠ 0 ∧ ‖c i‖ = Z' i) := fun i => by
      have := Finset.prod_ne_zero_iff.1 hne i (Finset.mem_univ i)
      refine ⟨?_, ?_⟩
      · by_contra hc; exact this (by rw [sphereCharacter_eq_zero ρ _ hc, zero_mul])
      · by_contra hc; exact this (by rw [sphereCharacter_eq_zero ρ _ hc, mul_zero])
    refine h ⟨(fun i => Units.mk0 _ (hz i).1.1, fun i => Units.mk0 _ (hz i).2.1), x, hx, l, fun i => ⟨hl i, (hz i).1.2, (hz i).2.2⟩, ?_⟩
    rfl
theorem std_wd (ρ : (Fv K v)ˣ →* ℂˣ) {L Z Z' : Fin j → ℝ} (hL : Function.Injective L) {p : X (Fv K v) j} {z}
    (h : IsStandardSupportPoint L Z Z' p z) : std ρ L Z Z' p = ∏ i, (ρ (z.1 i * z.2 i) : ℂ) := by
  obtain ⟨x, hx, l, hn, rfl⟩ := h
  rw [std_eq ρ Z Z' hL (fun i => (hn i).1) hx]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sphereCharacter_unit ρ _ _ (hn i).2.1, sphereCharacter_unit ρ _ _ (hn i).2.2, map_mul, Units.val_mul]
end CyclicBaseChange.E.StandardMonomialFunction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.StandardMonomialFunction
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
section nrm
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
def fE (q : Matrix (Fin j) (Fin j) (Fv K v) × (Fin j → Fv K v) × Matrix (Fin j) (Fin j) (Fv K v)) :
    Matrix (Fin j) (Fin j) (Fv K v) × Matrix (Fin j) (Fin j) (Fv K v) :=
  ((1 + q.1) * q.2.2 - diagonal q.2.1 * (1 + q.1), q.2.2)
def dgL : (Fin j → Fv K v) →L[Fv K v] Matrix (Fin j) (Fin j) (Fv K v) :=
  LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Fin j) (Fv K v) (Fv K v))
theorem map_nhds_diagonal_eq {l₀ : Fin j → Fv K v} (hl : Function.Injective l₀) :
    map fE (𝓝 ((0, l₀, diagonal l₀) : Matrix (Fin j) (Fin j) (Fv K v) × (Fin j → Fv K v) × Matrix (Fin j) (Fin j) (Fv K v))) =
      𝓝 (0, diagonal l₀) := by
  have c1 : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace (Fv K v) E] [FiniteDimensional (Fv K v) E], CompleteSpace E :=
    fun E _ _ _ => FiniteDimensional.complete (Fv K v) E
  have := c1 (Matrix (Fin j) (Fin j) (Fv K v) × (Fin j → Fv K v) × Matrix (Fin j) (Fin j) (Fv K v))
  have := c1 (Matrix (Fin j) (Fin j) (Fv K v) × Matrix (Fin j) (Fin j) (Fv K v))
  set a : Matrix (Fin j) (Fin j) (Fv K v) × (Fin j → Fv K v) × Matrix (Fin j) (Fin j) (Fv K v) := (0, l₀, diagonal l₀)
  have P1 := (ContinuousLinearMap.fst (Fv K v) (Matrix (Fin j) (Fin j) (Fv K v)) ((Fin j → Fv K v) × Matrix (Fin j) (Fin j) (Fv K v))).hasStrictFDerivAt (x := a)
  have P2 := (ContinuousLinearMap.snd (Fv K v) (Matrix (Fin j) (Fin j) (Fv K v)) ((Fin j → Fv K v) × Matrix (Fin j) (Fin j) (Fv K v))).hasStrictFDerivAt (x := a)
  have P3 := ((ContinuousLinearMap.fst (Fv K v) (Fin j → Fv K v) (Matrix (Fin j) (Fin j) (Fv K v))).comp (ContinuousLinearMap.snd (Fv K v) (Matrix (Fin j) (Fin j) (Fv K v)) ((Fin j → Fv K v) × Matrix (Fin j) (Fin j) (Fv K v)))).hasStrictFDerivAt (x := a)
  have P4 := ((ContinuousLinearMap.snd (Fv K v) (Fin j → Fv K v) (Matrix (Fin j) (Fin j) (Fv K v))).comp (ContinuousLinearMap.snd (Fv K v) (Matrix (Fin j) (Fin j) (Fv K v)) ((Fin j → Fv K v) × Matrix (Fin j) (Fin j) (Fv K v)))).hasStrictFDerivAt (x := a)
  have P5 := ((dgL (K := K) (v := v) (j := j)).comp ((ContinuousLinearMap.fst (Fv K v) (Fin j → Fv K v) (Matrix (Fin j) (Fin j) (Fv K v))).comp (ContinuousLinearMap.snd (Fv K v) (Matrix (Fin j) (Fin j) (Fv K v)) ((Fin j → Fv K v) × Matrix (Fin j) (Fin j) (Fv K v))))).hasStrictFDerivAt (x := a)
  have P6 := P1.const_add (1 : Matrix (Fin j) (Fin j) (Fv K v))
  have hf := (((P6.mul' P4).sub (P5.mul' P6)).prodMk P4)
  have e := hf.map_nhds_eq_of_surj ?_
  · have e2 : a = (0, l₀, diagonal l₀) := rfl
    have e3 : (fE a : Matrix (Fin j) (Fin j) (Fv K v) × Matrix (Fin j) (Fin j) (Fv K v)) = (0, diagonal l₀) := by simp [fE, a]
    rw [← e3]
    exact e
  · refine LinearMap.range_eq_top.2 fun ⟨A, B⟩ => ?_
    refine ⟨(of fun a b => if a = b then 0 else (A - B) a b / (l₀ b - l₀ a), fun a => -(A - B) a a, B), ?_⟩
    refine Prod.ext ?_ ?_
    · change (1 + (0 : Matrix (Fin j) (Fin j) (Fv K v))) * B + (of fun a b => if a = b then 0 else (A - B) a b / (l₀ b - l₀ a)) * diagonal l₀ -
        (diagonal l₀ * (of fun a b => if a = b then 0 else (A - B) a b / (l₀ b - l₀ a)) + diagonal (fun a => -(A - B) a a) * (1 + 0)) = A
      rw [add_zero, Matrix.one_mul, Matrix.mul_one]
      refine Matrix.ext fun a b => ?_
      rw [Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, mul_diagonal, diagonal_mul, of_apply]
      by_cases hab : a = b
      · subst hab
        simp
      · have hne : l₀ b - l₀ a ≠ 0 := sub_ne_zero.2 fun h => hab (hl h).symm
        rw [if_neg hab, diagonal_apply_ne _ hab]
        field_simp
        simp only [Matrix.sub_apply]
        ring
    · rfl
theorem eventually_conj_diagonal_nhds {l₀ : Fin j → Fv K v} (hl : Function.Injective l₀) {U : Set (GL (Fin j) (Fv K v))} (hU : U ∈ 𝓝 1)
    {V : Set (Fin j → Fv K v)} (hV : V ∈ 𝓝 l₀) : ∀ᶠ γ in 𝓝 (diagonal l₀ : Matrix (Fin j) (Fin j) (Fv K v)),
      ∃ u ∈ U, ∃ l ∈ V, γ = (u⁻¹).val * diagonal l * u.val := by
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL hU
  have hr : (0 : ℝ) < (SymplecticTransfer.qv v)⁻¹ ^ (m + 1) := pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ v)) _
  have hN : {n : Matrix (Fin j) (Fin j) (Fv K v) | ∀ a b, ‖n a b‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ (m + 1)} ∈ 𝓝 (0 : Matrix (Fin j) (Fin j) (Fv K v)) := by
    have : ∀ a b, ∀ᶠ n : Matrix (Fin j) (Fin j) (Fv K v) in 𝓝 0, ‖n a b‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ (m + 1) := fun a b => by
      have c : Continuous fun n : Matrix (Fin j) (Fin j) (Fv K v) => ‖n a b‖ := (continuous_id.matrix_elem a b).norm
      exact (c.tendsto' 0 0 (by simp)).eventually_le_const hr
    exact eventually_all.2 fun a => eventually_all.2 (this a)
  have hW := prod_mem_nhds hN (prod_mem_nhds hV (univ_mem (f := 𝓝 (diagonal l₀ : Matrix (Fin j) (Fin j) (Fv K v)))))
  have h2 := image_mem_map (m := fE (K := K) (v := v) (j := j)) hW
  rw [map_nhds_diagonal_eq hl] at h2
  have h3 : Tendsto (fun γ : Matrix (Fin j) (Fin j) (Fv K v) => ((0 : Matrix (Fin j) (Fin j) (Fv K v)), γ)) (𝓝 (diagonal l₀)) (𝓝 (0, diagonal l₀)) :=
    (Continuous.prodMk continuous_const continuous_id).tendsto _
  filter_upwards [h3 h2] with γ hγ
  obtain ⟨⟨n, l, γ'⟩, ⟨hn, hl', -⟩, e⟩ := hγ
  have e1 : (1 + n) * γ' - diagonal l * (1 + n) = 0 := congrArg Prod.fst e
  have e2 : γ' = γ := congrArg Prod.snd e
  subst e2
  obtain ⟨u, hu, hu'⟩ := SymplecticTransfer.Cong.exists_gl (m := m + 1) (Nat.succ_pos _) (g := 1 + n) (fun a b => by simpa using hn a b)
  refine ⟨u, hm u (SymplecticTransfer.principalCongruenceSubgroupGL_anti (Nat.le_succ m) hu), l, hl', ?_⟩
  have e3 : u.val * γ' = diagonal l * u.val := by rw [hu']; exact sub_eq_zero.1 e1
  rw [Matrix.mul_assoc, ← e3, ← Matrix.mul_assoc, inv_val_mul, Matrix.one_mul]
end nrm
theorem near {l₀ : Fin j → Fv K v} (hl : Function.Injective l₀) {U : Set (GL (Fin j) (Fv K v))} (hU : U ∈ 𝓝 1)
    {V : Set (Fin j → Fv K v)} (hV : V ∈ 𝓝 l₀) : ∀ᶠ γ in 𝓝 (diagonal l₀ : Matrix (Fin j) (Fin j) (Fv K v)),
      ∃ u ∈ U, ∃ l ∈ V, γ = (u⁻¹).val * diagonal l * u.val := eventually_conj_diagonal_nhds hl hU hV
end CyclicBaseChange.E.StandardMonomialFunction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.StandardMonomialFunction
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext act_one act_act)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem norm_one_of {u : Fv K v} (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have h1 : ‖u‖ ≤ 1 := by
    have := SymplecticTransfer.norm_add_le_of_le_local (x := u - 1) (y := 1) (r := 1) h.le (by simp)
    simpa using this
  refine le_antisymm h1 ?_
  by_contra hc
  have := SymplecticTransfer.norm_sub_le_of_le_local (x := u) (y := u - 1) (r := max ‖u‖ ‖u - 1‖) (le_max_left _ _) (le_max_right _ _)
  rw [sub_sub_cancel, norm_one] at this
  exact absurd this (not_le.2 (max_lt (not_le.1 hc) h))
theorem ker_small (ρ : (Fv K v)ˣ →* ℂˣ) (hρ : Continuous ρ) :
    ∃ m : ℕ, 0 < m ∧ ∀ u : (Fv K v)ˣ, ‖u.val - 1‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m → ρ u = 1 := by
  have c : Continuous fun u : (Fv K v)ˣ => ‖((ρ u : ℂˣ) : ℂ) - 1‖ := ((Units.continuous_val.comp hρ).sub continuous_const).norm
  have hV : ∀ᶠ u : (Fv K v)ˣ in 𝓝 1, ‖((ρ u : ℂˣ) : ℂ) - 1‖ ≤ 1 / 2 :=
    (c.tendsto' 1 0 (by simp)).eventually_le_const (by norm_num)
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, eventually_comap] at hV
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hV
  have q1 : (SymplecticTransfer.qv v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)
  have q0 : 0 < (SymplecticTransfer.qv v)⁻¹ := inv_pos.2 (SymplecticTransfer.residueCard_pos₃ v)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ q1
  have hε : (SymplecticTransfer.qv v)⁻¹ ^ (m + 1) < δ := (pow_le_pow_of_le_one q0.le q1.le (Nat.le_succ m)).trans_lt hm
  have hε1 : (SymplecticTransfer.qv v)⁻¹ ^ (m + 1) < 1 := pow_lt_one₀ q0.le q1 (Nat.succ_ne_zero m)
  refine ⟨m + 1, Nat.succ_pos m, fun u hu => ?_⟩
  have hn : ‖u.val‖ = 1 := norm_one_of (hu.trans_lt hε1)
  have hp : ∀ k : ℕ, ‖(u ^ k).val - 1‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ (m + 1) := fun k => by
    induction k with
    | zero => simpa using (pow_pos (SymplecticTransfer.residueCard_pos₃ v) (m + 1)).le
    | succ k ih =>
      have e : (u ^ (k + 1)).val - 1 = (u ^ k).val * (u.val - 1) + ((u ^ k).val - 1) := by
        rw [pow_succ, Units.val_mul]; ring
      rw [e]
      refine SymplecticTransfer.norm_add_le_of_le_local ?_ ih
      rw [norm_mul, Units.val_pow_eq_pow_val, norm_pow, hn, one_pow, one_mul]
      exact hu
  have := ArtinSatoTate.Ok.nss (a := ((ρ u : ℂˣ) : ℂ)) fun k => by
    have h2 := hb (y := (u ^ k).val) (by rw [dist_eq_norm]; exact (hp k).trans_lt hε) (a := u ^ k) rfl
    rwa [map_pow, Units.val_pow_eq_pow_val] at h2
  exact Units.ext this
theorem sphereCharacter_mul_unit (ρ : (Fv K v)ˣ →* ℂˣ) (Z : ℝ) (s : Fv K v) {τ : (Fv K v)ˣ} (h : ‖τ.val‖ = 1) :
    ph ρ Z (s * τ.val) = ρ τ * ph ρ Z s := by
  by_cases hs : s ≠ 0 ∧ ‖s‖ = Z
  · have key : ∀ u : (Fv K v)ˣ, ‖u.val‖ = Z → ph ρ Z (u.val * τ.val) = ρ τ * ph ρ Z u.val := fun u hu => by
      rw [← Units.val_mul, sphereCharacter_unit ρ Z _ (by rw [Units.val_mul, norm_mul, h, mul_one]; exact hu), sphereCharacter_unit ρ Z _ hu, map_mul, Units.val_mul, mul_comm]
    exact key (Units.mk0 s hs.1) hs.2
  · rw [sphereCharacter_eq_zero ρ Z hs, mul_zero, sphereCharacter_eq_zero]
    rintro ⟨h1, h2⟩
    exact hs ⟨left_ne_zero_of_mul h1, by rwa [norm_mul, h, mul_one] at h2⟩
theorem isLocallyConstant_ph (ρ : (Fv K v)ˣ →* ℂˣ) (hρ : Continuous ρ) (Z : ℝ) : IsLocallyConstant (ph ρ Z) := by
  obtain ⟨m, m0, hm⟩ := ker_small ρ hρ
  have q1 : (SymplecticTransfer.qv v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)
  have q0 : 0 < (SymplecticTransfer.qv v)⁻¹ := inv_pos.2 (SymplecticTransfer.residueCard_pos₃ v)
  have hε1 : (SymplecticTransfer.qv v)⁻¹ ^ m < 1 := pow_lt_one₀ q0.le q1 m0.ne'
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
  by_cases h0 : s₀ = 0
  · subst h0
    rw [sphereCharacter_eq_zero ρ Z (by simp)]
    by_cases hZ : 0 < Z
    · filter_upwards [Metric.ball_mem_nhds (0 : Fv K v) hZ] with s hs
      refine sphereCharacter_eq_zero ρ Z fun h => ?_
      have : ‖s‖ < Z := by simpa using hs
      exact absurd h.2 this.ne
    · refine Eventually.of_forall fun s => sphereCharacter_eq_zero ρ Z fun h => hZ ?_
      rw [← h.2]; exact norm_pos_iff.2 h.1
  · have hp : 0 < (SymplecticTransfer.qv v)⁻¹ ^ m * ‖s₀‖ := mul_pos (pow_pos q0 _) (norm_pos_iff.2 h0)
    filter_upwards [Metric.ball_mem_nhds s₀ hp] with s hs
    have hs' : ‖s - s₀‖ < (SymplecticTransfer.qv v)⁻¹ ^ m * ‖s₀‖ := by simpa [dist_eq_norm] using hs
    have hu : ‖s / s₀ - 1‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m := by
      rw [show s / s₀ - 1 = (s - s₀) / s₀ by rw [sub_div, div_self h0], norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
      exact hs'.le
    have hu0 : s / s₀ ≠ 0 := by
      intro h
      rw [h, zero_sub, norm_neg, norm_one] at hu
      exact absurd hu (not_le.2 hε1)
    have e : s = s₀ * (Units.mk0 _ hu0).val := by
      rw [Units.val_mk0, mul_comm, div_mul_cancel₀ s h0]
    have hn : ‖(Units.mk0 _ hu0).val‖ = 1 := norm_one_of (hu.trans_lt hε1)
    have h1 : ρ (Units.mk0 _ hu0) = 1 := hm _ hu
    rw [e, sphereCharacter_mul_unit ρ Z s₀ hn, h1, Units.val_one, one_mul]
theorem hasCompactSupport_sphereCharacter (ρ : (Fv K v)ˣ →* ℂˣ) (Z : ℝ) : HasCompactSupport (ph ρ Z) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fv K v) |Z|) fun s hs => sphereCharacter_eq_zero ρ Z fun h => hs ?_
  simpa [h.2] using le_abs_self Z
def VectorPairFactor (ρ : (Fv K v)ˣ →* ℂˣ) (Z Z' : Fin j → ℝ) (q : (Fin j → Fv K v) × (Fin j → Fv K v)) : ℂ :=
  ∏ i, (ph ρ (Z i) (q.1 i) * ph ρ (Z' i) (q.2 i))
theorem Ps_ev (ρ : (Fv K v)ˣ →* ℂˣ) (hρ : Continuous ρ) (Z Z' : Fin j → ℝ) (q₀) : ∀ᶠ q in 𝓝 q₀, VectorPairFactor ρ Z Z' q = VectorPairFactor ρ Z Z' q₀ := by
  have h : ∀ i, ∀ᶠ q : (Fin j → Fv K v) × (Fin j → Fv K v) in 𝓝 q₀,
      ph ρ (Z i) (q.1 i) = ph ρ (Z i) (q₀.1 i) ∧ ph ρ (Z' i) (q.2 i) = ph ρ (Z' i) (q₀.2 i) := fun i => by
    have c1 : Continuous fun q : (Fin j → Fv K v) × (Fin j → Fv K v) => q.1 i := (continuous_apply i).comp continuous_fst
    have c2 : Continuous fun q : (Fin j → Fv K v) × (Fin j → Fv K v) => q.2 i := (continuous_apply i).comp continuous_snd
    exact ((c1.tendsto q₀).eventually ((IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_ph ρ hρ (Z i)) _)).and
      ((c2.tendsto q₀).eventually ((IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_ph ρ hρ (Z' i)) _))
  filter_upwards [eventually_all.2 h] with q hq
  exact Finset.prod_congr rfl fun i _ => by rw [(hq i).1, (hq i).2]
theorem mk_cont : Continuous fun q : Matrix (Fin j) (Fin j) (Fv K v) × (Fin j → Fv K v) × (Fin j → Fv K v) => (mk q.1 q.2.1 q.2.2 : X (Fv K v) j) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨a, b⟩ | a | a
  · exact continuous_fst.matrix_elem a b
  · exact (continuous_apply a).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply a).comp (continuous_snd.comp continuous_snd)
theorem continuous_matrixPart₃ : Continuous (mt : X (Fv K v) j → _) := continuous_matrix fun a b => continuous_apply _
theorem rw_cont : Continuous (rw : X (Fv K v) j → _) := continuous_pi fun a => continuous_apply _
theorem cl_cont : Continuous (cl : X (Fv K v) j → _) := continuous_pi fun a => continuous_apply _
theorem inv_cont : Continuous fun x : GL (Fin j) (Fv K v) => (x⁻¹).val := Units.continuous_val.comp continuous_inv
theorem act_cont : Continuous fun q : GL (Fin j) (Fv K v) × X (Fv K v) j => act q.1 q.2 := by
  have c1 : Continuous fun q : GL (Fin j) (Fv K v) × X (Fv K v) j => q.1.val := Units.continuous_val.comp continuous_fst
  have c2 : Continuous fun q : GL (Fin j) (Fv K v) × X (Fv K v) j => (q.1⁻¹).val := inv_cont.comp continuous_fst
  have c3 := continuous_matrixPart₃.comp (continuous_snd (X := GL (Fin j) (Fv K v)) (Y := X (Fv K v) j))
  have c4 := rw_cont.comp (continuous_snd (X := GL (Fin j) (Fv K v)) (Y := X (Fv K v) j))
  have c5 := cl_cont.comp (continuous_snd (X := GL (Fin j) (Fv K v)) (Y := X (Fv K v) j))
  exact mk_cont.comp (((c2.matrix_mul c3).matrix_mul c1).prodMk ((c4.matrix_vecMul c1).prodMk (c2.matrix_mulVec c5)))
theorem act_cont' {T : Type} [TopologicalSpace T] {f : T → GL (Fin j) (Fv K v)} {g : T → X (Fv K v) j} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun q => act (f q) (g q) := by
  have c1 : Continuous fun q => (f q).val := Units.continuous_val.comp hf
  have c2 : Continuous fun q => ((f q)⁻¹).val := inv_cont.comp hf
  have c3 := continuous_matrixPart₃.comp hg
  have c4 := rw_cont.comp hg
  have c5 := cl_cont.comp hg
  exact mk_cont.comp (((c2.matrix_mul c3).matrix_mul c1).prodMk ((c4.matrix_vecMul c1).prodMk (c2.matrix_mulVec c5)))
theorem pres (x : GL (Fin j) (Fv K v)) (p : X (Fv K v) j) {l : Fin j → Fv K v} (h : mt p = (x⁻¹).val * diagonal l * x.val) :
    p = act x (mk (diagonal l) (rw p ᵥ* (x⁻¹).val) (x.val *ᵥ cl p)) := by
  refine x_ext h ?_ ?_
  · change rw p = (rw p ᵥ* (x⁻¹).val) ᵥ* x.val
    rw [vecMul_vecMul, inv_val_mul, vecMul_one]
  · change cl p = (x⁻¹).val *ᵥ (x.val *ᵥ cl p)
    rw [mulVec_mulVec, inv_val_mul, one_mulVec]
def SS' (L Z Z' : Fin j → ℝ) : Set (X (Fv K v) j) := {p | ∃ z, IsStandardSupportPoint L Z Z' p z}
theorem shell_cpt (Z : ℝ) : IsCompact {s : Fv K v | s ≠ 0 ∧ ‖s‖ = Z} := by
  by_cases h : Z = 0
  · convert isCompact_empty
    ext s; subst h; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => h.1 (norm_eq_zero.1 h.2)
  · convert isCompact_sphere (0 : Fv K v) Z using 1
    ext s; simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
    exact ⟨fun h => h.2, fun h' => ⟨fun e => h (by rw [← h', e, norm_zero]), h'⟩⟩
def th (q : GL (Fin j) (Fv K v) × (Fin j → Fv K v) × (Fin j → Fv K v) × (Fin j → Fv K v)) : X (Fv K v) j :=
  act q.1 (mk (diagonal q.2.1) q.2.2.1 q.2.2.2)
theorem th_cont : Continuous (th (K := K) (v := v) (j := j)) := by
  have cd : Continuous fun l : Fin j → Fv K v => (diagonal l : Matrix (Fin j) (Fin j) (Fv K v)) :=
    continuous_id.matrix_diagonal
  have c1 : Continuous fun q : GL (Fin j) (Fv K v) × (Fin j → Fv K v) × (Fin j → Fv K v) × (Fin j → Fv K v) =>
      (diagonal q.2.1 : Matrix (Fin j) (Fin j) (Fv K v)) := cd.comp (continuous_fst.comp continuous_snd)
  have c2 : Continuous fun q : GL (Fin j) (Fv K v) × (Fin j → Fv K v) × (Fin j → Fv K v) × (Fin j → Fv K v) =>
      (mk (diagonal q.2.1) q.2.2.1 q.2.2.2 : X (Fv K v) j) :=
    mk_cont.comp (c1.prodMk (continuous_snd.comp continuous_snd))
  unfold th
  exact act_cont' continuous_fst c2
def PS (L Z Z' : Fin j → ℝ) : Set (GL (Fin j) (Fv K v) × (Fin j → Fv K v) × (Fin j → Fv K v) × (Fin j → Fv K v)) :=
  (SymplecticTransfer.IntegralGLSubgroup v (Fin j) : Set (GL (Fin j) (Fv K v))) ×ˢ (Set.univ.pi fun i => {s : Fv K v | ‖s‖ = L i}) ×ˢ
    (Set.univ.pi fun i => {s : Fv K v | s ≠ 0 ∧ ‖s‖ = Z i}) ×ˢ (Set.univ.pi fun i => {s : Fv K v | s ≠ 0 ∧ ‖s‖ = Z' i})
theorem isCompact_standardParameterSet (L Z Z' : Fin j → ℝ) : IsCompact (PS (K := K) (v := v) L Z Z') := by
  have s1 : ∀ W : Fin j → ℝ, IsCompact (Set.univ.pi fun i => {s : Fv K v | s ≠ 0 ∧ ‖s‖ = W i}) :=
    fun W => isCompact_univ_pi fun i => shell_cpt _
  have s2 : IsCompact (Set.univ.pi fun i => {s : Fv K v | ‖s‖ = L i}) := by
    refine isCompact_univ_pi fun i => ?_
    exact (isCompact_closedBall (0 : Fv K v) |L i|).of_isClosed_subset (isClosed_eq continuous_norm continuous_const)
      fun s hs => mem_closedBall_zero_iff.2 ((show ‖s‖ = L i from hs).le.trans (le_abs_self _))
  exact SymplecticTransfer.integralGLSubgroup_compact.prod (s2.prod ((s1 Z).prod (s1 Z')))
theorem standardSupport_eq_image (L Z Z' : Fin j → ℝ) : (SS' L Z Z' : Set (X (Fv K v) j)) = th '' PS L Z Z' := by
  refine Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨z, x, hx, l, hn, e⟩
    exact ⟨(x, l, fun i => z.1 i, fun i => z.2 i), ⟨hx, fun i _ => (hn i).1, fun i _ => ⟨(z.1 i).ne_zero, (hn i).2.1⟩,
      fun i _ => ⟨(z.2 i).ne_zero, (hn i).2.2⟩⟩, e.symm⟩
  · rintro ⟨⟨x, l, r, c⟩, ⟨hx, h1, h2, h3⟩, e⟩
    exact ⟨(fun i => Units.mk0 _ (h2 i trivial).1, fun i => Units.mk0 _ (h3 i trivial).1), x, hx, l,
      fun i => ⟨h1 i trivial, (h2 i trivial).2, (h3 i trivial).2⟩, e.symm⟩
theorem isCompact_standardSupport (L Z Z' : Fin j → ℝ) : IsCompact (SS' L Z Z' : Set (X (Fv K v) j)) := by
  rw [standardSupport_eq_image]; exact (isCompact_standardParameterSet L Z Z').image th_cont
theorem std_ne {ρ : (Fv K v)ˣ →* ℂˣ} {L Z Z' : Fin j → ℝ} {p : X (Fv K v) j} (h : std ρ L Z Z' p ≠ 0) : p ∈ SS' L Z Z' := by
  by_contra hc
  exact h (by rw [std]; exact dif_neg hc)
theorem std_cs (ρ : (Fv K v)ˣ →* ℂˣ) (L Z Z' : Fin j → ℝ) : HasCompactSupport (std ρ L Z Z') :=
  HasCompactSupport.intro (isCompact_standardSupport L Z Z') fun p hp => by
    by_contra hc; exact hp (std_ne hc)
end CyclicBaseChange.E.StandardMonomialFunction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.StandardMonomialFunction
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext act_one act_act)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem std_zero {ρ : (Fv K v)ˣ →* ℂˣ} {L Z Z' : Fin j → ℝ} {p : X (Fv K v) j} (h : p ∉ SS' L Z Z') : std ρ L Z Z' p = 0 := by
  by_contra hc; exact h (std_ne hc)
theorem conj_back (x₀ : GL (Fin j) (Fv K v)) (m : Matrix (Fin j) (Fin j) (Fv K v)) :
    (x₀⁻¹).val * (x₀.val * m * (x₀⁻¹).val) * x₀.val = m := by
  calc _ = ((x₀⁻¹).val * x₀.val) * m * ((x₀⁻¹).val * x₀.val) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [inv_val_mul, Matrix.one_mul, Matrix.mul_one]
theorem conj_fwd (x₀ : GL (Fin j) (Fv K v)) (m : Matrix (Fin j) (Fin j) (Fv K v)) :
    x₀.val * ((x₀⁻¹).val * m * x₀.val) * (x₀⁻¹).val = m := by
  calc _ = (x₀.val * (x₀⁻¹).val) * m * (x₀.val * (x₀⁻¹).val) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [val_mul_inv, Matrix.one_mul, Matrix.mul_one]
def RelativeVectorCoordinates (x₀ : GL (Fin j) (Fv K v)) (q : GL (Fin j) (Fv K v) × X (Fv K v) j) : (Fin j → Fv K v) × (Fin j → Fv K v) :=
  (rw q.2 ᵥ* ((q.1 * x₀)⁻¹).val, (q.1 * x₀).val *ᵥ cl q.2)
theorem Gm_cont (x₀ : GL (Fin j) (Fv K v)) : Continuous (RelativeVectorCoordinates x₀) := by
  have c0 : Continuous fun q : GL (Fin j) (Fv K v) × X (Fv K v) j => q.1 * x₀ := continuous_fst.mul continuous_const
  have c1 : Continuous fun q : GL (Fin j) (Fv K v) × X (Fv K v) j => (q.1 * x₀).val := Units.continuous_val.comp c0
  have c2 : Continuous fun q : GL (Fin j) (Fv K v) × X (Fv K v) j => ((q.1 * x₀)⁻¹).val := inv_cont.comp c0
  have c3 : Continuous fun q : GL (Fin j) (Fv K v) × X (Fv K v) j => rw q.2 := rw_cont.comp continuous_snd
  have c4 : Continuous fun q : GL (Fin j) (Fv K v) × X (Fv K v) j => cl q.2 := cl_cont.comp continuous_snd
  exact (c3.matrix_vecMul c2).prodMk (c1.matrix_mulVec c4)
theorem Gm_one (x₀ : GL (Fin j) (Fv K v)) (l r c : Fin j → Fv K v) : RelativeVectorCoordinates x₀ (1, act x₀ (mk (diagonal l) r c)) = (r, c) := by
  refine Prod.ext ?_ ?_
  · change (r ᵥ* x₀.val) ᵥ* (((1 : GL (Fin j) (Fv K v)) * x₀)⁻¹).val = r
    rw [_root_.one_mul, vecMul_vecMul, val_mul_inv, vecMul_one]
  · change ((1 : GL (Fin j) (Fv K v)) * x₀).val *ᵥ ((x₀⁻¹).val *ᵥ c) = c
    rw [_root_.one_mul, mulVec_mulVec, val_mul_inv, one_mulVec]
theorem std_rep (ρ : (Fv K v)ˣ →* ℂˣ) {L : Fin j → ℝ} (Z Z' : Fin j → ℝ) (hL : Function.Injective L) {l : Fin j → Fv K v}
    (hl : ∀ i, ‖l i‖ = L i) {x₀ u : GL (Fin j) (Fv K v)} (hx : u * x₀ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)) {p : X (Fv K v) j}
    (e2 : x₀.val * mt p * (x₀⁻¹).val = (u⁻¹).val * diagonal l * u.val) : std ρ L Z Z' p = VectorPairFactor ρ Z Z' (RelativeVectorCoordinates x₀ (u, p)) := by
  have e3 : mt p = ((u * x₀)⁻¹).val * diagonal l * (u * x₀).val := by
    rw [← conj_back x₀ (mt p), e2]
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  exact (congrArg _ (pres (u * x₀) p e3)).trans (std_eq ρ Z Z' hL hl hx _ _)
theorem std_loc (ρ : (Fv K v)ˣ →* ℂˣ) (hρ : Continuous ρ) {L Z Z' : Fin j → ℝ} (hL : IsDistinctPositive L) {p₀ : X (Fv K v) j}
    (hp : p₀ ∈ SS' L Z Z') : ∀ᶠ p in 𝓝 p₀, std ρ L Z Z' p = std ρ L Z Z' p₀ := by
  obtain ⟨z, x₀, hx₀, l₀, hn, e⟩ := hp
  have hinj : Function.Injective l₀ := fun a b h => hL.1 (by rw [← (hn a).1, ← (hn b).1, h])
  have hG0 := Gm_one x₀ l₀ (fun i => (z.1 i).val) (fun i => (z.2 i).val)
  rw [← e] at hG0
  have hs0 : std ρ L Z Z' p₀ = VectorPairFactor ρ Z Z' (RelativeVectorCoordinates x₀ (1, p₀)) := by
    rw [hG0, e]; exact std_eq ρ Z Z' hL.1 (fun i => (hn i).1) hx₀ _ _
  have ev0 := Ps_ev ρ hρ Z Z' (RelativeVectorCoordinates x₀ (1, p₀))
  have ev := ((Gm_cont x₀).tendsto ((1 : GL (Fin j) (Fv K v)), p₀)).eventually ev0
  obtain ⟨U, hU, P, hP, hUP⟩ := mem_nhds_prod_iff.1 ev
  have hKU : U ∩ (SymplecticTransfer.IntegralGLSubgroup v (Fin j) : Set (GL (Fin j) (Fv K v))) ∈ 𝓝 (1 : GL (Fin j) (Fv K v)) :=
    inter_mem hU (SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem _))
  have hV : {l : Fin j → Fv K v | ∀ i, ‖l i‖ = L i} ∈ 𝓝 l₀ := by
    have : ∀ i, ∀ᶠ l : Fin j → Fv K v in 𝓝 l₀, ‖l i‖ = L i := fun i =>
      ((continuous_apply i).tendsto l₀).eventually
        ((SymplecticTransfer.isClopen_sphere v (L i) (hL.2 i).ne').isOpen.mem_nhds (hn i).1)
    exact eventually_all.2 this
  have hγ := near hinj hKU hV
  have cγ : Continuous fun p : X (Fv K v) j => x₀.val * mt p * (x₀⁻¹).val :=
    (continuous_const.matrix_mul continuous_matrixPart₃).matrix_mul continuous_const
  have v0 : x₀.val * mt p₀ * (x₀⁻¹).val = diagonal l₀ := by
    rw [e]; exact conj_fwd x₀ _
  rw [← v0] at hγ
  filter_upwards [hP, (cγ.tendsto p₀).eventually hγ] with p h1 h2
  obtain ⟨u, hu, l, hl, e2⟩ := h2
  rw [std_rep ρ Z Z' hL.1 hl (mul_mem hu.2 hx₀) e2, hs0]
  exact hUP (Set.mk_mem_prod hu.1 h1)
theorem std_lc (ρ : (Fv K v)ˣ →* ℂˣ) (hρ : Continuous ρ) {L : Fin j → ℝ} (Z Z' : Fin j → ℝ) (hL : IsDistinctPositive L) :
    IsLocallyConstant (std ρ L Z Z') := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun p₀ => ?_
  by_cases h : p₀ ∈ SS' L Z Z'
  · exact std_loc ρ hρ hL h
  · filter_upwards [(isCompact_standardSupport L Z Z').isClosed.isOpen_compl.mem_nhds h] with p hp
    rw [std_zero hp, std_zero h]
theorem lcc_std (ρ : (Fv K v)ˣ →* ℂˣ) (hρ : Continuous ρ) {L : Fin j → ℝ} (Z Z' : Fin j → ℝ) (hL : IsDistinctPositive L) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (std ρ L Z Z') := ⟨std_lc ρ hρ Z Z' hL, std_cs ρ L Z Z'⟩
theorem reg_mk {l r c : Fin j → Fv K v} (hl : Function.Injective l) (hr : ∀ i, r i ≠ 0) (hc : ∀ i, c i ≠ 0) :
    Reg (mk (diagonal l) r c : X (Fv K v) j) := by
  have hV := det_vandermonde_ne_zero_iff.2 hl
  rw [RegularOrbitalIntegrals.reg_iff]
  constructor
  · have e : (of fun i : Fin j => r ᵥ* (diagonal l) ^ i.val) = (vandermonde l)ᵀ * diagonal r := by
      refine Matrix.ext fun i a => ?_
      rw [mul_diagonal, transpose_apply, vandermonde_apply, of_apply, diagonal_pow, vecMul_diagonal, mul_comm]
      rfl
    change (of fun i : Fin j => r ᵥ* (diagonal l) ^ i.val).det ≠ 0
    rw [e, det_mul, det_transpose, det_diagonal]
    exact mul_ne_zero hV (Finset.prod_ne_zero_iff.2 fun i _ => hr i)
  · have e : (of fun i : Fin j => (diagonal l) ^ i.val *ᵥ c) = (vandermonde l)ᵀ * diagonal c := by
      refine Matrix.ext fun i a => ?_
      rw [mul_diagonal, transpose_apply, vandermonde_apply, of_apply, diagonal_pow, mulVec_diagonal]
      rfl
    change (of fun i : Fin j => (diagonal l) ^ i.val *ᵥ c).det ≠ 0
    rw [e, det_mul, det_transpose, det_diagonal]
    exact mul_ne_zero hV (Finset.prod_ne_zero_iff.2 fun i _ => hc i)
theorem spl_conj (x : GL (Fin j) (Fv K v)) {l : Fin j → Fv K v} (hl : Function.Injective l) :
    SplSep ((x⁻¹).val * diagonal l * x.val) := by
  refine ⟨l, hl, ?_⟩
  have := Matrix.charpoly_units_conj' x (diagonal l)
  rw [← Matrix.coe_units_inv] at this
  rw [this, charpoly_diagonal]
theorem reg_and_splSep_of_mem_SS {L Z Z' : Fin j → ℝ} (hL : IsDistinctPositive L) {p : X (Fv K v) j} (hp : p ∈ SS' L Z Z') : Reg p ∧ SplSep (mt p) := by
  obtain ⟨z, x, hx, l, hn, rfl⟩ := hp
  have hinj : Function.Injective l := fun a b h => hL.1 (by rw [← (hn a).1, ← (hn b).1, h])
  exact ⟨(RegularOrbitalIntegrals.reg_act x _).2 (reg_mk hinj (fun i => (z.1 i).ne_zero) fun i => (z.2 i).ne_zero), spl_conj x hinj⟩
end CyclicBaseChange.E.StandardMonomialFunction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.StandardMonomialFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext act_one act_act)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem det_diagonalUnit₂ (τ : Fin j → (Fv K v)ˣ) : GeneralLinearGroup.det (SymplecticTransfer.dg τ) = ∏ i, τ i :=
  Units.ext (by rw [GeneralLinearGroup.val_det_apply, SymplecticTransfer.det_diagonalGL₂, Units.coe_prod])
theorem tor {L : Fin j → ℝ} (hL : Function.Injective L) {l : Fin j → Fv K v} (hl : ∀ i, ‖l i‖ = L i)
    (x t : GL (Fin j) (Fv K v)) {γ : Matrix (Fin j) (Fin j) (Fv K v)} (hm : γ = (x⁻¹).val * diagonal l * x.val)
    (hc : t.val * γ = γ * t.val) (hr : ∀ z ∈ t.val.charpoly.roots, ‖z‖ = 1) :
    ∃ τ : Fin j → (Fv K v)ˣ, (∀ i, ‖(τ i).val‖ = 1) ∧ t = x⁻¹ * SymplecticTransfer.dg τ * x := by
  have hs : (x * t * x⁻¹).val * diagonal l = diagonal l * (x * t * x⁻¹).val := by
    have e1 : diagonal l = x.val * γ * (x⁻¹).val := by rw [hm]; exact (conj_fwd x _).symm
    simp only [Units.val_mul]
    rw [e1]
    calc _ = x.val * (t.val * ((x⁻¹).val * x.val) * γ) * (x⁻¹).val * (x⁻¹).val * 0 + x.val * t.val * ((x⁻¹).val * x.val) * γ * (x⁻¹).val := by
            simp only [Matrix.mul_zero, zero_add, Matrix.mul_assoc]
      _ = x.val * (t.val * γ) * (x⁻¹).val := by
            simp only [inv_val_mul, Matrix.mul_one, Matrix.mul_zero, zero_add, Matrix.mul_assoc]
      _ = x.val * (γ * t.val) * (x⁻¹).val := by rw [hc]
      _ = x.val * γ * ((x⁻¹).val * x.val) * t.val * (x⁻¹).val := by
            simp only [inv_val_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  obtain ⟨-, τ, hτ⟩ := diag_of_intertw hL hl hl _ hs
  have ht : t = x⁻¹ * SymplecticTransfer.dg τ * x := by rw [← hτ]; group
  refine ⟨τ, fun i => hr _ ?_, ht⟩
  have hp : t.val.charpoly = ∏ i, (Polynomial.X - Polynomial.C (τ i).val) := by
    have := Matrix.charpoly_units_conj' x (SymplecticTransfer.dg τ).val
    rw [← Matrix.coe_units_inv] at this
    rw [ht, Units.val_mul, Units.val_mul, this, SymplecticTransfer.diagonalGL_val, charpoly_diagonal]
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot, hp, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
theorem slc_std (ρ : (Fv K v)ˣ →* ℂˣ) (hρ : Continuous ρ) {L : Fin j → ℝ} (Z Z' : Fin j → ℝ) (hL : IsDistinctPositive L) : IsRegularSplitEquivariant ρ (std ρ L Z Z') := by
  refine ⟨lcc_std ρ hρ Z Z' hL, fun p hp => reg_and_splSep_of_mem_SS hL (std_ne hp), fun p t hc hr _ => ?_⟩
  by_cases h : ∃ x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j), ∃ l : Fin j → Fv K v, (∀ i, ‖l i‖ = L i) ∧ mt p = (x⁻¹).val * diagonal l * x.val
  · obtain ⟨x, hx, l, hl, hm⟩ := h
    obtain ⟨τ, hτ, ht⟩ := tor hL.1 hl x t hm hc hr
    have hd : ((ρ (GeneralLinearGroup.det t) : ℂˣ) : ℂ) = ∏ i, ((ρ (τ i) : ℂˣ) : ℂ) := by
      have h1 : GeneralLinearGroup.det t = ∏ i, τ i := by
        rw [ht, map_mul, map_mul, map_inv, det_diagonalUnit₂, mul_comm _ (GeneralLinearGroup.det x), mul_inv_cancel_left]
      rw [h1, map_prod, Units.coe_prod]
    have e0 := pres x p hm
    have e1 : std ρ L Z Z' p = ∏ i, (ph ρ (Z i) ((rw p ᵥ* (x⁻¹).val) i) * ph ρ (Z' i) ((x.val *ᵥ cl p) i)) :=
      (congrArg _ e0).trans (std_eq ρ Z Z' hL.1 hl hx _ _)
    have tv : t.val = (x⁻¹).val * (SymplecticTransfer.dg τ).val * x.val := by rw [ht]; simp only [Units.val_mul]
    constructor
    · have e2 := pres x (mk (mt p) (rw p ᵥ* t.val) (cl p)) hm
      have e3 : rw (mk (mt p) (rw p ᵥ* t.val) (cl p)) ᵥ* (x⁻¹).val = (rw p ᵥ* (x⁻¹).val) ᵥ* (SymplecticTransfer.dg τ).val := by
        change (rw p ᵥ* t.val) ᵥ* (x⁻¹).val = _
        rw [vecMul_vecMul, vecMul_vecMul, tv]
        congr 1
        simp only [Matrix.mul_assoc, val_mul_inv, Matrix.mul_one]
      have e4 := (congrArg _ e2).trans (std_eq ρ Z Z' hL.1 hl hx _ _)
      rw [e4, e1, hd, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [e3, SymplecticTransfer.diagonalGL_val, vecMul_diagonal, sphereCharacter_mul_unit ρ _ _ (hτ i), mul_assoc]
      rfl
    · have e2 := pres x (mk (mt p) (rw p) (t.val *ᵥ cl p)) hm
      have e3 : x.val *ᵥ cl (mk (mt p) (rw p) (t.val *ᵥ cl p)) = (SymplecticTransfer.dg τ).val *ᵥ (x.val *ᵥ cl p) := by
        change x.val *ᵥ (t.val *ᵥ cl p) = _
        rw [mulVec_mulVec, mulVec_mulVec, tv]
        congr 1
        calc _ = (x.val * (x⁻¹).val) * (SymplecticTransfer.dg τ).val * x.val := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [val_mul_inv, Matrix.one_mul]
      have e4 := (congrArg _ e2).trans (std_eq ρ Z Z' hL.1 hl hx _ _)
      rw [e4, e1, hd, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [e3, SymplecticTransfer.diagonalGL_val, mulVec_diagonal, mul_comm ((τ i).val), sphereCharacter_mul_unit ρ _ _ (hτ i),
        show rw (mk (mt p) (rw p) (t.val *ᵥ cl p)) = rw p from rfl]
      ring
  · have z : ∀ q : X (Fv K v) j, mt q = mt p → std ρ L Z Z' q = 0 := fun q hq => by
      refine std_zero fun hs => h ?_
      obtain ⟨z, x, hx, l, hn, e⟩ := hs
      exact ⟨x, hx, l, fun i => (hn i).1, by rw [← hq, e]; rfl⟩
    rw [z p rfl, mul_zero]
    exact ⟨z _ rfl, z _ rfl⟩
end CyclicBaseChange.E.StandardMonomialFunction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.StandardMonomialFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext act_one act_act)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
def cmE (C : UnitaryIdeleCharacterPair K) (u : (Fv K v)ˣ) : ℂ := C.χ₁ (localIdeleEmbedding₂ v u) / C.χ₂ (localIdeleEmbedding₂ v u)
theorem localCharacter_eq_of_norm_eq (C : UnitaryIdeleCharacterPair K) {u u' : (Fv K v)ˣ} (h : ‖u.val‖ = ‖u'.val‖) : cmE C u = cmE C u' := by
  have n : ‖(u / u').val‖ = 1 := by
    rw [Units.val_div_eq_div_val, norm_div, h, div_self (by simp)]
  have e : u = (u / u') * u' := by simp
  obtain ⟨a, b⟩ := C.unr v _ n
  rw [e, cmE, cmE, localIdeleInclusion_mul, map_mul, map_mul, a, b]; simp
theorem localCharacter_eq_of_norm_det_eq (C : UnitaryIdeleCharacterPair K) {x y : GLv (Fin j) v} (h : ‖x.val.det‖ = ‖y.val.det‖) : localDetCharacterRatio C x = localDetCharacterRatio C y :=
  localCharacter_eq_of_norm_eq (u := GeneralLinearGroup.det x) (u' := GeneralLinearGroup.det y) C h
theorem localMu_ne_zero (C : UnitaryIdeleCharacterPair K) (x : GLv (Fin j) v) : localDetCharacterRatio C x ≠ 0 := div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
theorem nrm_act (l : Fin j → Fv K v) (a t : Fin j → (Fv K v)ˣ) :
    act (SymplecticTransfer.dg t) (nrm l a) = mk (diagonal l) (fun i => (a i * t i).val) (fun i => ((t i)⁻¹).val) := by
  refine x_ext ?_ ?_ ?_
  · change ((SymplecticTransfer.dg t)⁻¹).val * diagonal l * (SymplecticTransfer.dg t).val = diagonal l
    rw [← SymplecticTransfer.diagonalGL_inv₃, SymplecticTransfer.diagonalGL_val, SymplecticTransfer.diagonalGL_val, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Pi.inv_apply, mul_comm ((t i)⁻¹.val), mul_assoc, Units.inv_mul, mul_one]
  · change (fun i => (a i).val) ᵥ* (SymplecticTransfer.dg t).val = _
    rw [SymplecticTransfer.diagonalGL_val]
    funext i
    rw [vecMul_diagonal]
    exact (Units.val_mul _ _).symm
  · change ((SymplecticTransfer.dg t)⁻¹).val *ᵥ (1 : Fin j → Fv K v) = _
    rw [← SymplecticTransfer.diagonalGL_inv₃, SymplecticTransfer.diagonalGL_val]
    funext i
    rw [mulVec_diagonal]
    simp
    rfl
theorem isHaarMeasure_and_integralGL_eq_one : (hK v j).IsHaarMeasure ∧ hK v j (SymplecticTransfer.IntegralGLSubgroup v (Fin j)) = 1 :=
  SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open ⟨1, one_mem _⟩
theorem localOrbitalIntegral_standardModel (C : UnitaryIdeleCharacterPair K) (ρ : (Fv K v)ˣ →* ℂˣ) {L Z Z' : Fin j → ℝ} (hL : IsDistinctPositive L) {l : Fin j → Fv K v} {a : Fin j → (Fv K v)ˣ}
    (hl : ∀ i, ‖l i‖ = L i) (ha : ∀ i, ‖(a i).val‖ = Z i * Z' i) (t₀ : Fin j → (Fv K v)ˣ) (ht : ∀ i, ‖(t₀ i).val‖ = (Z' i)⁻¹) :
    localOrbitalIntegral C (hK v j) (std ρ L Z Z') (nrm l a) = localDetCharacterRatio C (SymplecticTransfer.dg t₀) * ∏ i, (ρ (a i) : ℂ) := by
  have hZ' : ∀ i, Z' i ≠ 0 := fun i h => by
    have := ht i
    rw [h, _root_.inv_zero] at this
    exact (t₀ i).ne_zero (norm_eq_zero.1 this)
  set B : Set (GLv (Fin j) v) := {x | (SymplecticTransfer.dg t₀)⁻¹ * x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)} with hB
  have hin : ∀ x ∈ B, std ρ L Z Z' (act x (nrm l a)) * (C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) / C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) : ℂ) =
      localDetCharacterRatio C (SymplecticTransfer.dg t₀) * ∏ i, (ρ (a i) : ℂ) := fun x hx => by
    have e : x = SymplecticTransfer.dg t₀ * ((SymplecticTransfer.dg t₀)⁻¹ * x) := by group
    have e1 : act x (nrm l a) = act ((SymplecticTransfer.dg t₀)⁻¹ * x) (act (SymplecticTransfer.dg t₀) (nrm l a)) := by
      rw [act_act, ← e]
    have e2 : localDetCharacterRatio C x = localDetCharacterRatio C (SymplecticTransfer.dg t₀) := by
      refine localCharacter_eq_of_norm_det_eq C ?_
      conv_lhs => rw [e, Units.val_mul, det_mul, norm_mul, SymplecticTransfer.norm_det_integralGLSubgroup hx, mul_one]
    rw [e1, nrm_act, std_eq ρ Z Z' hL.1 hl hx, mul_comm]
    refine congrArg₂ _ e2 (Finset.prod_congr rfl fun i _ => ?_)
    rw [sphereCharacter_unit ρ _ _ (by rw [Units.val_mul, norm_mul, ha, ht, mul_assoc, mul_inv_cancel₀ (hZ' i), mul_one]),
      sphereCharacter_unit ρ _ _ (by rw [Units.val_inv_eq_inv_val, norm_inv, ht, inv_inv]), ← Units.val_mul, ← map_mul, mul_inv_cancel_right]
  have hout : ∀ x ∉ B, std ρ L Z Z' (act x (nrm l a)) = 0 := fun x hx => by
    refine std_zero fun hs => hx ?_
    obtain ⟨z, y, hy, l', hn, e⟩ := hs
    obtain ⟨-, t, ty, h1, h2⟩ := cmp hL.1 hl (fun i => (hn i).1) e
    have htn : ∀ i, ‖(t i).val‖ = Z' i := fun i => by
      have := h2 i
      have h3 : (1 : Fin j → Fv K v) i = 1 := rfl
      rw [h3, mul_one] at this
      rw [← this]; exact (hn i).2.2
    have e3 : (SymplecticTransfer.dg t₀)⁻¹ * x = SymplecticTransfer.dg (t₀⁻¹ * t⁻¹) * y := by
      rw [ty, SymplecticTransfer.diagonalGL_mul₂, SymplecticTransfer.diagonalGL_inv₃, SymplecticTransfer.diagonalGL_inv₃]; group
    change (SymplecticTransfer.dg t₀)⁻¹ * x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)
    rw [e3]
    refine mul_mem (SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun i => ?_) hy
    rw [Pi.mul_apply, Units.val_mul, norm_mul, Pi.inv_apply, Pi.inv_apply, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      norm_inv, norm_inv, ht, htn, inv_inv, mul_inv_cancel₀ (hZ' i)]
  have hf : (fun x : GLv (Fin j) v => std ρ L Z Z' (act x (nrm l a)) * (C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) / C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) : ℂ)) =
      B.indicator fun _ => localDetCharacterRatio C (SymplecticTransfer.dg t₀) * ∏ i, (ρ (a i) : ℂ) := by
    funext x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, hin x hx]
    · rw [Set.indicator_of_notMem hx, hout x hx, zero_mul]
  have hBo : IsOpen B := SymplecticTransfer.integralGLSubgroup_open.preimage (continuous_const.mul continuous_id)
  obtain ⟨h1, h2⟩ := isHaarMeasure_and_integralGL_eq_one (v := v) (j := j)
  have hBm : hK v j B = 1 := by
    rw [← h2]
    exact measure_preimage_mul _ _ _
  rw [localOrbitalIntegral, hf, integral_indicator_const _ hBo.measurableSet, Measure.real, hBm]
  simp
theorem exists_normShell_of_standardModel_ne_zero {ρ : (Fv K v)ˣ →* ℂˣ} {L Z Z' : Fin j → ℝ} {p : X (Fv K v) j} (hp : std ρ L Z Z' p ≠ 0) :
    ∃ l a x, IsInNormShell L (Z * Z') l a ∧ p = act x (nrm l a) := by
  obtain ⟨z, x, hx, l, hn, rfl⟩ := std_ne hp
  refine ⟨l, z.1 * z.2, SymplecticTransfer.dg (z.2)⁻¹ * x, fun i => ⟨(hn i).1, ?_⟩, ?_⟩
  · rw [Pi.mul_apply, Units.val_mul, norm_mul, (hn i).2.1, (hn i).2.2]; rfl
  · rw [← act_act, nrm_act]
    congr 2
    · funext i
      rw [Pi.mul_apply, Pi.inv_apply, mul_assoc, mul_inv_cancel, mul_one]
theorem exists_isMonomialOnShell_standardModel (C : UnitaryIdeleCharacterPair K) (ρ : (Fv K v)ˣ →* ℂˣ) (hρ : Continuous ρ) {L Z : Fin j → ℝ} (Z' : Fin j → ℝ) (hL : IsDistinctPositive L) (hV : Val v Z) :
    ∃ κ ≠ 0, IsMonomialOnShell C ρ L (Z * Z') κ (std ρ L Z Z') := by
  by_cases hex : ∃ t₀ : Fin j → (Fv K v)ˣ, ∀ i, ‖(t₀ i).val‖ = (Z' i)⁻¹
  · obtain ⟨t₀, ht⟩ := hex
    exact ⟨localDetCharacterRatio C (SymplecticTransfer.dg t₀), localMu_ne_zero C _, lcc_std ρ hρ Z Z' hL, fun p hp => exists_normShell_of_standardModel_ne_zero hp,
      fun l a hs => localOrbitalIntegral_standardModel C ρ hL (fun i => (hs i).1) (fun i => (hs i).2) t₀ ht⟩
  · refine ⟨1, one_ne_zero, lcc_std ρ hρ Z Z' hL, fun p hp => exists_normShell_of_standardModel_ne_zero hp, fun l a hs => ?_⟩
    exfalso
    choose u hu using hV
    refine hex ⟨fun i => u i / a i, fun i => ?_⟩
    have h1 : Z i ≠ 0 := by rw [← hu i]; exact norm_ne_zero_iff.2 (u i).ne_zero
    rw [Units.val_div_eq_div_val, norm_div, (hs i).2, hu i, Pi.mul_apply, div_mul_eq_div_div, div_self h1, one_div]
end CyclicBaseChange.E.StandardMonomialFunction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.StandardMonomialFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext act_one act_act)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem act_perm (σ : Equiv.Perm (Fin j)) (m r c : Fin j → Fv K v) :
    act (SymplecticTransfer.permGL (Fv K v) σ) (mk (diagonal m) r c) = mk (diagonal (m ∘ σ)) (r ∘ σ) (c ∘ σ) := by
  have L1 : ∀ M : Matrix (Fin j) (Fin j) (Fv K v), (1 : Matrix (Fin j) (Fin j) (Fv K v)).submatrix σ id * M = M.submatrix σ id := fun M =>
    Matrix.ext fun i b => by simp [Matrix.mul_apply, Matrix.one_apply]
  have L2 : ∀ M : Matrix (Fin j) (Fin j) (Fv K v), M * (1 : Matrix (Fin j) (Fin j) (Fv K v)).submatrix id σ = M.submatrix id σ := fun M =>
    Matrix.ext fun i b => by simp [Matrix.mul_apply, Matrix.one_apply]
  refine x_ext ?_ ?_ ?_
  · change (1 : Matrix (Fin j) (Fin j) (Fv K v)).submatrix σ id * diagonal m * (1 : Matrix (Fin j) (Fin j) (Fv K v)).submatrix id σ = diagonal (m ∘ σ)
    rw [L1, L2, submatrix_submatrix]
    exact submatrix_diagonal_equiv m σ
  · change r ᵥ* (1 : Matrix (Fin j) (Fin j) (Fv K v)).submatrix id σ = r ∘ σ
    funext b
    simp [vecMul, dotProduct, Matrix.one_apply]
  · change (1 : Matrix (Fin j) (Fin j) (Fv K v)).submatrix σ id *ᵥ c = c ∘ σ
    funext b
    simp [mulVec, dotProduct, Matrix.one_apply]
theorem conj_inv (x : GL (Fin j) (Fv K v)) {l : Fin j → Fv K v} (hl : ∀ i, l i ≠ 0) :
    ((x⁻¹).val * diagonal l * x.val).det ≠ 0 ∧ ((x⁻¹).val * diagonal l * x.val)⁻¹ = (x⁻¹).val * diagonal (fun i => (l i)⁻¹) * x.val := by
  have e : ((x⁻¹).val * diagonal l * x.val) * ((x⁻¹).val * diagonal (fun i => (l i)⁻¹) * x.val) = 1 := by
    calc _ = (x⁻¹).val * (diagonal l * (x.val * (x⁻¹).val) * diagonal (fun i => (l i)⁻¹)) * x.val := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [val_mul_inv, Matrix.mul_one, diagonal_mul_diagonal]
        have : (fun i => l i * (l i)⁻¹) = fun _ => (1 : Fv K v) := funext fun i => mul_inv_cancel₀ (hl i)
        rw [this, diagonal_one, Matrix.mul_one, inv_val_mul]
  refine ⟨fun h => ?_, Matrix.inv_eq_right_inv e⟩
  have := congrArg Matrix.det e
  rw [det_mul, h, zero_mul, det_one] at this
  exact zero_ne_one this
theorem rev_rev' (f : Fin j → Fv K v) : (f ∘ Fin.revPerm) ∘ Fin.revPerm = f := funext fun i => by simp
theorem involution_standardModel (ρ : (Fv K v)ˣ →* ℂˣ) {L : Fin j → ℝ} (Z Z' : Fin j → ℝ) (hL : IsDistinctPositive L) :
    io (std ρ L Z Z') = std ρ (fun i => (L i.rev)⁻¹) (fun i => Z i.rev) fun i => Z' i.rev := by
  have hL' : Function.Injective fun i : Fin j => (L i.rev)⁻¹ := fun a b h =>
    Fin.rev_injective (hL.1 (inv_injective h))
  funext p
  by_cases hA : ∃ x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j), ∃ l : Fin j → Fv K v, (∀ i, ‖l i‖ = L i) ∧ (mt p).det ≠ 0 ∧ (mt p)⁻¹ = (x⁻¹).val * diagonal l * x.val
  · obtain ⟨x, hx, l, hl, hd, hi⟩ := hA
    have hl0 : ∀ i, l i ≠ 0 := fun i h => by
      have := hl i
      rw [h, norm_zero] at this
      exact (hL.2 i).ne this
    have hm : mt p = (x⁻¹).val * diagonal (fun i => (l i)⁻¹) * x.val := by
      rw [← (conj_inv x hl0).2, ← hi, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)]
    set r := rw p ᵥ* (x⁻¹).val
    set c := x.val *ᵥ cl p
    have e1 : std ρ L Z Z' (mk (mt p)⁻¹ (rw p) (cl p)) = ∏ i, (ph ρ (Z i) (r i) * ph ρ (Z' i) (c i)) :=
      (congrArg _ (pres x (mk (mt p)⁻¹ (rw p) (cl p)) hi)).trans (std_eq ρ Z Z' hL.1 hl hx _ _)
    have e2 : p = act (SymplecticTransfer.permGL (Fv K v) Fin.revPerm * x)
        (mk (diagonal ((fun i => (l i)⁻¹) ∘ Fin.revPerm)) (r ∘ Fin.revPerm) (c ∘ Fin.revPerm)) := by
      rw [← act_act, act_perm, rev_rev', rev_rev', rev_rev']
      exact pres x p hm
    have e3 := (congrArg (std ρ (fun i => (L i.rev)⁻¹) (fun i => Z i.rev) fun i => Z' i.rev) e2).trans
      (std_eq ρ (fun i => Z i.rev) (fun i => Z' i.rev) hL' (l := (fun i => (l i)⁻¹) ∘ Fin.revPerm)
        (fun i => by simp [hl]) (mul_mem (SymplecticTransfer.permGL_mem _) hx) _ _)
    rw [e3, io, if_pos hd, e1]
    exact (Equiv.prod_comp Fin.revPerm fun i => ph ρ (Z i) (r i) * ph ρ (Z' i) (c i)).symm
  · have hz : std ρ (fun i => (L i.rev)⁻¹) (fun i => Z i.rev) (fun i => Z' i.rev) p = 0 := by
      refine std_zero fun hs => hA ?_
      obtain ⟨z, y, hy, l', hn, e⟩ := hs
      have hl0 : ∀ i, l' i ≠ 0 := fun i h => by
        have := (hn i).1
        rw [h, norm_zero] at this
        exact (inv_pos.2 (hL.2 i.rev)).ne this
      have hm : mt p = (y⁻¹).val * diagonal l' * y.val := by rw [e]; rfl
      obtain ⟨c1, c2⟩ := conj_inv y hl0
      refine ⟨SymplecticTransfer.permGL (Fv K v) Fin.revPerm * y, mul_mem (SymplecticTransfer.permGL_mem _) hy, (fun i => (l' i)⁻¹) ∘ Fin.revPerm, fun i => ?_, by rwa [hm], ?_⟩
      · simp [(hn _).1]
      · have hw := congrArg mt (act_perm (K := K) (v := v) Fin.revPerm ((fun i => (l' i)⁻¹) ∘ Fin.revPerm) 0 0)
        rw [rev_rev'] at hw
        have hw' : ((SymplecticTransfer.permGL (Fv K v) Fin.revPerm)⁻¹).val * diagonal ((fun i => (l' i)⁻¹) ∘ Fin.revPerm) * (SymplecticTransfer.permGL (Fv K v) Fin.revPerm).val = diagonal (fun i => (l' i)⁻¹) := hw
        rw [hm, c2, ← hw']
        simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rw [hz, io]
    by_cases hd : (mt p).det ≠ 0
    · rw [if_pos hd]
      refine std_zero fun hs => hA ?_
      obtain ⟨z, y, hy, l', hn, e⟩ := hs
      exact ⟨y, hy, l', fun i => (hn i).1, hd, congrArg mt e⟩
    · rw [if_neg hd]
end CyclicBaseChange.E.StandardMonomialFunction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.StandardMonomialFunction
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
def CoordinateFourierTransform (ρ : (Fv K v)ˣ →* ℂˣ) (Z : ℝ) (w : Fv K v) : ℂ := ∫ s, ph ρ Z s * (psi v (s * w) : ℂ) ∂SymplecticTransfer.localFieldHaar v
theorem ph_mul_unit (ρ : (Fv K v)ˣ →* ℂˣ) (Z : ℝ) (s : Fv K v) (u : (Fv K v)ˣ) :
    ph ρ (Z * ‖u.val‖) (s * u.val) = ρ u * ph ρ Z s := by
  have hu : ‖u.val‖ ≠ 0 := norm_ne_zero_iff.2 u.ne_zero
  by_cases hs : s ≠ 0 ∧ ‖s‖ = Z
  · have key : ∀ t : (Fv K v)ˣ, ‖t.val‖ = Z → ph ρ (Z * ‖u.val‖) (t.val * u.val) = ρ u * ph ρ Z t.val := fun t ht => by
      rw [← Units.val_mul, sphereCharacter_unit ρ _ _ (by rw [Units.val_mul, norm_mul, ht]), sphereCharacter_unit ρ Z _ ht, map_mul, Units.val_mul, mul_comm]
    exact key (Units.mk0 s hs.1) hs.2
  · rw [sphereCharacter_eq_zero ρ Z hs, mul_zero, sphereCharacter_eq_zero]
    rintro ⟨h1, h2⟩
    rw [norm_mul] at h2
    exact hs ⟨left_ne_zero_of_mul h1, mul_right_cancel₀ hu h2⟩
theorem mul_Tz_eq_norm_inv_mul (ρ : (Fv K v)ˣ →* ℂˣ) (Z : ℝ) (u : (Fv K v)ˣ) :
    (ρ u : ℂ) * CoordinateFourierTransform ρ Z u.val = ((‖u.val‖⁻¹ : ℝ) : ℂ) * CoordinateFourierTransform ρ (Z * ‖u.val‖) 1 := by
  have := SymplecticTransfer.integral_comp_mul_left_local (SymplecticTransfer.localFieldHaar v) u.ne_zero fun y => ph ρ (Z * ‖u.val‖) y * (psi v (y * 1) : ℂ)
  rw [CoordinateFourierTransform, CoordinateFourierTransform, ← this, ← integral_const_mul]
  refine congrArg _ (funext fun s => ?_)
  rw [mul_comm u.val s, ph_mul_unit, mul_one, mul_assoc]
theorem Tz_zero_eq_zero_of_ramified (ρ : (Fv K v)ˣ →* ℂˣ) (Z : ℝ) {e : (Fv K v)ˣ} (he : ‖e.val‖ = 1) (h1 : ρ e ≠ 1) : CoordinateFourierTransform ρ Z 0 = 0 := by
  have := SymplecticTransfer.integral_comp_mul_left_local (SymplecticTransfer.localFieldHaar v) e.ne_zero fun y => ph ρ Z y * (psi v (y * 0) : ℂ)
  have e1 : (fun x : Fv K v => ph ρ Z (e.val * x) * (psi v (e.val * x * 0) : ℂ)) = fun x => (ρ e : ℂ) * (ph ρ Z x * (psi v (x * 0) : ℂ)) := by
    funext x
    rw [mul_comm e.val x, sphereCharacter_mul_unit ρ Z x he]
    simp
  rw [e1, integral_const_mul, he, inv_one, Complex.ofReal_one, one_mul] at this
  have h2 : ((ρ e : ℂ) - 1) * CoordinateFourierTransform ρ Z 0 = 0 := by
    rw [sub_mul, one_mul, CoordinateFourierTransform, this, sub_self]
  refine (mul_eq_zero.1 h2).resolve_left fun h => h1 (Units.ext ?_)
  exact sub_eq_zero.1 h
theorem sphereCharacter_add {ρ : (Fv K v)ˣ →* ℂˣ} {r ε : ℝ} (hε : ε < 1) (hρ : ∀ u : (Fv K v)ˣ, ‖u.val - 1‖ ≤ ε → ρ u = 1)
    {s y : Fv K v} (hs : s ≠ 0 ∧ ‖s‖ = r) (hy : ‖y‖ ≤ r * ε) : ph ρ r (s + y) = ph ρ r s := by
  have r0 : 0 < r := by rw [← hs.2]; exact norm_pos_iff.2 hs.1
  have h1 : ‖(1 + y / s) - 1‖ ≤ ε := by
    rw [add_sub_cancel_left, norm_div, hs.2, div_le_iff₀ r0, mul_comm]; exact hy
  have h2 : ‖1 + y / s‖ = 1 := norm_one_of (h1.trans_lt hε)
  have h3 : 1 + y / s ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
  obtain ⟨u, hu⟩ : ∃ u : (Fv K v)ˣ, u.val = 1 + y / s := ⟨Units.mk0 _ h3, rfl⟩
  have e : s + y = s * u.val := by
    rw [hu, mul_add, mul_one, mul_comm s, div_mul_cancel₀ y hs.1]
  have h4 : ρ u = 1 := hρ u (by rw [hu]; exact h1)
  rw [e, sphereCharacter_mul_unit ρ r s (by rw [hu]; exact h2), h4, Units.val_one, one_mul]
theorem V1 {ρ : (Fv K v)ˣ →* ℂˣ} {r ε : ℝ} (h0 : 0 ≤ ε) (hε : ε < 1) (hρ : ∀ u : (Fv K v)ˣ, ‖u.val - 1‖ ≤ ε → ρ u = 1)
    (hG : CoordinateFourierTransform ρ r 1 ≠ 0) {y : Fv K v} (hy : ‖y‖ ≤ r * ε) : psi v y = 1 := by
  have hr : 0 < r := by
    by_contra hc
    refine hG ?_
    have : (fun s : Fv K v => ph ρ r s * (psi v (s * 1) : ℂ)) = fun _ => 0 := funext fun s => by
      rw [sphereCharacter_eq_zero ρ r fun h => hc (by rw [← h.2]; exact norm_pos_iff.2 h.1), zero_mul]
    rw [CoordinateFourierTransform, this, integral_zero]
  have hp : ∀ s, ph ρ r (s + y) = ph ρ r s := fun s => by
    by_cases h1 : s ≠ 0 ∧ ‖s‖ = r
    · exact sphereCharacter_add hε hρ h1 hy
    · by_cases h2 : s + y ≠ 0 ∧ ‖s + y‖ = r
      · have := sphereCharacter_add hε hρ h2 (y := -y) (by rwa [norm_neg])
        rw [add_neg_cancel_right] at this
        exact this.symm
      · rw [sphereCharacter_eq_zero ρ r h1, sphereCharacter_eq_zero ρ r h2]
  have e := integral_add_right_eq_self (μ := SymplecticTransfer.localFieldHaar v) (fun s => ph ρ r s * (psi v (s * 1) : ℂ)) y
  have e1 : (fun s : Fv K v => ph ρ r (s + y) * (psi v ((s + y) * 1) : ℂ)) = fun s => (ph ρ r s * (psi v (s * 1) : ℂ)) * (psi v y : ℂ) := by
    funext s
    rw [hp, mul_one, mul_one, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
  rw [e1, integral_mul_const] at e
  have h2 : CoordinateFourierTransform ρ r 1 * ((psi v y : ℂ) - 1) = 0 := by
    rw [mul_sub, mul_one, CoordinateFourierTransform, e, sub_self]
  have h3 : (psi v y : ℂ) = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hG)
  exact Circle.ext (by simpa using h3)
theorem V2 {ρ : (Fv K v)ˣ →* ℂˣ} {r : ℝ} {e : (Fv K v)ˣ} (he : ‖e.val‖ = 1) (h1 : ρ e ≠ 1)
    (hψ : ∀ y : Fv K v, ‖y‖ ≤ r * ‖e.val - 1‖ → psi v y = 1) : CoordinateFourierTransform ρ r 1 = 0 := by
  have := SymplecticTransfer.integral_comp_mul_left_local (SymplecticTransfer.localFieldHaar v) e.ne_zero fun y => ph ρ r y * (psi v (y * 1) : ℂ)
  have e1 : (fun x : Fv K v => ph ρ r (e.val * x) * (psi v (e.val * x * 1) : ℂ)) = fun x => (ρ e : ℂ) * (ph ρ r x * (psi v (x * 1) : ℂ)) := by
    funext x
    rw [mul_comm e.val x, sphereCharacter_mul_unit ρ r x he, mul_one, mul_one, mul_assoc]
    by_cases h : x ≠ 0 ∧ ‖x‖ = r
    · have e2 : x * e.val = x + x * (e.val - 1) := by ring
      have e3 : psi v (x * (e.val - 1)) = 1 := hψ _ (by rw [norm_mul, h.2])
      rw [e2, AddChar.map_add_eq_mul, e3, mul_one]
    · rw [sphereCharacter_eq_zero ρ r h, zero_mul, zero_mul]
  rw [e1, integral_const_mul, he, inv_one, Complex.ofReal_one, one_mul] at this
  have h2 : ((ρ e : ℂ) - 1) * CoordinateFourierTransform ρ r 1 = 0 := by
    rw [sub_mul, one_mul, CoordinateFourierTransform, this, sub_self]
  refine (mul_eq_zero.1 h2).resolve_left fun h => h1 (Units.ext ?_)
  exact sub_eq_zero.1 h
theorem exists_norm_eq_of_Tz_ne_zero {ρ : (Fv K v)ˣ →* ℂˣ} {r : ℝ} (hG : CoordinateFourierTransform ρ r 1 ≠ 0) : ∃ s : (Fv K v)ˣ, ‖s.val‖ = r := by
  by_contra hc
  refine hG ?_
  have : (fun s : Fv K v => ph ρ r s * (psi v (s * 1) : ℂ)) = fun _ => 0 := funext fun s => by
    rw [sphereCharacter_eq_zero ρ r fun h => hc ⟨Units.mk0 s h.1, h.2⟩, zero_mul]
  rw [CoordinateFourierTransform, this, integral_zero]
theorem one_radius (ρ : (Fv K v)ˣ →* ℂˣ) (hρ : Ram ρ) : ∃ R : (Fv K v)ˣ, ∀ r, CoordinateFourierTransform ρ r 1 ≠ 0 → r = ‖R.val‖ := by
  obtain ⟨hc, -, e₀, he₀, hne₀⟩ := hρ
  have q1 : (SymplecticTransfer.qv v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)
  have q0 : 0 < (SymplecticTransfer.qv v)⁻¹ := inv_pos.2 (SymplecticTransfer.residueCard_pos₃ v)
  let P : ℕ → Prop := fun m => ∀ u : (Fv K v)ˣ, ‖u.val‖ = 1 → ‖u.val - 1‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m → ρ u = 1
  have ex : ∃ m, P m := by
    obtain ⟨m, -, hm⟩ := ker_small ρ hc
    exact ⟨m, fun u _ h => hm u h⟩
  have hP0 : ¬ P 0 := fun h => hne₀ (h e₀ he₀ (by
    rw [pow_zero]; exact SymplecticTransfer.norm_sub_le_of_le_local he₀.le (by simp)))
  have ha : 0 < Nat.find ex := Nat.pos_of_ne_zero fun h => hP0 (h ▸ Nat.find_spec ex)
  obtain ⟨a, hae⟩ : ∃ a, Nat.find ex = a + 1 := ⟨Nat.find ex - 1, by omega⟩
  have hPa : P (a + 1) := hae ▸ Nat.find_spec ex
  have hPn : ¬ P a := Nat.find_min ex (by omega)
  simp only [P, not_forall] at hPn
  obtain ⟨e, he, hle, hne⟩ := hPn
  have hε1 : (SymplecticTransfer.qv v)⁻¹ ^ (a + 1) < 1 := pow_lt_one₀ q0.le q1 (Nat.succ_ne_zero a)
  have hε0 : 0 ≤ (SymplecticTransfer.qv v)⁻¹ ^ (a + 1) := (pow_pos q0 _).le
  have lt : ∀ r₁ r₂, CoordinateFourierTransform ρ r₁ 1 ≠ 0 → CoordinateFourierTransform ρ r₂ 1 ≠ 0 → ¬ r₁ < r₂ := fun r₁ r₂ h₁ h₂ hlt => by
    obtain ⟨s₁, n₁⟩ := exists_norm_eq_of_Tz_ne_zero h₁
    obtain ⟨s₂, n₂⟩ := exists_norm_eq_of_Tz_ne_zero h₂
    obtain ⟨k₁, hk₁⟩ := SymplecticTransfer.exists_norm_zpow s₁.ne_zero
    obtain ⟨k₂, hk₂⟩ := SymplecticTransfer.exists_norm_zpow s₂.ne_zero
    have hq : r₁ * SymplecticTransfer.qv v ≤ r₂ := by
      rw [← n₁, ← n₂, hk₁, hk₂, ← zpow_add_one₀ (SymplecticTransfer.residueCard_ne_zero₄ v)]
      refine zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ v).le ?_
      have : (k₁ : ℤ) < k₂ := by
        rw [← n₁, ← n₂, hk₁, hk₂] at hlt
        exact (zpow_lt_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)).1 hlt
      omega
    have r1 : 0 ≤ r₁ := by rw [← n₁]; exact norm_nonneg _
    refine h₁ (V2 he hne fun y hy => ?_)
    have hρ' : ∀ u : (Fv K v)ˣ, ‖u.val - 1‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ (a + 1) → ρ u = 1 := fun u hu =>
      hPa u (norm_one_of (hu.trans_lt hε1)) hu
    refine V1 hε0 hε1 hρ' h₂ (hy.trans ?_)
    calc r₁ * ‖e.val - 1‖ ≤ r₁ * (SymplecticTransfer.qv v)⁻¹ ^ a := mul_le_mul_of_nonneg_left hle r1
      _ = r₁ * SymplecticTransfer.qv v * (SymplecticTransfer.qv v)⁻¹ ^ (a + 1) := by
        rw [pow_succ]; field_simp [SymplecticTransfer.residueCard_ne_zero₄ v]
      _ ≤ _ := mul_le_mul_of_nonneg_right hq hε0
  by_cases h : ∃ r, CoordinateFourierTransform ρ r 1 ≠ 0
  · obtain ⟨r, hr⟩ := h
    obtain ⟨s, hs⟩ := exists_norm_eq_of_Tz_ne_zero hr
    refine ⟨s, fun r' hr' => ?_⟩
    rw [hs]
    exact le_antisymm (not_lt.1 (lt r r' hr hr')) (not_lt.1 (lt r' r hr' hr)) |>.symm ▸ rfl
  · exact ⟨1, fun r hr => absurd ⟨r, hr⟩ h⟩
end CyclicBaseChange.E.StandardMonomialFunction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.StandardMonomialFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext act_one act_act)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem int_pres (e : (Fin j → Fv K v) ≃ₜ (Fin j → Fv K v)) (hadd : ∀ a b, e (a + b) = e a + e b) (hb : ∀ y, ‖e y‖ ≤ 1 ↔ ‖y‖ ≤ 1)
    (f : (Fin j → Fv K v) → ℂ) : ∫ y, f (e y) ∂SymplecticTransfer.integralVectorHaar j v = ∫ y, f y ∂SymplecticTransfer.integralVectorHaar j v := by
  have h1 : SymplecticTransfer.integralVectorHaar j v {x | ‖x‖ ≤ 1} = 1 := SymplecticTransfer.vectorVolume_unitBall
  have hm := SymplecticTransfer.map_eq_of_set (SymplecticTransfer.integralVectorHaar j v) (AddEquiv.mk' e.toEquiv hadd) e.continuous e.symm.continuous (B := {x | ‖x‖ ≤ 1})
    (SymplecticTransfer.vec_ball_open one_pos).measurableSet (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact ENNReal.one_ne_top) (c := 1) (by
      rw [one_mul]
      exact congrArg _ (Set.ext fun y => hb y))
  have := SymplecticTransfer.integral_of_map (μ := SymplecticTransfer.integralVectorHaar j v) e zero_le_one (by
    rw [ENNReal.ofReal_one]; exact hm) f
  rw [this, Complex.ofReal_one, one_mul]
theorem mv_le {a : Matrix (Fin j) (Fin j) (Fv K v)} (ha : SymplecticTransfer.IsIntegralMatrix₃ v a) {y : Fin j → Fv K v} (hy : ‖y‖ ≤ 1) : ‖a *ᵥ y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (ha b i) (norm_nonneg _) ((norm_le_pi_norm y i).trans hy)
theorem norm_vecMul_le_one_of_integral {a : Matrix (Fin j) (Fin j) (Fv K v)} (ha : SymplecticTransfer.IsIntegralMatrix₃ v a) {y : Fin j → Fv K v} (hy : ‖y‖ ≤ 1) : ‖y ᵥ* a‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun i _ => ?_
  rw [norm_mul, mul_comm]
  exact mul_le_one₀ (ha i b) (norm_nonneg _) ((norm_le_pi_norm y i).trans hy)
def eC (x : GL (Fin j) (Fv K v)) : (Fin j → Fv K v) ≃ₜ (Fin j → Fv K v) where
  toFun y := x.val *ᵥ y
  invFun y := (x⁻¹).val *ᵥ y
  left_inv y := by simp only [mulVec_mulVec, inv_val_mul, one_mulVec]
  right_inv y := by simp only [mulVec_mulVec, val_mul_inv, one_mulVec]
  continuous_toFun := continuous_const.matrix_mulVec continuous_id
  continuous_invFun := continuous_const.matrix_mulVec continuous_id
def eR (x : GL (Fin j) (Fv K v)) : (Fin j → Fv K v) ≃ₜ (Fin j → Fv K v) where
  toFun y := y ᵥ* x.val
  invFun y := y ᵥ* (x⁻¹).val
  left_inv y := by simp only [vecMul_vecMul, val_mul_inv, vecMul_one]
  right_inv y := by simp only [vecMul_vecMul, inv_val_mul, vecMul_one]
  continuous_toFun := continuous_id.matrix_vecMul continuous_const
  continuous_invFun := continuous_id.matrix_vecMul continuous_const
theorem int_C {x : GL (Fin j) (Fv K v)} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)) (f : (Fin j → Fv K v) → ℂ) :
    ∫ y, f (x.val *ᵥ y) ∂SymplecticTransfer.integralVectorHaar j v = ∫ y, f y ∂SymplecticTransfer.integralVectorHaar j v := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hx
  refine int_pres (eC x) (fun a b => show x.val *ᵥ (a + b) = x.val *ᵥ a + x.val *ᵥ b from mulVec_add _ _ _) (fun y => ⟨fun h => ?_, mv_le h1⟩) f
  have := mv_le h2 h
  rwa [show (x⁻¹).val *ᵥ (eC x y) = y from (eC x).left_inv y] at this
theorem int_R {x : GL (Fin j) (Fv K v)} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)) (f : (Fin j → Fv K v) → ℂ) :
    ∫ y, f (y ᵥ* x.val) ∂SymplecticTransfer.integralVectorHaar j v = ∫ y, f y ∂SymplecticTransfer.integralVectorHaar j v := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hx
  refine int_pres (eR x) (fun a b => show (a + b) ᵥ* x.val = a ᵥ* x.val + b ᵥ* x.val from add_vecMul _ _ _) (fun y => ⟨fun h => ?_, norm_vecMul_le_one_of_integral h1⟩) f
  have := norm_vecMul_le_one_of_integral h2 h
  rwa [show (eR x y) ᵥ* (x⁻¹).val = y from (eR x).left_inv y] at this
theorem hat_cm (c : ℂ) (Φ : (Fin j → Fv K v) → ℂ) (y) : hat (psi v) (fun z => c * Φ z) y = c * hat (psi v) Φ y := by
  simp only [hat, mul_assoc, integral_const_mul]
  ring
theorem hat_C {x : GL (Fin j) (Fv K v)} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)) (B : (Fin j → Fv K v) → ℂ) (w : Fin j → Fv K v) :
    hat (psi v) (fun y => B (x.val *ᵥ y)) w = hat (psi v) B (w ᵥ* (x⁻¹).val) := by
  rw [hat, hat, ← int_C hx fun u => B u * (psi v (u ⬝ᵥ (w ᵥ* (x⁻¹).val)) : ℂ)]
  refine congrArg _ (congrArg _ (funext fun y => ?_))
  have e : (x.val *ᵥ y) ⬝ᵥ (w ᵥ* (x⁻¹).val) = y ⬝ᵥ w := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, inv_val_mul, vecMul_one, dotProduct_comm]
  rw [e]
theorem hat_R {x : GL (Fin j) (Fv K v)} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)) (A : (Fin j → Fv K v) → ℂ) (w : Fin j → Fv K v) :
    hat (psi v) (fun y => A (y ᵥ* (x⁻¹).val)) w = hat (psi v) A (x.val *ᵥ w) := by
  rw [hat, hat, ← int_R (inv_mem hx) fun u => A u * (psi v (u ⬝ᵥ (x.val *ᵥ w)) : ℂ)]
  refine congrArg _ (congrArg _ (funext fun y => ?_))
  have e : (y ᵥ* (x⁻¹).val) ⬝ᵥ (x.val *ᵥ w) = y ⬝ᵥ w := by
    rw [← dotProduct_mulVec, mulVec_mulVec, inv_val_mul, one_mulVec]
  rw [e]
theorem psi_sum {ι : Type} (s : Finset ι) (f : ι → Fv K v) : ((psi v (∑ i ∈ s, f i) : Circle) : ℂ) = ∏ i ∈ s, (psi v (f i) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, Circle.coe_mul, ih]
theorem hat_prod (f : Fin j → Fv K v → ℂ) (w : Fin j → Fv K v) : hat (psi v) (fun c => ∏ i, f i (c i)) w =
    ((AutomorphicRepresentationsGL.selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ∏ i, ∫ s, f i s * (psi v (s * w i) : ℂ) ∂SymplecticTransfer.localFieldHaar v := by
  rw [hat, SymplecticTransfer.vectorVolume_eq_pi]
  refine congrArg _ ?_
  have e : (fun c : Fin j → Fv K v => (∏ i, f i (c i)) * (psi v (c ⬝ᵥ w) : ℂ)) = fun c => ∏ i, (f i (c i) * (psi v (c i * w i) : ℂ)) := by
    funext c
    rw [Finset.prod_mul_distrib, dotProduct, psi_sum]
  rw [e]
  exact integral_fintype_prod_eq_prod fun i s => f i s * (psi v (s * w i) : ℂ)
theorem fourier_prod_sphereCharacter (ρ : (Fv K v)ˣ →* ℂˣ) (Z : Fin j → ℝ) (w : Fin j → Fv K v) : hat (psi v) (fun c => ∏ i, ph ρ (Z i) (c i)) w =
    ((AutomorphicRepresentationsGL.selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ∏ i, CoordinateFourierTransform ρ (Z i) (w i) := hat_prod _ _
theorem localPartialFourier_eq_prod_coordinateFourier (ρ : (Fv K v)ˣ →* ℂˣ) {L : Fin j → ℝ} (Z Z' : Fin j → ℝ) (hL : Function.Injective L) {l : Fin j → Fv K v}
    (hl : ∀ i, ‖l i‖ = L i) {x : GL (Fin j) (Fv K v)} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j)) {p : X (Fv K v) j}
    (hm : mt p = (x⁻¹).val * diagonal l * x.val) (c : Fv K v) :
    LocalPartialFourier c (std ρ L Z Z') p = (((AutomorphicRepresentationsGL.selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ∏ i, CoordinateFourierTransform ρ (Z' i) (c * (rw p ᵥ* (x⁻¹).val) i)) *
      (((AutomorphicRepresentationsGL.selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ∏ i, CoordinateFourierTransform ρ (Z i) (c * (x.val *ᵥ cl p) i)) := by
  have hg : ∀ y y', std ρ L Z Z' (mk (mt p) y y') =
      (∏ i, ph ρ (Z i) ((y ᵥ* (x⁻¹).val) i)) * ∏ i, ph ρ (Z' i) ((x.val *ᵥ y') i) := fun y y' => by
    rw [← Finset.prod_mul_distrib]
    exact (congrArg _ (pres x (mk (mt p) y y') hm)).trans (std_eq ρ Z Z' hL hl hx _ _)
  have inner : ∀ y, hat (psi v) (fun y' => std ρ L Z Z' (mk (mt p) y y')) (c • rw p) =
      (∏ i, ph ρ (Z i) ((y ᵥ* (x⁻¹).val) i)) * (((AutomorphicRepresentationsGL.selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ∏ i, CoordinateFourierTransform ρ (Z' i) (c * (rw p ᵥ* (x⁻¹).val) i)) := fun y => by
    rw [funext (hg y), hat_cm, hat_C (B := fun u => ∏ i, ph ρ (Z' i) (u i)) hx, fourier_prod_sphereCharacter, smul_vecMul]
    rfl
  rw [LocalPartialFourier, funext inner]
  simp_rw [mul_comm (∏ i, ph ρ (Z _) _)]
  rw [hat_cm, hat_R (A := fun u => ∏ i, ph ρ (Z i) (u i)) hx, fourier_prod_sphereCharacter, mulVec_smul]
  rfl
end CyclicBaseChange.E.StandardMonomialFunction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace StandardMonomialFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem Tz_mul_eq_mul_ph_inv {ρ : (Fv K v)ˣ →* ℂˣ} (hρ : Ram ρ) {R : (Fv K v)ˣ} (hR : ∀ r, CoordinateFourierTransform ρ r 1 ≠ 0 → r = ‖R.val‖) (c : (Fv K v)ˣ)
    {Z : ℝ} (hZ : 0 < Z) (s : Fv K v) : CoordinateFourierTransform ρ Z (c.val * s) =
      ((ρ c : ℂ)⁻¹ * ((Z / ‖R.val‖ : ℝ) : ℂ) * CoordinateFourierTransform ρ ‖R.val‖ 1) * ph ρ⁻¹ (‖R.val‖ / (‖c.val‖ * Z)) s := by
  obtain ⟨-, -, e, he, hne⟩ := hρ
  have hc0 : ‖c.val‖ ≠ 0 := norm_ne_zero_iff.2 c.ne_zero
  have hR0 : ‖R.val‖ ≠ 0 := norm_ne_zero_iff.2 R.ne_zero
  by_cases hs : s = 0
  · subst hs
    rw [mul_zero, Tz_zero_eq_zero_of_ramified ρ Z he hne, sphereCharacter_eq_zero _ _ (by simp), mul_zero]
  obtain ⟨u, rfl⟩ : ∃ u : (Fv K v)ˣ, u.val = s := ⟨Units.mk0 s hs, rfl⟩
  have hsc := mul_Tz_eq_norm_inv_mul ρ Z (c * u)
  rw [Units.val_mul] at hsc
  have hab : ((ρ (c * u) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  by_cases hn : ‖u.val‖ = ‖R.val‖ / (‖c.val‖ * Z)
  · have hz : Z * ‖c.val * u.val‖ = ‖R.val‖ := by
      rw [norm_mul, hn]; field_simp
    rw [hz] at hsc
    rw [sphereCharacter_unit ρ⁻¹ _ u hn]
    refine mul_left_cancel₀ hab ?_
    rw [hsc, map_mul, Units.val_mul, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    have a0 : ((ρ c : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have b0 : ((ρ u : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have e2 : ‖c.val * u.val‖⁻¹ = Z / ‖R.val‖ := by
      rw [← hz]; field_simp
    rw [e2]
    field_simp
  · have hG : CoordinateFourierTransform ρ (Z * ‖c.val * u.val‖) 1 = 0 := by
      by_contra hc
      refine hn ?_
      have := hR _ hc
      rw [norm_mul] at this
      rw [← this]; field_simp
    rw [hG, mul_zero] at hsc
    rw [(mul_eq_zero.1 hsc).resolve_left hab, sphereCharacter_eq_zero _ _ fun h => hn h.2, mul_zero]
theorem hat_zero (y : Fin j → Fv K v) : hat (psi v) (fun _ => 0) y = 0 := by
  simp [hat]
theorem localPartialFourier_standardModel (ρ : (Fv K v)ˣ →* ℂˣ) (hρ : Ram ρ) : ∃ R : (Fv K v)ˣ, ∀ (c : (Fv K v)ˣ) (L Z Z' : Fin j → ℝ),
    IsDistinctPositive L → Val v Z → Val v Z' → ∃ κ : ℂ, LocalPartialFourier c.val (std ρ L Z Z') =
      κ • std ρ⁻¹ L (fun i => ‖R.val‖ / (‖c.val‖ * Z' i)) fun i => ‖R.val‖ / (‖c.val‖ * Z i) := by
  obtain ⟨R, hR⟩ := one_radius ρ hρ
  refine ⟨R, fun c L Z Z' hL hZ hZ' => ?_⟩
  have pos : ∀ {W : Fin j → ℝ}, Val v W → ∀ i, 0 < W i := fun {W} h i => by
    obtain ⟨x, hx⟩ := h i
    rw [← hx]; exact norm_pos_iff.2 x.ne_zero
  refine ⟨(((AutomorphicRepresentationsGL.selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ∏ i, ((ρ c : ℂ)⁻¹ * ((Z' i / ‖R.val‖ : ℝ) : ℂ) * CoordinateFourierTransform ρ ‖R.val‖ 1)) *
    (((AutomorphicRepresentationsGL.selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ∏ i, ((ρ c : ℂ)⁻¹ * ((Z i / ‖R.val‖ : ℝ) : ℂ) * CoordinateFourierTransform ρ ‖R.val‖ 1)), funext fun p => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases h : ∃ x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j), ∃ l : Fin j → Fv K v, (∀ i, ‖l i‖ = L i) ∧ mt p = (x⁻¹).val * diagonal l * x.val
  · obtain ⟨x, hx, l, hl, hm⟩ := h
    have e1 := (congrArg (std ρ⁻¹ L (fun i => ‖R.val‖ / (‖c.val‖ * Z' i)) fun i => ‖R.val‖ / (‖c.val‖ * Z i)) (pres x p hm)).trans
      (std_eq ρ⁻¹ _ _ hL.1 hl hx _ _)
    have P1 : ∏ i, CoordinateFourierTransform ρ (Z' i) (c.val * (rw p ᵥ* (x⁻¹).val) i) = (∏ i, ((ρ c : ℂ)⁻¹ * ((Z' i / ‖R.val‖ : ℝ) : ℂ) * CoordinateFourierTransform ρ ‖R.val‖ 1)) *
        ∏ i, ph ρ⁻¹ (‖R.val‖ / (‖c.val‖ * Z' i)) ((rw p ᵥ* (x⁻¹).val) i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => Tz_mul_eq_mul_ph_inv hρ hR c (pos hZ' i) _
    have P2 : ∏ i, CoordinateFourierTransform ρ (Z i) (c.val * (x.val *ᵥ cl p) i) = (∏ i, ((ρ c : ℂ)⁻¹ * ((Z i / ‖R.val‖ : ℝ) : ℂ) * CoordinateFourierTransform ρ ‖R.val‖ 1)) *
        ∏ i, ph ρ⁻¹ (‖R.val‖ / (‖c.val‖ * Z i)) ((x.val *ᵥ cl p) i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => Tz_mul_eq_mul_ph_inv hρ hR c (pos hZ i) _
    rw [localPartialFourier_eq_prod_coordinateFourier ρ Z Z' hL.1 hl hx hm, e1.trans Finset.prod_mul_distrib, P1, P2]
    generalize (∏ i, ((ρ c : ℂ)⁻¹ * ((Z' i / ‖R.val‖ : ℝ) : ℂ) * CoordinateFourierTransform ρ ‖R.val‖ 1)) = a1
    generalize (∏ i, ((ρ c : ℂ)⁻¹ * ((Z i / ‖R.val‖ : ℝ) : ℂ) * CoordinateFourierTransform ρ ‖R.val‖ 1)) = a2
    generalize (∏ i, ph ρ⁻¹ (‖R.val‖ / (‖c.val‖ * Z' i)) ((rw p ᵥ* (x⁻¹).val) i)) = a3
    generalize (∏ i, ph ρ⁻¹ (‖R.val‖ / (‖c.val‖ * Z i)) ((x.val *ᵥ cl p) i)) = a4
    ring
  · have z : ∀ (ρ' : (Fv K v)ˣ →* ℂˣ) (W W' : Fin j → ℝ) (q : X (Fv K v) j), mt q = mt p → std ρ' L W W' q = 0 := fun ρ' W W' q hq => by
      refine std_zero fun hs => h ?_
      obtain ⟨z, x, hx, l, hn, e⟩ := hs
      exact ⟨x, hx, l, fun i => (hn i).1, by rw [← hq, e]; rfl⟩
    rw [z _ _ _ p rfl, mul_zero, LocalPartialFourier]
    have e2 : ∀ y, hat (psi v) (fun y' => std ρ L Z Z' (mk (mt p) y y')) (c.val • rw p) = 0 := fun y => by
      rw [funext fun y' => z ρ Z Z' (mk (mt p) y y') rfl, hat_zero]
    rw [funext e2, hat_zero]
end StandardMonomialFunction
theorem standardModelProperties₂ : StandardModelProperties := fun K _ _ v j C ρ L Z Z' hρ hL =>
  ⟨fun p z h => StandardMonomialFunction.std_wd ρ hL.1 h, StandardMonomialFunction.slc_std ρ hρ Z Z' hL, fun hV => StandardMonomialFunction.exists_isMonomialOnShell_standardModel C ρ hρ Z' hL hV, StandardMonomialFunction.involution_standardModel ρ Z Z' hL⟩
theorem standardModelFourierGaussSum₂ (h : StandardModelProperties) : StandardModelFourierGaussSum := fun K _ _ v j ρ hρ => StandardMonomialFunction.localPartialFourier_standardModel ρ hρ
end CyclicBaseChange.E
end
end
