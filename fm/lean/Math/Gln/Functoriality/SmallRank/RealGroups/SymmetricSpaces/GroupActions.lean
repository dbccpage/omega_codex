import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
instance actInstU : MulAction (UUq E) (MajorantSpace E) where
  smul γ Q := ⟨fun w => majorantAction (atC w γ.1) (Q.1 w), fun w => majorantActionUnitary₂ E γ Q w⟩
  one_smul Q := Subtype.ext (funext fun w => by
    show majorantAction (atC w (1 : UUq E).1) _ = _
    rw [show (1 : UUq E).1 = 1 from rfl, atC_one, majorantAction_one])
  mul_smul a b Q := Subtype.ext (funext fun w => by
    show majorantAction (atC w (a * b).1) _ = majorantAction (atC w a.1) (majorantAction (atC w b.1) _)
    rw [show (a * b).1 = a.1 * b.1 from rfl, atC_mul, majorantAction_mul])
theorem majorantSpace_smul_val (γ : UUq E) (Q : MajorantSpace E) (w : AutomorphicRepresentationsGL.CP E) : (γ • Q).1 w = majorantAction (atC w γ.1) (Q.1 w) := rfl
def actInstGL : MulAction (GLq E 2) (HyperbolicThreeSpaces E) where
  smul γ Q := ⟨fun w => normalizedHermitianFormAction (atC w γ) (Q.1 w), fun w => hermitianFormActionGLTwo₂ E γ Q w⟩
  one_smul Q := Subtype.ext (funext fun w => by
    show normalizedHermitianFormAction (atC w 1) _ = _
    rw [atC_one, normalizedHermitianFormAction_one])
  mul_smul a b Q := Subtype.ext (funext fun w => by
    show normalizedHermitianFormAction (atC w (a * b)) _ = normalizedHermitianFormAction (atC w a) (normalizedHermitianFormAction (atC w b) _)
    rw [atC_mul, normalizedHermitianFormAction_mul])
instance actInstP : MulAction (PGq E) (HyperbolicThreeSpaces E) :=
  letI := actInstGL (E := E)
  ProjGenLinGroup.mulActionOfGL fun u Q => Subtype.ext (funext fun w => by
    show normalizedHermitianFormAction (atC w (GeneralLinearGroup.scalar (Fin 2) u)) _ = _
    have : atC w (GeneralLinearGroup.scalar (Fin 2) u) =
        GeneralLinearGroup.scalar (Fin 2) (Units.map (AutomorphicRepresentationsGL.coE w).toMonoidHom u) := by
      ext i j
      by_cases h : i = j <;> simp [atC, GeneralLinearGroup.scalar, Matrix.scalar_apply, diagonal_apply, h]
    rw [this, normalizedHermitianFormAction_scalar])
instance actLinU : MulAction (UUq E) (IsotropicLine E) := MulAction.quotient (UUq E) (klingen E)
instance mulAction_isotropicPlane : MulAction (UUq E) (IsotropicPlane E) := MulAction.quotient (UUq E) (siegel E)
instance actLinP : MulAction (PGq E) (ProjectiveLinePGL E) := MulAction.quotient (PGq E) (borelP E)
def ContinuousActionUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], ContinuousConstSMul (UUq E) (MajorantSpace E)
def ContinuousActionPGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], ContinuousConstSMul (PGq E) (HyperbolicThreeSpaces E)
def UnitaryActsByPowers : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (m : ℕ), 0 < m → ∀ (γ : UUq E)
  (f : MajorantSpace E → MajorantSpace E), f = (γ • ·) → ∃ l : List (MajorantSpace E ≃ₜ MajorantSpace E), (∀ h ∈ l, ∃ h', h = h' ^ m) ∧ ⇑l.prod = f
def OrientationPGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (m : ℕ), 0 < m → ∀ (γ : PGq E)
  (f : HyperbolicThreeSpaces E → HyperbolicThreeSpaces E), f = (γ • ·) → ∃ l : List (HyperbolicThreeSpaces E ≃ₜ HyperbolicThreeSpaces E), (∀ h ∈ l, ∃ h', h = h' ^ m) ∧ ⇑l.prod = f
def HtInvU : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (γ : UUq E) (ℓ : IsotropicLine E) (g : UUa E)
  (Q : MajorantSpace E), htU (γ • ℓ) (unitaryRationalToAdelic E γ * g) (γ • Q) = htU ℓ g Q
def HtInvP : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (γ : PGq E) (ℓ : ProjectiveLinePGL E) (g : PGa E)
  (Q : HyperbolicThreeSpaces E), htP (γ • ℓ) (rationalToAdelicPGL E γ * g) (γ • Q) = htP ℓ g Q
def ProperlyDiscontinuousUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (UUa E)), IsLevelUnitary K →
  ∀ C : Set (MajorantSpace E), IsCompact C → ∀ g g' : UUa E,
    {γ : UUq E | (∃ x ∈ C, γ • x ∈ C) ∧ g'⁻¹ * (unitaryRationalToAdelic E γ * g) ∈ K}.Finite
def ProperlyDiscontinuousPGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (PGa E)), IsLevelPGL K →
  ∀ C : Set (HyperbolicThreeSpaces E), IsCompact C → ∀ g g' : PGa E,
    {γ : PGq E | (∃ x ∈ C, γ • x ∈ C) ∧ g'⁻¹ * (rationalToAdelicPGL E γ * g) ∈ K}.Finite
def ReductionClassesUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (UUa E)), UnitaryLift.Unr E → IsLevelUnitary K →
  ∃ s : Finset (UUa E), ∀ g, ∃ γ : UUq E, ∃ y ∈ s, y⁻¹ * (unitaryRationalToAdelic E γ * g) ∈ K
def ReductionCoreUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (UUa E)), UnitaryLift.Unr E → IsLevelUnitary K →
  ∀ ε : ℝ, 0 < ε → ∃ C : Set (MajorantSpace E), IsCompact C ∧ ∃ s : Finset (UUa E), ∀ (g : UUa E) (x : MajorantSpace E),
    (∀ ℓ, ε ≤ htU ℓ g x) → ∃ γ : UUq E, γ • x ∈ C ∧ ∃ y ∈ s, y⁻¹ * (unitaryRationalToAdelic E γ * g) ∈ K
def ReductionClassesPGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (PGa E)), IsLevelPGL K →
  ∃ s : Finset (PGa E), ∀ g, ∃ γ : PGq E, ∃ y ∈ s, y⁻¹ * (rationalToAdelicPGL E γ * g) ∈ K
def ReductionCorePGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (PGa E)), IsLevelPGL K →
  ∀ ε : ℝ, 0 < ε → ∃ C : Set (HyperbolicThreeSpaces E), IsCompact C ∧ ∃ s : Finset (PGa E), ∀ (g : PGa E) (x : HyperbolicThreeSpaces E),
    (∀ ℓ, ε ≤ htP ℓ g x) → ∃ γ : PGq E, γ • x ∈ C ∧ ∃ y ∈ s, y⁻¹ * (rationalToAdelicPGL E γ * g) ∈ K
def LinePlaneIncidenceUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
  (∀ (γ : UUq E) (ℓ : IsotropicLine E) (W : IsotropicPlane E), lineIncidentPlane ℓ W → lineIncidentPlane (γ • ℓ) (γ • W)) ∧
  (∀ (ℓ ℓ' : IsotropicLine E) (W W' : IsotropicPlane E), ℓ ≠ ℓ' → lineIncidentPlane ℓ W → lineIncidentPlane ℓ' W → lineIncidentPlane ℓ W' → lineIncidentPlane ℓ' W' → W = W') ∧
  (∀ W : IsotropicPlane E, ∃ ℓ ℓ' : IsotropicLine E, ℓ ≠ ℓ' ∧ lineIncidentPlane ℓ W ∧ lineIncidentPlane ℓ' W) ∧
  (∀ (g : UUa E) (x : MajorantSpace E) (ℓ ℓ' : IsotropicLine E), ℓ ≠ ℓ' → htU ℓ g x < 1 → htU ℓ' g x < 1 →
    ∃ W : IsotropicPlane E, ∀ ℓ'' : IsotropicLine E, htU ℓ'' g x < 1 → lineIncidentPlane ℓ'' W) ∧
  (∀ (W : IsotropicPlane E) (ℓ : IsotropicLine E), lineIncidentPlane ℓ W ↔ ∃ x : Fin 2 → E, x ≠ 0 ∧ ∃ c : E, c ≠ 0 ∧
    (UnitaryLift.mat (Quotient.out W)⁻¹).mulVec (isotropicLineVector ℓ) = c • Sum.elim x (0 : Fin 2 → E)) ∧
  ∀ ℓ ℓ' : ProjectiveLinePGL E, ℓ ≠ ℓ' → ∀ (g : PGa E) (x : HyperbolicThreeSpaces E), htP ℓ g x < 1 → 1 ≤ htP ℓ' g x
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace FreeActionOrbits
section gen
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢]
theorem orb_quot (P : Subgroup Γ) : Orb (Γ ⧸ P) P := by
  refine ⟨((1 : Γ) : Γ ⧸ P), fun y => ⟨Quotient.out y, ?_⟩, fun γ => ?_⟩
  · rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]; exact Quotient.out_eq' y
  · rw [← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]
theorem free_of {D : Type} [MulAction Γ D] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (hN : IsTorsionFreeLevel ι K)
    (γ : Γ) (x : D) (g : 𝒢) (hfin : {δ : Γ | (∃ y ∈ ({x} : Set D), δ • y ∈ ({x} : Set D)) ∧
      g⁻¹ * (ι δ * g) ∈ K}.Finite) (hx : γ • x = x) (hg : g⁻¹ * (ι γ * g) ∈ K) : γ = 1 := by
  have hpow : ∀ n : ℕ, (γ ^ n) • x = x ∧ g⁻¹ * (ι (γ ^ n) * g) ∈ K := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨by rw [pow_succ, mul_smul, hx, ih.1], ?_⟩
      have e : g⁻¹ * (ι (γ ^ (n + 1)) * g) = (g⁻¹ * (ι (γ ^ n) * g)) * (g⁻¹ * (ι γ * g)) := by
        rw [pow_succ, map_mul]; group
      rw [e]; exact K.mul_mem ih.2 hg
  have hfo : IsOfFinOrder γ := by
    by_contra hno
    refine (Set.infinite_of_injective_forall_mem (injective_pow_iff_not_isOfFinOrder.2 hno)
      (fun n => ?_)) hfin
    exact ⟨⟨x, rfl, by simp [(hpow n).1]⟩, (hpow n).2⟩
  exact hN g γ (by simpa [mul_assoc] using hg) hfo
theorem smul_mem_closure_pow_range {D : Type} [TopologicalSpace D] [MulAction Γ D] [ContinuousConstSMul Γ D] (m : ℕ) (γ : Γ)
    (h : ∃ l : List (D ≃ₜ D), (∀ h ∈ l, ∃ h', h = h' ^ m) ∧ ⇑l.prod = (γ • ·)) :
    Homeomorph.smul γ ∈ Subgroup.closure (Set.range fun h : D ≃ₜ D => h ^ m) := by
  obtain ⟨l, hl, hp⟩ := h
  have e : Homeomorph.smul γ = l.prod := Homeomorph.ext fun x => (congrFun hp x).symm
  rw [e]
  refine list_prod_mem fun h hh => Subgroup.subset_closure ?_
  obtain ⟨h', rfl⟩ := hl h hh
  exact ⟨h', rfl⟩
end gen
theorem count_field (E : Type) [Field E] [NumberField E] : Countable E := inferInstance
theorem count_GL (E ι : Type) [Field E] [Countable E] [Fintype ι] [DecidableEq ι] : Countable (GL ι E) := by
  have : Countable (ι → ι → E) := inferInstance
  have hf : Function.Injective (fun g : GL ι E => (show ι → ι → E from g.val)) := fun a b h => Units.ext h
  exact hf.countable
section U
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem countable_rational_unitary : Countable (UUq E) := by
  have := count_field E
  have := count_GL E (UnitaryLift.EvenUnitaryIndex 2)
  exact Subtype.countable
theorem inv_mat (a : UUq E) : UnitaryLift.mat a⁻¹ * UnitaryLift.mat a = 1 := Units.inv_mul a.1
theorem col_ne (a : UUq E) : (fun i => UnitaryLift.mat a i (Sum.inl 0)) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (inv_mat a) (Sum.inl 0)) (Sum.inl 0)
  have h0 : ∀ i, UnitaryLift.mat a i (Sum.inl 0) = 0 := fun i => congrFun h i
  simp [Matrix.mul_apply, h0] at h1
theorem isotropicLineVector_ne_zero (ℓ : IsotropicLine E) : isotropicLineVector ℓ ≠ 0 := col_ne _
theorem kl_of_col (a b : UUq E) (c : E) (h : ∀ i, UnitaryLift.mat b i (Sum.inl 0) = c * UnitaryLift.mat a i (Sum.inl 0))
    (i : UnitaryLift.EvenUnitaryIndex 2) (hi : i ≠ Sum.inl 0) : UnitaryLift.mat (a⁻¹ * b) i (Sum.inl 0) = 0 := by
  have h1 := congrFun (congrFun (inv_mat a) i) (Sum.inl 0)
  rw [Matrix.one_apply_ne hi, Matrix.mul_apply] at h1
  show (UnitaryLift.mat a⁻¹ * UnitaryLift.mat b) i (Sum.inl 0) = 0
  rw [Matrix.mul_apply]
  simp only [h]
  calc _ = c * ∑ j, UnitaryLift.mat a⁻¹ i j * UnitaryLift.mat a j (Sum.inl 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [h1, mul_zero]
theorem line_eq (a b : UUq E) (c : E) (h : ∀ i, UnitaryLift.mat b i (Sum.inl 0) = c * UnitaryLift.mat a i (Sum.inl 0)) :
    (a : IsotropicLine E) = (b : IsotropicLine E) := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact col_ne b (funext fun i => by simpa using h i)
  refine QuotientGroup.eq.2 fun i hi => ⟨kl_of_col a b c h i hi, ?_⟩
  rw [_root_.mul_inv_rev, inv_inv]
  exact kl_of_col b a c⁻¹ (fun j => by rw [h j, inv_mul_cancel_left₀ hc]) i hi
theorem siegel_entry {s : UUq E} (hs : s ∈ siegel E) (i j : Fin 2) :
    UnitaryLift.mat s (Sum.inr i) (Sum.inl j) = 0 := congrFun (congrFun hs i) j
theorem mem_siegel {s : UUq E} (h : ∀ i j : Fin 2, UnitaryLift.mat s (Sum.inr i) (Sum.inl j) = 0) : s ∈ siegel E := by
  show (UnitaryLift.mat s).toBlocks₂₁ = 0
  ext i j
  exact h i j
theorem base_inc : lineIncidentPlane (((1 : UUq E)) : IsotropicLine E) ((1 : UUq E) : IsotropicPlane E) := by
  intro i
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (siegel E) (1 : UUq E)
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (klingen E) (1 : UUq E)
  rw [hs, hk, one_mul, one_mul]
  have hs' : (s : UUq E)⁻¹ ∈ siegel E := (siegel E).inv_mem s.2
  show (UnitaryLift.mat (s : UUq E)⁻¹ * UnitaryLift.mat (k : UUq E)) (Sum.inr i) (Sum.inl 0) = 0
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl 0)]
  · rw [siegel_entry hs', zero_mul]
  · intro j _ hj
    rw [(k.2 j hj).1, mul_zero]
  · simp
theorem shape (ℓ : IsotropicLine E) (h : lineIncidentPlane ℓ ((1 : UUq E) : IsotropicPlane E)) (i : Fin 2) : isotropicLineVector ℓ (Sum.inr i) = 0 := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (siegel E) (1 : UUq E)
  have h2 : ∀ j, UnitaryLift.mat ((s : UUq E)⁻¹ * Quotient.out ℓ) (Sum.inr j) (Sum.inl 0) = 0 := fun j => by
    have := h j
    rwa [hs, one_mul] at this
  have e : Quotient.out ℓ = (s : UUq E) * ((s : UUq E)⁻¹ * Quotient.out ℓ) := by
    rw [mul_inv_cancel_left]
  show UnitaryLift.mat (Quotient.out ℓ) (Sum.inr i) (Sum.inl 0) = 0
  rw [e]
  show (UnitaryLift.mat (s : UUq E) * UnitaryLift.mat ((s : UUq E)⁻¹ * Quotient.out ℓ)) (Sum.inr i) (Sum.inl 0) = 0
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [siegel_entry s.2, h2]
theorem herm_elim (y y' : Fin 2 → E) :
    splitHermitianForm₂ (Sum.elim y 0 : UnitaryLift.EvenUnitaryIndex 2 → E) (Sum.elim y' 0 : UnitaryLift.EvenUnitaryIndex 2 → E) = 0 := by
  simp [splitHermitianForm₂, UnitaryLift.EvenFormMatrix, dotProduct, Fintype.sum_sum_type, Matrix.mulVec]
theorem exists_linearIndependent_sum_elim (y : Fin 2 → E) (hy : y ≠ 0) : ∃ y' : Fin 2 → E,
    LinearIndependent E ![(Sum.elim y 0 : UnitaryLift.EvenUnitaryIndex 2 → E), (Sum.elim y' 0 : UnitaryLift.EvenUnitaryIndex 2 → E)] := by
  by_cases h1 : y 1 = 0
  · have h0 : y 0 ≠ 0 := fun h0 => hy (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨![0, 1], LinearIndependent.pair_iff.2 fun s t h => ?_⟩
    have a := congrFun h (Sum.inl 0)
    have b := congrFun h (Sum.inl 1)
    simp [h1] at a b
    exact ⟨a.resolve_right h0, b⟩
  · refine ⟨![1, 0], LinearIndependent.pair_iff.2 fun s t h => ?_⟩
    have a := congrFun h (Sum.inl 0)
    have b := congrFun h (Sum.inl 1)
    simp at a b
    have hs : s = 0 := b.resolve_right h1
    subst hs
    exact ⟨rfl, by simpa using a⟩
theorem exists_siegel_coe_eq_line (hw : WittIsotropicPairUnitary) (ℓ : IsotropicLine E) (h : lineIncidentPlane ℓ ((1 : UUq E) : IsotropicPlane E)) :
    ∃ σ ∈ siegel E, (σ : IsotropicLine E) = ℓ := by
  have hv : isotropicLineVector ℓ = Sum.elim (fun i => isotropicLineVector ℓ (Sum.inl i)) 0 := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => simpa using shape ℓ h i
  have hy : (fun i => isotropicLineVector ℓ (Sum.inl i)) ≠ 0 := fun h0 => isotropicLineVector_ne_zero ℓ (by rw [hv, h0]; funext i; cases i <;> rfl)
  obtain ⟨y', hli⟩ := exists_linearIndependent_sum_elim _ hy
  rw [← hv] at hli
  obtain ⟨γ, c, c', h1, h2, hc⟩ := hw E _ _ hli (by rw [hv]; exact herm_elim _ _)
    (herm_elim _ _) (by rw [hv]; exact herm_elim _ _)
  have a0 : ∀ i, UnitaryLift.mat γ i (Sum.inl 0) = c * isotropicLineVector ℓ i := fun i => congrFun h1 i
  refine ⟨γ, mem_siegel fun i j => ?_, ?_⟩
  · have b0 : UnitaryLift.mat γ (Sum.inr i) (Sum.inl 0) = 0 := by rw [a0, shape ℓ h, mul_zero]
    fin_cases j
    · exact b0
    · have := congrFun h2 (Sum.inr i)
      simpa [b0] using this
  · rw [← Quotient.out_eq' ℓ]
    exact (line_eq _ _ c a0).symm
end U
end FreeActionOrbits
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace FreeActionOrbits
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem inc_one (hinc : LinePlaneIncidenceUnitary) (δ : UUq E) (ℓ : IsotropicLine E) (h : lineIncidentPlane ℓ (δ : IsotropicPlane E)) :
    lineIncidentPlane (δ⁻¹ • ℓ) ((1 : UUq E) : IsotropicPlane E) := by
  have := (hinc E).1 δ⁻¹ ℓ δ h
  rwa [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel] at this
theorem vec_shape (ℓ : IsotropicLine E) (h : lineIncidentPlane ℓ ((1 : UUq E) : IsotropicPlane E)) :
    ∃ y : Fin 2 → E, isotropicLineVector ℓ = Sum.elim y 0 := by
  refine ⟨fun i => isotropicLineVector ℓ (Sum.inl i), ?_⟩
  funext i
  cases i with
  | inl i => rfl
  | inr i => simpa using shape ℓ h i
theorem ht_plane (hH : HtU) (hI : HtInvU) (hinc : LinePlaneIncidenceUnitary) (γ : UUq E) (ℓ : IsotropicLine E) (h : lineIncidentPlane ℓ (γ : IsotropicPlane E))
    (g : UUa E) (Q₀ : MajorantSpace E) : ∃ (y : Fin 2 → E) (a : ℝ), 0 < a ∧
      ∀ Q : MajorantSpace E, htU ℓ g Q = a * archHeightUnitary (γ⁻¹ • Q) (Sum.elim y 0) := by
  obtain ⟨y, hy⟩ := vec_shape _ (inc_one hinc γ ℓ h)
  refine ⟨y, finiteLatticeHeight (unitaryRationalToAdelic E γ⁻¹ * g).1 (isotropicLineVector (γ⁻¹ • ℓ)),
    ((hH E).1 Q₀ _ _ (isotropicLineVector_ne_zero _)).2, fun Q => ?_⟩
  rw [← hI E γ⁻¹ ℓ g Q]
  show archHeightUnitary (γ⁻¹ • Q) (isotropicLineVector (γ⁻¹ • ℓ)) * finiteLatticeHeight (unitaryRationalToAdelic E γ⁻¹ * g).1 (isotropicLineVector (γ⁻¹ • ℓ)) =
    finiteLatticeHeight (unitaryRationalToAdelic E γ⁻¹ * g).1 (isotropicLineVector (γ⁻¹ • ℓ)) * archHeightUnitary (γ⁻¹ • Q) (Sum.elim y 0)
  rw [← hy, mul_comm]
theorem conv2U (hct : ContinuousActionUnitary) (hH : HtU) (hI : HtInvU) (hC : HoroballConvexUnitary) (hinc : LinePlaneIncidenceUnitary) (W : IsotropicPlane E) (g : UUa E)
    (ε : ℝ) (hε : 0 < ε) : ∃ (r : ℕ) (φ : MajorantSpace E → Fin r → ℝ), Topology.IsEmbedding φ ∧
      (∀ ℓ, lineIncidentPlane ℓ W → Convex ℝ (φ '' {x | htU ℓ g x < ε})) ∧
      ∀ s : Finset (IsotropicLine E), (∀ ℓ ∈ s, lineIncidentPlane ℓ W) → ∃ x, ∀ ℓ ∈ s, htU ℓ g x < ε := by
  classical
  have := hct E
  obtain ⟨r, φ, hφ, hcv⟩ := hC E
  obtain ⟨γ, rfl⟩ : ∃ γ : UUq E, (γ : IsotropicPlane E) = W := ⟨_, Quotient.out_eq' W⟩
  obtain ⟨Q₀, -⟩ := (hcv 1 one_pos).2 ∅
  refine ⟨r, φ ∘ (γ⁻¹ • ·), hφ.comp (Homeomorph.smul γ⁻¹).isEmbedding, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨y, a, ha, hQ⟩ := ht_plane hH hI hinc γ ℓ hℓ g Q₀
    have e : (φ ∘ (γ⁻¹ • ·)) '' {x | htU ℓ g x < ε} = φ '' {Q | archHeightUnitary Q (Sum.elim y 0) < ε / a} := by
      ext p
      constructor
      · rintro ⟨Q, hQ', rfl⟩
        refine ⟨γ⁻¹ • Q, ?_, rfl⟩
        show archHeightUnitary _ _ < _
        have hQ'' : htU ℓ g Q < ε := hQ'
        rw [lt_div_iff₀ ha, mul_comm, ← hQ]
        exact hQ''
      · rintro ⟨Q, hQ', rfl⟩
        refine ⟨γ • Q, ?_, by simp⟩
        show htU ℓ g _ < ε
        have hQ'' : archHeightUnitary Q (Sum.elim y 0) < ε / a := hQ'
        rw [hQ, inv_smul_smul, mul_comm, ← lt_div_iff₀ ha]
        exact hQ''
    rw [e]
    exact ((hcv _ (div_pos hε ha)).1 y)
  · intro s hs
    have hch : ∀ ℓ : IsotropicLine E, ∃ (y : Fin 2 → E) (a : ℝ), lineIncidentPlane ℓ (γ : IsotropicPlane E) →
        0 < a ∧ ∀ Q : MajorantSpace E, htU ℓ g Q = a * archHeightUnitary (γ⁻¹ • Q) (Sum.elim y 0) := fun ℓ => by
      by_cases h : lineIncidentPlane ℓ (γ : IsotropicPlane E)
      · obtain ⟨y, a, ha, hQ⟩ := ht_plane hH hI hinc γ ℓ h g Q₀
        exact ⟨y, a, fun _ => ⟨ha, hQ⟩⟩
      · exact ⟨0, 0, fun h' => absurd h' h⟩
    choose y a hya using hch
    have hnn : ∀ ℓ ∈ s, 0 ≤ a ℓ := fun ℓ hℓ => ((hya ℓ (hs ℓ hℓ)).1).le
    have hA : 0 < 1 + ∑ ℓ ∈ s, a ℓ := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg hnn)
    obtain ⟨Q, hQ⟩ := (hcv (ε / (1 + ∑ ℓ ∈ s, a ℓ)) (div_pos hε hA)).2 (s.image y)
    refine ⟨γ • Q, fun ℓ hℓ => ?_⟩
    obtain ⟨ha, hQ'⟩ := hya ℓ (hs ℓ hℓ)
    rw [hQ', inv_smul_smul]
    have hh := hQ (y ℓ) (Finset.mem_image_of_mem _ hℓ)
    have hlt : a ℓ < 1 + ∑ ℓ ∈ s, a ℓ := by
      have := Finset.single_le_sum hnn hℓ
      linarith
    calc a ℓ * _ < a ℓ * (ε / (1 + ∑ ℓ ∈ s, a ℓ)) := mul_lt_mul_of_pos_left hh ha
      _ = ε * (a ℓ / (1 + ∑ ℓ ∈ s, a ℓ)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hA).2 hlt) hε
      _ = ε := mul_one _
theorem inc_self (hinc : LinePlaneIncidenceUnitary) (γ : UUq E) : lineIncidentPlane (γ : IsotropicLine E) (γ : IsotropicPlane E) := by
  have := (hinc E).1 γ _ _ (base_inc (E := E))
  rwa [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
theorem exists_isotropicPlane_incident_line (hinc : LinePlaneIncidenceUnitary) (ℓ : IsotropicLine E) : ∃ W : IsotropicPlane E, lineIncidentPlane ℓ W := by
  have := inc_self hinc (Quotient.out ℓ)
  rw [show ((Quotient.out ℓ : UUq E) : IsotropicLine E) = ℓ from Quotient.out_eq' ℓ] at this
  exact ⟨_, this⟩
theorem flag_trans (hw : WittIsotropicPairUnitary) (hinc : LinePlaneIncidenceUnitary) (ℓ : IsotropicLine E) (W : IsotropicPlane E) (h : lineIncidentPlane ℓ W) :
    ∃ γ : UUq E, γ • ((1 : UUq E) : IsotropicLine E) = ℓ ∧ γ • ((1 : UUq E) : IsotropicPlane E) = W := by
  obtain ⟨δ, rfl⟩ : ∃ δ : UUq E, (δ : IsotropicPlane E) = W := ⟨_, Quotient.out_eq' W⟩
  obtain ⟨σ, hσ, hσℓ⟩ := exists_siegel_coe_eq_line hw _ (inc_one hinc δ ℓ h)
  refine ⟨δ * σ, ?_, ?_⟩
  · rw [mul_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, hσℓ, smul_inv_smul]
  · rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact QuotientGroup.mk_mul_of_mem δ hσ
theorem flag_stab (γ : UUq E) : γ ∈ borelU E ↔
    γ • ((1 : UUq E) : IsotropicLine E) = ((1 : UUq E) : IsotropicLine E) ∧ γ • ((1 : UUq E) : IsotropicPlane E) = ((1 : UUq E) : IsotropicPlane E) := by
  rw [← MulAction.mem_stabilizer_iff, ← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient,
    MulAction.stabilizer_quotient]
  rfl
def geometryRecordUnitary (hc : EuclideanCellUnitary) (hct : ContinuousActionUnitary) (ho : UnitaryActsByPowers) (hH : HtU) (hI : HtInvU) (hL : NorthcottUnitary) (hC : HoroballConvexUnitary)
    (hP : ProperlyDiscontinuousUnitary) (hcl : ReductionClassesUnitary) (hco : ReductionCoreUnitary) (hinc : LinePlaneIncidenceUnitary) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (K : Subgroup (UUa E)) (hu : UnitaryLift.Unr E) (hl : IsLevelUnitary K) (hN : IsTorsionFreeLevel (unitaryRationalToAdelic E) K) :
    Geom (unitaryRationalToAdelic E) K (8 * Fintype.card (AutomorphicRepresentationsGL.CP E)) :=
  haveI := hct E
  { D := MajorantSpace E
    Lin := IsotropicLine E
    Pln := IsotropicPlane E
    cts := hct E
    actL := actLinU
    actP := mulAction_isotropicPlane
    cell := hc E
    ori := fun m hm γ => smul_mem_closure_pow_range m γ (ho E m hm γ _ rfl)
    cnt := countable_rational_unitary
    cls := hcl E K hu hl
    prop := hP E K hl
    free := fun γ x g hx hg =>
      free_of (unitaryRationalToAdelic E) K hN γ x g (hP E K hl {x} isCompact_singleton g g) hx hg
    inc := lineIncidentPlane
    inc_smul := (hinc E).1
    uniq := (hinc E).2.1
    two := (hinc E).2.2.1
    ht := htU
    pos := fun ℓ g x => mul_pos ((hH E).1 x g _ (isotropicLineVector_ne_zero ℓ)).1 ((hH E).1 x g _ (isotropicLineVector_ne_zero ℓ)).2
    cont := fun ℓ g => ((hH E).2.2.2.2.1 (isotropicLineVector ℓ)).mul continuous_const
    inv := hI E
    invK := fun ℓ g x k hk => by
      show archHeightUnitary x _ * finiteLatticeHeight (g * k).1 _ = archHeightUnitary x _ * finiteLatticeHeight g.1 _
      rw [(hH E).2.2.1 g k _ (hl.1 hk)]
    shift := fun h => by
      obtain ⟨c, hc0, hcc⟩ := (hH E).2.2.2.1 h
      refine ⟨c, hc0, fun ℓ g x => ?_⟩
      show archHeightUnitary x _ * finiteLatticeHeight (g * h).1 _ ≤ c * (archHeightUnitary x _ * finiteLatticeHeight g.1 _)
      calc _ ≤ archHeightUnitary x (isotropicLineVector ℓ) * (c * finiteLatticeHeight g.1 (isotropicLineVector ℓ)) :=
            mul_le_mul_of_nonneg_left (hcc g _) ((hH E).1 x g _ (isotropicLineVector_ne_zero ℓ)).1.le
        _ = _ := by ring
    heightLocallyFinite := hL E
    span := fun g x ℓ ℓ' hne h1 h2 => (hinc E).2.2.2.1 g x ℓ ℓ' hne h1 h2
    conv₁ := fun ℓ g ε hε => by
      obtain ⟨W, hW⟩ := exists_isotropicPlane_incident_line hinc ℓ
      obtain ⟨r, φ, hφ, hcv, hne⟩ := conv2U hct hH hI hC hinc W g ε hε
      obtain ⟨x, hx⟩ := hne {ℓ} (by simpa using hW)
      exact ⟨r, φ, hφ, hcv ℓ hW, x, hx ℓ (by simp)⟩
    conv₂ := fun W g ε hε => conv2U hct hH hI hC hinc W g ε hε
    core := fun ε hε => hco E K hu hl ε hε }
theorem flag_orb (hc : EuclideanCellUnitary) (hct : ContinuousActionUnitary) (ho : UnitaryActsByPowers) (hH : HtU) (hI : HtInvU) (hL : NorthcottUnitary) (hC : HoroballConvexUnitary)
    (hP : ProperlyDiscontinuousUnitary) (hcl : ReductionClassesUnitary) (hco : ReductionCoreUnitary) (hinc : LinePlaneIncidenceUnitary) (hw : WittIsotropicPairUnitary)
    (K : Subgroup (UUa E)) (hu : UnitaryLift.Unr E) (hl : IsLevelUnitary K) (hN : IsTorsionFreeLevel (unitaryRationalToAdelic E) K) :
    Orb (geometryRecordUnitary hc hct ho hH hI hL hC hP hcl hco hinc E K hu hl hN).Flag (borelU E) := by
  refine ⟨⟨(((1 : UUq E) : IsotropicLine E), ((1 : UUq E) : IsotropicPlane E)), base_inc⟩, fun y => ?_, fun γ => ?_⟩
  · obtain ⟨γ, h1, h2⟩ := flag_trans hw hinc y.1.1 y.1.2 y.2
    exact ⟨γ, Subtype.ext (Prod.ext h1 h2)⟩
  · rw [flag_stab]
    exact ⟨fun h => Subtype.ext (Prod.ext h.1 h.2),
      fun h => ⟨congrArg (fun p => p.1.1) h, congrArg (fun p => p.1.2) h⟩⟩
end FreeActionOrbits
open FreeActionOrbits in
theorem geometryUnitary_of (hc : EuclideanCellUnitary) (hct : ContinuousActionUnitary) (ho : UnitaryActsByPowers) (hH : HtU) (hI : HtInvU) (hL : NorthcottUnitary) (hC : HoroballConvexUnitary)
    (hP : ProperlyDiscontinuousUnitary) (hcl : ReductionClassesUnitary) (hco : ReductionCoreUnitary) (hinc : LinePlaneIncidenceUnitary) (hw : WittIsotropicPairUnitary) : GeometryUnitary :=
  fun E _ _ _ K hu hl hN => ⟨geometryRecordUnitary hc hct ho hH hI hL hC hP hcl hco hinc E K hu hl hN,
    orb_quot _, orb_quot _, flag_orb hc hct ho hH hI hL hC hP hcl hco hinc hw K hu hl hN⟩
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
def KlingenSiegelGenerate : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], klingen E ⊔ siegel E = ⊤
def ConnectedGeometryUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (UUa E)),
  UnitaryLift.Unr E → IsLevelUnitary K → IsTorsionFreeLevel (unitaryRationalToAdelic E) K → ∃ X : Geom (unitaryRationalToAdelic E) K (8 * Fintype.card (AutomorphicRepresentationsGL.CP E)),
    Orb X.Pln (siegel E) ∧ Orb X.Lin (klingen E) ∧ Orb X.Flag (borelU E) ∧ X.Conn
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace FreeActionOrbits
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem conn_U (hinc : LinePlaneIncidenceUnitary) (hg : KlingenSiegelGenerate) (f : IsotropicLine E ⊕ IsotropicPlane E → Prop)
    (hf : ∀ ℓ W, lineIncidentPlane ℓ W → (f (.inl ℓ) ↔ f (.inr W))) (x y : IsotropicLine E ⊕ IsotropicPlane E) (hx : f x) : f y := by
  let H : Subgroup (UUq E) :=
    { carrier := {γ | ∀ δ : UUq E, f (.inr ((δ * γ : UUq E) : IsotropicPlane E)) ↔ f (.inr (δ : IsotropicPlane E))}
      mul_mem' := fun {a b} ha hb δ => by
        rw [← mul_assoc]
        exact (hb (δ * a)).trans (ha δ)
      one_mem' := fun δ => by rw [mul_one]
      inv_mem' := fun {a} ha δ => by
        have := ha (δ * a⁻¹)
        rw [inv_mul_cancel_right] at this
        exact this.symm }
  have hk : klingen E ≤ H := fun κ hκ δ => by
    have e : ((δ * κ : UUq E) : IsotropicLine E) = (δ : IsotropicLine E) := QuotientGroup.mk_mul_of_mem δ hκ
    have h1 := hf _ _ (inc_self hinc (δ * κ))
    rw [e] at h1
    exact h1.symm.trans (hf _ _ (inc_self hinc δ))
  have hs : siegel E ≤ H := fun σ hσ δ => by rw [QuotientGroup.mk_mul_of_mem δ hσ]
  have hall : ∀ γ : UUq E, γ ∈ H := fun γ => by
    have h := sup_le hk hs
    rw [hg E] at h
    exact h (Subgroup.mem_top γ)
  have hpl : ∀ γ : UUq E, f (.inr (γ : IsotropicPlane E)) ↔ f (.inr ((1 : UUq E) : IsotropicPlane E)) := fun γ => by
    have := hall γ 1
    rwa [one_mul] at this
  have key : ∀ z, f z ↔ f (.inr ((1 : UUq E) : IsotropicPlane E)) := fun z => by
    cases z with
    | inl ℓ =>
      obtain ⟨γ, rfl⟩ : ∃ γ : UUq E, (γ : IsotropicLine E) = ℓ := ⟨_, Quotient.out_eq' ℓ⟩
      exact (hf _ _ (inc_self hinc γ)).trans (hpl γ)
    | inr W =>
      obtain ⟨γ, rfl⟩ : ∃ γ : UUq E, (γ : IsotropicPlane E) = W := ⟨_, Quotient.out_eq' W⟩
      exact hpl γ
  exact (key y).2 ((key x).1 hx)
end FreeActionOrbits
open FreeActionOrbits in
theorem geoU'_of (hc : EuclideanCellUnitary) (hct : ContinuousActionUnitary) (ho : UnitaryActsByPowers) (hH : HtU) (hI : HtInvU) (hL : NorthcottUnitary) (hC : HoroballConvexUnitary)
    (hP : ProperlyDiscontinuousUnitary) (hcl : ReductionClassesUnitary) (hco : ReductionCoreUnitary) (hinc : LinePlaneIncidenceUnitary) (hw : WittIsotropicPairUnitary) (hg : KlingenSiegelGenerate) : ConnectedGeometryUnitary :=
  fun E _ _ _ K hu hl hN => ⟨geometryRecordUnitary hc hct ho hH hI hL hC hP hcl hco hinc E K hu hl hN,
    orb_quot _, orb_quot _, flag_orb hc hct ho hH hI hL hC hP hcl hco hinc hw K hu hl hN,
    ⟨((1 : UUq E) : IsotropicLine E)⟩, fun f hf x y hx => conn_U hinc hg f hf x y hx⟩
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace HeightRationalInvariance
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem quad_conj {ι : Type} [Fintype ι] [DecidableEq ι] (G : GL ι ℂ) (A : Matrix ι ι ℂ) (y : ι → ℂ) :
    star (G.val *ᵥ y) ⬝ᵥ (((G⁻¹).valᴴ * A * (G⁻¹).val) *ᵥ (G.val *ᵥ y)) = star y ⬝ᵥ (A *ᵥ y) := by
  have e1 : G.valᴴ * (G⁻¹).valᴴ = 1 := by
    rw [← conjTranspose_mul, show (G⁻¹).val * G.val = 1 from Units.inv_mul G, conjTranspose_one]
  have e2 : (G⁻¹).val * G.val = 1 := Units.inv_mul G
  have e : G.valᴴ * ((G⁻¹).valᴴ * A * (G⁻¹).val) * G.val = A := by
    calc _ = (G.valᴴ * (G⁻¹).valᴴ) * A * ((G⁻¹).val * G.val) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, e]

theorem coE_mulVec {ι : Type} [Fintype ι] (w : AutomorphicRepresentationsGL.CP E) (M : Matrix ι ι E) (v : ι → E) :
    (fun i => AutomorphicRepresentationsGL.coE w ((M *ᵥ v) i)) = M.map (AutomorphicRepresentationsGL.coE w) *ᵥ fun i => AutomorphicRepresentationsGL.coE w (v i) := by
  funext i; exact RingHom.map_mulVec _ _ _ _

theorem alg_mulVec {ι : Type} [Fintype ι] (M : Matrix ι ι E) (v : ι → E) :
    (fun i => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((M *ᵥ v) i)) = M.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) *ᵥ
      fun i => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v i) := by
  funext i; exact RingHom.map_mulVec _ _ _ _

theorem finiteLatticeHeight_rat {ι : Type} [Fintype ι] [DecidableEq ι] (γ : GL ι E) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E) :
    finiteLatticeHeight (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ * g) (γ.val *ᵥ v) = finiteLatticeHeight g v := by
  have key : ((GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ * g)⁻¹).val *ᵥ
      (fun j => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((γ.val *ᵥ v) j)) = (g⁻¹).val *ᵥ fun j => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v j) := by
    rw [alg_mulVec, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec]
    have : (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ)⁻¹.val * γ.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = 1 := by
      rw [← Units.inv_mul (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ)]; rfl
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, this, Matrix.mul_one]
  unfold finiteLatticeHeight
  rw [key]

theorem archHeightUnitary_smul (γ : UUq E) (Q : MajorantSpace E) (v : UnitaryLift.EvenUnitaryIndex 2 → E) : archHeightUnitary (γ • Q) (UnitaryLift.mat γ *ᵥ v) = archHeightUnitary Q v := by
  unfold archHeightUnitary
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [coE_mulVec, majorantSpace_smul_val, majorantAction]
  have : (UnitaryLift.mat γ).map (AutomorphicRepresentationsGL.coE w) = (atC w γ.1).val := rfl
  rw [this, quad_conj]

theorem klingen_00 {k : UUq E} (hk : k ∈ klingen E) : UnitaryLift.mat k (Sum.inl 0) (Sum.inl 0) ≠ 0 := by
  intro h0
  have e : (UnitaryLift.mat k⁻¹ * UnitaryLift.mat k) (Sum.inl 0) (Sum.inl 0) = 1 := by
    have : UnitaryLift.mat k⁻¹ * UnitaryLift.mat k = 1 := by
      show (k.1)⁻¹.val * k.1.val = 1
      exact Units.inv_mul k.1
    rw [this, one_apply_eq]
  rw [mul_apply, Finset.sum_eq_single (Sum.inl 0)] at e
  · rw [h0, mul_zero] at e; exact zero_ne_one e
  · intro j _ hj; rw [(hk j hj).1, mul_zero]
  · simp

theorem isotropicLineVector_smul (γ : UUq E) (ℓ : IsotropicLine E) : ∃ c : E, c ≠ 0 ∧ isotropicLineVector (γ • ℓ) = c • (UnitaryLift.mat γ *ᵥ isotropicLineVector ℓ) := by
  have h1 : (QuotientGroup.mk (γ * Quotient.out ℓ) : IsotropicLine E) = QuotientGroup.mk (Quotient.out (γ • ℓ)) := by
    have := MulAction.Quotient.smul_mk (H := klingen E) γ (Quotient.out ℓ)
    rw [QuotientGroup.out_eq', smul_eq_mul] at this
    rw [QuotientGroup.out_eq']
    exact this.symm
  have hk := QuotientGroup.eq.1 h1
  set k := (γ * Quotient.out ℓ)⁻¹ * Quotient.out (γ • ℓ) with hkdef
  have ho : Quotient.out (γ • ℓ) = (γ * Quotient.out ℓ) * k := (mul_inv_cancel_left _ _).symm
  refine ⟨UnitaryLift.mat k (Sum.inl 0) (Sum.inl 0), klingen_00 hk, ?_⟩
  funext i
  show UnitaryLift.mat (Quotient.out (γ • ℓ)) i (Sum.inl 0) = _
  rw [ho]
  show (UnitaryLift.mat γ * UnitaryLift.mat (Quotient.out ℓ) * UnitaryLift.mat k) i (Sum.inl 0) = _
  rw [mul_apply, Finset.sum_eq_single (Sum.inl 0)]
  · rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  · intro j _ hj; rw [(hk j hj).1, mul_zero]
  · simp

end HeightRationalInvariance
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace HeightRationalInvariance
section fin
variable {E : Type} [Field E] [NumberField E]

theorem coe_absF_eq_norm (u : Pl E) (x : Fv E u) : (absF u x : ℝ) = ‖x‖ := by
  rw [FinitePlace.norm_def]; rfl

theorem norm_le_one_v {u : Pl E} {x : Fv E u} (h : Valued.v x ≤ 1) : ‖x‖ ≤ 1 := by
  rw [FinitePlace.norm_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal u)).2 h

theorem int_ev (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : ∀ᶠ u in Filter.cofinite, ‖AutomorphicRepresentationsGL.ev u a‖ ≤ 1 := by
  filter_upwards [a.2] with u hu
  exact norm_le_one_v hu

theorem unit_ev (a b : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (hab : a * b = 1) : ∀ᶠ u in Filter.cofinite, ‖AutomorphicRepresentationsGL.ev u a‖ = 1 := by
  filter_upwards [int_ev a, int_ev b] with u h1 h2
  have e : ‖AutomorphicRepresentationsGL.ev u a‖ * ‖AutomorphicRepresentationsGL.ev u b‖ = 1 := by rw [← norm_mul, ← map_mul, hab, map_one, norm_one]
  nlinarith [norm_nonneg (AutomorphicRepresentationsGL.ev u a), norm_nonneg (AutomorphicRepresentationsGL.ev u b)]

theorem finite_mulSupport_absF (a b : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (hab : a * b = 1) :
    (Function.mulSupport fun u : Pl E => (absF u (AutomorphicRepresentationsGL.ev u a) : ℝ)).Finite := by
  refine Filter.eventually_cofinite.1 ?_
  filter_upwards [unit_ev a b hab] with u hu
  rw [coe_absF_eq_norm, hu]

theorem finprod_absF_mul (a a' b b' : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (ha : a * a' = 1) (hb : b * b' = 1) :
    ∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u (a * b)) : ℝ) =
      (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u a) : ℝ)) * ∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u b) : ℝ) := by
  rw [← finprod_mul_distrib (finite_mulSupport_absF a a' ha) (finite_mulSupport_absF b b' hb)]
  exact finprod_congr fun u => by rw [coe_absF_eq_norm, coe_absF_eq_norm, coe_absF_eq_norm, map_mul, norm_mul]
end fin

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem mk_liftToGL {A : Type} [CommRing A] (x : ProjGenLinGroup (Fin 2) A) : ProjGenLinGroup.mk (liftToGL x) = x :=
  Quotient.out_eq x

theorem hyperbolicThreeSpaces_smul_val (γ : PGq E) (Q : HyperbolicThreeSpaces E) (w : AutomorphicRepresentationsGL.CP E) : (γ • Q).1 w = normalizedHermitianFormAction (atC w (liftToGL γ)) (Q.1 w) := by
  conv_lhs => rw [← mk_liftToGL γ]
  rfl

theorem det_atC (w : AutomorphicRepresentationsGL.CP E) (g : GL (Fin 2) E) : (atC w g).val.det = AutomorphicRepresentationsGL.coE w g.val.det :=
  (RingHom.map_det (AutomorphicRepresentationsGL.coE w) g.val).symm

theorem archHeightPGL_smul (γ : PGq E) (Q : HyperbolicThreeSpaces E) (v : Fin 2 → E) :
    archHeightPGL (γ • Q) ((liftToGL γ).val *ᵥ v) = (∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w (liftToGL γ).val.det‖) * archHeightPGL Q v := by
  unfold archHeightPGL
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : (liftToGL γ).val.map (AutomorphicRepresentationsGL.coE w) = (atC w (liftToGL γ)).val := rfl
  rw [coE_mulVec, e, hyperbolicThreeSpaces_smul_val, normalizedHermitianFormAction, smul_mulVec, dotProduct_smul, quad_conj, smul_eq_mul,
    Complex.re_ofReal_mul, det_atC]

theorem firstColumn_ne_zero {A : Type} [Field A] (M : GL (Fin 2) A) : (fun i => M.val i 0) ≠ 0 := by
  intro h
  have e : ((M⁻¹).val * M.val) 0 0 = 1 := by rw [Units.inv_mul, one_apply_eq]
  rw [mul_apply, Fin.sum_univ_two, congrFun h 0, congrFun h 1] at e
  simp at e

theorem projectiveLineVector_ne_zero (ℓ : ProjectiveLinePGL E) : projectiveLineVector ℓ ≠ 0 := firstColumn_ne_zero _

theorem borel_00 {b₀ : GL (Fin 2) E} (h1 : b₀.val 1 0 = 0) : b₀.val 0 0 ≠ 0 := by
  intro h0
  have e : ((b₀⁻¹).val * b₀.val) 0 0 = 1 := by rw [Units.inv_mul, one_apply_eq]
  rw [mul_apply, Fin.sum_univ_two, h0, h1] at e
  simp at e

theorem projectiveLineVector_smul (γ : PGq E) (ℓ : ProjectiveLinePGL E) :
    ∃ c : E, c ≠ 0 ∧ projectiveLineVector (γ • ℓ) = c • ((liftToGL γ).val *ᵥ projectiveLineVector ℓ) := by
  have h1 : (QuotientGroup.mk (γ * Quotient.out ℓ) : ProjectiveLinePGL E) = QuotientGroup.mk (Quotient.out (γ • ℓ)) := by
    have := MulAction.Quotient.smul_mk (H := borelP E) γ (Quotient.out ℓ)
    rw [QuotientGroup.out_eq', smul_eq_mul] at this
    rw [QuotientGroup.out_eq']
    exact this.symm
  obtain ⟨b₀, ⟨hb1, -⟩, hb⟩ := Subgroup.mem_map.1 (QuotientGroup.eq.1 h1)
  have ho : ProjGenLinGroup.mk (liftToGL γ * liftToGL (Quotient.out ℓ) * b₀) =
      ProjGenLinGroup.mk (liftToGL (Quotient.out (γ • ℓ))) := by
    rw [map_mul, map_mul, mk_liftToGL, mk_liftToGL, mk_liftToGL, hb, mul_inv_cancel_left]
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 ho
  refine ⟨b₀.val 0 0 * u, mul_ne_zero (borel_00 hb1) u.ne_zero, ?_⟩
  funext i
  show (liftToGL (Quotient.out (γ • ℓ))).val i 0 = _
  rw [← hu, Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, mul_diagonal, Units.val_mul,
    mul_apply, Fin.sum_univ_two, hb1, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
  rw [show (liftToGL γ * liftToGL (Quotient.out ℓ)).val i 0 = ((liftToGL γ).val *ᵥ projectiveLineVector ℓ) i from rfl]
  ring

theorem liftToGL_rat (γ : PGq E) (g : PGa E) : ∃ z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ, liftToGL (rationalToAdelicPGL E γ * g) =
    GeneralLinearGroup.scalar (Fin 2) z * (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (liftToGL γ) * liftToGL g) := by
  have ho : ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (liftToGL γ) * liftToGL g) =
      ProjGenLinGroup.mk (liftToGL (rationalToAdelicPGL E γ * g)) := by
    rw [map_mul, mk_liftToGL, mk_liftToGL, ← ProjGenLinGroup.map_mk, mk_liftToGL]; rfl
  obtain ⟨z, hz⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 ho
  refine ⟨z, ?_⟩
  rw [← hz]
  refine Units.ext ?_
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar]
  exact (Matrix.scalar_commute (n := Fin 2) (z : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (fun _ => Commute.all _ _) _).eq.symm

theorem det_rat (γ : GL (Fin 2) E) (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ * g).val.det =
      algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) γ.val.det * g.val.det := by
  rw [Units.val_mul, det_mul]
  congr 1
  exact (RingHom.map_det _ _).symm

end HeightRationalInvariance
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace FreeActionOrbits
open HeightRationalInvariance
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem countable_rational_pgl : Countable (PGq E) := by
  have := count_field E
  have := count_GL E (Fin 2)
  exact (ProjGenLinGroup.mk_surjective (n := Fin 2) (R := E)).countable
def detF (g : GLa E 2) : ℝ := ∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u g.val.det) : ℝ)
theorem det_unit (g : GLa E 2) : g.val.det * (g⁻¹).val.det = 1 := by
  rw [← det_mul, Units.mul_inv, det_one]
theorem detF_pos (g : GLa E 2) : 0 < detF g := by
  have hfin := finite_mulSupport_absF _ _ (det_unit g)
  unfold detF
  rw [finprod_eq_prod _ hfin]
  refine Finset.prod_pos fun u _ => ?_
  rw [coe_absF_eq_norm, norm_pos_iff]
  intro h0
  have := congrArg (AutomorphicRepresentationsGL.ev u) (det_unit g)
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this
theorem detF_mul (g h : GLa E 2) : detF (g * h) = detF g * detF h := by
  unfold detF
  rw [Units.val_mul, det_mul]
  exact finprod_absF_mul _ _ _ _ (det_unit g) (det_unit h)
theorem norm_det_eq_one_of_mem_integralGL (u : Pl E) {m : GL (Fin 2) (Fv E u)} (hm : m ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2)) : ‖m.val.det‖ = 1 := by
  let H : Subgroup (GL (Fin 2) (Fv E u)) :=
    { carrier := {m | ‖m.val.det‖ = 1}
      mul_mem' := fun {a b} ha hb => by
        show ‖(a * b).val.det‖ = 1
        rw [Units.val_mul, det_mul, norm_mul, show ‖a.val.det‖ = 1 from ha, show ‖b.val.det‖ = 1 from hb, one_mul]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        have e : ‖a.val.det‖ * ‖(a⁻¹).val.det‖ = 1 := by
          rw [← norm_mul, ← det_mul, Units.mul_inv, det_one, norm_one]
        rw [show ‖a.val.det‖ = 1 from ha, one_mul] at e
        exact e }
  have hint : ∀ g : Matrix (Fin 2) (Fin 2) (Fv E u), (∀ i j, ‖g i j‖ ≤ 1) → ‖g.det‖ ≤ 1 := fun g hg => by
    rw [det_fin_two, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact mul_le_one₀ (hg _ _) (norm_nonneg _) (hg _ _)
    · rw [norm_neg, norm_mul]; exact mul_le_one₀ (hg _ _) (norm_nonneg _) (hg _ _)
  have hle : SymplecticTransfer.IntegralGLSubgroup u (Fin 2) ≤ H := (Subgroup.closure_le _).2 fun g hg => by
    have e : ‖g.val.det‖ * ‖(g⁻¹).val.det‖ = 1 := by
      rw [← norm_mul, ← det_mul, Units.mul_inv, det_one, norm_one]
    have h1 := hint _ hg.1
    have h2 := hint _ hg.2
    show ‖g.val.det‖ = 1
    nlinarith [norm_nonneg g.val.det, norm_nonneg (g⁻¹).val.det]
  exact hle hm
theorem detF_eq_one_of_mem_integral {k : GLa E 2} (hk : k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 2))) : detF k = 1 := by
  unfold detF
  have h : ∀ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u k.val.det) : ℝ) = 1 := fun u => by
    have hu := Subgroup.mem_iInf.1 hk u
    rw [Subgroup.mem_comap] at hu
    have e : (localComponentGL u k).val.det = AutomorphicRepresentationsGL.ev u k.val.det := (RingHom.map_det (AutomorphicRepresentationsGL.ev u) k.val).symm
    rw [coe_absF_eq_norm, ← e]
    exact norm_det_eq_one_of_mem_integralGL u hu
  rw [finprod_congr h, finprod_one]
theorem lift_mul (g : PGa E) (h : GLa E 2) : ∃ z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ, liftToGL (g * ProjGenLinGroup.mk h) =
    GeneralLinearGroup.scalar (Fin 2) z * (liftToGL g * h) := by
  have ho : ProjGenLinGroup.mk (liftToGL g * h) = ProjGenLinGroup.mk (liftToGL (g * ProjGenLinGroup.mk h)) := by
    rw [map_mul, mk_liftToGL, mk_liftToGL]
  obtain ⟨z, hz⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 ho
  refine ⟨z, ?_⟩
  rw [← hz]
  refine Units.ext ?_
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar]
  exact (Matrix.scalar_commute (n := Fin 2) (z : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (fun _ => Commute.all _ _) _).eq.symm
theorem hf_mul (hH : HtP) (g : PGa E) (h : GLa E 2) {v : Fin 2 → E} (hv : v ≠ 0) :
    finiteLatticeHeight (liftToGL (g * ProjGenLinGroup.mk h)) v * Real.sqrt (detF (liftToGL (g * ProjGenLinGroup.mk h))) =
      finiteLatticeHeight (liftToGL g * h) v * Real.sqrt (detF (liftToGL g)) * Real.sqrt (detF h) := by
  obtain ⟨z, hz⟩ := lift_mul g h
  rw [hz]
  have := (hH E).2.2.1 (liftToGL g * h) z v hv
  rw [show finiteLatticeHeight (GeneralLinearGroup.scalar (Fin 2) z * (liftToGL g * h)) v *
    Real.sqrt (detF (GeneralLinearGroup.scalar (Fin 2) z * (liftToGL g * h))) = _ from this]
  show finiteLatticeHeight (liftToGL g * h) v * Real.sqrt (detF (liftToGL g * h)) = _
  rw [detF_mul, Real.sqrt_mul (detF_pos _).le, mul_assoc]
theorem pos_P (hH : HtP) (ℓ : ProjectiveLinePGL E) (g : PGa E) (x : HyperbolicThreeSpaces E) : 0 < htP ℓ g x :=
  mul_pos (mul_pos ((hH E).1 x (liftToGL g) _ (projectiveLineVector_ne_zero ℓ)).1 ((hH E).1 x (liftToGL g) _ (projectiveLineVector_ne_zero ℓ)).2)
    (Real.sqrt_pos.2 (detF_pos _))
theorem htP_mul_integral (hH : HtP) (ℓ : ProjectiveLinePGL E) (g : PGa E) (x : HyperbolicThreeSpaces E) {k : PGa E}
    (hk : k ∈ prodSubgroupPGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 2))) : htP ℓ (g * k) x = htP ℓ g x := by
  obtain ⟨k', hk', rfl⟩ := Subgroup.mem_map.1 hk
  show archHeightPGL x _ * finiteLatticeHeight _ _ * Real.sqrt (detF _) = archHeightPGL x _ * finiteLatticeHeight _ _ * Real.sqrt (detF _)
  rw [mul_assoc, hf_mul hH g k' (projectiveLineVector_ne_zero ℓ), (hH E).2.2.2.1 _ _ _ hk', detF_eq_one_of_mem_integral hk', Real.sqrt_one, mul_one,
    mul_assoc]
theorem shift_P (hH : HtP) (h : PGa E) : ∃ c : ℝ, 0 < c ∧ ∀ (ℓ : ProjectiveLinePGL E) (g : PGa E) (x : HyperbolicThreeSpaces E),
    htP ℓ (g * h) x ≤ c * htP ℓ g x := by
  obtain ⟨h', rfl⟩ := ProjGenLinGroup.mk_surjective h
  obtain ⟨c, hc0, hcc⟩ := (hH E).2.2.2.2.1 h'
  refine ⟨c * Real.sqrt (detF h'), mul_pos hc0 (Real.sqrt_pos.2 (detF_pos _)), fun ℓ g x => ?_⟩
  show archHeightPGL x _ * finiteLatticeHeight _ _ * Real.sqrt (detF _) ≤
    c * Real.sqrt (detF h') * (archHeightPGL x _ * finiteLatticeHeight _ _ * Real.sqrt (detF _))
  rw [mul_assoc (archHeightPGL x _), hf_mul hH g h' (projectiveLineVector_ne_zero ℓ)]
  have hA := ((hH E).1 x (liftToGL g) _ (projectiveLineVector_ne_zero ℓ)).1.le
  calc _ ≤ archHeightPGL x (projectiveLineVector ℓ) * ((c * finiteLatticeHeight (liftToGL g) (projectiveLineVector ℓ)) * Real.sqrt (detF (liftToGL g)) *
        Real.sqrt (detF h')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcc _ _)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hA
    _ = _ := by ring
theorem projectiveLineVector_one : ∃ x : E, x ≠ 0 ∧ projectiveLineVector ((1 : PGq E) : ProjectiveLinePGL E) = x • ![1, 0] := by
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (borelP E) (1 : PGq E)
  obtain ⟨b₀, ⟨hb1, -⟩, hb0⟩ := Subgroup.mem_map.1 b.2
  have ho : ProjGenLinGroup.mk b₀ = ProjGenLinGroup.mk (liftToGL (Quotient.out ((1 : PGq E) : ProjectiveLinePGL E))) := by
    rw [mk_liftToGL, hb, one_mul, hb0]
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 ho
  refine ⟨b₀.val 0 0 * u, mul_ne_zero (borel_00 hb1) u.ne_zero, ?_⟩
  funext i
  show (liftToGL (Quotient.out ((1 : PGq E) : ProjectiveLinePGL E))).val i 0 = _
  rw [← hu, Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, mul_diagonal]
  fin_cases i <;> simp [hb1]
theorem exists_htP_eq_mul_archHeightPGL (hH : HtP) (hI : HtInvP) (γ : PGq E) (g : PGa E) (Q₀ : HyperbolicThreeSpaces E) : ∃ a : ℝ, 0 < a ∧
    ∀ Q : HyperbolicThreeSpaces E, htP (γ : ProjectiveLinePGL E) g Q = a * archHeightPGL (γ⁻¹ • Q) ![1, 0] := by
  obtain ⟨x, hx, hv⟩ := projectiveLineVector_one (E := E)
  have e0 : (![1, 0] : Fin 2 → E) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  refine ⟨finiteLatticeHeight (liftToGL (rationalToAdelicPGL E γ⁻¹ * g)) ![1, 0] * Real.sqrt (detF (liftToGL (rationalToAdelicPGL E γ⁻¹ * g))),
    mul_pos ((hH E).1 Q₀ _ _ e0).2 (Real.sqrt_pos.2 (detF_pos _)), fun Q => ?_⟩
  have hl : γ⁻¹ • (γ : ProjectiveLinePGL E) = ((1 : PGq E) : ProjectiveLinePGL E) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
  rw [← hI E γ⁻¹ (γ : ProjectiveLinePGL E) g Q, hl]
  show archHeightPGL (γ⁻¹ • Q) (projectiveLineVector _) * finiteLatticeHeight _ (projectiveLineVector _) * Real.sqrt (detF _) = _
  rw [hv, (hH E).2.1 _ _ _ x hx]
  ring
theorem conv1P (hct : ContinuousActionPGL) (hH : HtP) (hI : HtInvP) (hC : HoroballConvexPGL) (ℓ : ProjectiveLinePGL E) (g : PGa E)
    (ε : ℝ) (hε : 0 < ε) : ∃ (r : ℕ) (φ : HyperbolicThreeSpaces E → Fin r → ℝ), Topology.IsEmbedding φ ∧
      Convex ℝ (φ '' {x | htP ℓ g x < ε}) ∧ ∃ x, htP ℓ g x < ε := by
  have := hct E
  obtain ⟨r, φ, hφ, hcv⟩ := hC E
  obtain ⟨γ, rfl⟩ : ∃ γ : PGq E, (γ : ProjectiveLinePGL E) = ℓ := ⟨_, Quotient.out_eq' ℓ⟩
  obtain ⟨Q₀, -⟩ := (hcv 1 one_pos).2
  obtain ⟨a, ha, hQ⟩ := exists_htP_eq_mul_archHeightPGL hH hI γ g Q₀
  refine ⟨r, φ ∘ (γ⁻¹ • ·), hφ.comp (Homeomorph.smul γ⁻¹).isEmbedding, ?_, ?_⟩
  · have e : (φ ∘ (γ⁻¹ • ·)) '' {x | htP (γ : ProjectiveLinePGL E) g x < ε} =
        φ '' {Q | archHeightPGL Q (![1, 0] : Fin 2 → E) < ε / a} := by
      ext p
      constructor
      · rintro ⟨Q, hQ', rfl⟩
        refine ⟨γ⁻¹ • Q, ?_, rfl⟩
        show archHeightPGL _ _ < _
        have hQ'' : htP (γ : ProjectiveLinePGL E) g Q < ε := hQ'
        rw [lt_div_iff₀ ha, mul_comm, ← hQ]
        exact hQ''
      · rintro ⟨Q, hQ', rfl⟩
        refine ⟨γ • Q, ?_, by simp⟩
        show htP (γ : ProjectiveLinePGL E) g _ < ε
        have hQ'' : archHeightPGL Q (![1, 0] : Fin 2 → E) < ε / a := hQ'
        rw [hQ, inv_smul_smul, mul_comm, ← lt_div_iff₀ ha]
        exact hQ''
    rw [e]
    exact (hcv _ (div_pos hε ha)).1
  · obtain ⟨Q, hQ'⟩ := (hcv _ (div_pos hε ha)).2
    refine ⟨γ • Q, ?_⟩
    rw [hQ, inv_smul_smul, mul_comm, ← lt_div_iff₀ ha]
    exact hQ'
@[reducible] def actEmpty (Γ : Type) [Group Γ] : MulAction Γ Empty where
  smul _ x := x
  one_smul x := x.elim
  mul_smul _ _ x := x.elim
def geometryRecordPGL (hc : EuclideanCellPGL) (hct : ContinuousActionPGL) (ho : OrientationPGL) (hH : HtP) (hI : HtInvP) (hL : NorthcottPGL) (hC : HoroballConvexPGL)
    (hP : ProperlyDiscontinuousPGL) (hcl : ReductionClassesPGL) (hco : ReductionCorePGL) (hinc : LinePlaneIncidenceUnitary) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (K : Subgroup (PGa E)) (hl : IsLevelPGL K) (hN : IsTorsionFreeLevel (rationalToAdelicPGL E) K) :
    Geom (rationalToAdelicPGL E) K (3 * Fintype.card (AutomorphicRepresentationsGL.CP E)) :=
  haveI := hct E
  { D := HyperbolicThreeSpaces E
    Lin := ProjectiveLinePGL E
    Pln := Empty
    cts := hct E
    actL := actLinP
    actP := actEmpty _
    cell := hc E
    ori := fun m hm γ => smul_mem_closure_pow_range m γ (ho E m hm γ _ rfl)
    cnt := countable_rational_pgl
    cls := hcl E K hl
    prop := hP E K hl
    free := fun γ x g hx hg =>
      free_of (rationalToAdelicPGL E) K hN γ x g (hP E K hl {x} isCompact_singleton g g) hx hg
    inc := fun _ _ => False
    inc_smul := fun _ _ _ h => h
    uniq := fun _ _ _ _ _ h => h.elim
    two := fun W => W.elim
    ht := htP
    pos := pos_P hH
    cont := fun ℓ _ => (((hH E).2.2.2.2.2.1 (projectiveLineVector ℓ)).mul continuous_const).mul continuous_const
    inv := hI E
    invK := fun ℓ g x _ hk => htP_mul_integral hH ℓ g x (hl.1 hk)
    shift := shift_P hH
    heightLocallyFinite := hL E
    span := fun g x ℓ ℓ' hne h1 h2 => absurd h2 (not_lt.2 ((hinc E).2.2.2.2.2 ℓ ℓ' hne g x h1))
    conv₁ := fun ℓ g ε hε => conv1P hct hH hI hC ℓ g ε hε
    conv₂ := fun W => W.elim
    core := fun ε hε => hco E K hl ε hε }
end FreeActionOrbits
open FreeActionOrbits in
theorem geometryPGL_of (hc : EuclideanCellPGL) (hct : ContinuousActionPGL) (ho : OrientationPGL) (hH : HtP) (hI : HtInvP) (hL : NorthcottPGL) (hC : HoroballConvexPGL)
    (hP : ProperlyDiscontinuousPGL) (hcl : ReductionClassesPGL) (hco : ReductionCorePGL) (hinc : LinePlaneIncidenceUnitary) : GeometryPGL :=
  fun E _ _ _ K hl hN => ⟨geometryRecordPGL hc hct ho hH hI hL hC hP hcl hco hinc E K hl hN,
    inferInstanceAs (IsEmpty Empty), orb_quot _⟩
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
open HeightRationalInvariance

theorem htInvU (h : HtU) : HtInvU := by
  intro E _ _ _ γ ℓ g Q
  obtain ⟨c, hc, hv⟩ := isotropicLineVector_smul γ ℓ
  unfold htU
  rw [hv, (h E).2.1 _ _ _ c hc]
  show archHeightUnitary (γ • Q) _ * finiteLatticeHeight (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ.1 * g.1) (γ.1.val *ᵥ isotropicLineVector ℓ) = _
  rw [finiteLatticeHeight_rat]
  exact congrArg (· * _) (archHeightUnitary_smul γ Q (isotropicLineVector ℓ))

theorem htInvP (h : HtP) (hp : ProductFormulaCM) : HtInvP := by
  intro E _ _ _ γ ℓ g Q
  obtain ⟨c, hc, hv⟩ := projectiveLineVector_smul γ ℓ
  obtain ⟨z, hz⟩ := liftToGL_rat γ g
  have e3 := (h E).2.2.1 (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (liftToGL γ) * liftToGL g) z
    (projectiveLineVector (γ • ℓ)) (projectiveLineVector_ne_zero _)
  have e2 := (h E).2.1 (γ • Q) (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (liftToGL γ) * liftToGL g)
    ((liftToGL γ).val *ᵥ projectiveLineVector ℓ) c hc
  have hd0 : (liftToGL γ).val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  have hsplit := finprod_absF_mul (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (liftToGL γ).val.det)
    (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((liftToGL γ).val.det)⁻¹) (liftToGL g).val.det ((liftToGL g)⁻¹).val.det
    (by rw [← map_mul, mul_inv_cancel₀ hd0, map_one]) (by rw [← det_mul, Units.mul_inv, det_one])
  have key := hp E _ hd0
  have k2 : Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (liftToGL γ).val.det)) : ℝ)) *
      ∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w (liftToGL γ).val.det‖ = 1 := by
    rw [← Real.sqrt_sq (Finset.prod_nonneg fun w _ => norm_nonneg _),
      ← Real.sqrt_mul (finprod_nonneg fun u => NNReal.coe_nonneg _), ← Finset.prod_pow]
    exact (congrArg Real.sqrt key).trans Real.sqrt_one
  unfold htP
  rw [hz, mul_assoc, e3, ← mul_assoc, hv, e2, finiteLatticeHeight_rat, archHeightPGL_smul, det_rat, hsplit,
    Real.sqrt_mul (finprod_nonneg fun u => NNReal.coe_nonneg _)]
  linear_combination (archHeightPGL Q (projectiveLineVector ℓ) * finiteLatticeHeight (liftToGL g) (projectiveLineVector ℓ) *
    Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u (liftToGL g).val.det) : ℝ))) * k2

end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HeightProductBounds
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem absF_coe_eq_norm (u : Pl E) (x : Fv E u) : (absF u x : ℝ) = ‖x‖ := by
  rw [FinitePlace.norm_def]; rfl

theorem norm_le_one_iff (u : Pl E) (x : Fv E u) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := by
  rw [← absF_coe_eq_norm, NNReal.coe_le_one, HeightQuadraticForm.absF_le_one_iff]

theorem adele_bd (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : ∃ B : ℝ, 1 ≤ B ∧ ∀ u, ‖AutomorphicRepresentationsGL.ev u a‖ ≤ B := by
  have hf : {u : Pl E | ¬ ‖AutomorphicRepresentationsGL.ev u a‖ ≤ 1}.Finite := by
    refine (Filter.eventually_cofinite.1 a.2).subset fun u hu => ?_
    intro h; apply hu
    rw [norm_le_one_iff]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 h
  refine ⟨1 + ∑ u ∈ hf.toFinset, ‖AutomorphicRepresentationsGL.ev u a‖, ?_, fun u => ?_⟩
  · have := Finset.sum_nonneg (s := hf.toFinset) fun u _ => norm_nonneg (AutomorphicRepresentationsGL.ev u a); linarith
  · by_cases h : ‖AutomorphicRepresentationsGL.ev u a‖ ≤ 1
    · have := Finset.sum_nonneg (s := hf.toFinset) fun u _ => norm_nonneg (AutomorphicRepresentationsGL.ev u a); linarith
    · have := Finset.single_le_sum (f := fun u => ‖AutomorphicRepresentationsGL.ev u a‖) (fun u _ => norm_nonneg _)
        (hf.mem_toFinset.2 h)
      linarith

theorem mat_bd (M : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ∃ B : ℝ, 1 ≤ B ∧ ∀ u i j, ‖AutomorphicRepresentationsGL.ev u (M i j)‖ ≤ B := by
  choose B hB1 hB using fun p : ι × ι => adele_bd (M p.1 p.2)
  have h0 : 0 ≤ ∑ p, B p := Finset.sum_nonneg fun p _ => by linarith [hB1 p]
  refine ⟨1 + ∑ p, B p, by linarith, fun u i j => ?_⟩
  have := Finset.single_le_sum (f := B) (fun p _ => by linarith [hB1 p]) (Finset.mem_univ (i, j))
  linarith [hB (i, j) u]

theorem norm_sum_le {F : Type} [NormedField F] [IsUltrametricDist F] {κ : Type} (s : Finset κ) (f : κ → F)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_mul_mul_entry_le₂ {F : Type} [NormedField F] [IsUltrametricDist F] (A k C : Matrix ι ι F) (a c : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hA : ∀ i j, ‖A i j‖ ≤ a) (hk : ∀ i j, ‖k i j‖ ≤ 1) (hC : ∀ i j, ‖C i j‖ ≤ c)
    (i j : ι) : ‖(A * k * C) i j‖ ≤ a * c := by
  rw [mul_apply]
  refine norm_sum_le _ _ _ (mul_nonneg ha hc) fun b _ => ?_
  rw [norm_mul]
  have : ‖(A * k) i b‖ ≤ a := by
    rw [mul_apply]; refine norm_sum_le _ _ _ ha fun x _ => ?_
    rw [norm_mul]
    calc ‖A i x‖ * ‖k x b‖ ≤ a * 1 := mul_le_mul (hA i x) (hk x b) (norm_nonneg _) ha
      _ = a := mul_one a
  exact mul_le_mul this (hC b j) (norm_nonneg _) ha

theorem conj_bd (g g' : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ h k : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E), g'⁻¹ * (h * g) = k →
    (∀ u a b, ‖AutomorphicRepresentationsGL.ev u (k.val a b)‖ ≤ 1) → ∀ u i j, ‖AutomorphicRepresentationsGL.ev u (h.val i j)‖ ≤ B := by
  obtain ⟨a, ha1, ha⟩ := mat_bd g'.val
  obtain ⟨c, hc1, hc⟩ := mat_bd (g⁻¹).val
  refine ⟨a * c, by positivity, fun h k hk hint u i j => ?_⟩
  have e : h = g' * k * g⁻¹ := by rw [← hk]; group
  have e2 : AutomorphicRepresentationsGL.ev u (h.val i j) = (g'.val.map (AutomorphicRepresentationsGL.ev u) * k.val.map (AutomorphicRepresentationsGL.ev u) * (g⁻¹).val.map (AutomorphicRepresentationsGL.ev u)) i j := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, e]; rfl
  rw [e2]
  exact norm_mul_mul_entry_le₂ _ _ _ a c (by linarith) (by linarith) (fun i j => ha u i j) (fun i j => hint u i j)
    (fun i j => hc u i j) i j

end ArithmeticGroupCohomology.HeightProductBounds
end
end
section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace UnitaryAdelicTopology
theorem majorant_conj_eq_inv {Q : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ} (h : Q * UnitaryLift.EvenFormMatrix 2 ℂ * Q = UnitaryLift.EvenFormMatrix 2 ℂ) :
    UnitaryLift.EvenFormMatrix 2 ℂ * Q * UnitaryLift.EvenFormMatrix 2 ℂ = Q⁻¹ := by
  have e : Q * (UnitaryLift.EvenFormMatrix 2 ℂ * Q * UnitaryLift.EvenFormMatrix 2 ℂ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  exact (Matrix.inv_eq_right_inv e).symm
theorem exists_sqrt_majorant₂ {Q : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ} (hQ : Q.PosDef) (h : Q * UnitaryLift.EvenFormMatrix 2 ℂ * Q = UnitaryLift.EvenFormMatrix 2 ℂ) :
    ∃ P : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ, Pᴴ = P ∧ P * P = Q ∧ P * UnitaryLift.EvenFormMatrix 2 ℂ * P = UnitaryLift.EvenFormMatrix 2 ℂ := by
  have hQ0 : 0 ≤ Q := hQ.posSemidef.nonneg
  have hP0 : 0 ≤ CFC.sqrt Q := CFC.sqrt_nonneg Q
  have hPP : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ0
  have hPh : (CFC.sqrt Q)ᴴ = CFC.sqrt Q := hP0.posSemidef.1
  have hQi0 : 0 ≤ Q⁻¹ := hQ.posSemidef.inv.nonneg
  have hyp287 : 0 ≤ UnitaryLift.EvenFormMatrix 2 ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix 2 ℂ := by
    have := hP0.posSemidef.conjTranspose_mul_mul_same (UnitaryLift.EvenFormMatrix 2 ℂ)
    rw [UnitaryLift.evenFormMatrix_conjTranspose] at this
    exact this.nonneg
  have e1 : CFC.sqrt Q⁻¹ = UnitaryLift.EvenFormMatrix 2 ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix 2 ℂ := by
    rw [CFC.sqrt_eq_iff _ _ hQi0 hyp287, ← majorant_conj_eq_inv h]
    conv_rhs => rw [← hPP]
    calc UnitaryLift.EvenFormMatrix 2 ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix 2 ℂ * (UnitaryLift.EvenFormMatrix 2 ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix 2 ℂ)
        = UnitaryLift.EvenFormMatrix 2 ℂ * CFC.sqrt Q * (UnitaryLift.EvenFormMatrix 2 ℂ * UnitaryLift.EvenFormMatrix 2 ℂ) * CFC.sqrt Q * UnitaryLift.EvenFormMatrix 2 ℂ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have e2 : UnitaryLift.EvenFormMatrix 2 ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix 2 ℂ = (CFC.sqrt Q)⁻¹ := by
    rw [← e1, hQ.posSemidef.inv_sqrt]
  have hdQ : Q.det ≠ 0 := hQ.det_pos.ne'
  have hdet : IsUnit (CFC.sqrt Q).det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hdQ ?_
    rw [← hPP, Matrix.det_mul, h0, zero_mul]
  have e3 : CFC.sqrt Q * (UnitaryLift.EvenFormMatrix 2 ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix 2 ℂ) = 1 := by
    rw [e2, Matrix.mul_nonsing_inv _ hdet]
  refine ⟨CFC.sqrt Q, hPh, hPP, ?_⟩
  calc CFC.sqrt Q * UnitaryLift.EvenFormMatrix 2 ℂ * CFC.sqrt Q = CFC.sqrt Q * UnitaryLift.EvenFormMatrix 2 ℂ * CFC.sqrt Q * (UnitaryLift.EvenFormMatrix 2 ℂ * UnitaryLift.EvenFormMatrix 2 ℂ) := by
        rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]
    _ = CFC.sqrt Q * (UnitaryLift.EvenFormMatrix 2 ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix 2 ℂ) * UnitaryLift.EvenFormMatrix 2 ℂ := by simp only [Matrix.mul_assoc]
    _ = UnitaryLift.EvenFormMatrix 2 ℂ := by rw [e3, Matrix.one_mul]
theorem majorantAction_transitive {Q : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ} (hQ : Q.PosDef) (h : Q * UnitaryLift.EvenFormMatrix 2 ℂ * Q = UnitaryLift.EvenFormMatrix 2 ℂ) :
    ∃ g : GL (UnitaryLift.EvenUnitaryIndex 2) ℂ, g.val * UnitaryLift.EvenFormMatrix 2 ℂ * g.valᴴ = UnitaryLift.EvenFormMatrix 2 ℂ ∧ majorantAction g 1 = Q := by
  obtain ⟨P, hPh, hPP, hPS⟩ := exists_sqrt_majorant₂ hQ h
  have hdQ : Q.det ≠ 0 := hQ.det_pos.ne'
  have hdet : IsUnit P.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hdQ ?_
    rw [← hPP, Matrix.det_mul, h0, zero_mul]
  set u : GL (UnitaryLift.EvenUnitaryIndex 2) ℂ := Matrix.nonsingInvUnit P hdet
  have hu : u.val = P := rfl
  have hui : (u⁻¹).val = P⁻¹ := rfl
  refine ⟨u⁻¹, ?_, ?_⟩
  · rw [hui, Matrix.conjTranspose_nonsing_inv, hPh]
    calc P⁻¹ * UnitaryLift.EvenFormMatrix 2 ℂ * P⁻¹ = P⁻¹ * (P * UnitaryLift.EvenFormMatrix 2 ℂ * P) * P⁻¹ := by rw [hPS]
      _ = (P⁻¹ * P) * UnitaryLift.EvenFormMatrix 2 ℂ * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = UnitaryLift.EvenFormMatrix 2 ℂ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet,
            Matrix.one_mul, Matrix.mul_one]
  · rw [majorantAction, inv_inv, hu, hPh, Matrix.mul_one, hPP]
end UnitaryAdelicTopology
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace IsotropicPlaneSwap
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def InStandardPlane (u : UnitaryLift.EvenUnitaryIndex 2 → E) : Prop := ∀ i : Fin 2, u (Sum.inr i) = 0
def unitaryColumn (g : UUq E) (j : UnitaryLift.EvenUnitaryIndex 2) : UnitaryLift.EvenUnitaryIndex 2 → E := fun i => UnitaryLift.mat g i j
theorem mat_mul' (a b : UUq E) : UnitaryLift.mat (a * b) = UnitaryLift.mat a * UnitaryLift.mat b := rfl
theorem mv_mul (a b : UUq E) (v : UnitaryLift.EvenUnitaryIndex 2 → E) : UnitaryLift.mat (a * b) *ᵥ v = UnitaryLift.mat a *ᵥ (UnitaryLift.mat b *ᵥ v) := by
  rw [mat_mul', mulVec_mulVec]
theorem mv_one (v : UnitaryLift.EvenUnitaryIndex 2 → E) : UnitaryLift.mat (1 : UUq E) *ᵥ v = v := by
  show (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) E) *ᵥ v = v
  exact one_mulVec v
theorem mv_inv_self (a : UUq E) (v : UnitaryLift.EvenUnitaryIndex 2 → E) : UnitaryLift.mat a⁻¹ *ᵥ (UnitaryLift.mat a *ᵥ v) = v := by
  rw [← mv_mul, inv_mul_cancel, mv_one]
theorem mv_self_inv (a : UUq E) (v : UnitaryLift.EvenUnitaryIndex 2 → E) : UnitaryLift.mat a *ᵥ (UnitaryLift.mat a⁻¹ *ᵥ v) = v := by
  rw [← mv_mul, mul_inv_cancel, mv_one]
theorem unitaryColumn_mul (a b : UUq E) (j : UnitaryLift.EvenUnitaryIndex 2) : unitaryColumn (a * b) j = UnitaryLift.mat a *ᵥ unitaryColumn b j := by
  funext i
  simp only [unitaryColumn, mat_mul', mul_apply, mulVec, dotProduct]
theorem unitaryColumn_eq_mulVec_single (a : UUq E) (j : UnitaryLift.EvenUnitaryIndex 2) : unitaryColumn a j = UnitaryLift.mat a *ᵥ Pi.single j 1 := by
  rw [mulVec_single_one]; rfl
theorem unitaryColumn_one (j : UnitaryLift.EvenUnitaryIndex 2) : unitaryColumn (1 : UUq E) j = Pi.single j 1 := by
  rw [unitaryColumn_eq_mulVec_single, mv_one]
theorem single_ne_zero' (j : UnitaryLift.EvenUnitaryIndex 2) : (Pi.single j 1 : UnitaryLift.EvenUnitaryIndex 2 → E) ≠ 0 := by
  intro h
  have := congrFun h j
  simp at this
theorem unitaryColumn_ne_zero (a : UUq E) (j : UnitaryLift.EvenUnitaryIndex 2) : unitaryColumn a j ≠ 0 := by
  intro h
  have e := mv_inv_self a (Pi.single j 1)
  rw [← unitaryColumn_eq_mulVec_single, h, mulVec_zero] at e
  exact single_ne_zero' j e.symm
theorem unit_cols (g : UUq E) : (UnitaryLift.mat g)ᴴ * UnitaryLift.EvenFormMatrix 2 E * UnitaryLift.mat g = UnitaryLift.EvenFormMatrix 2 E := by
  have h : UnitaryLift.mat g * UnitaryLift.EvenFormMatrix 2 E * (UnitaryLift.mat g)ᴴ = UnitaryLift.EvenFormMatrix 2 E := g.2
  have a : (UnitaryLift.mat g * UnitaryLift.EvenFormMatrix 2 E) * ((UnitaryLift.mat g)ᴴ * UnitaryLift.EvenFormMatrix 2 E) = 1 := by
    rw [← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  have b := mul_eq_one_comm.1 a
  calc (UnitaryLift.mat g)ᴴ * UnitaryLift.EvenFormMatrix 2 E * UnitaryLift.mat g
        = ((UnitaryLift.mat g)ᴴ * UnitaryLift.EvenFormMatrix 2 E) * (UnitaryLift.mat g * UnitaryLift.EvenFormMatrix 2 E) * UnitaryLift.EvenFormMatrix 2 E := by
          simp only [Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]
    _ = _ := by rw [b, Matrix.one_mul]
theorem herm_mv (g : UUq E) (v v' : UnitaryLift.EvenUnitaryIndex 2 → E) :
    splitHermitianForm₂ (UnitaryLift.mat g *ᵥ v) (UnitaryLift.mat g *ᵥ v') = splitHermitianForm₂ v v' := by
  unfold splitHermitianForm₂
  rw [star_mulVec, mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul, ← Matrix.mul_assoc, unit_cols,
    ← dotProduct_mulVec]
theorem herm_smul_left (c : E) (v w : UnitaryLift.EvenUnitaryIndex 2 → E) : splitHermitianForm₂ (c • v) w = star c * splitHermitianForm₂ v w := by
  unfold splitHermitianForm₂
  have : star (c • v) = star c • star v := by
    funext i; simp [star_mul']
  rw [this, smul_dotProduct, smul_eq_mul]
theorem herm_add_left (v v' w : UnitaryLift.EvenUnitaryIndex 2 → E) : splitHermitianForm₂ (v + v') w = splitHermitianForm₂ v w + splitHermitianForm₂ v' w := by
  unfold splitHermitianForm₂
  rw [star_add, add_dotProduct]
theorem herm_single (j : Fin 2) (u : UnitaryLift.EvenUnitaryIndex 2 → E) : splitHermitianForm₂ (Pi.single (Sum.inl j) 1) u = u (Sum.inr j) := by
  unfold splitHermitianForm₂
  have : star (Pi.single (Sum.inl j) (1 : E) : UnitaryLift.EvenUnitaryIndex 2 → E) = Pi.single (Sum.inl j) 1 := by
    funext i; by_cases h : i = Sum.inl j
    · subst h; simp
    · simp [h]
  rw [this, single_dotProduct, one_mul]
  simp [UnitaryLift.EvenFormMatrix, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks, one_apply]
theorem mem_siegel (g : UUq E) : g ∈ siegel E ↔ ∀ i j : Fin 2, UnitaryLift.mat g (Sum.inr i) (Sum.inl j) = 0 :=
  ⟨fun h i j => congrFun (congrFun h i) j, fun h => by ext i j; exact h i j⟩
theorem siegel_mv {p : UUq E} (hp : p ∈ siegel E) {u : UnitaryLift.EvenUnitaryIndex 2 → E} (hu : InStandardPlane u) : InStandardPlane (UnitaryLift.mat p *ᵥ u) := by
  intro i
  have h := (mem_siegel p).1 hp i
  simp [mulVec, dotProduct, Fintype.sum_sum_type, h, hu 0, hu 1]
theorem klingen_col {k : UUq E} (hk : k ∈ klingen E) : unitaryColumn k (Sum.inl 0) = UnitaryLift.mat k (Sum.inl 0) (Sum.inl 0) • Pi.single (Sum.inl 0) 1 := by
  funext i
  by_cases h : i = Sum.inl 0
  · subst h; simp [unitaryColumn]
  · simp [unitaryColumn, h, (hk i h).1]
theorem sk_zero {p k : UUq E} (hp : p ∈ siegel E) (hk : k ∈ klingen E) (i : Fin 2) :
    UnitaryLift.mat (p * k) (Sum.inr i) (Sum.inl 0) = 0 := by
  have := congrFun (unitaryColumn_mul p k (Sum.inl 0)) (Sum.inr i)
  rw [klingen_col hk, mulVec_smul] at this
  show unitaryColumn (p * k) (Sum.inl 0) (Sum.inr i) = 0
  rw [this, Pi.smul_apply, siegel_mv hp (u := Pi.single (Sum.inl 0) 1) (fun j => by simp) i, smul_zero]
theorem out_mk' {G : Type} [Group G] (H : Subgroup G) (g : G) :
    ∃ h ∈ H, Quotient.out (QuotientGroup.mk g : G ⧸ H) = g * h := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H g
  exact ⟨h, h.2, e⟩
theorem mk_out_isotropicPlane (W : IsotropicPlane E) : (QuotientGroup.mk (Quotient.out W) : IsotropicPlane E) = W := QuotientGroup.out_eq' W
theorem mk_out_isotropicLine (ℓ : IsotropicLine E) : (QuotientGroup.mk (Quotient.out ℓ) : IsotropicLine E) = ℓ := QuotientGroup.out_eq' ℓ
theorem smul_L (γ : UUq E) (ℓ : IsotropicLine E) : γ • ℓ = (QuotientGroup.mk (γ * Quotient.out ℓ) : IsotropicLine E) := by
  conv_lhs => rw [← mk_out_isotropicLine ℓ]
  rfl
theorem smul_W (γ : UUq E) (W : IsotropicPlane E) : γ • W = (QuotientGroup.mk (γ * Quotient.out W) : IsotropicPlane E) := by
  conv_lhs => rw [← mk_out_isotropicPlane W]
  rfl
theorem isotropicLineVector_eq_unitaryColumn (ℓ : IsotropicLine E) : isotropicLineVector ℓ = unitaryColumn (Quotient.out ℓ) (Sum.inl 0) := rfl
theorem isotropicLineVector_ne (ℓ : IsotropicLine E) : isotropicLineVector ℓ ≠ 0 := unitaryColumn_ne_zero _ _
theorem isotropicLineVector_mk (g : UUq E) : ∃ c : E, isotropicLineVector (QuotientGroup.mk g : IsotropicLine E) = c • unitaryColumn g (Sum.inl 0) := by
  obtain ⟨k, hk, e⟩ := out_mk' (klingen E) g
  refine ⟨UnitaryLift.mat k (Sum.inl 0) (Sum.inl 0), ?_⟩
  rw [isotropicLineVector_eq_unitaryColumn, e, unitaryColumn_mul, klingen_col hk, mulVec_smul, ← unitaryColumn_eq_mulVec_single]
theorem inc_iff (ℓ : IsotropicLine E) (W : IsotropicPlane E) : lineIncidentPlane ℓ W ↔ InStandardPlane (UnitaryLift.mat (Quotient.out W)⁻¹ *ᵥ isotropicLineVector ℓ) := by
  unfold lineIncidentPlane InStandardPlane
  rw [isotropicLineVector_eq_unitaryColumn, ← unitaryColumn_mul]
  rfl
end IsotropicPlaneSwap
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace IsotropicPlaneSwap
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem fin2 (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
theorem col_prop {a b : UUq E} {c : E} (h : unitaryColumn b (Sum.inl 0) = c • unitaryColumn a (Sum.inl 0)) (i : UnitaryLift.EvenUnitaryIndex 2)
    (hi : i ≠ Sum.inl 0) : UnitaryLift.mat (a⁻¹ * b) i (Sum.inl 0) = 0 := by
  have e : unitaryColumn (a⁻¹ * b) (Sum.inl 0) = c • Pi.single (Sum.inl 0) 1 := by
    rw [unitaryColumn_mul, h, mulVec_smul, unitaryColumn_eq_mulVec_single, mv_inv_self]
  have := congrFun e i
  simpa [unitaryColumn, Pi.single_apply, hi] using this
theorem line_eq {ℓ ℓ' : IsotropicLine E} {c : E} (h : isotropicLineVector ℓ' = c • isotropicLineVector ℓ) : ℓ = ℓ' := by
  have hc : c ≠ 0 := by
    rintro rfl; rw [zero_smul] at h; exact isotropicLineVector_ne ℓ' h
  have h' : isotropicLineVector ℓ = c⁻¹ • isotropicLineVector ℓ' := by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [← mk_out_isotropicLine ℓ, ← mk_out_isotropicLine ℓ', QuotientGroup.eq]
  intro i hi
  refine ⟨col_prop h i hi, ?_⟩
  rw [_root_.mul_inv_rev, inv_inv]
  exact col_prop h' i hi
theorem indep {ℓ ℓ' : IsotropicLine E} (hne : ℓ ≠ ℓ') {s t : E} (h : s • isotropicLineVector ℓ + t • isotropicLineVector ℓ' = 0) : s = 0 ∧ t = 0 := by
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.1 h).resolve_right (isotropicLineVector_ne ℓ), rfl⟩
  · exfalso; apply hne
    refine line_eq (c := -(t⁻¹ * s)) ?_
    have : t • isotropicLineVector ℓ' = -(s • isotropicLineVector ℓ) := eq_neg_of_add_eq_zero_right h
    calc isotropicLineVector ℓ' = t⁻¹ • (t • isotropicLineVector ℓ') := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = _ := by rw [this, smul_neg, smul_smul, neg_smul]
theorem exists_isotropicLineVector_smul_eq (γ : UUq E) (ℓ : IsotropicLine E) : ∃ c : E, isotropicLineVector (γ • ℓ) = c • (UnitaryLift.mat γ *ᵥ isotropicLineVector ℓ) := by
  obtain ⟨c, hc⟩ := isotropicLineVector_mk (γ * Quotient.out ℓ)
  exact ⟨c, by rw [smul_L, hc, unitaryColumn_mul]; rfl⟩
theorem clause1 (γ : UUq E) (ℓ : IsotropicLine E) (W : IsotropicPlane E) (h : lineIncidentPlane ℓ W) : lineIncidentPlane (γ • ℓ) (γ • W) := by
  rw [inc_iff] at h ⊢
  obtain ⟨c, hc⟩ := exists_isotropicLineVector_smul_eq γ ℓ
  obtain ⟨p, hp, e⟩ := out_mk' (siegel E) (γ * Quotient.out W)
  rw [smul_W, e, hc, mulVec_smul, _root_.mul_inv_rev, mv_mul, _root_.mul_inv_rev, mv_mul, mv_inv_self]
  intro i
  rw [Pi.smul_apply, siegel_mv (inv_mem hp) h i, smul_zero]
theorem smul_sub_smul_eq_smul_single {a a' : UnitaryLift.EvenUnitaryIndex 2 → E} (ha : InStandardPlane a) (ha' : InStandardPlane a') :
    a' (Sum.inl 1) • a - a (Sum.inl 1) • a' =
      (a' (Sum.inl 1) * a (Sum.inl 0) - a (Sum.inl 1) * a' (Sum.inl 0)) • Pi.single (Sum.inl 0) 1 ∧
    a' (Sum.inl 0) • a - a (Sum.inl 0) • a' =
      (a (Sum.inl 1) * a' (Sum.inl 0) - a' (Sum.inl 1) * a (Sum.inl 0)) • Pi.single (Sum.inl 1) 1 := by
  constructor <;> funext k <;> rcases k with k | k <;> rcases fin2 k with rfl | rfl <;>
    simp [ha 0, ha 1, ha' 0, ha' 1] <;> ring
theorem clause2 (ℓ ℓ' : IsotropicLine E) (W W' : IsotropicPlane E) (hne : ℓ ≠ ℓ') (h1 : lineIncidentPlane ℓ W) (h2 : lineIncidentPlane ℓ' W)
    (h3 : lineIncidentPlane ℓ W') (h4 : lineIncidentPlane ℓ' W') : W = W' := by
  rw [inc_iff] at h1 h2 h3 h4
  rw [← mk_out_isotropicPlane W, ← mk_out_isotropicPlane W', QuotientGroup.eq, mem_siegel]
  set A := Quotient.out W
  set B := Quotient.out W'
  set a := UnitaryLift.mat B⁻¹ *ᵥ isotropicLineVector ℓ with ha_def
  set a' := UnitaryLift.mat B⁻¹ *ᵥ isotropicLineVector ℓ' with ha'_def
  set D := a' (Sum.inl 1) * a (Sum.inl 0) - a (Sum.inl 1) * a' (Sum.inl 0) with hD
  obtain ⟨l1, l2⟩ := smul_sub_smul_eq_smul_single h3 h4
  have back : ∀ s t : E, s • a - t • a' = 0 → s = 0 ∧ t = 0 := by
    intro s t hst
    have e := congrArg (UnitaryLift.mat B *ᵥ ·) hst
    simp only [mulVec_sub, mulVec_smul, ha_def, ha'_def, mv_self_inv, mulVec_zero] at e
    have := indep hne (s := s) (t := -t) (by rw [neg_smul, ← sub_eq_add_neg]; exact e)
    exact ⟨this.1, neg_eq_zero.1 this.2⟩
  have hDne : D ≠ 0 := by
    intro h0
    rw [← hD, h0, zero_smul] at l1
    have hl2 : a' (Sum.inl 0) • a - a (Sum.inl 0) • a' = 0 := by
      rw [l2]
      have : a (Sum.inl 1) * a' (Sum.inl 0) - a' (Sum.inl 1) * a (Sum.inl 0) = -D := by rw [hD]; ring
      rw [this, h0, neg_zero, zero_smul]
    obtain ⟨_, y1⟩ := back _ _ l1
    obtain ⟨_, y0⟩ := back _ _ hl2
    have a0 : a = 0 := by
      funext k; rcases k with k | k
      · rcases fin2 k with rfl | rfl
        · exact y0
        · exact y1
      · exact h3 k
    apply isotropicLineVector_ne ℓ
    rw [← mv_self_inv B (isotropicLineVector ℓ), ← ha_def, a0, mulVec_zero]
  intro i j
  have hmap : ∀ z, UnitaryLift.mat (A⁻¹ * B) *ᵥ (UnitaryLift.mat B⁻¹ *ᵥ z) = UnitaryLift.mat A⁻¹ *ᵥ z := by
    intro z; rw [mv_mul, mv_self_inv]
  have key : ∀ (s t : E) (col : UnitaryLift.EvenUnitaryIndex 2 → E) (d : E), s • a - t • a' = d • col →
      d * (UnitaryLift.mat (A⁻¹ * B) *ᵥ col) (Sum.inr i) = 0 := by
    intro s t col d e
    have e2 := congrArg (UnitaryLift.mat (A⁻¹ * B) *ᵥ ·) e
    simp only [mulVec_sub, mulVec_smul, ha_def, ha'_def, hmap] at e2
    have z := congrFun e2 (Sum.inr i)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1 i, h2 i, mul_zero, sub_zero] at z
    exact z.symm
  rcases fin2 j with rfl | rfl
  · have := key _ _ _ _ l1
    simp only [mulVec_single_one] at this
    exact (mul_eq_zero.1 this).resolve_left hDne
  · have := key _ _ _ _ l2
    simp only [mulVec_single_one] at this
    have hD' : a (Sum.inl 1) * a' (Sum.inl 0) - a' (Sum.inl 1) * a (Sum.inl 0) ≠ 0 := by
      intro h0; apply hDne; rw [hD]; linear_combination -h0
    exact (mul_eq_zero.1 this).resolve_left hD'
def swapMatrixTwo : Matrix (Fin 2) (Fin 2) E := !![0, 1; 1, 0]
theorem swapMatrixTwo_sq : swapMatrixTwo (E := E) * (swapMatrixTwo (E := E))ᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapMatrixTwo, mul_apply, Fin.sum_univ_two, conjTranspose_apply]
def leviSwapElement : UUq E := UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (fromBlocks swapMatrixTwo 0 0 swapMatrixTwo) (by
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply, fromBlocks_conjTranspose, swapMatrixTwo_sq])
theorem mSw_siegel : leviSwapElement (E := E) ∈ siegel E := by
  rw [mem_siegel]; intro i j
  show fromBlocks swapMatrixTwo 0 0 swapMatrixTwo (Sum.inr i) (Sum.inl j) = (0 : E)
  simp
theorem clause3 (W : IsotropicPlane E) : ∃ ℓ ℓ' : IsotropicLine E, ℓ ≠ ℓ' ∧ lineIncidentPlane ℓ W ∧ lineIncidentPlane ℓ' W := by
  refine ⟨QuotientGroup.mk (Quotient.out W), QuotientGroup.mk (Quotient.out W * leviSwapElement), ?_, ?_, ?_⟩
  · rw [Ne, QuotientGroup.eq, inv_mul_cancel_left]
    intro h
    have h1 := (h (Sum.inl 1) (by simp)).1
    have : fromBlocks (swapMatrixTwo (E := E)) 0 0 swapMatrixTwo (Sum.inl 1) (Sum.inl 0) = 0 := h1
    simp [swapMatrixTwo] at this
  · obtain ⟨k, hk, e⟩ := out_mk' (klingen E) (Quotient.out W)
    intro i
    rw [e, inv_mul_cancel_left]
    simpa using sk_zero (one_mem _) hk i
  · obtain ⟨k, hk, e⟩ := out_mk' (klingen E) (Quotient.out W * leviSwapElement)
    intro i
    rw [e, mul_assoc, inv_mul_cancel_left]
    exact sk_zero mSw_siegel hk i
theorem clause4 (hH : HtU) (hW : WittIsotropicPairUnitary) (g : UUa E) (x : MajorantSpace E) (ℓ ℓ' : IsotropicLine E) (hne : ℓ ≠ ℓ')
    (h1 : htU ℓ g x < 1) (h2 : htU ℓ' g x < 1) :
    ∃ W : IsotropicPlane E, ∀ ℓ'' : IsotropicLine E, htU ℓ'' g x < 1 → lineIncidentPlane ℓ'' W := by
  have horth := (hH E).2.2.2.2.2
  have o : ∀ ℓa ℓb : IsotropicLine E, htU ℓa g x < 1 → htU ℓb g x < 1 → splitHermitianForm₂ (isotropicLineVector ℓa) (isotropicLineVector ℓb) = 0 :=
    fun ℓa ℓb ha hb => horth x g _ _ ha hb
  have li : LinearIndependent E ![isotropicLineVector ℓ, isotropicLineVector ℓ'] := by
    rw [LinearIndependent.pair_iff]
    intro s t h; exact indep hne h
  obtain ⟨γ, c, c', e0, e1, -⟩ := hW E (isotropicLineVector ℓ) (isotropicLineVector ℓ') li (o _ _ h1 h1) (o _ _ h2 h2) (o _ _ h1 h2)
  refine ⟨QuotientGroup.mk γ, fun ℓ'' h3 => ?_⟩
  have e0' : unitaryColumn γ (Sum.inl 0) = c • isotropicLineVector ℓ := e0
  have e1' : unitaryColumn γ (Sum.inl 1) = c' • isotropicLineVector ℓ' + unitaryColumn γ (Sum.inl 0) := e1
  set u := UnitaryLift.mat γ⁻¹ *ᵥ isotropicLineVector ℓ'' with hu
  have hv : isotropicLineVector ℓ'' = UnitaryLift.mat γ *ᵥ u := by rw [hu, mv_self_inv]
  have hr : ∀ j : Fin 2, u (Sum.inr j) = splitHermitianForm₂ (unitaryColumn γ (Sum.inl j)) (isotropicLineVector ℓ'') := by
    intro j; rw [hv, unitaryColumn_eq_mulVec_single, herm_mv, herm_single]
  have hu0 : InStandardPlane u := by
    intro j
    rw [hr]
    rcases fin2 j with rfl | rfl
    · rw [e0', herm_smul_left, o _ _ h1 h3, mul_zero]
    · rw [e1', herm_add_left, herm_smul_left, e0', herm_smul_left, o _ _ h1 h3, o _ _ h2 h3, mul_zero,
        mul_zero, add_zero]
  rw [inc_iff]
  obtain ⟨p, hp, e⟩ := out_mk' (siegel E) γ
  rw [e, _root_.mul_inv_rev, mv_mul]
  exact siegel_mv (inv_mem hp) hu0
theorem clause5 (W : IsotropicPlane E) (ℓ : IsotropicLine E) : lineIncidentPlane ℓ W ↔ ∃ x : Fin 2 → E, x ≠ 0 ∧ ∃ c : E, c ≠ 0 ∧
    (UnitaryLift.mat (Quotient.out W)⁻¹).mulVec (isotropicLineVector ℓ) = c • Sum.elim x (0 : Fin 2 → E) := by
  rw [inc_iff]
  constructor
  · intro h
    set u := UnitaryLift.mat (Quotient.out W)⁻¹ *ᵥ isotropicLineVector ℓ with hu
    refine ⟨fun i => u (Sum.inl i), ?_, 1, one_ne_zero, ?_⟩
    · intro h0
      apply isotropicLineVector_ne ℓ
      have : u = 0 := by
        funext k; rcases k with k | k
        · exact congrFun h0 k
        · exact h k
      rw [← mv_self_inv (Quotient.out W) (isotropicLineVector ℓ), ← hu, this, mulVec_zero]
    · rw [one_smul]; funext k; rcases k with k | k
      · rfl
      · exact h k
  · rintro ⟨x, -, c, -, e⟩ i
    rw [e]; simp
end IsotropicPlaneSwap
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace IsotropicPlaneSwap
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem mk_liftToGL (p : PGq E) : ProjGenLinGroup.mk (liftToGL p) = p :=
  QuotientGroup.out_eq' (s := Subgroup.center (GL (Fin 2) E)) p
theorem tri_key (X Y : GL (Fin 2) E) (hXY : X.val 0 0 * Y.val 1 0 - X.val 1 0 * Y.val 0 0 = 0) :
    (X⁻¹ * Y).val 1 0 = 0 := by
  have eY : Y.val = X.val * (X⁻¹ * Y).val := by
    rw [Units.val_mul, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hdet : X.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit X)).ne_zero
  have : X.val.det * (X⁻¹ * Y).val 1 0 = 0 := by
    rw [Matrix.det_fin_two]
    rw [eY] at hXY
    simp only [mul_apply, Fin.sum_univ_two] at hXY
    linear_combination hXY
  exact (mul_eq_zero.1 this).resolve_left hdet
theorem projectiveLine_eq_of_wedge_eq_zero {ℓ ℓ' : ProjectiveLinePGL E} (h : projectiveLineVector ℓ 0 * projectiveLineVector ℓ' 1 - projectiveLineVector ℓ 1 * projectiveLineVector ℓ' 0 = 0) : ℓ = ℓ' := by
  set A := liftToGL (Quotient.out ℓ) with hA
  set B := liftToGL (Quotient.out ℓ') with hB
  have h' : A.val 0 0 * B.val 1 0 - A.val 1 0 * B.val 0 0 = 0 := h
  rw [← QuotientGroup.out_eq' ℓ, ← QuotientGroup.out_eq' ℓ', QuotientGroup.eq]
  refine Subgroup.mem_map.2 ⟨A⁻¹ * B, ⟨tri_key A B h', ?_⟩, ?_⟩
  · rw [_root_.mul_inv_rev, inv_inv]
    exact tri_key B A (by linear_combination -h')
  · rw [map_mul, map_inv, hA, hB, mk_liftToGL, mk_liftToGL]
theorem clause6 (hP : HtP) (ℓ ℓ' : ProjectiveLinePGL E) (hne : ℓ ≠ ℓ') (g : PGa E) (x : HyperbolicThreeSpaces E) (h1 : htP ℓ g x < 1) :
    1 ≤ htP ℓ' g x := by
  by_contra h2
  exact hne (projectiveLine_eq_of_wedge_eq_zero ((hP E).2.2.2.2.2.2 x (liftToGL g) _ _ h1 (not_le.1 h2)))
end IsotropicPlaneSwap
end ArithmeticGroupCohomology
end
end
section
set_option linter.unusedSectionVars false
namespace ArithmeticGroupCohomology
open IsotropicPlaneSwap in
theorem linePlaneIncidenceUnitary_of (hH : HtU) (hW : WittIsotropicPairUnitary) (hP : HtP) : LinePlaneIncidenceUnitary := by
  intro E _ _ _
  exact ⟨clause1, clause2, clause3, clause4 hH hW, clause5,
    fun ℓ ℓ' hne g x h1 => clause6 hP ℓ ℓ' hne g x h1⟩
end ArithmeticGroupCohomology
end
section
open NumberField Matrix
noncomputable section
namespace ModularityOverCMFields.SymmetricSpaceActionContinuity
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem contValU (γ : ArithmeticGroupCohomology.UUq E) : Continuous fun Q : ArithmeticGroupCohomology.MajorantSpace E => (γ • Q) := by
  refine Continuous.subtype_mk (continuous_pi fun w => ?_) _
  show Continuous fun Q : ArithmeticGroupCohomology.MajorantSpace E => ArithmeticGroupCohomology.majorantAction (ArithmeticGroupCohomology.atC w γ.1) (Q.1 w)
  have h : Continuous fun Q : ArithmeticGroupCohomology.MajorantSpace E => Q.1 w :=
    (continuous_apply w).comp continuous_subtype_val
  unfold ArithmeticGroupCohomology.majorantAction
  exact (continuous_const.matrix_mul h).matrix_mul continuous_const
theorem contValGL (γ : GL (Fin 2) E) : Continuous fun Q : ArithmeticGroupCohomology.HyperbolicThreeSpaces E => (ArithmeticGroupCohomology.actInstGL.toSMul.smul γ Q) := by
  refine Continuous.subtype_mk (continuous_pi fun w => ?_) _
  show Continuous fun Q : ArithmeticGroupCohomology.HyperbolicThreeSpaces E => ArithmeticGroupCohomology.normalizedHermitianFormAction (ArithmeticGroupCohomology.atC w γ) (Q.1 w)
  have h : Continuous fun Q : ArithmeticGroupCohomology.HyperbolicThreeSpaces E => Q.1 w :=
    (continuous_apply w).comp continuous_subtype_val
  unfold ArithmeticGroupCohomology.normalizedHermitianFormAction
  have h2 : Continuous fun Q : ArithmeticGroupCohomology.HyperbolicThreeSpaces E =>
      ((ArithmeticGroupCohomology.atC w γ)⁻¹).valᴴ * Q.1 w * ((ArithmeticGroupCohomology.atC w γ)⁻¹).val :=
    (continuous_const.matrix_mul h).matrix_mul continuous_const
  exact h2.const_smul (((‖(ArithmeticGroupCohomology.atC w γ).val.det‖ : ℝ) : ℂ))
end ModularityOverCMFields.SymmetricSpaceActionContinuity
namespace ArithmeticGroupCohomology
theorem continuousActionUnitary₂ : ArithmeticGroupCohomology.ContinuousActionUnitary := fun _ _ _ _ => ⟨fun γ => ModularityOverCMFields.SymmetricSpaceActionContinuity.contValU γ⟩
theorem continuousActionPGL₂ : ArithmeticGroupCohomology.ContinuousActionPGL := fun E _ _ _ => ⟨fun γ => by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  exact ModularityOverCMFields.SymmetricSpaceActionContinuity.contValGL g⟩
end ArithmeticGroupCohomology
end
end
