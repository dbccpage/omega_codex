import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CyclicCoverFiniteness.MatchedSubsequence

namespace PadicSections.G
open B HR MultiplicityOne₂ Fin1 FinH FrattiniFrame

def CyclicCoverSecondStepGroupForm : Prop :=
  ∀ (l g₀ n : ℕ) [Fact l.Prime], 2 ≤ g₀ → ∀ (G E : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* G) (c : Fin n → π.ker) (C : Cv l) lab Q al ph e, IsGenus C.k C.L (g₀ : ℤ) → FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e →
  ∀ (ga : π.ker ≃ₜ* π.ker) io jt, IsCyclicCoverOfGenusZero C lab io → TowerMapLiesOver C io jt → (∀ s s', twIsConj jt s s' → al s' = ga (al s)) →
  ∀ r, (l - 1) * (r - 2) = 2 * g₀ → n < r →
    (∃ (f : π.ker) (ta : π.ker ≃ₜ* π.ker), (∀ x, ta x = f * ga x * f⁻¹) ∧ IsFixedPointFreeOrderDividingAut l r ta) ∧
    ∀ (f : π.ker) (ta : π.ker ≃ₜ* π.ker), (∀ x, ta x = f * ga x * f⁻¹) → (∀ x, (⇑ta)^[l] x = x) →
      (∀ x, ta (MulAut.conjNormal e x) = MulAut.conjNormal e (ta x)) → ∃ y, y ∉ Set.range lab ∧
        IsCyclicCoverOfGenusZero C (Fin.snoc lab y : Fin (n + 1) → _) io ∧ ∃ V, CurveTraceFormula.lies V y ∧ CurveTraceFormula.keeps ph 1 V
def CyclicCoverThirdStepGroupForm : Prop :=
  ∀ (l g₀ n : ℕ) [Fact l.Prime], 2 ≤ g₀ → ∀ (G E : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* G) (c : Fin n → π.ker) (C : Cv l) lab Q al ph e, IsGenus C.k C.L (g₀ : ℤ) → FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e →
  ∀ (ga : π.ker ≃ₜ* π.ker) io jt, IsCyclicCoverOfGenusZero C lab io → TowerMapLiesOver C io jt → (∀ s s', twIsConj jt s s' → al s' = ga (al s)) →
  (l - 1) * (n - 2) = 2 * g₀ → (∃ f, ∀ x, (⇑ga)^[l] x = f * x * f⁻¹) ∧ (¬ ∃ f, ∀ x, ga x = f * x * f⁻¹) ∧
  ∀ (W : Subgroup G) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E'] (π' : E' →* G)
    (j : π.ker →* π'.ker) (t : π'.ker), IsLiftAdjoinedExtension l π W ga π' j t →
    (∀ z, (∀ x y, j y = z * j x * z⁻¹ → x⁻¹ * y ∈ frattiniSeries₂ π.ker l 3) → z ∈ j.range) ∧
    (∃ c' : Fin n → π'.ker, ∀ i, (GenusZeroNumberField.KernelMarkedClosure π.ker c i).map j = GenusZeroNumberField.KernelMarkedClosure π'.ker c' i ⊓ j.range ∧ c' i ∉ j.range ∧
      Subgroup.normalizer (((GenusZeroNumberField.KernelMarkedClosure π.ker c i).map j : Subgroup π'.ker) : Set π'.ker) = GenusZeroNumberField.KernelMarkedClosure π'.ker c' i) ∧
    ∀ c' : Fin n → π'.ker,
      (∀ i, Subgroup.normalizer (((GenusZeroNumberField.KernelMarkedClosure π.ker c i).map j : Subgroup π'.ker) : Set π'.ker) = GenusZeroNumberField.KernelMarkedClosure π'.ker c' i) →
      ActsInnerModFrattini l 3 π (π e) → ∀ e' : E', (∀ x, j (MulAut.conjNormal e x) = MulAut.conjNormal e' (j x)) → ∃ b, F0 l π' c' C.k b Q e'
def CurveGroupInLineGroup : Prop :=
  ∀ (l n : ℕ) [Fact l.Prime] (C : Cv l) (lab : Fin n → HPlace C.k C.L), Function.Injective lab → twHypS (Set.range lab) → 3 ≤ n → ∀ io, IsCyclicCoverOfGenusZero C lab io →
    (∀ V : HPlace C.k C.L, (∀ x, io x ∈ V.1 ↔ x ∈ V.1) → V ∈ Set.range lab) → ∀ jt : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab), TowerMapLiesOver C io jt →
    ∃ (b : Fin n → Option C.k) (j : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) →* MarkedLineGaloisGroup l b) (τ : MarkedLineGaloisGroup l b), PtNorm b ∧ Continuous j ∧ Function.Injective j ∧
      j.range.index = l ∧ (∀ s s', twIsConj jt s s' → j s' = τ * j s * τ⁻¹) ∧ (∀ z, ∃ (s : _) (a : ℕ), z = j s * τ ^ a) ∧
      (∀ z, (∀ s, z * j s = j s * z) → z = 1) ∧
      (∀ i W, CurveTraceFormula.lies W (lab i) → ∃ W₀ : towerPlace C.k (RatFunc C.k) (AlgebraicClosure (RatFunc C.k)) l (ptS b),
        twOverSet C.k (RatFunc C.k) {V | OverPt (b i) V} _ W₀.1 ∧ (twStab W).map j = twStab W₀ ⊓ j.range ∧
        ¬ twStab W₀ ≤ j.range ∧ Subgroup.normalizer (((twStab W).map j : Subgroup (MarkedLineGaloisGroup l b)) : Set (MarkedLineGaloisGroup l b)) = twStab W₀ ∧
        ∃ z, twStab W₀ = (Subgroup.zpowers z).topologicalClosure) ∧
      ∀ Q (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)), twFrob Q ph → (∀ i, CurveTraceFormula.phFix ph (lab i)) →
        (∀ y y' : C.L, ph (algebraMap _ _ y) = algebraMap _ _ y' → ph (algebraMap _ _ (io y)) = algebraMap _ _ (io y')) →
        (∀ i, (b i).map (fun a => a ^ Q) = b i) ∧ ∃ ph₀ : MarkedLineTower l b ≃+* MarkedLineTower l b, FixesLineCoordinate l b ph₀ ∧ ActsAsPowOnConstants l b Q ph₀ ∧
          ∀ s s', twIsConj ph s s' → twIsConj ph₀ (j s) (j s')
def SecondStepGroupFormReduction : Prop := FrattiniRigidityAnyCusps → CurveMapFixedPlaces → CyclicCoverSecondStepGroupForm
def CurveGroupInLineGroupReduction : Prop := TowerIsTowerOfLine → CurveGroupInLineGroup
def ThirdStepGroupFormReduction : Prop := FrattiniRigidityAnyCusps → CurveMapFixedPlaces → CurveGroupInLineGroup → CyclicCoverThirdStepGroupForm

def SecondStepOfGroupForm : Prop := FrobeniusDenseOpenSubgroup → LevelBasicProperties → CentraliserIsSection → CyclicCoverSecondStepGroupForm → CyclicCoverSecondStep
def ThirdStepOfGroupForm : Prop := FrobeniusDenseOpenSubgroup → LevelBasicProperties → LiftAdjoinedExtensionStatement → CyclicCoverThirdStepGroupForm → CyclicCoverThirdStep

end PadicSections.G
