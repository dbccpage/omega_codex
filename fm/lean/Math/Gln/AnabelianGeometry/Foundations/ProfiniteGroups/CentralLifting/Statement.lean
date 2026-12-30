import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.Filtration

namespace PadicSections
namespace G

structure QuotientLiftingProblem (E E' ι : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] where
  de : E
  c : ι → E
  de' : E'
  c' : ι → E'
  al : E ⧸ LfJ de ≃ₜ* E' ⧸ LfJ de'
  σ : ι ≃ ι
  w : ι → E' ⧸ LfJ de'
  hcusp : ∀ i, al '' LfZ (QuotientGroup.mk (c i) : E ⧸ LfJ de) =
    (fun y => w i * y * (w i)⁻¹) '' LfZ (QuotientGroup.mk (c' (σ i)) : E' ⧸ LfJ de')

end G
end PadicSections

namespace PadicSections
namespace G

section
variable {E E' ι : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

def IsLiftAtLevel (P : QuotientLiftingProblem E E' ι) (k : ℕ) (f : E →* E' ⧸ ClosedLowerCentralSeries P.de' k) : Prop :=
  Continuous f ∧ (∀ x, LowerCentralReduction P.de' k (f x) = P.al (QuotientGroup.mk x)) ∧
  ∀ i, ∃ y : E', (QuotientGroup.mk y : E' ⧸ LfJ P.de') = P.w i ∧
    f (P.c i) ∈ (QuotientGroup.mk' (ClosedLowerCentralSeries P.de' k)) ''
      ((fun z => y * z * y⁻¹) '' LfZ (P.c' (P.σ i)))

def SendsGeneratorToUnitPower (P : QuotientLiftingProblem E E' ι) (f : E →* E' ⧸ ClosedLowerCentralSeries P.de' 1) : Prop :=
  f P.de ∈ closure ((QuotientGroup.mk' (ClosedLowerCentralSeries P.de' 1)) '' (Subgroup.zpowers P.de' : Set E')) ∧
  (QuotientGroup.mk P.de' : E' ⧸ ClosedLowerCentralSeries P.de' 1) ∈ LfZ (f P.de)

def IsFullLift (P : QuotientLiftingProblem E E' ι) (F : E →* E') : Prop :=
  Continuous F ∧ (∀ x, (QuotientGroup.mk (F x) : E' ⧸ LfJ P.de') = P.al (QuotientGroup.mk x)) ∧
  (∀ i, ∃ y : E', (QuotientGroup.mk y : E' ⧸ LfJ P.de') = P.w i ∧
    F (P.c i) ∈ (fun z => y * z * y⁻¹) '' LfZ (P.c' (P.σ i))) ∧
  SendsGeneratorToUnitPower P ((QuotientGroup.mk' (ClosedLowerCentralSeries P.de' 1)).comp F)

def ExistsIsomorphicLift (P : QuotientLiftingProblem E E' ι) : Prop :=
  ∃ G : E ≃ₜ* E', IsFullLift P G.toMulEquiv.toMonoidHom

def ExistsFirstLevelLift (P : QuotientLiftingProblem E E' ι) : Prop := ∃ f, IsLiftAtLevel P 1 f ∧ SendsGeneratorToUnitPower P f

def LiftsExtendToNextLevel (P : QuotientLiftingProblem E E' ι) : Prop :=
  ∀ k, 1 ≤ k → ∀ f, IsLiftAtLevel P k f → ∃ f', IsLiftAtLevel P (k + 1) f' ∧ ∀ x, LowerCentralReductionSucc P.de' k (f' x) = f x

def LimitOfCompatibleLifts (P : QuotientLiftingProblem E E' ι) : Prop :=
  ∀ s : ∀ n : ℕ, E →* E' ⧸ ClosedLowerCentralSeries P.de' (n + 1), (∀ n, IsLiftAtLevel P (n + 1) (s n)) →
    (∀ n x, LowerCentralReductionSucc P.de' (n + 1) (s (n + 1) x) = s n x) → SendsGeneratorToUnitPower P (s 0) →
    ∃ F : E →* E', IsFullLift P F ∧ ∀ n x, QuotientGroup.mk (F x) = s n x

def FullLiftIsBijective (P : QuotientLiftingProblem E E' ι) : Prop :=
  ∀ F : E →* E', IsFullLift P F → ∃ G : E ≃ₜ* E', ∀ x, G x = F x

structure LiftingHypotheses (P : QuotientLiftingProblem E E' ι) : Prop where
  step1 : ExistsFirstLevelLift P
  step : LiftsExtendToNextLevel P
  lim : LimitOfCompatibleLifts P
  bij : FullLiftIsBijective P

noncomputable def SuccessiveLifts (P : QuotientLiftingProblem E E' ι) (L : LiftingHypotheses P) :
    ∀ n : ℕ, {f : E →* E' ⧸ ClosedLowerCentralSeries P.de' (n + 1) // IsLiftAtLevel P (n + 1) f}
  | 0 => ⟨Classical.choose L.step1, (Classical.choose_spec L.step1).1⟩
  | n + 1 => ⟨Classical.choose (L.step (n + 1) (Nat.succ_pos n) (SuccessiveLifts P L n).1 (SuccessiveLifts P L n).2),
      (Classical.choose_spec
        (L.step (n + 1) (Nat.succ_pos n) (SuccessiveLifts P L n).1 (SuccessiveLifts P L n).2)).1⟩

theorem existsIsomorphicLift_of_liftingHypotheses (P : QuotientLiftingProblem E E' ι) (L : LiftingHypotheses P) : ExistsIsomorphicLift P := by
  obtain ⟨F, hF, -⟩ := L.lim (fun n => (SuccessiveLifts P L n).1) (fun n => (SuccessiveLifts P L n).2)
    (fun n x => (Classical.choose_spec
      (L.step (n + 1) (Nat.succ_pos n) (SuccessiveLifts P L n).1 (SuccessiveLifts P L n).2)).2 x)
    (Classical.choose_spec L.step1).2
  obtain ⟨G, hG⟩ := L.bij F hF
  refine ⟨G, ?_⟩
  have h : G.toMulEquiv.toMonoidHom = F := MonoidHom.ext hG
  rw [h]
  exact hF

end

end G
end PadicSections
