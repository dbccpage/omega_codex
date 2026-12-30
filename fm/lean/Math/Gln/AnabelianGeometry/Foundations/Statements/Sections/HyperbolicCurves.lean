import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaTower.UniquenessAndLifts

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace SecGH

open B HR

section Words

def IsNoncuspidalTowerPlace {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) {n : ℕ}
    (S : Fin n → HPlace k L) (W : towerPlace k L A l (Set.range S)) : Prop :=
  ¬ twOverSet k L (Set.range S) _ W.1

def FixesTowerPlace {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S) (W : towerPlace k L A l S) : Prop :=
  ∀ x, ph x ∈ W.1 ↔ x ∈ W.1

def KeepsCuspInertia {k₁ L₁ A₁ k₂ L₂ A₂ : Type} [Field k₁] [Field L₁] [Algebra k₁ L₁] [Field A₁] [Algebra L₁ A₁]
    [Field k₂] [Field L₂] [Algebra k₂ L₂] [Field A₂] [Algebra L₂ A₂] (l : ℕ) {n : ℕ}
    (S₁ : Fin n → HPlace k₁ L₁) (S₂ : Fin n → HPlace k₂ L₂)
    (al : towerGaloisGroup₂ k₁ L₁ A₁ l (Set.range S₁) ≃ₜ* towerGaloisGroup₂ k₂ L₂ A₂ l (Set.range S₂)) : Prop :=
  ∀ i, ∃ W₁ : towerPlace k₁ L₁ A₁ l (Set.range S₁), twOverSet k₁ L₁ {S₁ i} _ W₁.1 ∧
    ∃ W₂ : towerPlace k₂ L₂ A₂ l (Set.range S₂), twOverSet k₂ L₂ {S₂ i} _ W₂.1 ∧
      (twStab W₁).map al.toMulEquiv.toMonoidHom = twStab W₂

variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
  (l : ℕ) {n : ℕ} (S : Fin n → HPlace (HE.Cl K) L)

def SecAct (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))) : Prop :=
  (∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x)) ∧
  (∀ g₁ (y : L), s g₁ (algebraMap L _ y) = algebraMap L _ (mA g₁ y)) ∧
  (∀ x, IsOpen {g₁ : HE.GK K | s g₁ x = x})

def SecUnr (S₀ : Set (ValuationSubring K))
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))) : Prop :=
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ → ∀ g₁, HE.InertAt g₁ u →
    ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) x, s g₁ (σ x) = σ (s g₁ x)

def FrobeniusPointCondition (p g : ℕ) (PL : Set (ValuationSubring (HE.Cl K)))
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))) : Prop :=
  ∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ g₀ : HE.GK K, HE.Fr p g₀ u d ∧
    ∃ (L' A' : Type) (_ : Field L') (_ : Field A') (_ : Algebra (kF (K := K) p) L') (_ : Algebra L' A')
      (S' : Fin n → HPlace (kF (K := K) p) L'), IsHyperbolicCurveData (kF (K := K) p) L' A' g S' ∧
    ∃ al : towerGaloisGroup₂ (kF (K := K) p) L' A' l (Set.range S') ≃ₜ* towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S),
      KeepsCuspInertia l S' S al ∧
    ∃ ph : twT (kF (K := K) p) L' A' l (Set.range S') ≃+* twT (kF (K := K) p) L' A' l (Set.range S'),
      twFrob (p ^ d) ph ∧ KeepsS l S' ph ∧
      (∀ σ σ', twIsConj ph σ σ' → ∀ x, (al σ') (s g₀ x) = s g₀ ((al σ) x)) ∧
      ∃ W' : towerPlace (kF (K := K) p) L' A' l (Set.range S'), IsNoncuspidalTowerPlace l S' W' ∧ FixesTowerPlace ph W'

def SecGHyps (p g : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)))
    (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K))) : Prop :=
  p.Prime ∧ l.Prime ∧ p ≠ l ∧ B.IsFunField ka K ∧ IsHyperbolicCurveData (HE.Cl K) L A g S ∧ ¬ CurveSolutionUniqueness.HasModel p L S ∧
  CurveWithGaloisAction.IsCompatibleGaloisAction S mA ∧ SecAct l S mA s ∧ S₀.Finite ∧ SecUnr l S S₀ s ∧ (∀ u ∈ PL, HE.below u ∉ S₀) ∧
  IsDensePlaceSet p PL ∧ FrobeniusPointCondition l S p g PL s

end Words

def NonisotrivialSectionTheorem : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L),
    IsHyperbolicCurveData (HE.Cl K) L A g S → ¬ CurveSolutionUniqueness.HasModel p L S →
  ∀ mA : HE.GK K → L ≃+* L, CurveWithGaloisAction.IsCompatibleGaloisAction S mA →
  ∀ s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
    SecAct l S mA s →
  ∀ S₀ : Set (ValuationSubring K), S₀.Finite → SecUnr l S S₀ s →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S₀) → IsDensePlaceSet p PL → FrobeniusPointCondition l S p g PL s →
  ∃! W : towerPlace (HE.Cl K) L A l (Set.range S), IsNoncuspidalTowerPlace l S W ∧ ∀ g₁, FixesTowerPlace (s g₁) W


section PtHW

variable {K : Type} [Field K]

def IsActionOnSubgroup {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (l : ℕ) {n : ℕ}
    (H : Subgroup (HE.GK K)) (S : Fin n → HPlace (HE.Cl K) L) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))) : Prop :=
  (∀ g₁ ∈ H, ∀ g₂ ∈ H, ∀ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧
  (∀ g₁ ∈ H, ∀ x : HE.Cl K, mA g₁ (algebraMap _ L x) = algebraMap _ L (g₁ x)) ∧
  (∀ x : L, IsOpen {g₁ : HE.GK K | g₁ ∈ H ∧ mA g₁ x = x}) ∧
  (∀ g₁ ∈ H, ∀ i, (S i).1.comap (mA g₁).symm.toRingHom = (S i).1) ∧
  (∀ g₁ ∈ H, ∀ y : L, s g₁ (algebraMap L _ y) = algebraMap L _ (mA g₁ y))

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def FrobeniusFixedPlaceData (k : Type) [Field k] (F : Subgroup E) (n g l Q : ℕ) (c : Fin n → F) (e : E) : Prop :=
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra k L) (_ : Algebra L A)
    (S : Fin n → HPlace k L), IsHyperbolicCurveData k L A g S ∧
  ∃ al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F, IsInertiaMarking F c l S al ∧
  ∃ ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S),
    twFrob Q ph ∧ KeepsS l S ph ∧ MarkingIntertwinesConj F l S ph al e ∧
    ∃ W : towerPlace k L A l (Set.range S), IsNoncuspidalTowerPlace l S W ∧ FixesTowerPlace ph W

def UnrSec (π : E →* HE.GK K) (S₀ : Set (ValuationSubring K)) (sec : HE.GK K →* E) : Prop :=
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ → ∀ g₁, HE.InertAt g₁ u →
    ∀ f ∈ π.ker, sec g₁ * f = f * sec g₁

def PtHyp (p l n g : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K] (π : E →* HE.GK K)
    (c : Fin n → π.ker) (sec : HE.GK K →* E) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) : Prop :=
  p.Prime ∧ l.Prime ∧ p ≠ l ∧ B.IsFunField ka K ∧ Continuous π ∧ Continuous sec ∧
  (∀ g₁, π (sec g₁) = g₁) ∧ S₀.Finite ∧ UnrSec π S₀ sec ∧ (∀ u ∈ PL, HE.below u ∉ S₀) ∧ IsDensePlaceSet p PL ∧
  ∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ g₀ : HE.GK K, HE.Fr p g₀ u d ∧
    FrobeniusFixedPlaceData (kF (K := K) p) π.ker n g l (p ^ d) c (sec g₀)

def SectionPointConclusion (l n g : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (sec : HE.GK K →* E) : Prop :=
  ∃ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) ∧ H.Normal ∧
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A)
    (S : Fin n → HPlace (HE.Cl K) L), IsHyperbolicCurveData (HE.Cl K) L A g S ∧
  ∃ al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker, IsInertiaMarking π.ker c l S al ∧
  ∃ (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))),
    IsActionOnSubgroup l H S mA s ∧ (∀ h ∈ H, MarkingIntertwinesConj π.ker l S (s h) al (sec h)) ∧
    ∃ W : towerPlace (HE.Cl K) L A l (Set.range S), IsNoncuspidalTowerPlace l S W ∧ ∀ h ∈ H, FixesTowerPlace (s h) W

end PtHW

def SectionPointTheorem : Prop :=
  ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (sec : HE.GK K →* E)
    (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K))),
    PtHyp p l n g ka π c sec S₀ PL → SectionPointConclusion l n g π c sec

def SecAHyps (p l n g : ℕ) {K : Type} [Field K] (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker)
    (sec : HE.GK K →* E) (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))) : Prop :=
  PtHyp p l n g ka π c sec S₀ PL ∧ IsHyperbolicCurveData (HE.Cl K) L A g S ∧ IsInertiaMarking π.ker c l S al ∧ IsActionOnSubgroup l ⊤ S mA s ∧
  (∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x)) ∧ (∀ g₁, MarkingIntertwinesConj π.ker l S (s g₁) al (sec g₁)) ∧
  ¬ CurveSolutionUniqueness.HasModel p L S

def SectionUniqueFixedPlace : Prop :=
  ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (sec : HE.GK K →* E)
    (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))),
    SecAHyps p l n g ka π c sec S₀ PL S al mA s →
  ∃! W : towerPlace (HE.Cl K) L A l (Set.range S), IsNoncuspidalTowerPlace l S W ∧ ∀ g₁, FixesTowerPlace (s g₁) W


def ExistsOpenSubgroupFixedPlace : Prop :=
  ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (sec : HE.GK K →* E)
    (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))),
    SecAHyps p l n g ka π c sec S₀ PL S al mA s →
  ∃ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) ∧ H.Normal ∧
    ∃ W : towerPlace (HE.Cl K) L A l (Set.range S), IsNoncuspidalTowerPlace l S W ∧ ∀ h ∈ H, FixesTowerPlace (s h) W

def OpenSubgroupFixedPlaceUnique : Prop :=
  ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (sec : HE.GK K →* E)
    (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))),
    SecAHyps p l n g ka π c sec S₀ PL S al mA s →
  ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → H.Normal →
  ∀ W W' : towerPlace (HE.Cl K) L A l (Set.range S), IsNoncuspidalTowerPlace l S W → (∀ h ∈ H, FixesTowerPlace (s h) W) →
    IsNoncuspidalTowerPlace l S W' → (∀ h ∈ H, FixesTowerPlace (s h) W') → W = W'

def TowerAutKeepsNoncuspidalPlaces : Prop :=
  ∀ (K : Type) [Field K] (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (l n : ℕ)
    (S : Fin n → HPlace (HE.Cl K) L) (m : L ≃+* L)
    (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
    (∀ x : HE.Cl K, ∃ x' : HE.Cl K, m (algebraMap _ L x') = algebraMap _ L x) →
    (∀ i, (S i).1.comap m.symm.toRingHom = (S i).1) →
    (∀ y : L, gh (algebraMap L _ y) = algebraMap L _ (m y)) →
    ∀ W : towerPlace (HE.Cl K) L A l (Set.range S), IsNoncuspidalTowerPlace l S W →
      ∃ W' : towerPlace (HE.Cl K) L A l (Set.range S), IsNoncuspidalTowerPlace l S W' ∧ ∀ x, x ∈ W'.1 ↔ gh.symm x ∈ W.1

theorem action_one_apply_of_mul₂ {T : Type} [Ring T] {G : Type} [Group G] (s : G → (T ≃+* T))
    (hm : ∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x)) (x : T) : s 1 x = x := by
  have h := hm 1 1 ((s 1).symm x)
  simp only [mul_one, RingEquiv.apply_symm_apply] at h
  exact h.symm

theorem action_symm_apply_of_mul {T : Type} [Ring T] {G : Type} [Group G] (s : G → (T ≃+* T))
    (hm : ∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x)) (g : G) (x : T) : (s g).symm x = s g⁻¹ x := by
  apply (s g).injective
  rw [RingEquiv.apply_symm_apply, ← hm, mul_inv_cancel, action_one_apply_of_mul₂ s hm]

theorem sectionUniqueFixedPlace_of_openSubgroup (hE : ExistsOpenSubgroupFixedPlace) (hU : OpenSubgroupFixedPlaceUnique) (hK : TowerAutKeepsNoncuspidalPlaces) : SectionUniqueFixedPlace := by
  intro p l n g ka K _ _ _ _ _ E _ _ _ _ _ _ π c sec S₀ PL L A _ _ _ _ S al mA s hy
  obtain ⟨H, hHo, hHn, W, hW, hWf⟩ := hE p l n g ka K E π c sec S₀ PL L A S al mA s hy
  have hact := hy.2.2.2.1
  have hm := hy.2.2.2.2.1
  have hall : ∀ g₁, FixesTowerPlace (s g₁) W := by
    intro g₁
    obtain ⟨W', hW'off, hW'⟩ := hK K L A l n S (mA g₁⁻¹) (s g₁⁻¹)
      (fun x => ⟨g₁ x, by rw [hact.2.1 _ (Subgroup.mem_top _) (g₁ x), ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl⟩) (hact.2.2.2.1 _ (Subgroup.mem_top _))
      (hact.2.2.2.2 _ (Subgroup.mem_top _)) W hW
    have hfx : ∀ h ∈ H, FixesTowerPlace (s h) W' := by
      intro h hh x
      rw [hW', hW', action_symm_apply_of_mul s hm, action_symm_apply_of_mul s hm, inv_inv]
      have hc' : g₁ * h * g₁⁻¹ ∈ H := hHn.conj_mem h hh g₁
      rw [← hm g₁ h, show g₁ * h = (g₁ * h * g₁⁻¹) * g₁ by group, hm]
      exact hWf _ hc' _
    have hEq : W' = W := hU p l n g ka K E π c sec S₀ PL L A S al mA s hy H hHo hHn W' W hW'off hfx hW hWf
    intro x
    have := hW' x
    rw [hEq, action_symm_apply_of_mul s hm, inv_inv] at this
    exact this.symm
  refine ⟨W, ⟨hW, hall⟩, fun W₂ hW₂ => ?_⟩
  exact hU p l n g ka K E π c sec S₀ PL L A S al mA s hy H hHo hHn W₂ W hW₂.1 (fun h _ => hW₂.2 h) hW (fun h _ => hall h)


def MarkedCurvesIsoOverOpenSubgroup : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F)
    (H : Subgroup (HE.GK K)), IsOpen (H : Set (HE.GK K)) →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))),
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HE.Cl K) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HE.Cl K) L') (al' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S') ≃ₜ* F)
    (mA' : HE.GK K → L' ≃+* L')
    (s' : HE.GK K → (twT (HE.Cl K) L' A' l (Set.range S') ≃+* twT (HE.Cl K) L' A' l (Set.range S'))),
  IsHyperbolicCurveData (HE.Cl K) L A g S → IsInertiaMarking F c l S al → IsHyperbolicCurveData (HE.Cl K) L' A' g S' → IsInertiaMarking F c l S' al' →
  IsActionOnSubgroup l H S mA s → IsActionOnSubgroup l H S' mA' s' →
  (∀ h ∈ H, ∃ e : E, MarkingIntertwinesConj F l S (s h) al e ∧ MarkingIntertwinesConj F l S' (s' h) al' e) → ¬ CurveSolutionUniqueness.HasModel p L S →
  ∃ (e : ℕ) (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L' A' l (Set.range S'))
    (thL : L ≃+* L'),
    ((∀ x : HE.Cl K, thL (algebraMap _ L x) = algebraMap _ L' (x ^ (p ^ e))) ∨
      (∀ x : HE.Cl K, thL (algebraMap _ L (x ^ (p ^ e))) = algebraMap _ L' x)) ∧
    (∀ y : L, th (algebraMap L _ y) = algebraMap L' _ (thL y)) ∧
    (∀ i, (S' i).1 = (S i).1.comap thL.symm.toRingHom) ∧
    ∃ f : F, ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (σ' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S')),
      (∀ x, σ' x = th (σ (th.symm x))) → ((al' σ' : F) : E) = f * (al σ : E) * f⁻¹

def SectionGivesMarkedDatum : Prop :=
  ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)))
    (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K))),
    SecGHyps l S p g ka mA s S₀ PL →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* HE.GK K) (c : Fin n → π.ker)
      (sec : HE.GK K →* E) (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker),
      SecAHyps p l n g ka π c sec S₀ PL S al mA s

theorem nonisotrivialSectionTheorem_of_uniqueFixedPlace (hA : SectionUniqueFixedPlace) (hE : SectionGivesMarkedDatum) : NonisotrivialSectionTheorem := by
  intro p l n g hp hl hpl ka K _ _ _ _ _ hK L A _ _ _ _ S hC hM mA hAct s hs S₀ hS₀ hU PL hPL hD hPt
  have hy : SecGHyps l S p g ka mA s S₀ PL :=
    ⟨hp, hl, hpl, hK, hC, hM, hAct, hs, hS₀, hU, hPL, hD, hPt⟩
  obtain ⟨E, _, _, _, _, _, _, π, c, sec, al, hA'⟩ := hE p l n g ka K L A S mA s S₀ PL hy
  exact hA p l n g ka K E π c sec S₀ PL L A S al mA s hA'

end SecGH
end G
end PadicSections
