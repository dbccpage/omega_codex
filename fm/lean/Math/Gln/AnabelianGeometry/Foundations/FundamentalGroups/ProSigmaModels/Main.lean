import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.TowerStabiliser
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaTower.FrobeniusModInertia
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.OpenImage

noncomputable section

namespace PadicSections
namespace G
namespace ModelTowerLiftInputs

open B HR TowerLiftExistence ModelTowerLift ModelTowerLiftSubgroup

def ModelGaloisActionLifts : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (F Ga0 : Subgroup E) (c : Fin n → F) (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L),
    CuspPermutationHypotheses p l n g π F Ga0 c S₀ PL S al mA →
  ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (HR.kF (K := K) p) L₁) (jL : L₁ →+* L)
    (S₁ : Fin n → HPlace (HR.kF (K := K) p) L₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (HR.kF (K := K) p) (HR.kF (K := K) p).subtype L₁ jL S₁ →
  ∀ g₁ : Ga0.map π, ∃ gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S),
    (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) ∧
    ∀ y, y ∈ T0 (A := A) (l := l) S jL ↔ gh y ∈ T0 S jL

def ModelBaseChangeFrobeniusLift : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (F Ga0 : Subgroup E) (c : Fin n → F) (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L),
    CuspPermutationHypotheses p l n g π F Ga0 c S₀ PL S al mA →
  ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (HR.kF (K := K) p) L₁) (jL : L₁ →+* L)
    (S₁ : Fin n → HPlace (HR.kF (K := K) p) L₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (HR.kF (K := K) p) (HR.kF (K := K) p).subtype L₁ jL S₁ →
  ∃ B3 : Set (ValuationSubring K), B3.Finite ∧ ∀ u ∈ PL, HE.below u ∉ B3 →
    (∀ x ∈ π.ker, ∃ th, IsCompatibleTowerAutomorphism (L := L) (A := A) l π F S al x th ∧ ∀ y, y ∈ T0 (A := A) (l := l) S jL ↔ th y ∈ T0 S jL) ∧
    ∃ (d : ℕ) (e : E), HE.DegIs p u d ∧ HE.Fr p (π e) u d ∧
      ∃ th, IsCompatibleTowerAutomorphism (L := L) (A := A) l π F S al e th ∧ ∀ y, y ∈ T0 (A := A) (l := l) S jL ↔ th y ∈ T0 S jL

def ModelInertiaLeImage : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (F Ga0 : Subgroup E) (c : Fin n → F) (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L),
    CuspPermutationHypotheses p l n g π F Ga0 c S₀ PL S al mA →
  ∃ B4 : Set (ValuationSubring K), B4.Finite ∧ ∀ u ∈ PL, HE.below u ∉ B4 →
    ∀ h : HE.GK K, HE.InertAt h u → h ∈ Ga0.map π

theorem existsLiftPreservingModelTower_of_inputs (hX : ModelGaloisActionLifts) (hB : ModelBaseChangeFrobeniusLift) (hIn : ModelInertiaLeImage) : ExistsLiftPreservingModelTower := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs F Ga0 c S₀ PL L A _ _ _ _ S al mA hI
    L₁ i1 i2 jL S₁ hmod
  obtain ⟨hFn, hFk, -, -, hGo, hGn, hGF, -, -, -, hDen, -, -, -, -, -, -, -, hmA, -, -, hlift⟩ := id hI
  have hFG : F ≤ TowerLiftStabilizer l π F S al (T0 (A := A) (l := l) S jL) := le_towerLiftStabilizer hFk (fun σ y => t0_keep jL σ y)
  have hGaG : Ga0 ≤ TowerLiftStabilizer l π F S al (T0 (A := A) (l := l) S jL) := by
    intro a ha
    obtain ⟨gh, hgh, hghT⟩ := hX p l n g hp hl hpl hn ka K hK E π hπ hπs F Ga0 c S₀ PL L A S al mA hI
      L₁ i1 i2 jL S₁ hmod ⟨π a, Subgroup.mem_map_of_mem π ha⟩
    obtain ⟨e', he', hpe', hrel⟩ := hlift _ gh hgh
    have hG' : e' ∈ TowerLiftStabilizer l π F S al (T0 (A := A) (l := l) S jL) := by
      refine ⟨gh, ⟨fun x => ⟨_, hgh x⟩, fun x => ⟨(mA ⟨π a, Subgroup.mem_map_of_mem π ha⟩).symm x, ?_⟩,
        fun x => ?_, hrel⟩, hghT⟩
      · apply gh.injective
        rw [RingEquiv.apply_symm_apply, hgh, RingEquiv.apply_symm_apply]
      · rw [hgh, hmA, hpe']
    have hk : e'⁻¹ * a ∈ F := by
      rw [← hGF]
      refine Subgroup.mem_inf.2 ⟨Ga0.mul_mem (Ga0.inv_mem he') ha, ?_⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, hpe']
      exact inv_mul_cancel _
    have := (TowerLiftStabilizer l π F S al (T0 (A := A) (l := l) S jL)).mul_mem hG' (hFG hk)
    rwa [mul_inv_cancel_left] at this
  haveI : T2Space (HE.GK K) := krullTopology_t2
  have hHo : IsOpen ((Ga0.map π : Subgroup (HE.GK K)) : Set (HE.GK K)) :=
    CompactOpenSubgroupImage.map_isOpen π hπ hπs Ga0 hGo
  have hHn : (Ga0.map π).Normal := hGn.map π hπs
  obtain ⟨B3, hB3f, hB3⟩ := hB p l n g hp hl hpl hn ka K hK E π hπ hπs F Ga0 c S₀ PL L A S al mA hI
    L₁ i1 i2 jL S₁ hmod
  obtain ⟨B4, hB4f, hB4⟩ := hIn p l n g hp hl hpl hn ka K hK E π hπ hπs F Ga0 c S₀ PL L A S al mA hI
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  intro e
  obtain ⟨-, -, hD⟩ := hDen
  obtain ⟨u, hu, hub, ph, m, hdeg, hfr, hN⟩ := hD (Ga0.map π) hHo hHn (π e) (B3 ∪ B4) (hB3f.union hB4f)
  obtain ⟨hker, d, e', hdeg', hfr', he'G⟩ := hB3 u hu (fun h => hub (Or.inl h))
  have hdm : d = m := by
    unfold HE.DegIs at hdeg hdeg'
    exact Nat.pow_right_injective hp.two_le (hdeg'.symm.trans hdeg)
  subst hdm
  have hin := FrobeniusDifferInertia.fr_inv_mul_inert p hp hfr hfr'
  have hinH := hB4 u hu (fun h => hub (Or.inr h)) _ hin
  have h1 : (π e')⁻¹ * π e ∈ Ga0.map π := by
    have := (Ga0.map π).inv_mem ((Ga0.map π).mul_mem hN hinH)
    rwa [show ((π e)⁻¹ * ph * (ph⁻¹ * π e'))⁻¹ = (π e')⁻¹ * π e by group] at this
  obtain ⟨a, ha, hpa⟩ := Subgroup.mem_map.1 h1
  have hk : (e' * a)⁻¹ * e ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hpa]; group
  have hmem := (TowerLiftStabilizer l π F S al (T0 (A := A) (l := l) S jL)).mul_mem
    ((TowerLiftStabilizer l π F S al (T0 (A := A) (l := l) S jL)).mul_mem he'G (hGaG ha)) (hker _ hk)
  rw [mul_inv_cancel_left] at hmem
  exact hmem

end ModelTowerLiftInputs

namespace TowerLiftExistence

theorem liftWithModel_of_inputs (hX : ModelTowerLiftInputs.ModelGaloisActionLifts) (hB : ModelTowerLiftInputs.ModelBaseChangeFrobeniusLift) (hIn : ModelTowerLiftInputs.ModelInertiaLeImage) :
    CuspPermutationExistsWithModel :=
  ModelTowerLift.liftWithModel_of_preservingModelTower (ModelTowerLiftInputs.existsLiftPreservingModelTower_of_inputs hX hB hIn)

end TowerLiftExistence
end G
end PadicSections
