import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.GaussRingStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.PlaceTransport.BaseFieldTower
import Gln.AnabelianGeometry.Foundations.FieldTheory.TransportOfStructure.ChangeOfClosure
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FiniteResidueField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.AutomorphismDegree
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace ResidueTowerPlaces

open B TowerReductionStatements GoodReductionOverClosure

section Res

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem constant_mem_valuationSubring₄ (u : ValuationSubring (HE.Cl K)) (c : HR.kF (K := K) p) : (c : HE.Cl K) ∈ u := by
  obtain ⟨M, hM, hc⟩ := (ConstantFieldCharP.mem_constantField (K := K) p).1 c.2
  exact (AutomorphismDegreeMod.mem_u (K := K) p hM hc u).1

def resHom (u : ValuationSubring (HE.Cl K)) : HR.kF (K := K) p →+* IsLocalRing.ResidueField u :=
  (IsLocalRing.residue u).comp ((HR.kF (K := K) p).subtype.codRestrict u (constant_mem_valuationSubring₄ p u))

theorem resHom_apply (u : ValuationSubring (HE.Cl K)) (c : HR.kF (K := K) p) :
    resHom p u c = IsLocalRing.residue u ⟨c, constant_mem_valuationSubring₄ p u c⟩ := rfl

theorem resHom_surj {ka : Type} [Field ka] [Finite ka] [Algebra ka K] (hK : B.IsFunField ka K)
    (u : ValuationSubring (HE.Cl K)) (hu : u ≠ ⊤) : Function.Surjective (resHom p u) := by
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  obtain ⟨d, hd, -⟩ := PlaceFrobeniusOrbits.frEx (ka := ka) (K := K) p hK u hu
  intro b
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective b
  obtain ⟨c, hc, hv⟩ := FamCut.exists_const_congr_of_finite_residueField (K := K) u hd x.2
  refine ⟨⟨c, Subfield.subset_closure hc⟩, ?_⟩
  rw [resHom_apply]
  show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  rw [Ideal.Quotient.eq, ValuationSubring.valuation_lt_one_iff]
  have e : (((⟨(c : HE.Cl K), constant_mem_valuationSubring₄ p u ⟨c, Subfield.subset_closure hc⟩⟩ : u) - x : u) : HE.Cl K) =
      -((x : HE.Cl K) - c) := by
    push_cast; ring
  rw [e, Valuation.map_neg]
  exact hv

def resE {ka : Type} [Field ka] [Finite ka] [Algebra ka K] (hK : B.IsFunField ka K)
    (u : ValuationSubring (HE.Cl K)) (hu : u ≠ ⊤) : HR.kF (K := K) p ≃+* IsLocalRing.ResidueField u :=
  RingEquiv.ofBijective (resHom p u) ⟨(resHom p u).injective, resHom_surj p hK u hu⟩

end Res


section Tr

variable {k k' Lb Ab : Type} [Field k] [Field k'] [Field Lb] [Algebra k Lb] [Field Ab] [Algebra Lb Ab]
  (ψ : k' ≃+* k)

@[instance_reducible] def algebraViaConstantIso : Algebra k' Lb := ((algebraMap k Lb).comp ψ.toRingHom).toAlgebra

theorem algebraViaConstantIso_apply (c : k') : @algebraMap k' Lb _ _ (algebraViaConstantIso ψ) c = algebraMap k Lb (ψ c) := rfl

theorem hcK : letI := algebraViaConstantIso (Lb := Lb) ψ
    ∀ x : k, algebraMap k Lb x = algebraMap k' Lb (ψ.symm x) := by
  let _ := algebraViaConstantIso (Lb := Lb) ψ
  intro x
  rw [algebraViaConstantIso_apply, RingEquiv.apply_symm_apply]

def plK {n : ℕ} (Sb : Fin n → HPlace k Lb) : letI := algebraViaConstantIso (Lb := Lb) ψ; Fin n → HPlace k' Lb :=
  let _ := algebraViaConstantIso (Lb := Lb) ψ
  fun i => BaseFieldIsoTransport.hpOf ψ.symm (hcK ψ) (Sb i)

theorem markedPlaceCongr_val {n : ℕ} (Sb : Fin n → HPlace k Lb) (i : Fin n) : (plK ψ Sb i).1 = (Sb i).1 := rfl

theorem curveK {n : ℕ} (g : ℕ) (Sb : Fin n → HPlace k Lb) (h : HR.IsHyperbolicCurveData k Lb Ab g Sb) :
    letI := algebraViaConstantIso (Lb := Lb) ψ; HR.IsHyperbolicCurveData k' Lb Ab g (plK ψ Sb) := by
  let _ := algebraViaConstantIso (Lb := Lb) ψ
  have e : (fun i => BaseFieldIsoTransport.hpEquiv ψ.symm (hcK ψ) (plK ψ Sb i)) = Sb := funext fun _ => rfl
  have h2 := (TowerBaseFieldChange.isHyperbolicCurveData_iff (A := Ab) ψ.symm (hcK ψ) g (plK ψ Sb))
  rw [e] at h2
  exact h2.1 h

theorem reducedTower_residueField_iso {n : ℕ} (l : ℕ) (Sb : Fin n → HPlace k Lb) :
    letI := algebraViaConstantIso (Lb := Lb) ψ; twT k Lb Ab l (Set.range Sb) = twT k' Lb Ab l (Set.range (plK ψ Sb)) := by
  let _ := algebraViaConstantIso (Lb := Lb) ψ
  refine TowerBaseFieldChange.twT_eq_of_places_eq (A := Ab) ψ.symm (hcK ψ) l _ _ (fun U => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨i, rfl⟩, hV⟩
    exact ⟨plK ψ Sb i, ⟨i, rfl⟩, hV⟩
  · rintro ⟨_, ⟨i, rfl⟩, hV⟩
    exact ⟨Sb i, ⟨i, rfl⟩, hV⟩

end Tr

section Pl

variable {k k' Lb Ab : Type} [Field k] [Field k'] [Field Lb] [Algebra k Lb] [Algebra k' Lb] [Field Ab]
  [Algebra Lb Ab] {l : ℕ} {Sa : Set (HPlace k Lb)} {Sc : Set (HPlace k' Lb)}
  (φT : twT k Lb Ab l Sa ≃ₐ[Lb] twT k' Lb Ab l Sc)

def galoisGroupCongr : towerGaloisGroup₂ k Lb Ab l Sa ≃ₜ* towerGaloisGroup₂ k' Lb Ab l Sc :=
  { AlgEquiv.autCongr φT with
    continuous_toFun := (autGroup_krull_homeomorph_of_algEquiv Lb _ _ φT).1
    continuous_invFun := (autGroup_krull_homeomorph_of_algEquiv Lb _ _ φT).2 }

theorem galoisGroupCongr_apply (τ : towerGaloisGroup₂ k Lb Ab l Sa) (x : twT k' Lb Ab l Sc) : galoisGroupCongr φT τ x = φT (τ (φT.symm x)) := rfl

theorem galoisGroupCongr_symm_apply (τ : towerGaloisGroup₂ k' Lb Ab l Sc) (x : twT k Lb Ab l Sa) :
    (galoisGroupCongr φT).symm τ x = φT.symm (τ (φT x)) := rfl

def plT (hk : ∀ c : k', ∃ c0 : k, algebraMap k' Lb c = algebraMap k Lb c0) (Wq : towerPlace k Lb Ab l Sa) :
    towerPlace k' Lb Ab l Sc :=
  ⟨Wq.1.comap φT.symm.toRingEquiv.toRingHom, fun h0 => Wq.2.1 (by
      ext x
      refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
      have h1 : φT x ∈ Wq.1.comap φT.symm.toRingEquiv.toRingHom := by
        rw [h0]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      simpa using h1), fun c => by
      rw [ValuationSubring.mem_comap]
      show φT.symm (algebraMap Lb _ (algebraMap k' Lb c)) ∈ Wq.1
      obtain ⟨c0, hc0⟩ := hk c
      rw [φT.symm.commutes, hc0]
      exact Wq.2.2 c0⟩

variable (hk : ∀ c : k', ∃ c0 : k, algebraMap k' Lb c = algebraMap k Lb c0)

theorem mem_towerPlaceCongr_iff (Wq : towerPlace k Lb Ab l Sa) (x : twT k' Lb Ab l Sc) :
    x ∈ (plT φT hk Wq).1 ↔ φT.symm x ∈ Wq.1 := Iff.rfl

theorem towerPlaceCongr_comap (Wq : towerPlace k Lb Ab l Sa) :
    (plT φT hk Wq).1.comap (algebraMap Lb _) = Wq.1.comap (algebraMap Lb _) := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_towerPlaceCongr_iff, φT.symm.commutes]

theorem stabilizer_map_galoisGroupCongr (Wq : towerPlace k Lb Ab l Sa) :
    (twStab Wq).map (galoisGroupCongr φT).toMulEquiv.toMonoidHom = twStab (plT φT hk Wq) := by
  ext τ
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    intro x
    show galoisGroupCongr φT σ x ∈ (plT φT hk Wq).1 ↔ x ∈ (plT φT hk Wq).1
    rw [mem_towerPlaceCongr_iff, mem_towerPlaceCongr_iff, galoisGroupCongr_apply, AlgEquiv.symm_apply_apply]
    exact hσ _
  · intro hτ
    refine ⟨(galoisGroupCongr φT).symm τ, fun y => ?_, (galoisGroupCongr φT).apply_symm_apply τ⟩
    rw [galoisGroupCongr_symm_apply]
    have h2 := hτ (φT y)
    rw [mem_towerPlaceCongr_iff, mem_towerPlaceCongr_iff, AlgEquiv.symm_apply_apply] at h2
    exact h2

end Pl

end ResidueTowerPlaces
end G
end PadicSections
