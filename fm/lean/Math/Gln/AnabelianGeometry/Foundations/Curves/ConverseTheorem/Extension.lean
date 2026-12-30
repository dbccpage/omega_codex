import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Equivariance

noncomputable section

namespace PadicSections
namespace G

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap Polynomial

namespace CapConvB

open CapConvA

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  {T : IntermediateField L A}

def pe (pi : L →+* HE.Cl K) [Algebra.IsAlgebraic L T] : T →+* HE.Cl K :=
  letI := pi.toAlgebra
  (IsAlgClosed.lift : T →ₐ[L] HE.Cl K).toRingHom

theorem pe_algebraMap (pi : L →+* HE.Cl K) [Algebra.IsAlgebraic L T] (y : L) :
    pe pi (algebraMap L T y) = pi y := by
  letI := pi.toAlgebra
  exact (IsAlgClosed.lift : T →ₐ[L] HE.Cl K).commutes y

theorem exists_galoisToTowerHom [Fact p.Prime] [CharP (HE.Cl K) p] (pi : L →+* HE.Cl K) [Algebra.IsAlgebraic L T]
    [Normal L T]
    (hgen : Subfield.closure (Set.range (algebraMap (kF (K := K) p) L) ∪ Set.range (algebraMap L0 L)) = ⊤)
    (ha : ∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), LiftsOnConstants (K := K) (p := p) e g → ∀ y y' : L,
      e (algebraMap L T y) = algebraMap L T y' → pi y' = g (pi y))
    (hlift : ∀ g : HE.GK K, ∃ e : TowerAutomorphismGroup L0 T, LiftsOnConstants (K := K) (p := p) e g) (g : HE.GK K) :
    ∃ ω : TowerAutomorphismGroup L0 T, ∀ t, pe pi (ω t) = g (pe pi t) := by
  obtain ⟨e, he⟩ := hlift g
  letI := pi.toAlgebra
  let P : T →ₐ[L] HE.Cl K := IsAlgClosed.lift
  have hP : ∀ t, pe pi t = P t := fun _ => rfl
  let ψ : T →ₐ[L] HE.Cl K :=
    { toRingHom := (g : HE.Cl K →+* HE.Cl K).comp (P.toRingHom.comp (e.symm : T →+* T))
      commutes' := by
        intro y
        obtain ⟨y'', hy''⟩ := aut_preserves_functionField (K := K) (p := p) (L0 := L0) (T := T) hgen e.symm y
        have h1 : e (algebraMap L T y'') = algebraMap L T y := by
          rw [← hy'']; exact e.apply_symm_apply _
        have h2 := ha e g he y'' y h1
        show g (P (e.symm (algebraMap L T y))) = pi y
        rw [hy'', P.commutes]
        exact h2.symm }
  letI : Algebra T (HE.Cl K) := P.toRingHom.toAlgebra
  haveI : IsScalarTower L T (HE.Cl K) := IsScalarTower.of_algebraMap_eq (fun y => (P.commutes y).symm)
  let h : T ≃ₐ[L] T := ψ.restrictNormal' T
  have hh : ∀ t, P (h t) = ψ t := fun t => AlgHom.restrictNormal_commutes ψ T t
  refine ⟨(h.restrictScalars L0) * e, fun t => ?_⟩
  show pe pi (h (e t)) = _
  rw [hP, hh]
  show g (P (e.symm (e t))) = _
  rw [e.symm_apply_apply]
  rfl

section Om

variable [Fact p.Prime] [CharP (HE.Cl K) p] (pi : L →+* HE.Cl K) [Normal L T]
    (hgen : Subfield.closure (Set.range (algebraMap (kF (K := K) p) L) ∪ Set.range (algebraMap L0 L)) = ⊤)
    (ha : ∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), LiftsOnConstants (K := K) (p := p) e g → ∀ y y' : L,
      e (algebraMap L T y) = algebraMap L T y' → pi y' = g (pi y))
    (hlift : ∀ g : HE.GK K, ∃ e : TowerAutomorphismGroup L0 T, LiftsOnConstants (K := K) (p := p) e g)

theorem eq_of_pe_apply_eq {ω ω' : TowerAutomorphismGroup L0 T} {g : HE.GK K} (h : ∀ t, pe pi (ω t) = g (pe pi t))
    (h' : ∀ t, pe pi (ω' t) = g (pe pi t)) : ω = ω' := by
  exact AlgEquiv.ext fun t => (pe pi).injective ((h t).trans (h' t).symm)

def om : HE.GK K →* TowerAutomorphismGroup L0 T where
  toFun g := Classical.choose (exists_galoisToTowerHom pi hgen ha hlift g)
  map_one' := eq_of_pe_apply_eq pi (Classical.choose_spec (exists_galoisToTowerHom pi hgen ha hlift 1))
    (fun t => by simp)
  map_mul' g g' := eq_of_pe_apply_eq pi (Classical.choose_spec (exists_galoisToTowerHom pi hgen ha hlift (g * g')))
    (fun t => by
      show pe pi (Classical.choose (exists_galoisToTowerHom pi hgen ha hlift g)
        (Classical.choose (exists_galoisToTowerHom pi hgen ha hlift g') t)) = _
      rw [Classical.choose_spec (exists_galoisToTowerHom pi hgen ha hlift g),
        Classical.choose_spec (exists_galoisToTowerHom pi hgen ha hlift g')]
      rfl)

theorem galoisToTowerHom_spec (g : HE.GK K) (t : T) : pe pi (om pi hgen ha hlift g t) = g (pe pi t) :=
  Classical.choose_spec (exists_galoisToTowerHom pi hgen ha hlift g) t

theorem lf_om (g : HE.GK K) : LiftsOnConstants (K := K) (p := p) (om pi hgen ha hlift g) g := by
  intro c c' hc
  obtain ⟨e, he⟩ := hlift g
  apply (pe pi).injective
  rw [galoisToTowerHom_spec]
  have h1 := ha e g he (algebraMap (kF (K := K) p) L c) (algebraMap (kF (K := K) p) L c')
    (he c c' hc)
  simp only [constantsToIntermediateField, RingHom.comp_apply, pe_algebraMap]
  exact h1.symm

theorem continuous_om₄ : Continuous (om pi hgen ha hlift) := by
  apply continuous_of_continuousAt_one
  intro U hU
  rw [map_one] at hU
  obtain ⟨E0, hE0, hsub⟩ := (krullTopology_mem_nhds_one_iff L0 T U).1 hU
  let b := Module.finBasis L0 E0
  have hmem : (⋂ i, (MulAction.stabilizer (HE.GK K) (pe pi (b i : T)) : Set (HE.GK K))) ∈
      nhds (1 : HE.GK K) :=
    Filter.iInter_mem.2 fun i => (stabilizer_isOpen_of_isIntegral (K := K) (pe pi (b i : T))).mem_nhds
      (Subgroup.one_mem _)
  refine Filter.mem_map.2 (Filter.mem_of_superset hmem (fun g hg => ?_))
  show om pi hgen ha hlift g ∈ U
  apply hsub
  have hgi : ∀ i, om pi hgen ha hlift g (b i : T) = b i := fun i => by
    apply (pe pi).injective
    rw [galoisToTowerHom_spec]
    have := Set.mem_iInter.1 hg i
    exact this
  have hlin : ((om pi hgen ha hlift g).toLinearMap.comp E0.val.toLinearMap) = E0.val.toLinearMap :=
    b.ext fun i => hgi i
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  exact LinearMap.congr_fun hlin ⟨z, hz⟩

end Om

end CapConvB

end G
end PadicSections
