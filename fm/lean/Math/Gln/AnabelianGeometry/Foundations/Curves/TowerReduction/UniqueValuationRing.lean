import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.AlmostEverywhere
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.GaussRingUniqueExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.DirectedLayers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.InertiaAndParameters

noncomputable section
namespace PadicSections
namespace G
namespace TowerValuationRingUnique

open PadicSections.B PadicSections.V

theorem natCast_ne_zero_of_residueField₂ {E : Type} [Field E] {O : ValuationSubring E} (l : ℕ)
    (h : (l : IsLocalRing.ResidueField O) ≠ 0) : (l : E) ≠ 0 := by
  intro hE; apply h
  have : (l : O) = 0 := Subtype.ext (by simpa using hE)
  rw [← map_natCast (IsLocalRing.residue O), this, map_zero]

theorem uniq {l n g : ℕ} (hl : l.Prime) {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A]
    [Algebra F A] {O : ValuationSubring E} {S : Fin n → HPlace E F} (hE : IsClosedEquicharRankOneValuedField E O)
    (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0) (hC : HR.IsHyperbolicCurveData E F A g S)
    {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (R : GoodReductionWithPlaces E O F Fb (Set.range S)) :
    ∃ W : ValuationSubring (twT E F A l (Set.range S)),
      W.comap (algebraMap F (twT E F A l (Set.range S))) = R.Gr.A ∧
      ∀ W' : ValuationSubring (twT E F A l (Set.range S)),
        W'.comap (algebraMap F (twT E F A l (Set.range S))) = R.Gr.A → W' = W := by
  obtain ⟨B, hB⟩ := exists_valuationSubring_comap_algebraMap_eq (M := twT E F A l (Set.range S)) R.Gr.A
  refine ⟨B, hB, fun B' hB' => ?_⟩
  have hEc : IsAlgClosed E := hE.1
  have hlE : (l : E) ≠ 0 := natCast_ne_zero_of_residueField₂ l hl0
  let _ : Algebra E A := ((algebraMap F A).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  ext x
  obtain ⟨E', hfd, hgal, hdeg, hunr, hxE⟩ := towerLayersDirected_main E F A l
    ⟨hEc, R.Gr.fun_F, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlE⟩ (Set.range S) {(x : A)} (by simp)
  have hxE' : (x : A) ∈ E' := hxE _ (Finset.mem_singleton_self _)
  have hle : E' ≤ twT E F A l (Set.range S) :=
    le_iSup_of_le (ι := {M : IntermediateField F A // FiniteDimensional F M ∧ IsGalois F M ∧
      (∃ a : ℕ, Module.finrank F M = l ^ a) ∧ twUnramOff E F A (Set.range S) M})
      (f := fun M => M.1) ⟨E', hfd, hgal, hdeg, hunr⟩ le_rfl
  have hcu : IsUnramifiedOffPlaces (Set.range S) E' :=
    (trivial_inertia_iff_unramified E F A l hEc R.Gr.fun_F hl hlE (Set.range S) E' hfd hgal hdeg).1 hunr
  obtain ⟨Fb', _, _, _, _, R', -, -, -, huniq, -⟩ :=
    unramifiedTowerHasGoodReduction_holds E O F Fb (Set.range S) l hE hl hl0 R E' hdeg hcu
  let ι : E' →+* twT E F A l (Set.range S) := (IntermediateField.inclusion hle).toRingHom
  have hres : ∀ B0 : ValuationSubring (twT E F A l (Set.range S)),
      B0.comap (algebraMap F _) = R.Gr.A → B0.comap ι = R'.Gr.A := by
    intro B0 hB0
    apply huniq
    rw [ValuationSubring.comap_comap]
    exact hB0
  have e := (hres B' hB').trans (hres B hB).symm
  have hx : ι ⟨x, hxE'⟩ = x := Subtype.ext rfl
  constructor
  · intro h
    have : (⟨x, hxE'⟩ : E') ∈ B'.comap ι := by show ι _ ∈ B'; rw [hx]; exact h
    rw [e] at this
    have h2 : ι ⟨x, hxE'⟩ ∈ B := this
    rwa [hx] at h2
  · intro h
    have : (⟨x, hxE'⟩ : E') ∈ B.comap ι := by show ι _ ∈ B; rw [hx]; exact h
    rw [← e] at this
    have h2 : ι ⟨x, hxE'⟩ ∈ B' := this
    rwa [hx] at h2

end TowerValuationRingUnique
end G
end PadicSections
