import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.AbstractAxis
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Comparison
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.L.Fam.Tr
open IsLocalRing Filter Topology
open Iwasawa hiding twist
variable {p : ℕ} [hp : Fact p.Prime] {G H O A A₁ U : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing O] [PComplete p O]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁]
  [CommRing U] [IsLocalRing U] [IsNoetherianRing U] [PComplete p U] [IsAdicComplete (maximalIdeal U) U] {E : Edge p G} {E' : Edge p H}

variable {D : Setting p} [IsIso D.B] {V : Values D.B D.basic} {V₁ : Values D.B .one} {S Z 𝓛 : Set (Place p)} [hS : Fact (IsLevel D.K.toSubgroup S)] {C : Coef p}

variable (X : Forms D.B D.basic D.K U) (β : U →+* A) (i : C.WW →+* A) (ψ : Cl (RotationKernelField D).toSubgroup (pPlaces p) →* Aˣ)

variable {X β i ψ} [IsLocalHom β] [IsLocalHom i] (h : IsAxis X β i ψ) (hV : Input D V V₁)
  (has : ∀ b S [Fact (IsLevel D.K.toSubgroup S)], D.pR ⊆ S → V.HasΘ X (br D b) S)
include h hV has

theorem IsAxis.sim (b) (le : D.pR ⊆ S) : Sim _ (fun t => induce D.B i (rotationKernelField_le D) ψ h.one (V₁.Θ₁ (RotationKernelField D) C (Ch.res (br D b) (rotationKernelField_le _)) S t))
    fun t => Edge.spec _ β (V.Θ X (br D b) S t) := by
  let Y : Forms D.B D.basic D.K A := ⟨{x | (∃ y : Pt p A, y.x = x) ∧ x.comp β ∈ X.pts}, h.dense.mono fun _ k => ⟨k.1, k.2.1⟩, fun x => X.π (x.comp β), X.S₀,
    fun x ⟨⟨y, e⟩, m⟩ => (X.lim _ m).elim fun y' l => ⟨y.up (C := y.C ⊔ y'.C) le_sup_left, e, l.2.mono l.2.level le_rfl le_sup_right⟩⟩
  have up (S) [Fact (IsLevel D.K.toSubgroup S)] (le) := Values.IsΘ.spec (has b S le) (X₁ := Y) β fun x m => ⟨m.2, .of_forall fun _ => ⟨by simp [Y], by simp [Y]⟩⟩
  have one (S) [Fact (IsLevel D.K.toSubgroup S)] := hV.laws₁.hasΘ_lim (S := S) (isLim_triv D.B (RotationKernelField D) C) ((isFix_branchCharacter D b).res (rotationKernelField_le D))
    fun _ => Coef.Wr_le_unramifiedCompositumRing (branchCharacter_mem D b _)
  obtain ⟨T, _, sub, -, -, pr⟩ := hV.prim S (S \ S) hS.1 (hS.1.diff hS.1.stable) (by simp)
  exact Values.IsNormalisedByLocalModel.ind i sub hV.laws.isU hV.laws₁.isU hV.per hV.z (rotationKernelField_le D) (X := Y) (X₁ := (isLim_triv D.B (RotationKernelField D) C).forms) ψ h.one
    (h.dense.mono fun _ k => ⟨⟨k.1, k.2.1⟩, k.2.2⟩) (up S le) (one S) (up T (le.trans sub)) (one T) fun t => (through_induce (pr C b t) i ψ h.one).primitive

theorem IsAxis.prim : Prim D V X := fun S 𝓛 lv le ps d => by
  obtain ⟨T, f, sub, d, g, pr⟩ := hV.prim S 𝓛 lv ps d
  refine ⟨T, f, sub, d, g, fun b t => (through_spec β).1 ((through_induce (pr C b t) i ψ h.one).of_dvd_pow (n := 1) ?_)⟩
  rw [pow_one]; exact ((h.sim hV has b (le.trans sub)).associated t).symm.dvd

end ArtinSoluble.L.Fam.Tr
