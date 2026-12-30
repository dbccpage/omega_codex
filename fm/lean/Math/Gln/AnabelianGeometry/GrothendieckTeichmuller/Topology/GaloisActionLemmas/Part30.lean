import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

open Classical in
private def ChosenPathToImage (t : ∀ I, M I ≃ M I) (I : Type) (a : M I) : G (M I) :=
  if h : (P a (t I a)).Nonempty then h.some else 1

private theorem chosenPathToImage_mem (hV : V2) (t : ∀ I, M I ≃ M I) (I : Type) [Finite I] (a : M I) :
    ChosenPathToImage t I a ∈ P a (t I a) := by
  have hpc : PathConnectedSpace (M I) := (hV I).2
  have h : (P a (t I a)).Nonempty := ⟨_, cls_mem (PathConnectedSpace.somePath a (t I a))⟩
  rw [ChosenPathToImage, dif_pos h]
  exact h.some_mem

private def BasePointCorrectedFamily (t : ∀ I, M I ≃ M I) (E : Fam) : Fam :=
  fun I => gauge (E I) (fun x => (ChosenPathToImage t I x)⁻¹)

private theorem basePointCorrectedFamily_P (t : ∀ I, M I ≃ M I) (E : Fam) {I : Type} {x y : M I} {g : G (M I)}
    (hg : g ∈ P x y) : BasePointCorrectedFamily t E I g = (ChosenPathToImage t I y)⁻¹ * E I g * ChosenPathToImage t I x := by
  rw [BasePointCorrectedFamily, gauge_P _ _ hg, inv_inv]

theorem systemImplication_holds : systemImplication := by
  intro hV hT τ m t E hC hTow
  obtain ⟨_, hbij, hfg, _⟩ := id hTow
  refine ⟨BasePointCorrectedFamily t E, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro I _ a b
    have hca := chosenPathToImage_mem hV t I a
    have hcb := chosenPathToImage_mem hV t I b
    have hE := hbij I a b
    refine ⟨fun g hg => ?_, fun g hg g' hg' he => ?_, fun h hh => ?_⟩
    · rw [basePointCorrectedFamily_P t E hg]
      exact P.mul (P.mul (P.inv hcb) (hE.mapsTo hg)) hca
    · rw [basePointCorrectedFamily_P t E hg, basePointCorrectedFamily_P t E hg'] at he
      exact hE.injOn hg hg' (mul_left_cancel (mul_right_cancel he))
    · obtain ⟨g, hg, he⟩ := hE.surjOn (P.mul (P.mul hcb hh) (P.inv hca))
      refine ⟨g, hg, ?_⟩
      rw [basePointCorrectedFamily_P t E hg, he]
      group
  · intro I J _ j a
    have : Finite J := Finite.of_injective j j.injective
    have hca := chosenPathToImage_mem hV t I a
    have hcJ := chosenPathToImage_mem hV t J (fg j a)
    have hq := P.map (fg j) hca
    rw [(hfg I J j).1 a] at hq
    refine ⟨(profinitePathMap (fg j) (ChosenPathToImage t I a))⁻¹ * ChosenPathToImage t J (fg j a),
      mem_Pi.2 (P.mul (P.inv hq) hcJ), fun g hg => ?_⟩
    have hg' := mem_Pi.1 hg
    rw [basePointCorrectedFamily_P t E hg', basePointCorrectedFamily_P t E (P.map (fg j) hg'), map_mul, map_mul, map_inv,
      (hfg I J j).2 g]
    group
  · intro I _ A a g hg
    have hgP : g ∈ P a a := by
      obtain ⟨b, γ, _, s, hs, rfl⟩ := hg
      exact P.mul (P.mul hs (P.map mk (cls_mem γ))) (P.inv hs)
    obtain ⟨c', hc', he⟩ := hT τ m t E hC hTow I A a g hg
    have hca := chosenPathToImage_mem hV t I a
    refine ⟨(ChosenPathToImage t I a)⁻¹ * c', mem_Pi.2 (P.mul (P.inv hca) hc'), ?_⟩
    rw [basePointCorrectedFamily_P t E hgP, he]
    group
  · intro I _ a
    refine ⟨ChosenPathToImage t I a, chosenPathToImage_mem hV t I a, fun g hg => ?_⟩
    rw [basePointCorrectedFamily_P t E (mem_Pi.1 hg)]
    group

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
