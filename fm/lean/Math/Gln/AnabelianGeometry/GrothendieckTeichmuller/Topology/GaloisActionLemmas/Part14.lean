import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem galoisActionConclusion_holds : galoisActionConclusion := by
  intro hL2 hX1 hSYS hEXT hTRG j σ
  obtain ⟨hK, hOm⟩ := hEXT
  have : Countable Qb := Subtype.countable
  obtain ⟨τ, hτ⟩ := hK Qb j (tw j σ)
  obtain ⟨m, hm⟩ := hX1.1 τ
  obtain ⟨t, E, hT⟩ := hL2 τ
  have hT' : Tow τ t E := hT
  obtain ⟨B, hB, hCl⟩ := hSYS τ m t E hm hT'
  have : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ RatFuncClosure₂).isAlgClosed
  have hTr := hTRG Qb j (tw j σ) τ t E hτ hT'
  have hpt : ∀ (I : Type) [Finite I] (a : I ↪ Qb), t I (pt j a) = pt (tw j σ) a := by
    intro I _ a
    exact (hT'.1 I).1 (cf j a) (cf (tw j σ) a) (fun i => (hτ (a i)).symm)
  refine ⟨m, B, E, hB, ⟨?_, ?_, ?_⟩, hTr⟩
  · intro I _ a b
    rw [← hpt I a, ← hpt I b]
    exact hT'.2.1 I _ _
  · intro I _ a
    rw [← hpt I a]
    exact hCl I _
  · intro I J _ k a b p _
    exact (hT'.2.2.1 I J k).2 p

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
