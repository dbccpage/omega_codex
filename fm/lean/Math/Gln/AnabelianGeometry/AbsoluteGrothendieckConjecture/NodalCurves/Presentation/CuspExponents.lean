import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.AdditiveFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.TorsionCuspInfiniteOrder

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n k : ℕ} {α β : Fin g → F}
  {x : Fin n → F}

def flagCusp (G : CuspidalGraphOfGroups F k n) (b : GraphFlag k n) : G.D (G.vx b) := G.z (G.vx b) ((G.ev (G.vx b)).symm ⟨b, rfl⟩)

theorem ps_lam (hP : ProP p F) (hM : MarkSys p α β x) (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x) (b : GraphFlag k n) :
    ∃ l : ZMod p, l ≠ 0 ∧ ∀ c : G.D (G.vx b) → ZMod p, ps_Add c → c (flagCusp G b) = l * c (G.yD b) := by
  obtain ⟨hcl, hMv, hcyc⟩ := hS.1 (G.vx b)
  obtain ⟨d, hd, hC⟩ := hcyc ((G.ev (G.vx b)).symm ⟨b, rfl⟩)
  rw [Equiv.apply_symm_apply] at hC
  have hz1 : (flagCusp G b : F) ≠ 1 := by
    intro h1
    have : CompactSpace (G.D (G.vx b)) := isCompact_iff_compactSpace.1 hcl.isCompact
    have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_pow_ne p hMv ((G.ev (G.vx b)).symm ⟨b, rfl⟩) 0
    rw [pow_zero, pow_one] at this
    exact this (Subtype.ext h1)
  obtain ⟨u, e, he, he1, heu⟩ := exists_unit_padicPower_of_cyc_eq hP hM hz1 hC.symm
  have hle : Cyc (flagCusp G b : F) ≤ G.D (G.vx b) :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (flagCusp G b).2) hcl
  have hmem : ∀ w, e w ∈ G.D (G.vx b) := fun w => hle (he1 ▸ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p e he w)
  refine ⟨(PadicInt.toZMod (u : ℤ_[p]))⁻¹, inv_ne_zero (toZMod_unit_ne_zero u), fun c hc => ?_⟩
  have key := additive_ofAdd_eq_toZMod_mul (h := fun w => c ⟨e w, hmem w⟩) (fun a b' => by
    simp only [map_mul]; exact hc ⟨e a, hmem a⟩ ⟨e b', hmem b'⟩) (u : ℤ_[p])
  have h1 : (⟨e (Multiplicative.ofAdd 1), hmem _⟩ : G.D (G.vx b)) = flagCusp G b := Subtype.ext he1
  have h2 : (⟨e (Multiplicative.ofAdd (u : ℤ_[p])), hmem _⟩ : G.D (G.vx b)) =
      ⟨d, hd⟩ * G.yD b * ⟨d, hd⟩⁻¹ := Subtype.ext heu
  rw [h1, h2, ps_add_conj hc] at key
  rw [key, ← mul_assoc, inv_mul_cancel₀ (toZMod_unit_ne_zero u), one_mul]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
