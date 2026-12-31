import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.FlagAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] {π : E →* Γ} [CompactSpace π.ker] {k n : ℕ} {G : CuspidalGraphOfGroups π.ker k n}
variable [TotallyDisconnectedSpace E] {x : Fin n → π.ker}

theorem flag_eq_of_flagAction_one_atEveryPrime (hp : 2 ≤ p) (hP : ProP p π.ker) (hS : G.Str p x) (hR : G.Rig) {b b' : GraphFlag k n}
    (h : as_C G 1 b b') : b = b' := by
  obtain ⟨a, ha, h1, h2⟩ := h
  let f : π.ker := ⟨a, by rw [MonoidHom.mem_ker, ha, map_one]⟩
  obtain ⟨hv, hf⟩ := hR.1 (G.vx b) (G.vx b') f⁻¹ fun d hd => by
    rw [inv_inv]; exact (h1 d).1 hd
  rw [← hv] at hf
  exact flag_eq_of_conj_in_vertex_group_atEveryPrime hp hP hS hv.symm (inv_mem_iff.1 hf) h2

theorem flagAction_target_unique_atEveryPrime (hp : 2 ≤ p) (hP : ProP p π.ker) (hS : G.Str p x) (hR : G.Rig) {e : E} {b b' b'' : GraphFlag k n}
    (h : as_C G e b b') (h' : as_C G e b b'') : b' = b'' :=
  flag_eq_of_flagAction_one_atEveryPrime hp hP hS hR (mul_inv_cancel e ▸ as_C_mul (as_C_inv h) h')

end

end AbsoluteGrothendieck.MarkedGraphOfGroups
