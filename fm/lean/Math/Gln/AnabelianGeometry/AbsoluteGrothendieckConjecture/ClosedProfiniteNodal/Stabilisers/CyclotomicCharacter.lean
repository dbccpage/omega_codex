import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Stabilisers.BranchCycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.ActionOnGraph

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups E1 VertexStabiliser₂ inc as_NE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsQuotE)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups prV yG)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker] {k n : ℕ}
  {G : CuspidalGraphOfGroups π.ker k n} {x : Fin n → π.ker}

theorem vertexStabiliser_conj_flag_eq_pow_cyclotomic (hS : HasHyperbolicVertexGroups G x) {v : Fin (G.r + 1)} {g : ℕ} (hQ : IsQuotE p (inc G v) (prV G v) (yG G v) g True)
    (a : VertexStabiliser₂ G v) (j : Fin (G.nv v)) :
    ∃ s : π.ker, PwA (G.y (G.ev v j).1) (chF π a) (s⁻¹ * MulAut.conjNormal (a : E) (G.y (G.ev v j).1) * s) := by
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 (hS.1 v).1.isCompact
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a0, ε, Φ, hW, -⟩ := hQ
  let ψ : G.D v →* G.D v := (((MulAut.conjNormal (a : E) : MulAut π.ker) : π.ker →* π.ker).comp
    (G.D v).subtype).codRestrict (G.D v) fun d => ((as_NE _ (a : E)).1 a.2.2 d).1 d.2
  obtain ⟨f, hf⟩ := branch_cycle_conj_mul_inv_pow_mem hW (fun d d' h => Subtype.ext (Subtype.ext (congrArg (fun z : VertexStabiliser₂ G v => (z : E)) h))) a ψ
    (fun d => rfl) j
  have key : PwA (yG G v j) (chF π a) (f * ψ (yG G v j) * f⁻¹) := by
    refine profinitePow_iff_isLevelwisePow.2 fun N m hN ho hm => ?_
    have := N.quotient_finite_of_isOpen ho
    let K : ℕ+ := ⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
    have h1 := hf N hN ho (ex (chF π a) (m * K)) fun ζ hζ => profiniteCyclotomicChar_spec _ (m * K) ζ (by
      rw [PNat.mul_coe, mul_comm, pow_mul]
      exact (congrArg (· ^ (m : ℕ)) hζ).trans (one_pow _))
    have h2 := mul_mem h1 (pow_mul_inv_pow_mem_of_modEq hN hm (profiniteInt_residue_modEq_of_dvd (chF π a) (m' := m * K) ⟨K, PNat.mul_coe _ _⟩))
    rwa [mul_assoc, inv_mul_cancel_left] at h2
  refine ⟨(f : π.ker)⁻¹, ?_⟩
  rw [inv_inv]
  exact profinitePow_map (G.D v).subtype continuous_subtype_val key

theorem graphFixing_conj_flag_eq_pow_cyclotomic (hS : HasHyperbolicVertexGroups G x) (b : GraphFlag k n) {g : ℕ}
    (hQ : IsQuotE p (inc G (G.vx b)) (prV G (G.vx b)) (yG G (G.vx b)) g True)
    (hm : (VertexStabiliser₂ G (G.vx b)).map π = (E1 G).map π) {e : E} (he : e ∈ E1 G) :
    ∃ s : π.ker, PwA (G.y b) (chF π e) (s⁻¹ * MulAut.conjNormal e (G.y b) * s) := by
  obtain ⟨a, ha, h⟩ : π e ∈ (VertexStabiliser₂ G (G.vx b)).map π := hm ▸ ⟨e, he, rfl⟩
  obtain ⟨j, hj⟩ := (G.ev (G.vx b)).surjective ⟨b, rfl⟩
  obtain ⟨s, hs⟩ := vertexStabiliser_conj_flag_eq_pow_cyclotomic hS hQ ⟨a, ha⟩ j
  rw [hj] at hs
  have hk : e * a⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  refine ⟨⟨_, hk⟩ * s, ?_⟩
  have e1 : chF π e = chF π a := by rw [chF, chF, h]
  have e2 : ((⟨_, hk⟩ : π.ker) * s)⁻¹ * MulAut.conjNormal e (G.y b) * (⟨_, hk⟩ * s) =
      s⁻¹ * MulAut.conjNormal a (G.y b) * s := Subtype.ext (by
    simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv]; group)
  rw [e1, e2]
  exact hs

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
