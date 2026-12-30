import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.VertexStabilisers.FlagStabilisers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.FlagAction

namespace AbsoluteGrothendieck.WeakMarkings.VertexStabilisers
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.CharacterOnH2FromWeights (HypW)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ}
  {α β : Fin g → (⊤ : Subgroup π.ker)} {G : CuspidalGraphOfGroups π.ker k 0}

theorem flag_stabiliser_pw_and_vertex_decomposition_atEveryPrime (hp : 2 ≤ p) (hH : HypW p π α β) (hG : G.Good p (nl π.ker) g) (hR : G.Rig) (u : E → ℤ_[p]ˣ)
    (I : E → CuspidalGraphOfGroups.Iso G G) (hI : ∀ e : E, G.NatBy p G (MulAut.conjNormal e) (u e) (I e)) :
    IsOpen (E1 G : Set E) ∧
    (∀ v : Fin (G.r + 1), IsClosed (VertexStabiliser₂ G v : Set E) ∧ (VertexStabiliser₂ G v).map π = (E1 G).map π ∧
      VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
    ∀ c : GraphFlag k 0, (∀ γ ∈ St G c, IsPadicPower₄ p (G.y c) (u γ) (MulAut.conjNormal γ (G.y c))) ∧
      ∀ γ ∈ VertexStabiliser₂ G (G.vx c), ∃ d ∈ G.D (G.vx c), ((d : π.ker) : E)⁻¹ * γ ∈ St G c := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have hP := hH.2.2.2.1
  have hM := hH.2.2.2.2.1
  have hS := hG.1
  have hT : ∀ (e : E) (b : GraphFlag k 0), as_C G e b ((I e).τ b) := fun e b => as_C_nat (hI e) b
  have hτ : ∀ e : E, e ∈ E1 G ↔ (I e).τ = Equiv.refl _ := fun e =>
    ⟨fun h => Equiv.ext fun b => flagAction_target_unique_atEveryPrime hp hP hS hR (hT e b) ((as_E1 e).1 h b),
      fun h => (as_E1 e).2 fun b => by have := hT e b; rwa [h] at this⟩
  have hop := as_E1_open hH.2.1 (fun v => (hS.1 v).1) _ hT
  have hcl : IsClosed (E1 G : Set E) := Subgroup.isClosed_of_isOpen _ hop
  have hker : π.ker ≤ E1 G := fun e he => as_E1_sat (e := 1) (by rw [he, map_one]) (one_mem _)
  have hmax := NodalSurfaceGroup.flag_generator_maximal_procyclic hS hG.2.1
  have hA : ∀ (b : GraphFlag k 0), ∀ e ∈ E1 G, ∃ a : E, π a = π e ∧ a ∈ St G b ∧ a ∈ VertexStabiliser₂ G (G.vx b) := by
    intro b e he
    obtain ⟨a, ha, h⟩ := (as_E1 e).1 he b
    have h1 := (as_C0_self a b).1 h
    exact ⟨a, ha, ⟨as_E1_sat ha he, h1.2⟩, as_E1_sat ha he, h1.1⟩
  have hEv : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype := by
    intro v
    apply le_antisymm
    · rintro a ⟨⟨-, h1⟩, ha⟩
      refine ⟨⟨a, ha⟩, inv_mem_iff.1 (hR.1 v v (⟨a, ha⟩ : π.ker)⁻¹ fun d hd => ?_).2, rfl⟩
      rw [inv_inv]
      exact ((as_NE _ a).1 h1 d).1 hd
    · rintro _ ⟨d, hd, rfl⟩
      exact ⟨(inc G v ⟨d, hd⟩).2, d.2⟩
  have hk : ∀ {a e : E}, π a = π e → e * a⁻¹ ∈ π.ker := fun {a e} h => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  have hmap : ∀ A : Subgroup E, A ≤ E1 G → (∀ e ∈ E1 G, ∃ a : E, π a = π e ∧ a ∈ A) →
      A.map π = (E1 G).map π := fun A h1 h2 => le_antisymm (Subgroup.map_mono h1) (by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨a, ha, h⟩ := h2 e he
    exact ⟨a, h, ha⟩)
  refine ⟨hop, fun v => ⟨hcl.inter (as_NE_closed _ (hS.1 v).1), hmap _ inf_le_left fun e he => ?_, hEv v⟩,
    fun b => ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩⟩
  · obtain ⟨b, hb⟩ := G.ev v ⟨0, (hS.1 v).2.1.1⟩
    obtain ⟨a, ha, -, h⟩ := hA b e he
    exact ⟨a, ha, hb ▸ h⟩
  · obtain ⟨f, -, h2⟩ := hI γ
    obtain ⟨d, -, h3⟩ := h2 b
    rw [(hτ γ).1 hγ.1, Equiv.refl_apply] at h3
    generalize f (G.vx b) * d = a at h3
    have h4 := (as_NE_cyc _ γ).1 hγ.2
    have h5 : a⁻¹ ∈ Cyc (G.y b) := by
      refine NodalSurfaceGroup.as_norm hP hM (hmax b) (grp_le_of_mem (power_mem_aux h3) ?_)
      have := conj_mem_cyc_conj_of_mem₂ a⁻¹ (h4.symm ▸ grp_self _ : G.y b ∈ Cyc (MulAut.conjNormal γ (G.y b)))
      rwa [inv_inv] at this ⊢
    rwa [as_comm hP h5 (h4 ▸ grp_self _), inv_mul_cancel_right] at h3
  · obtain ⟨a, ha, h1, h2⟩ := hA b γ hγ.1
    have h3 : γ * a⁻¹ ∈ VertexStabiliser₂ G (G.vx b) ⊓ π.ker := ⟨(VertexStabiliser₂ G _).mul_mem hγ ((VertexStabiliser₂ G _).inv_mem h2), hk ha⟩
    rw [hEv] at h3
    obtain ⟨d, hd, e1⟩ := h3
    refine ⟨d, hd, ?_⟩
    rw [show (d : E) = γ * a⁻¹ from e1]
    simpa using h1

end

end AbsoluteGrothendieck.WeakMarkings.VertexStabilisers
