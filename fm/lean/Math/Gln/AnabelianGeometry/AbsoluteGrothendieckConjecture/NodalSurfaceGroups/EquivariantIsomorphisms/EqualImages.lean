import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.EquivariantIsomorphisms.ActionOnCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.SubgroupImage

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → (⊤ : Subgroup π'.ker)}
  {G' : CuspidalGraphOfGroups π'.ker k' 0} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

theorem flag_translate_map_of_equivariant (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g)
    (hN : Nodes π (nl π.ker) G.c) (hH' : IsCyclotomicSurfaceExtension p π' α' β') (hG' : G'.Good p (nl π'.ker) g') (hN' : Nodes π' (nl π'.ker) G'.c)
    (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) (hC' : HasCurveVertexStabilisers C' ε h') {δ : GraphFieldBijection C C'} {h0 : Fin (G.r + 1) → ℤ_[p]ˣ}
    (hδ : δ.IsNodalDataIso ε h0 h') (hq : δ.Eqv)
    {e : E} {e' : E'} (he : π' e' = π e) {b b2 : GraphFlag k 0} (hb : as_C G e b b2) :
    as_C G' e' (δ.I.τ b) (δ.I.τ b2) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨a, ha, h0⟩ := hb
  refine (exists_unique_curve_move hI hIs hS hp hH hG hN hε hC h0.1).elim fun A hA => ?_
  refine (hA.2.1.2.2 ⟨b, rfl⟩).elim fun b3 h3 => ?_
  have e3 : b3 = ⟨b2, rfl⟩ := Subtype.ext (as_C_uniq hp hH.2.2.2.1 hG.1 (hS hp Γ E π g α β k G hH hG hN).1
    h3.1 ⟨a, rfl, h0⟩)
  have h4 := h3.2
  rw [e3] at h4
  refine (hq a _ _ A hA.1).elim fun e2 c => c.elim fun A' c => ?_
  refine ((curve_move_compatible hI hIs hS hp hH' hG' hN' hε hC' c.2.1).2.2 ⟨δ.I.τ b, δ.I.hvx b⟩).elim fun b4 h5 => ?_
  have e4 : b4 = ⟨δ.I.τ b2, δ.I.hvx b2⟩ := by
    have k2 := (hδ.2.1 _).2.2.2 ⟨b, rfl⟩ ⟨δ.I.τ b, δ.I.hvx b⟩ rfl
    have k3 := (hδ.2.1 _).2.2.2 ⟨b2, rfl⟩ ⟨δ.I.τ b2, δ.I.hvx b2⟩ rfl
    exact (hC' _).2.1 (Subtype.ext (valuationSubring_eq_of_commuting_square c.2.2 h4 k2 k3 h5.2))
  obtain ⟨a', ha', h6⟩ := h5.1
  rw [e4] at h6
  exact ⟨a', by rw [ha', c.1, ha, he], h6⟩

theorem mem_graphFixer_iff_of_equivariant (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g)
    (hN : Nodes π (nl π.ker) G.c) (hH' : IsCyclotomicSurfaceExtension p π' α' β') (hG' : G'.Good p (nl π'.ker) g') (hN' : Nodes π' (nl π'.ker) G'.c)
    (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) (hC' : HasCurveVertexStabilisers C' ε h') {δ : GraphFieldBijection C C'} {h0 : Fin (G.r + 1) → ℤ_[p]ˣ}
    (hδ : δ.IsNodalDataIso ε h0 h') (hq : δ.Eqv)
    {e : E} {e' : E'} (he : π' e' = π e) : e ∈ E1 G ↔ e' ∈ E1 G' := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  rw [as_E1, as_E1, δ.I.τ.surjective.forall]
  refine forall_congr' fun b => ⟨flag_translate_map_of_equivariant hI hIs hS hp hH hG hN hH' hG' hN' hε hC hC' hδ hq he, fun h1 => ?_⟩
  obtain ⟨b2, h2⟩ := exists_flag_translate hS hp hH hG hN e b
  have h3 := as_C_uniq hp hH'.2.2.2.1 hG'.1 (hS hp Γ E' π' g' α' β' k' G' hH' hG' hN').1
    (flag_translate_map_of_equivariant hI hIs hS hp hH hG hN hH' hG' hN' hε hC hC' hδ hq he h2) h1
  exact δ.I.τ.injective h3 ▸ h2

theorem range_vertexStabiliser_le (hS : Stab_Cut p) (hp : p ≠ 2) (hH' : IsCyclotomicSurfaceExtension p π' α' β') (hG' : G'.Good p (nl π'.ker) g')
    (hN' : Nodes π' (nl π'.ker) G'.c) (h1 : ∀ (e : E) (e' : E'), π' e' = π e → e ∈ E1 G → e' ∈ E1 G')
    (v : Fin (G.r + 1)) (w : Fin (G'.r + 1)) : (prj π (VertexStabiliser₂ G v)).range ≤ (prj π' (VertexStabiliser₂ G' w)).range := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨e, he⟩ := hH'.2.2.1 (π a)
  have h2 : π' e ∈ (VertexStabiliser₂ G' w).map π' := by
    rw [((hS hp Γ E' π' g' α' β' k' G' hH' hG' hN').2.2.2.2.2.1 w).2.1]
    exact ⟨e, h1 a e he a.2.1, rfl⟩
  obtain ⟨c, hc, e1⟩ := h2
  exact ⟨⟨c, hc⟩, by rw [as_prj, as_prj, e1, he]⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup
