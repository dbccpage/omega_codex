import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Uniqueness.DataIsomorphism

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {S : NodalGraphShape k n} {A : Grd π.ker S} {ε : ℕ → Qb p} {C : Cvs A.gr} {δ : Dat p Γ S}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {S' : NodalGraphShape k' n} {A' : Grd π'.ker S'} {C' : Cvs A'.gr} {δ' : Dat p Γ S'}

theorem exists_curve_iso_of_datum_iso (hK : KummerCocycleProperties p) (hS : Stab_Cut p) (hT : EdgeThicknessClass₃ p) (hp : p ≠ 2) (hε : CurveSurfaceGroup.Eps p ε)
    (hH : Hyp p π α β x) (hG : A.gr.Good p x g) (hN : Nodes π x A.gr.c) (h1 : E1 A.gr = ⊤) (hδ : δ.IsFieldNodalDatum)
    (hR : Real A C ε δ) (hH' : Hyp p π' α' β' x') (hG' : A'.gr.Good p x' g') (hN' : Nodes π' x' A'.gr.c)
    (h1' : E1 A'.gr = ⊤) (hδ' : δ'.IsFieldNodalDatum) (hR' : Real A' C' ε δ')
    (hI : δ.Iso ε δ') : ∃ D : GraphFieldBijection C C', D.IsNodalDataIso ε δ.h δ'.h := by
  refine hR.2.elim fun ψ r => hR'.2.elim fun ψ' r' => ?_
  have hs := vertex_stabilizer_surjective hS hp hH hG hN h1
  have hs' := vertex_stabilizer_surjective hS hp hH' hG' hN' h1'
  refine hI.elim fun σ hI => hI.elim fun τ hI => hI.elim fun φ hI => hI.elim fun u hI => hI.elim fun κ hI => ?_
  have hv := hI.2.2.2.1
  refine (Classical.axiomOfChoice fun v => (exists_ringEquiv_comm_square (ψ v) (ψ' (σ v))).2 (φ v)).elim fun Ψ hφ => ?_
  have a1 := fun v => (semilinear_iff_of_related_curves (r.1 v) (r'.1 _) (hφ v)).2 (hv v).1
  have a2 := fun v => (equivariant_iff_of_related_curves (r.1 v) (r'.1 _) (hφ v) (hs v) (hs' _)).2 (hv v).2.2.1
  have a3 := fun v b b' e => (places_correspond_iff_of_related_curves (r.1 v) (r'.1 _) (hφ v) b b').2 ((hv v).2.2.2 b b' e).1
  refine ⟨⟨⟨σ, τ, hI.1, hI.2.1⟩, Ψ⟩, hI.2.2.1, fun v => ⟨a1 v, (hv v).2.1, a2 v, a3 v⟩, ?_⟩
  intro v w b1 b2 t b1' b2' t' s1 s2 θ θ' hE hE' e1 p1 p2 hθ hθ'
  change S'.Fa (σ v) at b1'
  change S'.Fa (σ w) at b2'
  replace e1 : b1'.1 = τ b1.1 := e1
  have f2 : b2.1 = flip b1.1 := as_flip hE
  have e2 : b2'.1 = τ b2.1 := by rw [as_flip hE', e1, f2, hI.2.1]
  have hb : ∃ (e : Fin k) (d : Bool), b1.1 = Sum.inl (e, d) :=
    hE.elim fun e q => q.elim (fun q => ⟨e, _, q.1⟩) fun q => ⟨e, _, q.1⟩
  have hb' : ∃ (e : Fin k') (d : Bool), b1'.1 = Sum.inl (e, d) :=
    hE'.elim fun e q => q.elim (fun q => ⟨e, _, q.1⟩) fun q => ⟨e, _, q.1⟩
  refine hb.elim fun e hb => hb.elim fun d c1 => hb'.elim fun e' hb' => hb'.elim fun d' c1' => ?_
  have c2 : b2.1 = Sum.inl (e, !d) := by rw [f2, c1]; rfl
  have c2' : b2'.1 = Sum.inl (e', !d') := by rw [as_flip hE', c1']; rfl
  have z1 := parameter_symm_of_related (r.1 _) (datum_parameter_at_edge_flag hδ b1 c1)
  have z2 := parameter_symm_of_related (r.1 _) (datum_parameter_at_edge_flag hδ b2 c2)
  have z1' := parameter_symm_of_related (r'.1 _) (datum_parameter_at_edge_flag hδ' b1' c1')
  have z2' := parameter_symm_of_related (r'.1 _) (datum_parameter_at_edge_flag hδ' b2' c2')
  have y1 := parameter_map_of_equivariant_of_places_correspond (hs v) (a2 v) (a3 v b1 b1' e1) z1
  have y2 := parameter_map_of_equivariant_of_places_correspond (hs w) (a2 w) (a3 w b2 b2' e2) z2
  have i1 := ((hv v).2.2.2 b1 b1' e1).2 ⟨_, c1⟩
  have i2 := ((hv w).2.2.2 b2 b2' e2).2 ⟨_, c2⟩
  refine (exists_kummerCocycle_parameter_ratio hK hS hp hH hG hN hε hR.1 h1 z1 p1).elim fun u1 q => q.elim fun l1 k1 => ?_
  refine (exists_kummerCocycle_parameter_ratio hK hS hp hH hG hN hε hR.1 h1 z2 p2).elim fun u2 q => q.elim fun l2 k2 => ?_
  refine ((hT hp Γ E' π' g' n α' β' x' k' _ ε C' _ hH' hG' hN' hε hR'.1 _ _ b1' b2' t' hE').2.2.2.2.2
    _ _ y1 y2).1.elim fun θ1 hθ1 => ?_
  refine (edge_cocycle_parameter_change hK hS hp hH hG hN hε hR.1 hE z1 p1 z2 p2 (edge_cocycle_condition_of_datum hS hp hH hG hN r.2 hE c1) hθ k1.1 k2.1
    k1.2 k2.2).elim fun m1 q1 => ?_
  refine (edge_cocycle_parameter_change hK hS hp hH' hG' hN' hε hR'.1 hE' y1 (parameter_map_of_equivariant_of_places_correspond (hs v) (a2 v) (a3 v b1 b1' e1) p1) y2
    (parameter_map_of_equivariant_of_places_correspond (hs w) (a2 w) (a3 w b2 b2' e2) p2) hθ1 hθ' k1.1 k2.1 (valuation_div_sub_lt_one_map (a1 v) (a3 v b1 b1' e1) k1.2)
    (valuation_div_sub_lt_one_map (a1 w) (a3 w b2 b2' e2) k2.2)).elim fun m2 q2 => ?_
  refine (edge_cocycle_parameter_change hK hS hp hH' hG' hN' hε hR'.1 hE' z1' y1 z2' y2 (edge_cocycle_condition_of_datum hS hp hH' hG' hN' r'.2 hE' c1') hθ1
    i1.1 i2.1 ((valuation_parameter_ratio_lt_one_iff (r'.1 _) (hφ v) b1' _ _ _).2 i1.2) ((valuation_parameter_ratio_lt_one_iff (r'.1 _) (hφ w) b2' _ _ _).2 i2.2)).elim
    fun m3 q3 => ?_
  have q4 : ∃ m : ℤ_[p], ∀ γ : Γ, δ'.θ e' γ + δ.h v * κ b1.1 γ + δ.h w * κ b2.1 γ - δ.θ e γ =
      (chG p γ - 1) * m := by
    have n1 : v = S.vx b1.1 := b1.2.symm
    have n2 : w = S.vx b2.1 := b2.2.symm
    rw [congrArg δ.h n1, congrArg δ.h n2, c1, c2]
    cases d
    · refine (hI.2.2.2.2 e e' (!d') (by rw [← c2', e2, c2]; rfl)).imp fun m H γ => ?_
      rw [← H γ, add_right_comm]
      rfl
    · exact hI.2.2.2.2 e e' d' (by rw [← c1', e1, c1])
  refine q4.elim fun m4 q4 => ⟨m2 + m3 + m4 - m1, fun γ hγ γ' hγ' e3 => ?_⟩
  have j1 : θ γ - δ.θ e (π γ) - δ.h v * l1 (π γ) - δ.h w * l2 (π γ) = (chG p (π γ) - 1) * m1 := q1 γ hγ
  have j2 : θ' γ' - θ1 γ' - δ'.h (σ v) * l1 (π' γ') - δ'.h (σ w) * l2 (π' γ') = (chG p (π' γ') - 1) * m2 :=
    q2 γ' hγ'
  have j3 : θ1 γ' - δ'.θ e' (π' γ') - δ'.h (σ v) * κ b1.1 (π' γ') - δ'.h (σ w) * κ b2.1 (π' γ') =
      (chG p (π' γ') - 1) * m3 := q3 γ' hγ'
  rw [← e3, (hv v).2.1, (hv w).2.1] at j2 j3
  change _ = (chG p (π γ) - 1) * _
  linear_combination j2 + j3 + q4 (π γ) - j1

theorem extensions_iso_iff_data_iso (hS : Stab_Cut p) (hK : KummerCocycleProperties p) (hT : EdgeThicknessClass₃ p) (h6 : NodalIsomTheoremFixedGraph p) : LevelExtensionStatement p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x E' _ _ _ _ _ _ π' g' α' β' x' k k' S S' A A' ε C C' δ δ' hH hH' hG hN hG' hN'
    h1 h1' hε hδ hδ' hR hR'
  have H := h6 hp Γ E π g n α β x E' π' g' α' β' x' k k' _ _ ε C C' _ _ hH hH' hG hN hG' hN' hε hR.1 hR'.1 h1 h1'
  exact ⟨fun a => a.elim fun Θ hΘ => (H.1 Θ hΘ).exists.elim fun D hD =>
      datum_iso_of_curve_iso hK hS hT hp hε hH hG hN h1 hδ hR hH' hG' hN' h1' hδ' hR' D hD.1,
    fun a => (exists_curve_iso_of_datum_iso hK hS hT hp hε hH hG hN h1 hδ hR hH' hG' hN' h1' hδ' hR' a).elim fun D hD =>
      (H.2 D hD).imp fun Θ hΘ => hΘ.1⟩

end
end AbsoluteGrothendieck.NodalDataConverse
