import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Uniqueness.ExtensionAndDatumCurves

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

theorem exists_ringEquiv_comm_square {M X M' X' : Type} [Field M] [Field X] [Field M'] [Field X'] (ψ : M ≃+* X) (ψ' : M' ≃+* X') :
    (∀ Ψ : M ≃+* M', ∃ φ : X ≃+* X', ∀ z : M, φ (ψ z) = ψ' (Ψ z)) ∧
      ∀ φ : X ≃+* X', ∃ Ψ : M ≃+* M', ∀ z : M, φ (ψ z) = ψ' (Ψ z) :=
  ⟨fun Ψ => ⟨(ψ.symm.trans Ψ).trans ψ', fun z => by simp⟩, fun φ => ⟨(ψ.trans φ).trans ψ'.symm, fun z => by simp⟩⟩

theorem datum_iso_of_curve_iso (hK : KummerCocycleProperties p) (hS : Stab_Cut p) (hT : EdgeThicknessClass₃ p) (hp : p ≠ 2) (hε : CurveSurfaceGroup.Eps p ε)
    (hH : Hyp p π α β x) (hG : A.gr.Good p x g) (hN : Nodes π x A.gr.c) (h1 : E1 A.gr = ⊤) (hδ : δ.IsFieldNodalDatum)
    (hR : Real A C ε δ) (hH' : Hyp p π' α' β' x') (hG' : A'.gr.Good p x' g') (hN' : Nodes π' x' A'.gr.c)
    (h1' : E1 A'.gr = ⊤) (hδ' : δ'.IsFieldNodalDatum) (hR' : Real A' C' ε δ')
    (D : GraphFieldBijection C C') (hD : D.IsNodalDataIso ε δ.h δ'.h) : δ.Iso ε δ' := by
  refine hR.2.elim fun ψ r => hR'.2.elim fun ψ' r' => ?_
  have hs := vertex_stabilizer_surjective hS hp hH hG hN h1
  have hs' := vertex_stabilizer_surjective hS hp hH' hG' hN' h1'
  have hL := hD.1
  have hv := hD.2.1
  refine (Classical.axiomOfChoice fun v => (exists_ringEquiv_comm_square (ψ v) (ψ' (D.I.σ v))).1 (D.ψ v)).elim fun φ hφ => ?_
  have P : ∀ (v : Fin (S.r + 1)) (b : S.Fa v) (b' : S'.Fa (D.I.σ v)) (a : Fin k × Bool), b'.1 = D.I.τ b.1 →
      b.1 = Sum.inl a → (C' _).Par b' ((ψ' _).symm (δ'.s _ b')) ∧ (C' _).Par b' (D.ψ v ((ψ v).symm (δ.s v b))) :=
    fun v b b' a e1 e2 => ⟨(flagEquiv_inl_eq_inl_of_fix_inr hL a).elim fun a' e3 => parameter_symm_of_related (r'.1 _) (datum_parameter_at_edge_flag hδ' b' (by rw [e1, e2, e3])),
      parameter_map_of_equivariant_of_places_correspond (pr' := π'.comp (VertexStabiliser₂ A'.gr _).subtype) (hs v) (hv v).2.2.1 ((hv v).2.2.2 b b' e1)
        (parameter_symm_of_related (r.1 v) (datum_parameter_at_edge_flag hδ b e2))⟩
  have key : ∀ b : GraphFlag k n, ∃ w : Qb p × (Γ → ℤ_[p]), ∀ (v : Fin (S.r + 1)) (b0 : S.Fa v) (b' : S'.Fa (D.I.σ v)),
      b0.1 = b → b'.1 = D.I.τ b0.1 → (∃ a : Fin k × Bool, b0.1 = Sum.inl a) → IsPadicKummerCocycle ε w.1 w.2 ∧
      ((C' _).b b').1.valuation (D.ψ v ((ψ v).symm (δ.s v b0)) / (ψ' _).symm (δ'.s _ b') -
        algebraMap (Qb p) (C' (D.I.σ v)).M w.1) < 1 := fun b => by
    rcases b with a | j
    · have q := P _ ⟨Sum.inl a, rfl⟩ ⟨_, D.I.hvx _⟩ a rfl rfl
      refine (exists_kummerCocycle_parameter_ratio hK hS hp hH' hG' hN' hε hR'.1 h1' q.1 q.2).elim fun u q1 => q1.elim fun κ q2 => ?_
      refine ⟨(u, κ), fun v b0 b' e1 e2 _ => ?_⟩
      obtain ⟨b0, rfl⟩ := b0
      change b0 = _ at e1
      subst e1
      have e3 : b' = ⟨_, D.I.hvx _⟩ := Subtype.ext e2
      rw [e3]
      exact q2
    · exact ⟨(0, 0), fun v b0 b' e1 _ e3 => e3.elim fun a e4 => absurd (e4.symm.trans e1) Sum.inl_ne_inr⟩
  refine (Classical.axiomOfChoice key).elim fun w hw => ?_
  refine ⟨D.I.σ, D.I.τ, φ, fun b => (w b).1, fun b => (w b).2, D.I.hvx, D.I.hfl, hL, fun v =>
    ⟨(semilinear_iff_of_related_curves (r.1 v) (r'.1 _) (hφ v)).1 (hv v).1, (hv v).2.1,
      (equivariant_iff_of_related_curves (r.1 v) (r'.1 _) (hφ v) (hs v) (hs' _)).1 (hv v).2.2.1, fun b b' e =>
      ⟨(places_correspond_iff_of_related_curves (r.1 v) (r'.1 _) (hφ v) b b').1 ((hv v).2.2.2 b b' e), fun a =>
        ⟨(hw _ v b b' rfl e a).1, (valuation_parameter_ratio_lt_one_iff (r'.1 _) (hφ v) b' _ _ _).1 (hw _ v b b' rfl e a).2⟩⟩⟩, fun e e' d he => ?_⟩
  refine (as_edge_ex D.I hL e).elim fun t' hE' => ?_
  have p1 := P _ (S.ft e) ⟨_, D.I.hvx _⟩ _ rfl rfl
  have p2 := P _ (S.fo e) ⟨_, D.I.hvx _⟩ _ rfl rfl
  have w1 := hw _ _ (S.ft e) ⟨_, D.I.hvx _⟩ rfl rfl ⟨_, rfl⟩
  have w2 := hw _ _ (S.fo e) ⟨_, D.I.hvx _⟩ rfl rfl ⟨_, rfl⟩
  refine ((hT hp Γ E' π' g' n α' β' x' k' _ ε C' _ hH' hG' hN' hε hR'.1 _ _ ⟨_, D.I.hvx (S.ft e).1⟩
    ⟨_, D.I.hvx (S.fo e).1⟩ t' hE').2.2.2.2.2 _ _ p1.2 p2.2).1.elim fun θ hθ => ?_
  refine (edge_cocycle_parameter_change hK hS hp hH' hG' hN' hε hR'.1 hE' p1.1 p1.2 p2.1 p2.2
    (edge_cocycle_condition_of_datum hS hp hH' hG' hN' r'.2 (b1 := ⟨_, D.I.hvx (S.ft e).1⟩) (b2 := ⟨_, D.I.hvx (S.fo e).1⟩) hE' he)
    hθ w1.1 w2.1 w1.2 w2.2).elim fun m1 q1 => ?_
  refine (hD.2.2 _ _ (S.ft e) (S.fo e) _ ⟨_, D.I.hvx _⟩ ⟨_, D.I.hvx _⟩ t' _ _ _ _ ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩ hE' rfl
    (parameter_symm_of_related (r.1 _) (hδ.2 e).1) (parameter_symm_of_related (r.1 _) (hδ.2 e).2.1) (r.2 e) hθ).elim fun m2 q2 => ?_
  refine ⟨m2 - m1, fun σ => ?_⟩
  refine (flag_stabilizer_surjects hS hp hH hG hN h1 (S.ft e).1 σ).elim fun γ hγ => ?_
  refine (flag_stabilizer_surjects hS hp hH' hG' hN' h1' (D.I.τ (S.ft e).1) σ).elim fun γ' hγ' => ?_
  have q3 : θ γ' - δ'.θ e' (π' γ') - δ'.h (D.I.σ (S.vt e)) * (w (Sum.inl (e, true))).2 (π' γ') -
      δ'.h (D.I.σ (S.vo e)) * (w (Sum.inl (e, false))).2 (π' γ') = (chG p (π' γ') - 1) * m1 := q1 γ' hγ'.1
  have q4 : θ γ' - δ.θ e (π γ) = (chG p (π γ) - 1) * m2 := q2 γ hγ.1 γ' hγ'.1 (hγ.2.trans hγ'.2.symm)
  rw [hγ'.2, (hv _).2.1, (hv _).2.1] at q3
  rw [hγ.2] at q4
  linear_combination q4 - q3

end
end AbsoluteGrothendieck.NodalDataConverse
