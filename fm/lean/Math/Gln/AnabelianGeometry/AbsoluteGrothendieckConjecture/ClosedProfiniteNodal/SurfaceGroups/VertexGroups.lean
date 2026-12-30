import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.EdgeExponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.Theorems

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasCompatibleGeneratingSystems EdgeRelation zb Uni SatisfiesGraphRelations Ind PresAll Ord_Cut prescribedCuspOrders_holds)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂ (flagCuspInVertexGroup flagFamily_ev_symm_apply satisfiesEdgeExponentRelations induces_iff_liesOver rightTranslationHom₄ regularEmbedding_injective exists_conj_rightTranslationHom_of_orderOf_eq map_surfaceRelator₂ exists_factor_of_generators_mem_range hom_apply_eq_of_eq_on_surfaceGenerators)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n} {x : Fin n → F}

theorem ed_unit_exponents_of_y_eq_zb (hz : ∀ b : GraphFlag k n, G.y b = zb G b) (P : Type) [Group P] : satisfiesEdgeExponentRelations G P fun _ : Fin k => 1 := by
  intro φ s _ h e
  have e1 : ∀ b, G.yD b = flagCuspInVertexGroup G b := fun b => Subtype.ext (hz b)
  have := h e
  rw [e1, e1] at this
  simpa only [pow_one] using this

theorem presAll_of_wk_of_uni (hW : HasCompatibleGeneratingSystems G x) (hz : ∀ b : GraphFlag k n, G.y b = zb G b)
    (hU : ∀ (P : Type) [Group P] [Finite P], Uni G P fun _ : Fin k => 1) : PresAll G := by
  intro P _ _ φ s hφ h
  obtain ⟨u, ⟨u1, u2, u3⟩, hu⟩ := hU P (fun v i => φ v (G.α v i)) (fun v i => φ v (G.β v i))
    (fun b => φ _ (flagCuspInVertexGroup G b)) s ⟨fun v => by
      have e : (fun j : Fin (G.nv v) => φ _ (flagCuspInVertexGroup G (G.ev v j).1)) = fun j => φ v (G.z v j) :=
        funext fun j => flagFamily_ev_symm_apply G (fun w j => φ w (G.z w j)) v j
      rw [e, ← map_surfaceRelator₂, (hW.1 v).2.2.1.1, map_one], ed_unit_exponents_of_y_eq_zb hz P φ s hφ h⟩
  exact ⟨u, ⟨u1, u2, (induces_iff_liesOver hW φ s hφ _ _ u1).1 u3⟩,
    fun w ⟨w1, w2, w3⟩ => hu w ⟨w1, w2, (induces_iff_liesOver hW φ s hφ _ _ w1).2 w3⟩⟩

theorem exists_hom_vertexGroup_extending (hW : HasCompatibleGeneratingSystems G x)
    (hU : ∀ (P : Type) [Group P] [Finite P], Uni G P fun _ : Fin k => 1) {X : Type} [Group X] [Finite X]
    (a a' : ∀ v : Fin (G.r + 1), Fin (G.gv v) → X)
    (ξ : ∀ v : Fin (G.r + 1), Fin (G.nv v) → X) 
    (hr : ∀ v : Fin (G.r + 1), rel (a v) (a' v) (ξ v) = 1) {m : ℕ}
    (ho : ∀ (v : Fin (G.r + 1)) (j : Fin (G.nv v)), orderOf (ξ v j) = m) (v : Fin (G.r + 1)) :
    ∃ f : G.D v →* X, IsLocallyConstant f ∧
      (∀ i : Fin (G.gv v), f (G.α v i) = a v i) ∧ (∀ i : Fin (G.gv v), f (G.β v i) = a' v i) ∧
      ∀ j : Fin (G.nv v), f (G.z v j) = ξ v j := by
  let η : GraphFlag k n → X := fun b => ξ (G.vx b) ((G.ev (G.vx b)).symm ⟨b, rfl⟩)
  have hs : ∀ e : Fin k, ∃ σ : Equiv.Perm X,
      σ * rightTranslationHom₄ X (η (Sum.inl (e, false))) ^ (fun _ : Fin k => 1) e * σ⁻¹ * rightTranslationHom₄ X (η (Sum.inl (e, true))) = 1 :=
    fun e => by
    obtain ⟨σ, hσ⟩ := exists_conj_rightTranslationHom_of_orderOf_eq (x := η (Sum.inl (e, false))) (y := (η (Sum.inl (e, true)))⁻¹)
      (by rw [orderOf_inv, ho, ho])
    exact ⟨σ, by rw [pow_one, hσ, map_inv, inv_mul_cancel]⟩
  choose s hs using hs
  obtain ⟨⟨ψ, q⟩, ⟨u1, -, h1, h2, -⟩, -⟩ := hU _ (fun v i => rightTranslationHom₄ X (a v i))
    (fun v i => rightTranslationHom₄ X (a' v i)) (fun b => rightTranslationHom₄ X (η b)) s ⟨fun v => by
      have e : (fun j : Fin (G.nv v) => rightTranslationHom₄ X (η (G.ev v j).1)) = fun j => rightTranslationHom₄ X (ξ v j) :=
        funext fun j => flagFamily_ev_symm_apply G (fun w j => rightTranslationHom₄ X (ξ w j)) v j
      rw [e, ← map_surfaceRelator₂, hr, map_one], hs⟩
  let f : G.D v →* Equiv.Perm X := (MulAut.conj (q v)⁻¹).toMonoidHom.comp (ψ.comp (G.D v).subtype)
  have hf : ∀ (d : G.D v) (u : X), ψ d = q v * rightTranslationHom₄ X u * (q v)⁻¹ → f d = rightTranslationHom₄ X u := fun d u h => by
    show (q v)⁻¹ * ψ d * (q v)⁻¹⁻¹ = _
    rw [h]
    group
  have e1 : ∀ i, f (G.α v i) = rightTranslationHom₄ X (a v i) := fun i => hf _ _ (h1 v i).1
  have e2 : ∀ i, f (G.β v i) = rightTranslationHom₄ X (a' v i) := fun i => hf _ _ (h1 v i).2
  have e3 : ∀ j, f (G.z v j) = rightTranslationHom₄ X (ξ v j) := fun j => hf _ _
    ((flagFamily_ev_symm_apply G (fun w j => ψ (G.z w j)) v j).symm.trans ((h2 _).trans
      (flagFamily_ev_symm_apply G (fun w j => q w * rightTranslationHom₄ X (ξ w j) * (q w)⁻¹) v j)))
  obtain ⟨f0, g1, g2⟩ := exists_factor_of_generators_mem_range (hW.1 v).2.2.1 (rightTranslationHom₄ X) (regularEmbedding_injective X) (f := f)
    ((u1.comp_continuous continuous_subtype_val).comp (MulAut.conj (q v)⁻¹)) (fun i => ⟨_, (e1 i).symm⟩)
    (fun i => ⟨_, (e2 i).symm⟩) (fun j => ⟨_, (e3 j).symm⟩)
  exact ⟨f0, g1, fun i => regularEmbedding_injective X ((g2 _).trans (e1 i)), fun i => regularEmbedding_injective X ((g2 _).trans (e2 i)),
    fun j => regularEmbedding_injective X ((g2 _).trans (e3 j))⟩

theorem vertexGroups_surfaceGroup_of_unit_exponents : ClosedProfiniteNodalTheorem.Pre_Cut := by
  classical
  intro F _ _ _ _ _ _ k n G x hW h1 _ hz hU
  refine ⟨fun v => ⟨(hW.1 v).2.2.1.1, fun P _ _ a a' ξ hr => ?_⟩, presAll_of_wk_of_uni hW hz hU⟩
  choose Q i1 i2 b b' η hr' ho using fun w : Fin (G.r + 1) =>
    prescribedCuspOrders_holds (G.gv w) (G.nv w) (Nat.card P) Nat.card_pos (h1 w) (hW.1 w).2.1
  let A : ∀ w : Fin (G.r + 1), Fin (G.gv w) → P := Pi.mulSingle v a
  let A' : ∀ w : Fin (G.r + 1), Fin (G.gv w) → P := Pi.mulSingle v a'
  let Z : ∀ w : Fin (G.r + 1), Fin (G.nv w) → P := Pi.mulSingle v ξ
  have hA : ∀ w, rel (A w) (A' w) (Z w) = 1 := fun w => by
    by_cases h : w = v
    · subst h
      simpa only [A, A', Z, Pi.mulSingle_eq_same] using hr
    · simp [A, A', Z, Pi.mulSingle_eq_of_ne h, rel, Pi.one_def]
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_hom_vertexGroup_extending hW hU (X := P × ∀ w, Q w)
    (fun w i => (A w i, MonoidHom.mulSingle Q w (b w i))) (fun w i => (A' w i, MonoidHom.mulSingle Q w (b' w i)))
    (fun w j => (Z w j, MonoidHom.mulSingle Q w (η w j))) (fun w => Prod.ext
      ((map_surfaceRelator₂ (MonoidHom.fst P (∀ w, Q w)) _ _ _).trans (hA w))
      ((map_surfaceRelator₂ (MonoidHom.snd P (∀ w, Q w)) _ _ _).trans
        ((map_surfaceRelator₂ (MonoidHom.mulSingle Q w) _ _ _).symm.trans (by rw [hr', map_one]; rfl))))
    (m := Nat.card P) (fun w j => by
      rw [Prod.orderOf_mk, orderOf_injective (MonoidHom.mulSingle Q w) (Pi.mulSingle_injective w), ho]
      exact Nat.lcm_eq_right (orderOf_dvd_natCard _)) v
  have g2 : ∀ i, (MonoidHom.fst P _).comp f (G.α v i) = a i := fun i => by simp [f2, A]
  have g3 : ∀ i, (MonoidHom.fst P _).comp f (G.β v i) = a' i := fun i => by simp [f3, A']
  have g4 : ∀ j, (MonoidHom.fst P _).comp f (G.z v j) = ξ j := fun j => by simp [f4, Z]
  exact ⟨(MonoidHom.fst P _).comp f, ⟨f1.comp Prod.fst, g2, g3, g4⟩, fun t ⟨t1, t2, t3, t4⟩ =>
    MonoidHom.ext (hom_apply_eq_of_eq_on_surfaceGenerators (hW.1 v).2.2.1 t1 (f1.comp Prod.fst) (fun i => (t2 i).trans (g2 i).symm)
      (fun i => (t3 i).trans (g3 i).symm) (fun i => (t4 i).trans (g4 i).symm))⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups
