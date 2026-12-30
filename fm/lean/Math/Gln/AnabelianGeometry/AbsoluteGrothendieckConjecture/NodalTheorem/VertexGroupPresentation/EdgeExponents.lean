import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.FiniteQuotientsDensity

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n} {x : Fin n → F}

def flagCuspInVertexGroup (G : CuspidalGraphOfGroups F k n) (b : GraphFlag k n) : G.D (G.vx b) := G.z (G.vx b) ((G.ev (G.vx b)).symm ⟨b, rfl⟩)

theorem flagFamily_ev_symm_apply (G : CuspidalGraphOfGroups F k n) {T : Type} (f : ∀ w : Fin (G.r + 1), Fin (G.nv w) → T) (v : Fin (G.r + 1))
    (j : Fin (G.nv v)) : f (G.vx (G.ev v j).1) ((G.ev (G.vx (G.ev v j).1)).symm ⟨(G.ev v j).1, rfl⟩) = f v j := by
  have key : ∀ (b : GraphFlag k n) (v : Fin (G.r + 1)) (h : G.vx b = v),
      f (G.vx b) ((G.ev (G.vx b)).symm ⟨b, rfl⟩) = f v ((G.ev v).symm ⟨b, h⟩) := by
    intro b v h
    subst h
    rfl
  rw [key _ v (G.ev v j).2]
  exact congrArg (f v) ((G.ev v).symm_apply_apply j)

theorem procyclic_yD_eq_procyclic_zD (hW : HasCompatibleGeneratingSystems G x) (b : GraphFlag k n) : Cyc (G.yD b) = Cyc (flagCuspInVertexGroup G b) := by
  have h := (hW.1 (G.vx b)).2.2.2
  let j := (G.ev (G.vx b)).symm ⟨b, rfl⟩
  have e : yG G (G.vx b) j = G.yD b := Subtype.ext (by
    show G.y (G.ev (G.vx b) j).1 = G.y b
    rw [Equiv.apply_symm_apply])
  let π := Pi.evalMonoidHom (fun _ : Fin (G.nv (G.vx b)) => G.D (G.vx b)) j
  rw [← e]
  exact le_antisymm (grp_le_of_mem (grp_map_mem π (continuous_apply j) (h ▸ grp_self _ : yG G (G.vx b) ∈ Cyc _)))
    (grp_le_of_mem (grp_map_mem π (continuous_apply j) (h.symm ▸ grp_self _ : G.z (G.vx b) ∈ Cyc _)))

def satisfiesEdgeExponentRelations (G : CuspidalGraphOfGroups F k n) (P : Type) [Group P] (c : Fin k → ℕ) : Prop :=
  ∀ (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P), (∀ v : Fin (G.r + 1), IsLocallyConstant (φ v)) →
    G.Cmp φ s → ∀ e : Fin k,
      s e * φ _ (flagCuspInVertexGroup G (Sum.inl (e, false))) ^ c e * (s e)⁻¹ * φ _ (flagCuspInVertexGroup G (Sum.inl (e, true))) = 1

theorem exists_coprime_edgeExponents (hE : Exp_Cut) (hW : HasCompatibleGeneratingSystems G x) (P : Type) [Group P] [Finite P] :
    ∃ c : Fin k → ℕ, (∀ i : Fin k, (c i).Coprime (Nat.card P)) ∧ satisfiesEdgeExponentRelations G P c := by
  have h1 : ∀ b : GraphFlag k n, ∃ a : ℕ, a.Coprime (Nat.card P) ∧
      G.yD b * (flagCuspInVertexGroup G b ^ a)⁻¹ ∈ Cyc (flagCuspInVertexGroup G b ^ Nat.card P) := fun b => by
    have : CompactSpace (G.D (G.vx b)) := isCompact_iff_compactSpace.1 (hW.1 (G.vx b)).1.isCompact
    exact hE _ _ _ _ Nat.card_pos (procyclic_yD_eq_procyclic_zD hW b)
  choose a ha1 ha2 using h1
  choose c hc1 hc2 using fun e : Fin k =>
    exists_coprime_mul_modEq Nat.card_pos (ha1 (Sum.inl (e, false))) (ha1 (Sum.inl (e, true)))
  refine ⟨c, hc1, fun φ s hφ h e => conj_pow_mul_eq_one_of_coprime_card (ha1 _) (hc2 e) ?_⟩
  rw [← map_eq_pow_of_mem_procyclic_pow_card (hφ _) (ha2 _), ← map_eq_pow_of_mem_procyclic_pow_card (hφ _) (ha2 _)]
  exact h e

theorem exponents_of_edgeExponents (hx : ∀ e : Fin k, EdgeRelation G e) {P : Type} [Group P] {c : Fin k → ℕ} (h : satisfiesEdgeExponentRelations G P c) : EdgeExponentCondition G P c := by
  intro ψ hψ e
  have h1 := h (fun v => ψ.comp (G.D v).subtype) (fun e => ψ (G.t e))
    (fun v => hψ.comp_continuous continuous_subtype_val) (fun e => by
      have h2 := congrArg ψ (hx e)
      rw [map_mul, map_mul, map_mul, map_inv, map_one] at h2
      exact h2) e
  rw [map_mul, map_mul, map_mul, map_inv, map_pow]
  exact h1

theorem induces_iff_liesOver (hW : HasCompatibleGeneratingSystems G x) {P : Type} [Group P] (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P)
    (hφ : ∀ v : Fin (G.r + 1), IsLocallyConstant (φ v)) (ψ : F →* P) (q : Fin (G.r + 1) → P)
    (hψ : IsLocallyConstant ψ) :
    Ind G (fun v i => φ v (G.α v i)) (fun v i => φ v (G.β v i)) (fun b => φ _ (flagCuspInVertexGroup G b)) s ψ q ↔ G.Over φ s ψ q := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun v d => ?_, h3⟩
    refine hom_apply_eq_of_eq_on_surfaceGenerators (hW.1 v).2.2.1 (f := ψ.comp (G.D v).subtype) (f' := (MulAut.conj (q v)).toMonoidHom.comp (φ v))
      (hψ.comp_continuous continuous_subtype_val) ((hφ v).comp (MulAut.conj (q v))) (fun i => (h1 v i).1)
      (fun i => (h1 v i).2) (fun j => ?_) d
    have e1 := flagFamily_ev_symm_apply G (fun w j => ψ (G.z w j)) v j
    have e2 := flagFamily_ev_symm_apply G (fun w j => q w * φ w (G.z w j) * (q w)⁻¹) v j
    exact e1.symm.trans ((h2 _).trans e2)
  · rintro ⟨h1, h3⟩
    exact ⟨fun v i => ⟨h1 v _, h1 v _⟩, fun b => h1 _ (flagCuspInVertexGroup G b), h3⟩

theorem presAll_of_exists_of_unique (hE : Exp_Cut) (hW : HasCompatibleGeneratingSystems G x) (hx : ∀ e : Fin k, EdgeRelation G e)
    (hU : ∀ (P : Type) [Group P] [Finite P] (c : Fin k → ℕ), (∀ i : Fin k, (c i).Coprime (Nat.card P)) → EdgeExponentCondition G P c →
      Uni G P c) : PresAll G := by
  intro P _ _ φ s hφ h
  obtain ⟨c, hc, hd⟩ := exists_coprime_edgeExponents hE hW P
  obtain ⟨u, ⟨u1, u2, u3⟩, hu⟩ := hU P c hc (exponents_of_edgeExponents hx hd) (fun v i => φ v (G.α v i)) (fun v i => φ v (G.β v i))
    (fun b => φ _ (flagCuspInVertexGroup G b)) s ⟨fun v => by
      have e : (fun j : Fin (G.nv v) => φ _ (flagCuspInVertexGroup G (G.ev v j).1)) = fun j => φ v (G.z v j) :=
        funext fun j => flagFamily_ev_symm_apply G (fun w j => φ w (G.z w j)) v j
      rw [e, ← map_surfaceRelator₂, (hW.1 v).2.2.1.1, map_one], hd φ s hφ h⟩
  exact ⟨u, ⟨u1, u2, (induces_iff_liesOver hW φ s hφ _ _ u1).1 u3⟩,
    fun w ⟨w1, w2, w3⟩ => hu w ⟨w1, w2, (induces_iff_liesOver hW φ s hφ _ _ w1).2 w3⟩⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂
