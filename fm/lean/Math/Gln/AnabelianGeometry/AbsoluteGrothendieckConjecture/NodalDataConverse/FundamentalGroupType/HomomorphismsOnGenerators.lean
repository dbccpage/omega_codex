import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem monoidHom_map_surfaceRelation {G H : Type} [Group G] [Group H] (f : G →* H) {g n : ℕ} (α β : Fin g → G) (x : Fin n → G) :
    f (rel α β x) = rel (fun j => f (α j)) (fun j => f (β j)) fun c => f (x c) := by
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv]

variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)]
  {F : Type} [Group F] [TopologicalSpace F] {y : ∀ v : Fin (S.r + 1), S.Fa v → D v}
  {α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v} {i : ∀ v : Fin (S.r + 1), D v →* F} {t : Fin k → F}

def flagGroupGenerator (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (i : ∀ v : Fin (S.r + 1), D v →* F) (b : GraphFlag k n) : F :=
  i (S.vx b) (y (S.vx b) ⟨b, rfl⟩)

theorem flagGroupGenerator_eq (v : Fin (S.r + 1)) (b : S.Fa v) : flagGroupGenerator y i b.1 = i v (y v b) := by
  obtain ⟨b, rfl⟩ := b
  rfl

theorem vertex_relation_map_eq_one (hV : ProPVertexGroupsMarked p y α β) {P : Type} [Group P] (ψ : F →* P) (v : Fin (S.r + 1)) :
    rel (fun j => ψ (i v (α v j))) (fun j => ψ (i v (β v j))) (fun j => ψ (flagGroupGenerator y i (S.ev v j).1)) = 1 := by
  have h := monoidHom_map_surfaceRelation (ψ.comp (i v)) (α v) (β v) fun j => y v (S.ev v j)
  rw [(hV v).2.2.2.1, map_one] at h
  simp only [flagGroupGenerator_eq]
  exact h.symm

theorem edge_relation_map_eq_one (hU : IsProPFundamentalGroup p y i t) {P : Type} [Group P] (ψ : F →* P) (e : Fin k) :
    ψ (t e) * ψ (flagGroupGenerator y i (Sum.inl (e, false))) * (ψ (t e))⁻¹ * ψ (flagGroupGenerator y i (Sum.inl (e, true))) = 1 := by
  rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_one ψ]
  exact congrArg ψ (hU.2.1 e)

theorem exists_hom_of_values_on_generators (hV : ProPVertexGroupsMarked p y α β) (hU : IsProPFundamentalGroup p y i t) {P : Type} [Group P] [Finite P] (hp : IsPGroup p P)
    (a b : ∀ v : Fin (S.r + 1), Fin (S.gv v) → P) (ξ : GraphFlag k n → P) (s : Fin k → P)
    (h1 : ∀ v, rel (a v) (b v) (fun j => ξ (S.ev v j).1) = 1)
    (h2 : ∀ e, s e * ξ (Sum.inl (e, false)) * (s e)⁻¹ * ξ (Sum.inl (e, true)) = 1) :
    ∃ (ψ : F →* P) (q : Fin (S.r + 1) → P), IsLocallyConstant ψ ∧ q 0 = 1 ∧
      (∀ v j, ψ (i v (α v j)) = q v * a v j * (q v)⁻¹) ∧ (∀ v j, ψ (i v (β v j)) = q v * b v j * (q v)⁻¹) ∧
      (∀ c, ψ (flagGroupGenerator y i c) = q (S.vx c) * ξ c * (q (S.vx c))⁻¹) ∧
      ∀ e, ψ (t e) = q (S.vt e) * s e * (q (S.vo e))⁻¹ := by
  choose φ f1 f2 f3 f4 using fun v => ((hV v).2.2.2.2 P hp (a v) (b v) _ (h1 v)).exists
  have f5 : ∀ v (c : S.Fa v), φ v (y v c) = ξ c.1 := fun v c => by
    obtain ⟨j, rfl⟩ := (S.ev v).surjective c
    exact f4 v j
  obtain ⟨⟨ψ, q⟩, a1, a2, a3, a4⟩ := (hU.2.2 P hp φ s f1 fun e => by rw [f5, f5]; exact h2 e).exists
  exact ⟨ψ, q, a1, a2, fun v j => by rw [← f2]; exact a3 v _, fun v j => by rw [← f3]; exact a3 v _,
    fun c => by rw [← f5 (S.vx c) ⟨c, rfl⟩]; exact a3 _ _, a4⟩

theorem hom_eq_and_conjugator_eq_one_of_generators (hV : ProPVertexGroupsMarked p y α β) (hU : IsProPFundamentalGroup p y i t) {P : Type} [Group P] [Finite P] (hp : IsPGroup p P)
    (ψ κ : F →* P) (q : Fin (S.r + 1) → P) (hψ : IsLocallyConstant ψ) (hκ : IsLocallyConstant κ) (h0 : q 0 = 1)
    (h1 : ∀ v j, ψ (i v (α v j)) = q v * κ (i v (α v j)) * (q v)⁻¹)
    (h2 : ∀ v j, ψ (i v (β v j)) = q v * κ (i v (β v j)) * (q v)⁻¹)
    (h3 : ∀ c, ψ (flagGroupGenerator y i c) = q (S.vx c) * κ (flagGroupGenerator y i c) * (q (S.vx c))⁻¹)
    (h4 : ∀ e, ψ (t e) = q (S.vt e) * κ (t e) * (q (S.vo e))⁻¹) : ψ = κ ∧ q = 1 := by
  have hl : ∀ v, IsLocallyConstant (κ.comp (i v)) := fun v => hκ.comp_continuous (hU.1 v)
  have hv : ∀ v d, ψ (i v d) = q v * κ (i v d) * (q v)⁻¹ := fun v d => by
    have := ((hV v).2.2.2.2 P hp _ _ _ (vertex_relation_map_eq_one (i := i) hV ψ v)).unique (y₁ := ψ.comp (i v))
      (y₂ := (MulAut.conj (q v)).toMonoidHom.comp (κ.comp (i v)))
      ⟨hψ.comp_continuous (hU.1 v), fun _ => rfl, fun _ => rfl, fun j => congrArg ψ (flagGroupGenerator_eq v _).symm⟩
      ⟨(hl v).comp (MulAut.conj (q v)), fun j => (h1 v j).symm, fun j => (h2 v j).symm, fun j => by
        rw [h3, (S.ev v j).2, flagGroupGenerator_eq]; rfl⟩
    exact DFunLike.congr_fun this d
  have := (hU.2.2 P hp (fun v => κ.comp (i v)) (fun e => κ (t e)) hl (edge_relation_map_eq_one hU κ)).unique (y₁ := (ψ, q))
    (y₂ := (κ, 1)) ⟨hψ, h0, hv, h4⟩ ⟨hκ, rfl, fun v d => by simp, fun e => by simp⟩
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end
end AbsoluteGrothendieck.NodalDataConverse
