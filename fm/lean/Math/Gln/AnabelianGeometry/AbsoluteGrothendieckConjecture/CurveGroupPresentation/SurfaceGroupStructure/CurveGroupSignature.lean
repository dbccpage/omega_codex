import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements

namespace AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
noncomputable section

theorem as_list {α : Type} {n : ℕ} (b : Fin n → α) (S S' : Finset α) (hb : Function.Injective b)
    (hS : ∀ V : α, V ∈ S ↔ ∃ c : Fin n, b c = V) (h : S ⊆ S') :
    ∃ (n' : ℕ) (b' : Fin (n + n') → α), Function.Injective b' ∧ (∀ V : α, V ∈ S' ↔ ∃ c : Fin (n + n'), b' c = V) ∧
      (fun c : Fin n => b' (Fin.castAdd n' c)) = b ∧ n + n' = S'.card := by
  classical
  let e := (S' \ S).equivFin.symm
  have hi : Function.Injective (Fin.append b fun c => (e c : α)) :=
    Fin.append_injective_iff.2 ⟨hb, Subtype.val_injective.comp e.injective, fun i j hij =>
      (Finset.mem_sdiff.1 (e j).2).2 (hij ▸ (hS _).2 ⟨i, rfl⟩)⟩
  have hm : ∀ V : α, V ∈ S' ↔ ∃ c, Fin.append b (fun c => (e c : α)) c = V := fun V => ⟨fun hV => by
    by_cases h' : V ∈ S
    · obtain ⟨c, rfl⟩ := (hS V).1 h'
      exact ⟨Fin.castAdd _ c, by simp⟩
    · exact ⟨Fin.natAdd _ (e.symm ⟨V, Finset.mem_sdiff.2 ⟨hV, h'⟩⟩), by simp⟩, by
    rintro ⟨c, rfl⟩
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simpa using h ((hS _).2 ⟨c, rfl⟩)
    · simpa using (Finset.mem_sdiff.1 (e c).2).1⟩
  refine ⟨_, _, hi, hm, funext fun c => by simp, ?_⟩
  have : S' = Finset.univ.image (Fin.append b fun c => (e c : α)) := by
    ext V
    simp [hm]
  conv_rhs => rw [this, Finset.card_image_of_injective _ hi]
  simp

theorem typeTheorem_of_openSubgroupHasType (hG : PuncturedLineGroup.GroupProperty) (hM : PuncturedLineGroup.MarkingTheorem) (hA : OpenSubgroupHasType) (hC : QuotientByCuspInertia) (hV : Cov_Cut)
    (hD : Dbl_Cut) (hK : OpenCurveCuspQuotient) (hL : CurveSurfaceGroup.Lay_Cut) (hN : Nu_Cut) : TypeTheorem := by
  intro k _ _ _ M _ _ _ _ _ F _ _ _ _ _ _ n b S ρ hk hb hρ
  classical
  obtain ⟨D, S', hS, hl⟩ := (hL k M).1 S
  have hrh := (hL k M).2 D S' hl
  let y : Fin D.card → k := fun c => D.equivFin.symm c
  have y1 : Function.Injective y := Subtype.val_injective.comp D.equivFin.symm.injective
  have y2 : ∀ a : k, a ∈ D ↔ ∃ c, y c = a := fun a =>
    ⟨fun h => ⟨D.equivFin ⟨a, h⟩, by simp [y]⟩, by rintro ⟨c, rfl⟩; exact (D.equivFin.symm c).2⟩
  have : Algebra.IsAlgebraic (RatFunc k) (AlgebraicClosure M) := Algebra.IsAlgebraic.trans _ M _
  have : IsAlgClosure (RatFunc k) (AlgebraicClosure M) := ⟨inferInstance, this⟩
  obtain ⟨F0, _, _, _, _, _, _, π, hπ⟩ := hG k (AlgebraicClosure M) _ y
  obtain ⟨ζ, ν, z1, z2, z3⟩ := hM k (AlgebraicClosure M) _ y F0 π hk y1 hπ
  obtain ⟨U, ρ', u1, u2, u3, u4⟩ := hV k M F0 _ y D S' π hl y2 hπ
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen u1).isCompact
  obtain ⟨n', b', b1, b2, b3, b4⟩ := as_list b S S' hb.1 hb.2 hS
  obtain ⟨cb, tb, d1, d2⟩ := hD k M F0 _ y S' π ζ ν U ρ' _ b' y1 (fun V => by
    rw [hl.2.1]
    exact or_congr_right ⟨fun ⟨a, ha, h⟩ => by obtain ⟨c, rfl⟩ := (y2 a).1 ha; exact ⟨c, h⟩,
      fun ⟨c, h⟩ => ⟨_, (y2 _).2 ⟨c, rfl⟩, h⟩⟩) hπ.1 hπ.2.1 z1 z2 u1 u3 ⟨b1, b2⟩
  obtain ⟨g1, α1, β1, x1, t1, t2, t3⟩ := hA F0 0 _ _ _ _ U _ cb tb (by omega) z3 u1 d1
  have h2 := hl.1
  have hpos : 0 < Module.finrank (RatFunc k) M := Module.finrank_pos
  obtain ⟨d, hd⟩ : ∃ d, D.card = d + 2 := ⟨D.card - 2, by omega⟩
  have e1 : Module.finrank (RatFunc k) M * (d + 1) + 2 = 2 * FunctionFieldAdelesRiemannRoch.gen k M + (n + n') := by
    rw [b4, ← hrh, hd]; rfl
  have e2 : 2 * g1 + (n + n') = Module.finrank (RatFunc k) M * (d + 1) + 2 := by
    rw [u2] at t3
    have e3 : ((D.card + 1 : ℕ) : ℤ) = d + 3 := by rw [hd]; push_cast; ring
    rw [e3] at t3
    zify at t3 ⊢
    linarith
  obtain rfl : g1 = FunctionFieldAdelesRiemannRoch.gen k M := by omega
  have e4 : 1 ≤ Module.finrank (RatFunc k) M * (d + 1) := Nat.mul_pos hpos d.succ_pos
  have e5 : 1 ≤ n + n' := by
    obtain ⟨j, -⟩ := d1 0 1
    exact j.pos
  obtain ⟨ε, n1, n2⟩ := hN k M U _ _ α1 β1 x1 b' S' ρ' e5 (by omega) t2 b1 b2 u4.1 u4.2.1
    (fun γ h => (u4.2.2 γ).2 h) (d2 x1 t1)
  obtain ⟨q, q1, q2, q3⟩ := hK k M F U S S' ρ ρ' n n' b' x1 hρ u4 ⟨b1, b2⟩ (b3 ▸ hb) (d2 x1 t1)
  refine ⟨_, _, _, ε, hC U F _ n n' α1 β1 x1 q t2 q2, b3 ▸ q3, n1, fun c => ?_⟩
  obtain ⟨γ, g1, g2⟩ := n2 (Fin.castAdd n' c)
  exact ⟨γ, congrFun b3 c ▸ g1, q1 γ ▸ q.map_isConj g2⟩

end
end AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
