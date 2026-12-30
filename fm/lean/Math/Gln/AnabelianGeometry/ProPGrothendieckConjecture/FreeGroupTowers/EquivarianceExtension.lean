import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

example : (∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (A B : BranchedGaloisCover k G) (p : ℕ) [Fact p.Prime] (_ : k →+* Qb p), Cof p A →
    ∀ (f : A.KK ≃+* B.KK) (κ : MulAut G), (∀ c, f (algebraMap k _ c) ∈ Set.range (algebraMap k B.KK)) →
    (∃ D : OpenSubgroup G, ∀ v ∈ D, (A.af v).trans f = f.trans (B.af (κ v))) → ∀ d, (A.af d).trans f = f.trans (B.af (κ d))) ↔ allEquivarianceExtension := by
  constructor
  · rintro h p _ k _ _ _ G _ _ _ _ _ _ ⟨ι⟩ D T T' σ τ κ hD hT hc he d z
    exact RingEquiv.congr_fun (h k G T T' p ι hT τ κ (fun c => ⟨_, (hc c).symm⟩)
      ⟨⟨D, hD⟩, fun v hv => RingEquiv.ext (he v hv)⟩ d) z
  · rintro h k _ _ _ G _ _ _ _ _ _ A B p _ ι hA f κ hc ⟨D, he⟩ d
    choose σ hσ using hc
    exact RingEquiv.ext (h p k G ⟨ι⟩ D A B σ f κ D.isOpen hA (fun c => (hσ c).symm)
      (fun v hv => RingEquiv.congr_fun (he v hv)) d)

theorem eq_self_of_commutes_openSubgroup {p : ℕ} [Fact p.Prime] {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (hι : Nonempty (k →+* Qb p)) (T : BranchedGaloisCover k G)
    (hT : Cof p T) {W : Subgroup G} (hW : IsOpen (W : Set G)) (θ : T.KK →ₐ[k] T.KK)
    (h : ∀ v ∈ W, ∀ z, θ (T.af v z) = T.af v (θ z)) (y : T.KK) : θ y = y := by
  obtain ⟨V, hV, op, -, Q, _, _, _, _, _, _, g, a, b, q, T1, i, sg, -, qs, fu, qu, -⟩ := hT (W ⊓ towerStabilizer T y) (hW.inter (T.lin.2 y))
  obtain ⟨z, hz⟩ := (qu.2 y).2 fun v _ => (hV v.2).2
  have e := allEquivariantEmbeddingUnique_holds inQ p k Q a b G sg hι T1 T V q (θ.comp i) i fu op
    (by rw [MonoidHom.range_eq_top.2 qs]; exact isOpen_univ) fun v w => ⟨by
      show θ (i _) = T.af v (θ (i w))
      rw [qu.1, h _ (hV v.2).1], qu.1 v w⟩
  rw [← hz]
  exact AlgHom.congr_fun e z

theorem allEquivarianceExtension_holds : allEquivarianceExtension := by
  intro p _ k _ _ _ G _ _ _ _ _ _ hι D T T' σ τ κ hD hT hc he d z
  let θ : T.KK →ₐ[k] T.KK :=
    { ((((T.af d).trans τ).trans (T'.af (κ d)⁻¹)).trans τ.symm : T.KK ≃+* T.KK).toRingHom with
      commutes' := fun c => by
        show τ.symm (T'.af (κ d)⁻¹ (τ (T.af d _))) = _
        rw [T.lin.1, hc, T'.lin.1, ← hc, τ.symm_apply_apply] }
  have hθ : ∀ w, τ (θ w) = T'.af (κ d)⁻¹ (τ (T.af d w)) := fun w => τ.apply_symm_apply _
  have e := eq_self_of_commutes_openSubgroup hι T hT (isOpen_normalCore_of_isOpen₆ D hD) θ (fun v hv w => τ.injective (by
    have h1 : T.af d (T.af v w) = T.af (d * v * d⁻¹) (T.af d w) := by
      rw [← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul, inv_mul_cancel_right]
    rw [he v (D.normalCore_le hv), hθ, hθ, h1, he _ (hv d), ← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul]
    simp [mul_assoc])) z
  have h2 := hθ z
  rw [e] at h2
  rw [h2, ← branchedGaloisCover_action_mul]
  simp

end ProPGrothendieck.FreeGroupTowers
