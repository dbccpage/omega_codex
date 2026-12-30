import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem dual_congr_of_forall_form_eq {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {z w : Y.Q} (e : ∀ m : Y.Q → ℂ_[p], IsZeroExtendedHom U m → m z = m w) {l} : IsPairingDual U z l → IsPairingDual U w l :=
  fun ⟨h, x, χ, l', c, u, d, a⟩ => ⟨h, x, χ, l', c, u, ⟨d.1, fun m o => (d.2 m o).trans (e m o)⟩, a⟩
theorem isotropicTowerHasNode_of (nm : DualsAreNorms) (t0 : T0) (t1 : T1) (en : UnipotentTowerCommonNode) : IsotropicTowerHasNode := by
  intro p _ Y X D ud is
  refine en p Y X D ud ⊤ ⟨isOpen_univ, fun _ _ _ _ => trivial⟩ fun O _ c k mk => ?_
  obtain ⟨vu, hm, ks, xp⟩ := ud.2.1 k mk
  obtain ⟨n, n0, q, mq, t⟩ := t1 p Y X O k ud.1 c.1 hm.1 vu ks xp
  refine ⟨n, n0, fun y my l d N _ oN le => ?_⟩
  have my' : q⁻¹ * y * q ∈ O := mul_mem (mul_mem (inv_mem mq) my) mq
  obtain ⟨a, b⟩ := (t _ rfl).1.2 (q⁻¹ * y * q)
  have e : (k ^ n * MulAut.conj q) (q⁻¹ * y * q) = (k ^ n) y := by
    rw [MulAut.mul_apply, MulAut.conj_apply]; congr 1; group
  rw [e] at a b
  replace a := a.2 my'
  replace b := b my'
  have hO : FrattiniTowerIntersection X O ≤ O := iInf_le _ 0
  have d' := dual_congr_of_forall_form_eq (w := (k ^ n) y * (q⁻¹ * y * q)⁻¹) (fun m o => by
    have e1 := o.2.2 _ (mul_mem a (inv_mem my)) _ my
    have e2 := o.2.2 _ (hO b) _ my'
    have e3 := o.2.2 _ mq _ my'
    have e4 := o.2.2 _ my _ mq
    rw [inv_mul_cancel_right] at e1 e2
    rw [show q * (q⁻¹ * y * q) = y * q by group] at e3
    linear_combination e2 - e1 + e4 - e3) d
  obtain ⟨V, l1, rfl⟩ : ∃ V ≤ O, N = V.subgroupOf O := ⟨N.map O.subtype, Subgroup.map_subtype_le _, (Subgroup.comap_map_eq_self_of_injective O.subtype_injective N).symm⟩
  have oV : IsOpen (V : Set Y.Q) := by
    have := c.1.isOpenEmbedding_subtypeVal.isOpenMap _ oN
    convert this using 1
    exact Set.ext fun x => ⟨fun m => ⟨⟨x, l1 m⟩, m, rfl⟩, fun ⟨_, m, r⟩ => r ▸ m⟩
  have hV : FrattiniTowerIntersection X O ≤ V := fun x m => le (show (⟨x, hO m⟩ : O) ∈ (FrattiniTowerIntersection X O).subgroupOf O from m)
  have hX := (t0 p Y X O ud.1 c.1).2.1 V oV hV
  obtain ⟨-, l', d₁, r⟩ := (nm p Y O V l1 oV _ (hV b)).2 l d'
  have : (V.subgroupOf V).FiniteIndex := by rw [Subgroup.subgroupOf_self]; infer_instance
  have cl := ((nm p Y V V le_rfl oV _ (hV b)).2 l' d₁).1
  exact ⟨_, cl.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun x m => is V oV _ (hX b) l' d₁ (show Subgroup.subgroupOfEquivOfLe l1 x ∈ (X V).subgroupOf V from hX m), r⟩
theorem universalNormDualClass_of (u2 : U2) (en : UnipotentTowerCommonNode) : UF' := fun p _ Y X D ud e ⟨W, w⟩ => en p Y X D ud W w.1 (u2 p Y X D ud e W w)
end ProPGrothendieck.SO.U
