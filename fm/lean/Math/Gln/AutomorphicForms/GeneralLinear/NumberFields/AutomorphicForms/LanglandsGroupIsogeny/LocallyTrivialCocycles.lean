import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CharacterFactorisation

open Filter Topology Function
open ModelCorollaries.Statement (Rep)
open Subgroup (zpowers)

noncomputable section
namespace GeneralLinearForms.Unique
open CharacterStabilisers CorP CutP
namespace ShaLocallyTrivialCocycle

variable {G : Cpt} {A : Subgroup G} [A.Normal] {X Y : Subgroup (CircleCharacters A)} {z : G → A} (AZ : A ≤ IdentityComponentCentre₂ G)
  (co : ∀ g h, ∀ χ ∈ X, χ (z (g * h)) = χ (z g) * act g⁻¹ χ (z h))
  (lc : ∀ g, ∀ x ∈ G0 G, ∃ y ∈ G0 G, z g * (g * x) * (y * (g * x) * y⁻¹)⁻¹ ∈ ann X)

omit [A.Normal] in
include AZ lc in
theorem loc {H : Subgroup G} (o : IsOpen (H : Set G)) {χ} (m : χ ∈ X) (r : Realised H χ) {g} (h : g ∈ H) : χ (z g) = 1 := by
  obtain ⟨d, ρ, i, c⟩ := r
  obtain ⟨x, hx, ne⟩ := dagger o i ⟨g, h⟩
  obtain ⟨y, hy, k⟩ := lc g x hx
  have t (a : A) (p : H) : tr ρ (⟨a, G0_le o (AZ a.2).1⟩ * p) = χ a * tr ρ p := by rw [tr, val_mul, c a _ rfl]; simp [tr]
  have e := t ⟨_, Subgroup.map_subtype_le _ k⟩ (⟨y, G0_le o hy⟩ * (⟨g, h⟩ * x) * (⟨y, G0_le o hy⟩)⁻¹)
  rw [(isCh_tr_rep ρ).conj, mem_ann.1 k χ m] at e
  refine Circle.ext (mul_right_cancel₀ ne ((t _ _).symm.trans (Eq.trans (congrArg _ (Subtype.ext ?_)) e)))
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right]

include AZ co lc in
theorem piece (l : Y ≤ X) (st : Stable Y) {U θ} (pc : Piece Y U θ) : ∃ t : CircleCharacters A →* Circle, ∀ g ∈ U, ∀ y ∈ Y, θ y (z g) = t (act g⁻¹ (θ y)) / t (θ y) := by
  have oU := piece_open pc
  obtain ⟨U₀, u, o, -, eU, pc⟩ := pc
  have UU : U₀ ≤ U := eU ▸ le_sup_right
  have uU : u ∈ U := eU ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers u)
  obtain ⟨t, ht⟩ := factor (MonoidHom.mk' (fun y : Y => act u⁻¹ (θ y) / θ y) fun y y' => by
      rw [Subgroup.coe_mul, (pc _ y.2).2.1 _ y'.2]; exact mul_div_mul_comm (act _ (θ y)) (act _ (θ y')) _ _)
    (MonoidHom.mk' (fun y : Y => θ y (z u)) fun y y' => by rw [Subgroup.coe_mul, (pc _ y.2).2.1 _ y'.2]; rfl) fun y e =>
    loc AZ lc oU (l (pc _ y.2).1) ((pc _ y.2).2.2.2.2 U UU le_rfl (eU.le.trans (sup_le (Subgroup.zpowers_le.2 (inv_mem_iff (H := fix (θ y)).1 (div_eq_one.1 e)))
      (pc _ y.2).2.2.2.1))) uU
  have z0 (g) (m : g ∈ U₀) (y) (hy : y ∈ Y) : θ y (z g) = t (act g⁻¹ (θ y)) / t (θ y) := by
    rw [(pc y hy).2.2.2.1 _ (inv_mem m), div_self', loc AZ lc o (l (pc _ hy).1) ((pc _ hy).2.2.2.2 U₀ le_rfl UU (pc _ hy).2.2.2.1) m]
  let W : Subgroup G :=
    { carrier := {g | g ∈ U ∧ ∀ y ∈ Y, θ y (z g) = t (act g⁻¹ (θ y)) / t (θ y)}
      one_mem' := ⟨one_mem _, z0 1 (one_mem _)⟩
      mul_mem' := fun {g h} a b => ⟨mul_mem a.1 b.1, fun y hy => by
        have := b.2 _ (st g⁻¹ y hy)
        rw [(pc y hy).2.2.1 _ (inv_mem a.1), act_act, ← mul_inv_rev] at this
        rw [co _ _ _ (l (pc _ hy).1), a.2 y hy, this, mul_comm, div_mul_div_cancel]⟩
      inv_mem' := fun {g} a => ⟨inv_mem a.1, fun y hy => by
        have := a.2 _ (st g y hy)
        rw [(pc y hy).2.2.1 _ a.1, act_act, inv_mul_cancel, act_one] at this
        have e := co g⁻¹ g _ (l (pc _ hy).1)
        rw [inv_mul_cancel, z0 1 (one_mem _) y hy, inv_one, act_one, div_self', inv_inv, this] at e
        rw [eq_inv_of_mul_eq_one_left e.symm, inv_div, inv_inv]⟩ }
  have : U ≤ W := eU.le.trans (sup_le (Subgroup.zpowers_le.2 ⟨uU, fun y hy => (ht ⟨y, hy⟩).symm.trans (map_div t ..)⟩) fun g m => ⟨UU m, z0 g m⟩)
  exact ⟨t, fun g m => (this m).2⟩

include AZ co lc in
theorem cores (l : Y ≤ X) (st : Stable Y) {U θ} (pc : Piece Y U θ) : ∃ τ : Y →* Circle, ∀ g (y : Y), trc U θ y (z g) = τ ⟨_, st g⁻¹ y y.2⟩ / τ y := by
  obtain ⟨t, ht⟩ := piece AZ co lc l st pc
  have : Fintype (G ⧸ U) := @Fintype.ofFinite _ (U.quotient_finite_of_isOpen (piece_open pc))
  obtain ⟨U₀, u, -, -, -, pc⟩ := pc
  let s (r : G) (y : CircleCharacters A) := t (θ (act r⁻¹ y)) / act r (θ (act r⁻¹ y)) (z r)
  refine ⟨MonoidHom.mk' (fun y => ∏ x : G ⧸ U, s x.out y) fun y y' => ?_, fun g y => ?_⟩
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [s, Subgroup.coe_mul, act_mul, (pc _ (st _ _ y.2)).2.1 _ (st _ _ y'.2), map_mul, MonoidHom.mul_apply, mul_div_mul_comm]
  · show _ = (∏ x : G ⧸ U, s x.out (act g⁻¹ y)) / ∏ x : G ⧸ U, s x.out y
    rw [corestriction_apply₃, ← Equiv.prod_comp (MulAction.toPerm g⁻¹) fun x : G ⧸ U => s x.out (act g⁻¹ y), ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    have w := out_mem U g x
    show _ = s (g⁻¹ • x).out _ / _
    generalize (g⁻¹ • x).out = r' at w
    generalize x.out = r at w
    have m := st r⁻¹ _ y.2
    have n := l (st r _ (pc _ m).1)
    have e := co r (r⁻¹ * g * r') _ n
    have k : θ (act r'⁻¹ (act g⁻¹ y)) = act (r⁻¹ * g * r')⁻¹ (θ (act r⁻¹ y)) := by rw [← (pc _ m).2.2.1 _ (inv_mem w)]; simp [act_act, mul_assoc]
    rw [act_act, inv_mul_cancel, act_one, ht _ w _ m, show r * (r⁻¹ * g * r') = g * r' by group, co _ _ _ n, act_act,
      show g⁻¹ * r = r' * (r⁻¹ * g * r')⁻¹ by group, ← act_act, ← k] at e
    rw [eq_div_of_mul_eq' e]
    simp only [s, div_eq_mul_inv, mul_inv, inv_inv]
    ac_rfl
end ShaLocallyTrivialCocycle
open ShaLocallyTrivialCocycle

theorem locallyTrivialCocycleTrivial_of_dual (h44 : St_dual) : LocallyTrivialCocycleTrivial := by
  intro G A _ X z gd co lc
  classical
  obtain ⟨cA, AZ, c, h⟩ := id gd
  have st := good_stable gd
  have : CompactSpace A := isCompact_iff_compactSpace.1 cA.isCompact
  obtain ⟨b, hb⟩ := common (fun (χ : X) (b : A) => ∀ g, χ.1 (z g) = act g⁻¹ χ.1 b / χ.1 b)
    (fun χ => closed_all fun g => isClosed_eq continuous_const ((c _ (st _ _ χ.2)).div' (c _ χ.2))) fun s => by
    obtain ⟨Y, l, sY, tY, n, U, θ, pc, e⟩ := h (s.image (·.1)) fun χ m => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m; exact i.2
    choose τ hτ using fun k => cores AZ co lc l tY (pc k)
    obtain ⟨b, hb⟩ := (h44 (G.sub A cA) Y fun y m => c y (l m)).1 (∏ k, τ k)
    refine ⟨b, fun χ m g => ?_⟩
    have m := sY _ (Finset.mem_image_of_mem _ m)
    rw [← show _ = χ.1 b from hb ⟨_, m⟩, ← show _ = act g⁻¹ χ.1 b from hb ⟨_, tY g⁻¹ _ m⟩, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply, ← Finset.prod_div_distrib]
    conv_lhs => rw [← e _ m, MonoidHom.finsetProd_apply]
    exact Finset.prod_congr rfl fun k _ => hτ k g ⟨_, m⟩
  refine ⟨b, b.2, fun g => ?_⟩
  rw [show b.1 * (z g * g) * b.1⁻¹ * g⁻¹ = (b * z g * (MulAut.conjNormal g⁻¹⁻¹ b)⁻¹ : A) by simp [mul_assoc]]
  refine mem_ann.2 fun χ m => ?_
  rw [map_mul, map_mul, map_inv, hb ⟨χ, m⟩ g, ← act_apply]
  simp

end GeneralLinearForms.Unique
