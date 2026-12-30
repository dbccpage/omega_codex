import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Corestriction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CharacterExtension.CircleDivisible

open Filter Topology Function
open ModelCorollaries.Statement (Rep)
open Subgroup (zpowers)

noncomputable section
namespace GeneralLinearForms.Unique
open FullP CosetP CharacterStabilisers
namespace CutP

theorem factor {W B : Type} [Group W] [CommGroup B] (δ : W →* B) (f : W →* Circle) (h : ∀ w, δ w = 1 → f w = 1) : ∃ t : B →* Circle, ∀ w, t (δ w) = f w := by
  obtain ⟨t, e, -⟩ := GeneralLinearForms.Proofs₂.CircleDivisible.main B δ.range ⊥
    (δ.rangeRestrict.liftOfSurjective δ.rangeRestrict_surjective ⟨f, fun w m => h w (congrArg Subtype.val m)⟩) fun x m => by
      rw [show x = 1 from Subtype.ext m, map_one]
  exact ⟨t, fun w => (e (δ.rangeRestrict w)).trans (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _)⟩

theorem common {Z ι : Type} [TopologicalSpace Z] [CompactSpace Z] (C : ι → Z → Prop) (c : ∀ i, IsClosed {z | C i z})
    (h : ∀ s : Finset ι, ∃ z, ∀ i ∈ s, C i z) : ∃ z, ∀ i, C i z := by
  simpa [Set.Nonempty] using CompactSpace.iInter_nonempty c fun s => by simpa [Set.Nonempty] using h s

theorem closed_all {Z : Type} {ι : Sort*} [TopologicalSpace Z] {C : ι → Z → Prop} (c : ∀ i, IsClosed {z | C i z}) : IsClosed {z | ∀ i, C i z} := by
  rw [Set.ofPred_forall]; exact isClosed_iInter c

variable {G : Cpt} {A : Subgroup G} [A.Normal]
theorem piece_open {Y : Subgroup (CircleCharacters A)} {U θ} (h : Piece Y U θ) : IsOpen (U : Set G) := by
  obtain ⟨U₀, u, o, -, rfl, -⟩ := h
  exact Subgroup.isOpen_mono le_sup_right o
end CutP
open CutP

theorem s_cut (h44 : St_dual) (h47 : St_piece) (h48 : St_cor) : St_cut := by
  intro G G' Γ _ γ γ' S hS Φ al Q A nA X up gd
  classical
  have h := al.1
  have st := good_stable gd
  obtain ⟨-, cA, AZ, ΦQ, AQ, onto, sg⟩ := id up
  obtain ⟨F, hF⟩ := common (fun (i : X × X) (F : G × G' → CircleCharacters A → Circle) => ∀ p ∈ Q, F p (i.1 * i.2) = F p i.1 * F p i.2 ∧
      (∀ q ∈ Q, F (p * q) i.1 = F p i.1 * F q (act p.1⁻¹ i.1)) ∧ (∀ a : A, p = (a.1, 1) → F p i.1 = i.1.1 a) ∧ (Sig S Φ p → act p.1 i.1.1 = i.1 → F p i.1 = 1))
    (fun i => closed_all fun p => closed_all fun _ => (isClosed_eq (by fun_prop) (by fun_prop)).inter <|
      (closed_all fun q => closed_all fun _ => isClosed_eq (by fun_prop) (by fun_prop)).inter <|
      (closed_all fun q => closed_all fun _ => isClosed_eq (by fun_prop) (by fun_prop)).inter
      (closed_all fun q => closed_all fun _ => isClosed_eq (by fun_prop) (by fun_prop))) fun s => by
    obtain ⟨Y, -, sY, tY, n, U, θ, pc, e⟩ := gd.2.2.2 (s.image (·.1.1) ∪ s.image (·.2.1)) fun χ m => by
      rcases Finset.mem_union.1 m with m | m <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m <;> exact Subtype.prop _
    choose F hF using fun k => h48 G G' Γ γ γ' S hS Φ al Q A (U k) Y (θ k) up tY (piece_open (pc k)) (h47 G G' Γ γ γ' S hS Φ al Q A Y _ _ up tY (pc k))
    refine ⟨fun p y => ∏ k, F k p y, fun i m p pQ => ?_⟩
    have m1 := sY _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ m))
    have m2 := sY _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))
    have H (k) := hF k p pQ trivial _ m1
    simp only [← Finset.prod_mul_distrib]
    refine ⟨Finset.prod_congr rfl fun k _ => (H k).1 _ m2, fun q qQ => Finset.prod_congr rfl fun k _ => (H k).2.1 q qQ trivial, fun a ea => ?_,
      fun s f => Finset.prod_eq_one fun k _ => (H k).2.2.2 s f⟩
    conv_rhs => rw [← e _ m1, MonoidHom.finsetProd_apply]
    exact Finset.prod_congr rfl fun k _ => (H k).2.2.1 a ea
  have co {p q} (m : p ∈ Q) (n : q ∈ Q) {y} (hy : y ∈ X) : F (p * q) y = F p y * F q (act p.1⁻¹ y) := (hF (⟨y, hy⟩, 1) p m).2.1 q n
  have ev (a : A) {y} (hy : y ∈ X) : F (a.1, 1) y = y a := (hF (⟨y, hy⟩, 1) _ (AQ _ a.2)).2.2.1 a rfl
  have si {p} (m : p ∈ Q) (s : Sig S Φ p) {y} (hy : y ∈ X) (f : p.1 ∈ fix y) : F p y = 1 := (hF (⟨y, hy⟩, 1) p m).2.2.2 s f
  have one {y} (hy : y ∈ X) : F 1 y = 1 := (ev 1 hy).trans (map_one _)
  let Q' : Subgroup (G × G') :=
    { carrier := {p | p ∈ Q ∧ ∀ y ∈ X, F p y = 1}
      one_mem' := ⟨one_mem _, fun _ => one⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun y hy => by rw [co a.1 b.1 hy, a.2 y hy, b.2 _ (st _ _ hy), mul_one]⟩
      inv_mem' := fun a => ⟨inv_mem a.1, fun y hy => by
        have := co (inv_mem a.1) a.1 hy
        rwa [inv_mul_cancel, one hy, a.2 _ (st _ _ hy), mul_one, eq_comm] at this⟩ }
  have ΦQ' : Φ ≤ Q' := fun p m => ⟨ΦQ m, fun y hy => si (ΦQ m) (sig_Φ hS h m) hy (act_G0 AZ (G0_Φ hS h m) y)⟩
  have AQ' (a : A) : (a.1, 1) ∈ Q' ↔ a.1 ∈ ann X := (and_iff_right (AQ _ a.2)).trans ((forall₂_congr fun y hy => by rw [ev a hy]).trans mem_ann.symm)
  have dec (p) (m : p ∈ Q) : ∃ b : A, (b.1, 1) * p ∈ Q' ∧ Sig S Φ ((b.1, 1) * p) := by
    obtain ⟨a, ha, s⟩ := sg p m
    have n := mul_mem (AQ a ha) m
    generalize e : (a, 1) * p = σ at s n
    obtain ⟨t, ht⟩ := factor (MonoidHom.mk' (fun y : X => act σ.1⁻¹ y.1 / y.1) fun y y' => mul_div_mul_comm (act _ y.1) (act _ y'.1) _ _)
      (MonoidHom.mk' (fun y : X => F σ y) fun y y' => (hF (y, y') σ n).1) fun y e => si n s y.2 (inv_mem_iff.1 (div_eq_one.1 e))
    obtain ⟨b, hb⟩ := (h44 (G.sub A cA) X gd.2.2.1).1 (t.comp X.subtype)
    have bQ := AQ _ b.2
    refine ⟨b * MulAut.conjNormal σ.1 b⁻¹ * ⟨a, ha⟩, ?_⟩
    rw [show ((b * MulAut.conjNormal σ.1 b⁻¹ * ⟨a, ha⟩ : A).1, (1 : G')) * p = (b.1, 1) * σ * (b.1, 1)⁻¹ by subst e; ext <;> simp [mul_assoc]]
    refine ⟨⟨mul_mem (mul_mem bQ n) (inv_mem bQ), fun y hy => ?_⟩, sig_conj hS s (upto_le hS h up bQ)⟩
    have e1 : F σ y = (act σ.1⁻¹ y / y) b := (ht ⟨y, hy⟩).symm.trans (hb ⟨_, div_mem (st _ _ hy) hy⟩)
    rw [mul_assoc, co bQ (mul_mem n (inv_mem bQ)) hy, act_G0 AZ (inv_mem (AZ b.2).1), co n (inv_mem bQ) hy, ev b hy, e1,
      show ((b.1, 1)⁻¹ : G × G') = ((b⁻¹).1, 1) by simp, ev _ (st _ _ hy), ← mul_assoc]
    simp
  have le : ann X ≤ A := Subgroup.map_subtype_le _
  refine ⟨Q', ⟨fun a m g => ?_⟩, ?_, le.trans AZ, ΦQ', fun a m => (AQ' ⟨a, le m⟩).2 m, fun g => ?_, fun p m => ?_⟩
  · refine (mem_ann (a := MulAut.conjNormal g ⟨a, le m⟩)).2 fun χ hχ => ?_
    simpa [act_apply] using (mem_ann (a := ⟨a, le m⟩)).1 m _ (st g⁻¹ χ hχ)
  · refine cA.isClosedMap_subtype_val _ ?_
    convert closed_all (Z := A) fun χ => closed_all fun m : χ ∈ X => isClosed_eq (gd.2.2.1 χ m) (continuous_const (y := 1))
    ext; simp
  · obtain ⟨g', m⟩ := onto g
    obtain ⟨b, n, -⟩ := dec _ m
    obtain ⟨b', k⟩ := Φ_G0 hS h (AZ b.2).1
    exact ⟨_, by simpa using mul_mem (inv_mem (ΦQ' k)) n⟩
  · obtain ⟨b, n, s⟩ := dec p m.1
    exact ⟨b, (AQ' b).1 ((mul_mem_cancel_right m).1 n), s⟩

end GeneralLinearForms.Unique
