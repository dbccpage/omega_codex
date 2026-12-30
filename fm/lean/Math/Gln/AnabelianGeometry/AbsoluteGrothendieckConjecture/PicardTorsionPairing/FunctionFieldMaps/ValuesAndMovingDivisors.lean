import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.FunctionValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.Classes

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Cv k}

theorem val_map_eq_val_of_comap_eq {a : X.F →+* Y.F} (ha : ∀ c : k, a (algebraMap k X.F c) = algebraMap k Y.F c)
    {W : Place k Y.F} {V : Place k X.F} (h : W.1.comap a = V.1) {f : X.F} (hf : 0 ≤ ord V f) :
    val W (a f) = val V f := by
  refine val_eq W ?_
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have h1 := val_spec V hf
  rw [← ha, ← map_sub, val_lt_one_iff]
  rw [val_lt_one_iff] at h1
  rcases h1 with h1 | h1
  · exact Or.inl (by rw [h1, map_zero])
  · refine Or.inr ?_
    rw [ps_ord h ht]
    have h2 := ps_e_pos h ht
    nlinarith

theorem exists_ne_zero_of_mapDomain_ne_zero {α β : Type} (b : α → β) (D : α →₀ ℤ) {V : β} (h : Finsupp.mapDomain b D V ≠ 0) :
    ∃ P : α, D P ≠ 0 ∧ b P = V := by
  classical
  obtain ⟨P, hP, e⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h))
  exact ⟨P, Finsupp.mem_support_iff.1 hP, e⟩

theorem ev_mapDomain_eq_ev_map_of_ord_eq_zero (a : X.F →ₐ[k] Y.F) {f : X.F} (h0 : f ≠ 0) (D : Dv k Y.F)
    (h : ∀ P : Place k Y.F, D P ≠ 0 → ord (ps_b a P) f = 0) :
    ev f (Finsupp.mapDomain (ps_b a) D) = ev (a f) D := by
  classical
  let φ : Place k X.F → k := fun V => if val V f = 0 then 1 else val V f
  have hφ : ∀ V : Place k X.F, φ V ≠ 0 := fun V => by
    by_cases e : val V f = 0
    · simp [φ, e]
    · simp [φ, e]
  have hv : ∀ P : Place k Y.F, D P ≠ 0 → φ (ps_b a P) = val (ps_b a P) f := fun P hP =>
    if_neg (val_ne_zero _ h0 (h P hP))
  have e1 : ev f (Finsupp.mapDomain (ps_b a) D) =
      (Finsupp.mapDomain (ps_b a) D).prod fun (V : Place k X.F) (n : ℤ) => φ V ^ n :=
    Finsupp.prod_congr fun V hV => by
      obtain ⟨P, hP, rfl⟩ := exists_ne_zero_of_mapDomain_ne_zero _ _ (Finsupp.mem_support_iff.1 hV)
      rw [hv P hP]
  rw [e1, Finsupp.prod_mapDomain_index (fun _ => zpow_zero _) fun V m n => zpow_add₀ (hφ V) m n]
  refine Finsupp.prod_congr fun P hP => ?_
  have hP' := Finsupp.mem_support_iff.1 hP
  rw [hv P hP', ← val_map_eq_val_of_comap_eq (a := a.toRingHom) a.commutes (ps_b_spec a P) (h P hP').ge]
  rfl

theorem rep_zero_of_isDiv₂ {f : X.F} {D : Dv k X.F} (h : IsDiv X f D) : Rep (0 : J X) D := by
  obtain ⟨x, hx⟩ := ((divisorClassRepresentation_holds k X).2.1 D).1 (deg_isDiv h)
  have e : x = 0 := (divisorClass_eq_iff_isDiv_sub_of_rep hx (show Rep (0 : J X) 0 from ⟨zero_mem _, rfl⟩)).2 ⟨f, by rwa [sub_zero]⟩
  rwa [e] at hx

theorem rep_nsmul₂ {x : J X} {D : Dv k X.F} (h : Rep x D) (n : ℕ) : Rep (n • x) (n • D) := by
  have := rep_zsmul h (n : ℤ)
  rwa [natCast_zsmul, natCast_zsmul] at this

theorem exists_rep_vanishing_on_finset (w : J X) (S : Finset (Place k X.F)) : ∃ W : Dv k X.F, Rep w W ∧ ∀ P ∈ S, W P = 0 := by
  obtain ⟨D, hD⟩ := exists_divisorClass_rep w
  obtain ⟨h, hh⟩ := approx S (fun _ => (0 : X.F)) fun V => -D V
  by_cases h0 : h = 0
  · exact ⟨D, hD, fun P hP => absurd (by rw [h0, sub_zero]) (hh P hP).1⟩
  have h1 := isDiv_dv_of_ne_zero (X := X) h0
  refine ⟨D + dv k h, ?_, fun P hP => ?_⟩
  · have := divisorClass_rep_add hD (rep_zero_of_isDiv₂ h1)
    rwa [add_zero] at this
  · have h2 := (hh P hP).2
    rw [sub_zero] at h2
    rw [Finsupp.add_apply, h1.2 P, h2, add_neg_cancel]

theorem conorm_apply_eq_zero_iff (a : X.F →ₐ[k] Y.F) (D : Dv k X.F) (P : Place k Y.F) :
    divisorConorm₂ a.toRingHom D P = 0 ↔ D (ps_b a P) = 0 := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm (ps_b a P)
  have h2 := ps_e_pos (ps_b_spec a P) ht
  rw [ps_con_over D (ps_b_spec a P) ht, mul_eq_zero, or_iff_right (by omega)]

theorem isDiv_conorm_of_pow_eq (a : X.F →ₐ[k] Y.F) {l : ℕ} (hl : l ≠ 0) {f : X.F} {D : Dv k X.F} (hf : IsDiv X f (l • D))
    {y : Y.F} (hy : y ^ l = a f) : IsDiv Y y (divisorConorm₂ a.toRingHom D) := by
  refine ⟨fun e => ?_, fun P => ?_⟩
  · rw [e, zero_pow hl] at hy
    exact hf.1 ((_root_.map_eq_zero a).1 hy.symm)
  have h1 := (con_isDiv (ps_cst a) hf).2 P
  rw [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, show a.toRingHom f = y ^ l from hy.symm, ord_pow] at h1
  exact mul_left_cancel₀ (show (l : ℤ) ≠ 0 by exact_mod_cast hl) h1

theorem rep_diff (P Q : Place k X.F) : ∃ z : J X, Rep z (Finsupp.single P 1 - Finsupp.single Q 1) := by
  refine ((divisorClassRepresentation_holds k X).2.1 _).1 ((mem_Dz_iff_deg_eq_zero _).1 ?_)
  unfold DegreeZeroDivisors₂
  rw [AddMonoidHom.mem_ker, map_sub, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single, sub_self]

end
end AbsoluteGrothendieck.PicTorsionPairing
