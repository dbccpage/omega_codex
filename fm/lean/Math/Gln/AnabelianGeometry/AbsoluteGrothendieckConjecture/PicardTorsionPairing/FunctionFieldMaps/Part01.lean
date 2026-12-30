import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.FunctionFieldMaps.ValuesAndMovingDivisors

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Cv k}

theorem nd_two (a : X.F →ₐ[k] Y.F) {y : Y.F} {ω : k} {σ : RingAut Y.F} (hd : Deck a y ω σ) (D : Dv k X.F)
    (hy : IsDiv Y y (divisorConorm₂ a.toRingHom D)) : ∃ Q Q' : Place k Y.F, ps_b a Q' = ps_b a Q ∧ D (ps_b a Q) = 0 ∧
      val Q' y = ω * val Q y := by
  have : Infinite (Place k Y.F) := infinite_places
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset (divisorConorm₂ a.toRingHom D).support
  rw [Finsupp.notMem_support_iff] at hQ
  have hσ : ∀ c : k, σ (algebraMap k Y.F c) = algebraMap k Y.F c := fun c => by
    rw [← a.commutes c]; exact hd.1 _
  let Q' : Place k Y.F := ps_cm (σ : Y.F ≃+* Y.F) (fun c => ⟨c, hσ c⟩) Q
  have hb : ps_b a Q' = ps_b a Q := Subtype.ext (SetLike.ext fun t => by
    rw [ps_b_mem, ps_b_mem, ps_cm_mem]
    exact (hd.1 t).symm ▸ Iff.rfl)
  have hD := (conorm_apply_eq_zero_iff a D Q).1 hQ
  have hQ' : ord Q' y = 0 := by rw [← hy.2 Q', conorm_apply_eq_zero_iff, hb, hD]
  have h1 := val_map_eq_val_of_comap_eq (X := Y) (Y := Y) (a := (σ : Y.F ≃+* Y.F).toRingHom) hσ (W := Q) (V := Q') rfl hQ'.ge
  refine ⟨Q, Q', hb, hD, ?_⟩
  rw [← h1, show (σ : Y.F ≃+* Y.F).toRingHom y = algebraMap k Y.F ω * y from hd.2,
    val_mul Q (ord_const Q ω).ge (by rw [← hy.2 Q, hQ]), val_const]

theorem nd_core (hN : Nrm_Cut) (hW : WeilReciprocity₃) (a : X.F →ₐ[k] Y.F) {l : ℕ} (hl : l ≠ 0) {x : J X} {D : Dv k X.F}
    (hx : Rep x D) {f : X.F} (hf : IsDiv X f (l • D)) {y : Y.F} (hy : y ^ l = a f) {ω : k} {σ : RingAut Y.F}
    (hd : Deck a y ω σ) (hv : ∀ z : J Y, ∃ w : J Y, l • w = z) : ∃ x' : J X, l • x' = 0 ∧ IsWeilPairingValue l x x' ω := by
  have hy' := isDiv_conorm_of_pow_eq a hl hf hy
  obtain ⟨Q, Q', hb, hQ, hval⟩ := nd_two a hd D hy'
  obtain ⟨z, hz⟩ := rep_diff Q' Q
  obtain ⟨w, rfl⟩ := hv z
  obtain ⟨W, hw, hWS⟩ := exists_rep_vanishing_on_finset w (divisorConorm₂ a.toRingHom D).support
  obtain ⟨u, hu⟩ := (divisorClass_eq_iff_isDiv_sub_of_rep hz (rep_nsmul₂ hw l)).1 rfl
  have hWD : ∀ P : Place k Y.F, W P ≠ 0 → D (ps_b a P) = 0 := fun P hP => by
    by_contra e
    exact hP (hWS P (Finsupp.mem_support_iff.2 fun e' => e ((conorm_apply_eq_zero_iff a D P).1 e')))
  have hs : ∀ P R : Place k Y.F, D (ps_b a R) = 0 → (Finsupp.single R (1 : ℤ)) P ≠ 0 → D (ps_b a P) = 0 :=
    fun P R hR hP => by
      by_cases e : P = R
      · rwa [e]
      · exact absurd (Finsupp.single_eq_of_ne e) hP
  have hQ' : D (ps_b a Q') = 0 := by rwa [hb]
  have hlW : ∀ P : Place k Y.F, (l • W) P ≠ 0 → D (ps_b a P) = 0 := fun P hP =>
    hWD P fun e => hP (by rw [Finsupp.smul_apply, e, smul_zero])
  have hUD : ∀ P : Place k Y.F, (Finsupp.single Q' 1 - Finsupp.single Q 1 - l • W : Dv k Y.F) P ≠ 0 →
      D (ps_b a P) = 0 := fun P hP => by
    by_contra e
    refine hP ?_
    rw [Finsupp.sub_apply, Finsupp.sub_apply, not_not.1 fun h => e (hs P Q' hQ' h),
      not_not.1 fun h => e (hs P Q hQ h), not_not.1 fun h => e (hlW P h), sub_zero, sub_zero]
  have hun : ∀ U : Dv k Y.F, (∀ P : Place k Y.F, U P ≠ 0 → D (ps_b a P) = 0) → IsUnitOnSupport y U := fun U hU =>
    ⟨hy'.1, fun P hP => by rw [← hy'.2 P, conorm_apply_eq_zero_iff, hU P hP]⟩
  obtain ⟨g, hg0, hg1, hg2⟩ := hN k X Y a u hu.1
  let E : Dv k X.F := Finsupp.mapDomain (ps_b a) W
  have hgE : IsDiv X g (-(l • E)) := by
    refine hg1 _ _ hu ((ps_push_iff a _ _).2 ?_)
    change _ = Finsupp.mapDomain.addMonoidHom (ps_b a) _
    rw [map_sub, map_sub, map_nsmul]
    change _ = Finsupp.mapDomain (ps_b a) _ - Finsupp.mapDomain (ps_b a) _ - l • E
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, hb, sub_self, zero_sub]
  have hgi : IsDiv X g⁻¹ (l • E) := by
    have := isDiv_inv_neg hgE
    rwa [neg_neg] at this
  have hE := ps_rep_push a hw
  have hDE : DisjointSupports D E := fun V => by
    by_cases e : E V = 0
    · exact Or.inr e
    obtain ⟨P, hP, rfl⟩ := exists_ne_zero_of_mapDomain_ne_zero _ _ e
    exact Or.inl (hWD P hP)
  refine ⟨_, divisorClass_eq_of_rep_of_rep (rep_nsmul₂ hE l) (rep_zero_of_isDiv₂ hgi), D, E, f, g⁻¹, hx, hE, hf, hgi, hDE, ?_⟩
  have e1 : ev f E = ev y (l • W) := by
    rw [ev_mapDomain_eq_ev_map_of_ord_eq_zero a hf.1 W fun P hP => by rw [← hf.2, Finsupp.smul_apply, hWD P hP, smul_zero], ← hy,
      ev_pow (hun W hWD), ev_nsmul]
  have e2 : ev g⁻¹ D = (ev g D)⁻¹ := ev_inv ⟨hg0, fun V hV => by
    rw [← hgE.2, Finsupp.neg_apply, Finsupp.smul_apply, (hDE V).resolve_left hV, smul_zero, neg_zero]⟩
  have e3 := hg2 D _ ((pull_iff_eq_divisorConorm a.toRingHom D _).2 rfl) fun P V h hV => by
    rw [← hu.2 P]
    by_contra e
    exact hV (ps_b_iff.1 h ▸ hUD P e)
  have e4 := hW k Y y u _ _ hy' hu fun P => by
    by_cases e : (Finsupp.single Q' 1 - Finsupp.single Q 1 - l • W : Dv k Y.F) P = 0
    · exact Or.inr e
    · exact Or.inl ((conorm_apply_eq_zero_iff a D P).2 (hUD P e))
  have hq := hun _ fun P => hs P Q hQ
  have hq' : IsUnitOnSupport y (-Finsupp.single Q (1 : ℤ)) := ⟨hq.1, fun P hP => hq.2 P fun e => hP (by
    rw [Finsupp.neg_apply, e, neg_zero])⟩
  have hvq : val Q y ≠ 0 := val_ne_zero Q hy'.1 (hq.2 Q (by rw [Finsupp.single_eq_same]; exact one_ne_zero))
  rw [e1, e2, e3, ← e4, div_inv_eq_mul, ← ev_add (hun _ hlW) (hun _ hUD), add_sub_cancel, sub_eq_add_neg,
    ev_add (hun _ fun P => hs P Q' hQ') hq', ev_neg, ev_single, ev_single, zpow_one, zpow_one, hval,
    mul_inv_cancel_right₀ hvq]

end
end AbsoluteGrothendieck.PicTorsionPairing
