import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.BasePoints.NoBasePoint

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Finsupp AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical IntermediateField
theorem exists_place_comap_isUnif {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k} {β : Y.F ≃+* Y.F} {σ : k ≃+* k} (s : IsSemilinearOver β σ) (P : Place k Y.F) : ∃ Q : Place k Y.F, (∀ a, a ∈ Q.1 ↔ β a ∈ P.1) ∧ ∀ u, IsUnif P (β u) → IsUnif Q u := by
  obtain ⟨Q, q⟩ : ∃ Q : Place k Y.F, ∀ a, a ∈ Q.1 ↔ β a ∈ P.1 := ⟨⟨P.1.comap β.toRingHom, fun c => show β _ ∈ P.1 from s c ▸ P.2.1 _,
    fun o => P.2.2 (top_unique fun a _ => β.apply_symm_apply a ▸ (o.ge trivial : β.symm a ∈ P.1.comap β.toRingHom))⟩, fun _ => Iff.rfl⟩
  refine ⟨Q, q, fun u i => isUnif_of_ord Q ?_⟩
  obtain ⟨t, j⟩ := exists_isUnif_thm Q
  have a := q u⁻¹
  have b := q t⁻¹
  have c := q (t / u)
  simp only [map_inv₀, map_div₀, mem_iff_ord, ord_inv, ord_div Q j.1 ((map_ne_zero β).1 i.1), ord_div P ((map_ne_zero β).2 j.1) i.1, ord_unif _ i, ord_unif _ j] at a b c
  omega
theorem coveringAuxiliaryStatement_of (hs : HS) (ca : OperatorOnForms) (_ : CurvePullbackStatement) (_ : RatiosAndCoordinates) : CoveringAuxiliaryStatement := by
  intro p hp k _ _ _ Y d x dx g t K hg ht hK M h β σ s f
  obtain ⟨c, u, -⟩ := ca p k Y d x dx g t K hg ht hK
  let δ : Derivation k Y.F Y.F := Derivation.mk'
    { toFun := fun a => β.symm (d (β a))
      map_add' := by simp
      map_smul' := fun e a => β.injective (by simp only [Algebra.smul_def, map_mul, RingHom.id_apply, s e, β.apply_symm_apply]; rw [← Algebra.smul_def, d.map_smul, Algebra.smul_def]) } fun a b => by simp
  have w : ∀ a, d (β a) = β (d a) * d (β x) := fun a => β.symm.injective (by
    rw [map_mul, β.symm_apply_apply]; exact ((hs p k Y d x dx).2.2.2.1 Y.F).2 (.id k _) δ a)
  obtain ⟨P⟩ := exists_place (k := k) (F := Y.F)
  obtain ⟨m, i, m0, -⟩ := exists_mem_ord_eq_neg_at_two_places h P P
  have r : ∀ a ∈ M, β a * d (β x) = β m * d (β x) / m * a := fun a j => by
    have := f _ ⟨a, j, m, i, rfl⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero β).2 m0)] at this
    rw [this]; ring
  obtain ⟨e, he⟩ := const_of_regular (k := k) (f := β m * d (β x) / m) fun P => by
    obtain ⟨a, j, a0, o, -⟩ := exists_mem_ord_eq_neg_at_two_places h P P
    obtain ⟨Q, q, v⟩ := exists_place_comap_isUnif s P
    obtain ⟨y, l⟩ := exists_isUnif_thm P
    obtain ⟨y, rfl⟩ := β.surjective y
    have := (q _).1 (sd_0.2 ((sd_div hK (v y l) 0 a).2 (by rw [zero_sub]; exact mem_riemannRochSpace_iff_forall_ord_ge.1 (h.1 j).1 Q)))
    rw [map_div₀, ← mul_div_mul_right _ _ (right_ne_zero_of_mul (w y ▸ (hK P _ l).1)), ← w y, sd_0, sd_div hK l, r a j] at this
    rw [← mem_iff_ord, ← mul_inv_cancel_right₀ a0 (_ / m), sd_0]
    exact sd_up (mul_eq_zero_or_add_le_ord_mul₂ this (.inr le_rfl)) (by rw [ord_inv]; omega)
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq e hp.out.pos
  obtain ⟨y, l⟩ := (h.1 i).2
  have a := (u (β m * d (β x))).2.2.2.1.2 ⟨β y, by rw [w y, l, map_div₀]; ring⟩
  rw [r m i, he, map_pow, (u m).2.1, (u m).2.2.2.1.2 ⟨y, l⟩, ← map_pow] at a
  replace a := ((algebraMap k Y.F).injective (mul_right_cancel₀ m0 a)).symm
  obtain ⟨z, hz⟩ : ∃ z : ZMod p, ZMod.castHom dvd_rfl k z = b := (ZMod.fieldRange_castHom_eq_bot p (K := k)).ge ((Subfield.mem_bot_iff_pow_eq_self k p).2 a)
  exact ⟨_, z.val, s, w, fun n j => by rw [r n j, he, a, show b = z.val by simp [← hz], map_natCast]⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
