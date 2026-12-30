import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
theorem ac_lt {Ω Ω' : Type} [Field Ω] [Field Ω'] (ψ : Ω ≃+* Ω') {V : ValuationSubring Ω} {V' : ValuationSubring Ω'} (h : ∀ y, ψ y ∈ V' ↔ y ∈ V) (y : Ω) : V'.valuation (ψ y) < 1 ↔ V.valuation y < 1 := by
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, h, map_eq_zero_iff _ ψ.injective]
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q}
  {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] {ζ ζ' : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a) (T' : MarkedPuncturedLine p x ζ' a) (ψ : T.Ω ≃ₐ[k] T'.Ω) (hz : ψ T.z = T'.z)
omit [CharZero k] in
theorem place_comap_algEquiv_symm {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω'] (ψ : Ω ≃ₐ[k] Ω') {V : ValuationSubring Ω} (h : IsPlaceTrivialOnConstants k V) : IsPlaceTrivialOnConstants k (V.comap (ψ.symm : Ω' →+* Ω)) :=
  ⟨fun e => h.1 (eq_top_iff.2 fun y _ => by simpa using e.ge (show ψ y ∈ (⊤ : ValuationSubring Ω') from trivial)), fun y o => h.2 _ (o.algHom ψ.symm.toAlgHom)⟩
include hz
omit [CharZero k] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem ac_gal : ∃ Γ : (T.Ω ≃ₐ[T.M] T.Ω) →* (T'.Ω ≃ₐ[T'.M] T'.Ω), Continuous Γ ∧ ∀ u y, Γ u y = ψ (u (ψ.symm y)) := by
  classical
  have m : ∀ y ∈ T'.M, ψ.symm y ∈ T.M := fun y o => by
    rw [← T'.gen, ← hz] at o
    exact (adjoin_simple_le_iff.2 (show ψ.symm (ψ T.z) ∈ T.M by simp) : _ ≤ T.M.comap ψ.symm.toAlgHom) o
  refine ⟨.mk' (fun u => .ofRingEquiv (f := ψ.symm.toRingEquiv.trans (u.toRingEquiv.trans ψ.toRingEquiv)) fun y => ψ.eq_symm_apply.1 (u.commutes ⟨_, m _ y.2⟩)) fun u v => by ext; simp,
    continuous_of_continuousAt_one _ fun U hU => ?_, fun _ _ => rfl⟩
  rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
  obtain ⟨S, hS⟩ := hU
  exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image ψ.symm, fun s o => hS _ fun y m => ψ.eq_symm_apply.1 (o _ (Finset.mem_image_of_mem _ m))⟩
omit [TotallyDisconnectedSpace Q] [CompactSpace Q] [IsTopologicalGroup Q] in
theorem ac_map : ∃ b : Q →* Q, Continuous b ∧ (∀ u : Ge T.M, ∃ v : Ge T'.M, ∀ y, v.1 (ψ y) = ψ (u.1 y)) ∧ ∀ (u : Ge T.M) (v : Ge T'.M), (∀ y, v.1 (ψ y) = ψ (u.1 y)) → T'.h v = b (T.h u) := by
  obtain ⟨G, gc, e⟩ := ac_gal T T' ψ hz
  let Γ : Ge T.M →* Ge T'.M := (G.comp (Ge T.M).subtype).codRestrict _ fun u => (mem_Ge_iff_fixes_algebraic _ _).2 fun y o => by
    rw [MonoidHom.comp_apply, e]; exact ψ.eq_symm_apply.1 ((mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (o.algHom ψ.symm.toAlgHom))
  have c : Continuous Γ := (gc.comp continuous_subtype_val).subtype_mk _
  have e' : ∀ u y, (Γ u).1 (ψ y) = ψ (u.1 y) := fun u y => (e _ _).trans (by simp)
  have hk : T.h.ker ≤ (T'.h.comp Γ).ker := fun u o => by
    change Γ u ∈ T'.h.ker
    rw [T.hk, klP] at o
    rw [T'.hk, klP]
    refine klA Γ c ?_ o
    rintro s ⟨V, v1, v2, v3⟩
    have w := ac_lt ψ.toRingEquiv (V := V) (V' := V.comap (ψ.symm : T'.Ω →+* T.Ω)) (by simp)
    refine ⟨_, place_comap_algEquiv_symm ψ v1, fun ⟨i, l⟩ => v2 ⟨i, ?_⟩, ψ.surjective.forall.2 fun y o => by simpa [e'] using (w _).2 (v3 y (by simpa using o))⟩
    rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at l ⊢
    simpa [Subtype.ext_iff, ← hz, sub_eq_zero, ← ψ.eq_symm_apply] using l
  have := compactSpace_Ge T.M
  let b := T.h.liftOfRightInverse _ (Function.rightInverse_surjInv T.hs) ⟨_, hk⟩
  have hb : ∀ u, b (T.h u) = T'.h (Γ u) := fun u => T.h.liftOfRightInverse_comp_apply _ _ _ u
  exact ⟨b, (T.hc.isClosedMap.isQuotientMap T.hc T.hs).continuous_iff.2 ((T'.hc.comp c).congr fun u => (hb u).symm), fun u => ⟨_, e' u⟩, fun u v o => by
    rw [hb]; exact congrArg _ (Subtype.ext (AlgEquiv.ext (ψ.surjective.forall.2 fun y => (o y).trans (e' u y).symm)))⟩
theorem ac_st [Algebra.IsAlgebraic k κ] (ru : CompatibleRootsOfUnityExist₃) (ti : KummerCharactersInertiaOnLine) (pp : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {la : ℤ_[p]}
    (hl : ∀ m, ψ (T.θ (ζ m)) = T'.θ (ζ' m) ^ (PadicInt.toZModPow m la).val) :
    ∃ β : MulAut Q, PreservesMarks p x β la ∧ ∀ (u : Ge T.M) (v : Ge T'.M), (∀ y, v.1 (ψ y) = ψ (u.1 y)) → T'.h v = β (T.h u) := by
  obtain ⟨b, bc, b1, b2⟩ := ac_map T T' ψ hz
  obtain ⟨d, -, d1, d2⟩ := ac_map T' T ψ.symm (ψ.symm_apply_eq.2 hz.symm)
  have : CharZero T'.Ω := charZero_of_injective_algebraMap (algebraMap k _).injective
  have ep := T'.ep.map T'.θ.toRingHom
  refine ⟨{ b with invFun := d, left_inv := T.hs.forall.2 fun u => ?_, right_inv := T'.hs.forall.2 fun v => ?_ }, ⟨bc, (Classical.skolem (p := fun i u => IsPadicPower₅ p (x i) la (u⁻¹ * b (x i) * u))).1 fun i => ?_⟩, b2⟩
  · obtain ⟨v, o⟩ := b1 u
    exact (congrArg d (b2 u v o)).symm.trans (d2 v u (ψ.surjective.forall.2 fun y => by simp [o])).symm
  · obtain ⟨u, o⟩ := d1 v
    exact (congrArg b (d2 v u o)).symm.trans (b2 u v (ψ.symm.surjective.forall.2 fun y => by simp [o])).symm
  obtain ⟨V, s, v1, v2, v3, v4, v5⟩ := T.can i
  obtain ⟨W, t, w1, w2, w3, w4, w5⟩ := T'.can i
  obtain ⟨-, A⟩ := (ti p k _ T'.M T'.z _ T'.gen T'.tr ep).2.2 _ (isAlgebraic_algebraMap (a i))
  have w := ac_lt ψ.toRingEquiv (V := V) (V' := V.comap (ψ.symm : T'.Ω →+* T.Ω)) (by simp)
  obtain ⟨c1, -, c2⟩ := A W w1 w2
  obtain ⟨g, hg⟩ := c1 _ (place_comap_algEquiv_symm ψ v1) (by simpa [hz] using (w _).2 v2)
  obtain ⟨v, o⟩ := b1 s
  have f : ∀ (g : Ge T'.M) m, g.1 (T'.θ (ζ' m)) = T'.θ (ζ' m) := fun g m => (mem_Ge_iff_fixes_algebraic _ _).1 g.2 _ ((Algebra.IsAlgebraic.isAlgebraic _).algHom _)
  refine ⟨T'.h g, ?_⟩
  rw [← v4, ← b2 s v o, v4, ← w4, ← map_inv, ← map_mul, ← map_mul]
  refine c2 Q pp _ T'.hc _ _ _ w3 (fun y m => ?_) (fun m r e => by rw [((ru p _).2 _ ep).1]; exact w5 m r e) fun m r e => ?_
  · obtain ⟨y', e⟩ := ψ.surjective (g.1 y)
    refine (ac_lt g.1.toRingEquiv hg _).1 ?_
    simpa [← e, o] using (w _).2 (v3 y' (by simpa [← e] using (hg y).2 m))
  · obtain ⟨y', e'⟩ := ψ.surjective (g.1 r)
    have := v5 m y' (ψ.injective (by
      rw [map_pow, e', ← map_pow, e, map_sub, map_sub, hz, AlgEquiv.commutes]
      exact congrArg₂ _ (g.1.commutes T'.z) (g.1.commutes (algebraMap k _ (a i)))))
    refine g.1.injective ?_
    simp [← e', o, this, hl, f]
end ProPGrothendieck.MarkedLine
