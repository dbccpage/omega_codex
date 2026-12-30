import Gln.AlgebraicGeometry.Flattening.BlowupStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace FlatteningTheory.Mono

lemma cart {S : Scheme.{u}} {K : S.IdealSheafData} {U : S.Opens} (hK : IsCartier K)
    (hU : (K.support : Set S) = (U : Set S)ᶜ) :
    QuasiCompact U.ι ∧ IsSchemeTheoreticallyDominant U.ι := by
  choose V hx a ha hV using hK
  have hb : ∀ x, S.basicOpen (a x) = U ⊓ (V x).1 := by
    intro x
    ext y
    by_cases hy : y ∈ (V x).1
    · have h := K.mem_support_iff_of_mem hy
      rw [hV, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton, ← SetLike.mem_coe, hU] at h
      simp only [Set.mem_compl_iff, SetLike.mem_coe, not_iff_not] at h
      simp [← h, hy]
    · exact ⟨fun h => (hy (S.basicOpen_le _ h)).elim, fun h => (hy h.2).elim⟩
  constructor
  · have : IsAffineHom U.ι := by
      refine isAffineHom_of_forall_exists_isAffineOpen _ fun x => ⟨(V x).1, hx x, (V x).2, ?_⟩
      have h := ((V x).2.basicOpen (a x)).preimage_of_isOpenImmersion U.ι (by simp [hb])
      rwa [hb, Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq] at h
    infer_instance
  · refine ⟨le_bot_iff.1 (Scheme.IdealSheafData.le_of_iSup_eq_top V ?_ fun x s hs => ?_)⟩
    · exact top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨x, hx x⟩
    · have h := Scheme.Hom.ideal_ker_le U.ι (V x) hs
      rw [RingHom.mem_ker, Scheme.Opens.ι_app] at h
      have := (V x).2.isLocalization_basicOpen (a x)
      have hi := IsLocalization.injective (M := Submonoid.powers (a x)) Γ(S, S.basicOpen (a x))
        (Submonoid.powers_le.2 (ha x))
      have e : S.basicOpen (a x) ≤ U.ι ''ᵁ U.ι ⁻¹ᵁ (V x).1 := by
        simp [hb, Scheme.Hom.image_preimage_eq_opensRange_inf]
      have h2 := congrArg (S.presheaf.map (homOfLE e).op).hom h
      erw [map_zero, ← CommRingCat.comp_apply, ← Functor.map_comp] at h2
      show s ∈ (⊥ : Ideal _)
      exact Ideal.mem_bot.2 (hi (by rw [map_zero]; exact h2))

lemma ext_over {S X T : Scheme.{u}} (f : X ⟶ S) (U : S.Opens) [Mono (f ∣_ U)] {p q : T ⟶ X}
    (t : T ⟶ U.toScheme) (hp : t ≫ U.ι = p ≫ f) (hq : t ≫ U.ι = q ≫ f) : p = q := by
  have P := isPullback_morphismRestrict f U
  have h : P.lift t p hp = P.lift t q hq := by
    rw [← cancel_mono (f ∣_ U), P.lift_fst, P.lift_fst]
  rw [← P.lift_snd t p hp, h, P.lift_snd]

end FlatteningTheory.Mono

namespace FlatteningTheory

theorem rowMono : RowMono.{u} := by
  intro S X K U g _ _ hK hU hm
  obtain ⟨h1, h2⟩ := Mono.cart hK hU
  have P := isPullback_morphismRestrict (pullback.fst g g ≫ g) U
  have h3 : IsSchemeTheoreticallyDominant ((pullback.fst g g ≫ g) ⁻¹ᵁ U).ι :=
    IsSchemeTheoreticallyDominant.of_isPullback P
  have h4 : ((pullback.fst g g ≫ g) ⁻¹ᵁ U).ι ≫ pullback.fst g g =
      ((pullback.fst g g ≫ g) ⁻¹ᵁ U).ι ≫ pullback.snd g g :=
    Mono.ext_over g U _ (by rw [P.w, Category.assoc])
      (by rw [P.w, Category.assoc, ← pullback.condition])
  have h5 : (((pullback.fst g g ≫ g) ⁻¹ᵁ U).ι ≫ pullback.fst g g) ≫ pullback.diagonal g =
      ((pullback.fst g g ≫ g) ⁻¹ᵁ U).ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, h4]
  have h6 := Scheme.Hom.le_ker_comp (((pullback.fst g g ≫ g) ⁻¹ᵁ U).ι ≫ pullback.fst g g)
    (pullback.diagonal g)
  rw [h5, h3.1] at h6
  exact (pullback.isIso_diagonal_iff g).1
    (IsClosedImmersion.isIso_iff_ker_eq_bot.2 (le_bot_iff.1 h6))

end FlatteningTheory
