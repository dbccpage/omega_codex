import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.FibrePoints
noncomputable section
open Classical IsLocalRing Matrix Filter
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity SpecializationCocycleGluing PushforwardCyclotomicCharacter PushforwardCocycleRestriction PushforwardModel PushforwardNormalization PushforwardGeometricGaloisGroup PushforwardInertiaCocycle PushforwardPointValuation PushforwardSpecialization PushforwardTraceFormula RestrictionFibrePoints HE
theorem res_of (hS : GoodReductionAtUnitConstants) (hZ : SpZ) (hP : Pts) (hC : Arc) : Res := by
  intro ka kb _ _ _ l _ A _ _ _ B _ _ _ _ _ b R e h
  obtain ⟨a₁, ha₁, hgo⟩ := go h hS hZ
  obtain ⟨hb, hA, hB, he, htr, hpr', hR⟩ := h
  have := hb.1
  have := hb.2.1.isAlgClosed
  have := hb.2.1.isAlgebraic
  have := hB.2.1
  obtain ⟨a, d2, n5, hsm⟩ := (hP ka kb l A hb hA).1 a₁ ha₁
  refine ⟨a, n5, fun u hu => ?_⟩
  suffices ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra ka D) (f : B →ₐ[ka] D) (φ : FractionFieldGaloisGroup D → FractionFieldGaloisGroup B) (ρ : FractionFieldGaloisGroup D →* GL (Fin R.d) (PadicAlgCl l)),
      Nice ka D (f b) ∧ Algebra.trdeg ka D = 1 ∧
      (∀ n, Set.BijOn (fun z : D →ₐ[ka] kb => z.comp f) (RationalPointsOfBasicOpen ka kb (f b) n) {z ∈ RationalPointsOfBasicOpen ka kb b n | ∀ x, u x = 0 → z (algebraMap A B x) = 0}) ∧
      (∀ i j, Continuous fun g => (ρ g).val i j) ∧ (∀ g, ρ g = R.ρ (φ g)) ∧ R.ρ '' (φ '' {g | Geo g}) = R.ρ '' ImageFixingElements e ∧
      ∀ n (z : D →ₐ[ka] kb) g, Frb z n g → Frb (z.comp f) n (φ g) by
    obtain ⟨D, _, _, _, f, φ, ρ, x1, x2, x3, x4, x5, x6, x7⟩ := this
    obtain ⟨D', _, _, _, f', q, y1, y2, y3, y4, y5, y6⟩ := loc (kb := kb) x1
    exact ⟨D', _, inferInstance, _, f'.comp f, φ ∘ q, y1, y2.trans x2, fun n _ => (x3 n).comp (y3 n),
      ⟨⟨R.d, ρ.comp q, fun i j => (x4 i j).comp y4, R.fin.imp fun E hE => ⟨hE.1, fun g i j => by rw [MonoidHom.comp_apply, x5]; exact hE.2 _ i j⟩⟩, rfl,
        fun g => congrArg Units.val (x5 _)⟩, by rw [Set.image_comp φ, y5, x6], fun n z g hg => x7 n _ _ (y6 n z g hg)⟩
  by_cases hal : Algebra.IsAlgebraic ka A
  · have := isAlgebraic_fractionField_closure (A := A)
    have : Algebra.IsAlgebraic ka (FractionFieldClosure A) := Algebra.IsAlgebraic.trans ka A (FractionFieldClosure A)
    have f1 : IsField A := isField_of_isIntegral_of_isField' (Field.toIsField ka)
    refine ⟨B, _, inferInstance, _, AlgHom.id ka B, id, R.ρ, hB, ?_, fun n => ⟨fun z hz => ⟨hz, fun x hx => ?_⟩, fun _ _ _ _ h => h, fun z hz => ⟨z, hz.1, rfl⟩⟩, R.cont,
      fun _ => rfl, by rw [Set.image_id]; exact congrArg _ (Set.ext (geo_iff e (per (ka := ka)))), fun n z g hg => hg⟩
    · rw [trdeg_eq_add_of_injective (k := ka) (A := A) fun x y h => inj (e.injective (by rw [he, he, h])), htr, trdeg_eq_zero, zero_add]
    · by_cases h0 : x = 0
      · simp [h0]
      · obtain ⟨y, hy⟩ := f1.mul_inv_cancel h0
        simpa [hx] using congrArg u hy
  · obtain ⟨n, hn, hdeg⟩ := deg u
    have hr : Rat n u := fun x => (hdeg _).2 ⟨x, rfl⟩
    obtain ⟨O, w, r, ph, hA', g, G, hs, hr, hph, hu, g1, g2⟩ : ∃ (O : ValuationSubring (FractionFieldClosure A)) (w : ValuationSubring (FractionFieldClosure B)) (r : O →+* kb)
      (ph : Ab A →+* kb) (hA : ∀ x : Ab A, x.1 ∈ O) (g : FractionFieldGaloisGroup A), GaussRingFibreData ka kb b R e O w ∧ Function.Surjective r ∧ (∀ c, r c = 0 ↔ O.valuation c.1 < 1) ∧
      (∀ x, ph x = r ⟨x.1, hA x⟩) ∧ (∀ x, ph (algebraMap A _ x) = u x) ∧ (∀ y, g y ∈ O ↔ y ∈ O) ∧ ∀ y ∈ O, O.valuation (g y - y ^ Nat.card ka ^ n) < 1 := by
      obtain ⟨O, ε, g, b1, b2, b3, b4⟩ := hC ka kb l A a n u hb n5 hsm hal hn hu hr
      choose b0 b2 using b2
      have hr : ∀ c, (ε.toRingHom.comp (residue O)) c = 0 ↔ O.valuation c.1 < 1 := fun c => by
        rw [RingHom.comp_apply, _root_.map_eq_zero, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      obtain ⟨a', rfl⟩ := d2
      obtain ⟨w, G⟩ := hgo O b1 (centred_of_centred_mul (a' := a') ⟨b0, (SpecializationValuationComparison.eq_iff _ _).2 ⟨b0 _, fun x => hu ((b2 _).symm.trans ((hr ⟨_, b0 _⟩).2 x))⟩⟩).1
      exact ⟨O, w, _, (ε.toRingHom.comp (residue O)).comp ((Ab A).val.toRingHom.codRestrict O fun y => ab_mem b0 y.2), fun y => ab_mem b0 y.2, g, G,
        ε.surjective.comp residue_surjective, hr, fun _ => rfl, b2, b3, b4⟩
    obtain ⟨g₁, h1, k2⟩ := keep G hpr' g g1
    have h2 : ∀ c ∈ O, w.valuation (g₁ (e c) - e c ^ Nat.card ka ^ n) < 1 := fun c hc => by
      rw [k2, ← map_pow, ← map_sub]; exact (SpecializationValuationComparison.lt_of e (wO G.gs) _).2 (g2 c hc)
    have : CompactSpace (FractionFieldGaloisGroup B) := absoluteGaloisCompact_holds _
    have hon : Function.Surjective ph := onto (ka := ka) ph fun t => (hu _).trans (u.commutes t)
    obtain ⟨A₀, B₀, _, _, _, _, _, _, _, _, u₀, β, e₀, θ, s, F⟩ := fibre (ka := ka) e w r hs hr (wO G.gs) G.gs.1.1 (fun t =>
      ⟨⟨_, hA' (algebraMap A _ (algebraMap ka A t))⟩, (he _).trans (by rw [← IsScalarTower.algebraMap_apply ka A B]), (hph _).symm.trans ((hu _).trans (u.commutes t))⟩) G.al n hn
    obtain ⟨H, π, h₁, hcl, hc, hπs, hH, hπ, hN, hN0, hF, hpr⟩ := grp F hs G.gs G.kl g₁ h1 h2
    have : CompactSpace H := isCompact_iff_compactSpace.1 hcl.isCompact
    obtain ⟨ρ₀, c1, c2, hρ⟩ := PushforwardCyclotomicCharacter.desc π hπs hc (R.ρ.comp H.subtype) (fun g hg => unr hR G.gs.1 (ker_in F hH hπ g hg)) fun i j =>
      finiteExtensionValued_comp (f := fun g => (R.ρ g).val i j) ⟨R.cont i j, R.fin.imp fun _ h => ⟨h.1, fun g => h.2 g i j⟩⟩ continuous_subtype_val
    have hb0 : β b ≠ 0 := fun h0 => G.gs.1.2.not_lt ((F.ker ⟨_, G.gs.1.1 b⟩).1 (by rw [F.sB, h0, map_zero]))
    have := F.nm
    have := F.fin
    have hB0 : Nice ka B₀ (β b) := ⟨hb0, F.ft, isIntegrallyClosed_of_isLocalization _ _ (powers_le_nonZeroDivisors_of_noZeroDivisors hb0)⟩
    obtain ⟨x, hx⟩ := G.cx
    have hp := fibre_points_comp F hs G.gs hH hπ ph hA' hph hon hpr hN he u hu (fun z hz => by
      obtain ⟨g, p, hp, -⟩ := ((hP ka kb l B₀ hb F.ft).2.2 (β b) 0 hB0 z ⟨hz, fun a => by simp⟩).1
      exact ⟨p, hp⟩) (G.la ph fun x => by rw [hph, hr])
    have hβ : ∀ x a, u₀ a = u x → β (algebraMap A B x) = algebraMap A₀ B₀ a := fun x a hxa => inj (by
      rw [← F.sB _ (G.gs.1.1 _), ← F.he, ← F.th, hxa, ← hu, hph, ← F.sO _ ((wO G.gs _).2 (hA' _))]
      exact congrArg s (Subtype.ext (he x).symm))
    have hm : ∀ (z : B₀ →ₐ[ka] kb) x, u x = 0 → z (β (algebraMap A B x)) = 0 := fun z x hx => by
      rw [hβ x 0 ((map_zero _).trans hx.symm), map_zero, map_zero]
    have hinj : ∀ z z' : B₀ →ₐ[ka] kb, z (β b) ≠ 0 → (∀ y, z' (β y) = z (β y)) → z = z' := fun z z' hz h => by
      obtain ⟨τ, hτ⟩ := twist u ((z.comp β).comp (IsScalarTower.toAlgHom ka A B)) (hm z)
      have k : ∀ z' : B₀ →ₐ[ka] kb, (∀ y, z' (β y) = z (β y)) → τ (z' (β b)) ≠ 0 ∧ ∀ a, τ (z' (algebraMap A₀ B₀ a)) = u₀ a := fun z' h =>
        ⟨by rw [h]; simpa using hz, fun a => by
          obtain ⟨x, hx⟩ := (hdeg _).1 ((F.rg _).2 ⟨a, rfl⟩)
          rw [← hβ x a hx.symm, h, ← hx]; exact hτ x⟩
      have := hp.2.1 (x₁ := τ.toAlgHom.comp z) (k z fun _ => rfl) (x₂ := τ.toAlgHom.comp z') (k z' h) (AlgHom.ext fun y => congrArg τ (h y).symm)
      exact AlgHom.ext fun y => τ.injective (DFunLike.congr_fun this y)
    choose φ hφ using hπs
    have hρ' : ∀ g, ρ₀ g = R.ρ (φ g) := fun g => (congrArg ρ₀ (hφ g).symm).trans (hρ _)
    have hgeo := geo_iff e₀ fun x => by
      obtain ⟨x, rfl⟩ := θ.surjective x
      exact (per (ka := ka) x).imp fun N h => ⟨h.1, by rw [← map_pow, h.2]⟩
    refine ⟨B₀, _, inferInstance, _, β, fun g => φ g, ρ₀, hB0, ?_, fun m => ⟨fun z hz => ⟨⟨hz.1, fun a => hz.2 _⟩, hm z⟩,
      fun z hz z' _ h => hinj z z' hz.1 fun y => (DFunLike.congr_fun h y).symm, fun z hz => ?_⟩, c1, hρ', Set.Subset.antisymm ?_ ?_,
      fun m z g hg => frb F G.gs hπ z m (φ g) ((hφ g).symm ▸ hg)⟩
    · rw [trdeg_eq_add_of_injective (k := ka) (A := A₀) fun x y h => inj (e₀.injective (by rw [F.he, F.he, h])), dim F hs G.gs G.al hx, trdeg_eq_zero, zero_add]
    · obtain ⟨τ, hτ⟩ := twist u (z.comp (IsScalarTower.toAlgHom ka A B)) hz.2
      obtain ⟨z₀, -, h0⟩ := hp.surjOn (show τ.toAlgHom.comp z ∈ {z : B →ₐ[ka] kb | z b ≠ 0 ∧ ∀ x, z (algebraMap A B x) = u x} from ⟨by simpa using hz.1.1, hτ⟩)
      have b3 : ∀ y, (τ.symm.toAlgHom.comp z₀) (β y) = z y := fun y => (congrArg τ.symm (DFunLike.congr_fun h0 y)).trans (τ.symm_apply_apply _)
      generalize τ.symm.toAlgHom.comp z₀ = z₁ at b3
      letI := Fintype.ofFinite ka
      have hf : ∀ x, (FiniteField.frobeniusAlgHom ka kb ^ m) x = x ^ Nat.card ka ^ m := fun x => by
        rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, Nat.card_eq_fintype_card]
      have b5 : z₁ (β b) ≠ 0 := fun a => hz.1.1 ((b3 b).symm.trans a)
      have := hinj z₁ ((FiniteField.frobeniusAlgHom ka kb ^ m).comp z₁) b5 fun y => (hf _).trans (show z₁ (β y) ^ _ = z₁ (β y) by rw [b3]; exact hz.1.2 y)
      exact ⟨z₁, ⟨b5, fun y => (hf _).symm.trans (DFunLike.congr_fun this y).symm⟩, AlgHom.ext b3⟩
    · rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      obtain ⟨k, hk, rfl⟩ := hN0 τ ((hgeo τ).1 hτ)
      exact ⟨k, hk, (hρ k).symm.trans (hρ' _)⟩
    · rintro _ ⟨k, hk, rfl⟩
      obtain ⟨k', t1, t2, t3⟩ := G.im k hk
      exact ⟨_, ⟨_, (hgeo _).2 (nf_map F hs G.gs hH hπ ⟨k', hN k' t1 t2⟩ t1), rfl⟩, (hρ' _).symm.trans ((hρ _).trans t3)⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
