import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.FibreTraceFormula
noncomputable section
open Classical IsLocalRing Matrix
namespace PadicSections.G.FunctionFieldLanglands.RestrictionFibrePoints
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity SpecializationCocycleGluing PushforwardCocycleRestriction PushforwardModel PushforwardNormalization PushforwardGeometricGaloisGroup PushforwardPointValuation PushforwardSpecialization LocalSystemEquidistribution HE
theorem twist {ka kb A : Type} [Field ka] [Finite ka] [Field kb] [Algebra ka kb] [IsAlgClosed kb] [Algebra.IsAlgebraic ka kb] [CommRing A] [Algebra ka A]
    (u z : A →ₐ[ka] kb) (h : ∀ x, u x = 0 → z x = 0) : ∃ τ : kb ≃ₐ[ka] kb, ∀ x, τ (z x) = u x := by
  obtain ⟨τ, hτ⟩ := ext z.toRingHom u.toRingHom (fun x => ⟨fun hx => by_contra fun h0 => by
    obtain ⟨N, hN, e'⟩ := per (ka := ka) (u x)
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have : z (x ^ (N + 1) - 1) = 0 := h _ (by rw [map_sub, map_pow, map_one, sub_eq_zero]; exact mul_right_cancel₀ h0 ((pow_succ _ _).symm.trans (e'.trans (one_mul _).symm)))
    rw [map_sub, map_pow, show z x = 0 from hx] at this
    simp at this, h x⟩) fun y => (Algebra.IsIntegral.isIntegral (R := ka) y).tower_top (A := z.range) |>.isAlgebraic
  let ψ : kb →ₐ[ka] kb := ⟨τ, fun t => (congrArg τ (z.commutes t).symm).trans ((hτ _).trans (u.commutes t))⟩
  exact ⟨AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ), hτ⟩
theorem deg {ka kb A : Type} [Field ka] [Finite ka] [Field kb] [Algebra ka kb] [Algebra.IsAlgebraic ka kb] [CommRing A] [Algebra ka A] [h : Algebra.FiniteType ka A]
    (u : A →ₐ[ka] kb) : ∃ n, 1 ≤ n ∧ ∀ x, x ^ Nat.card ka ^ n = x ↔ ∃ a, u a = x := by
  obtain ⟨s, hs⟩ := h.1
  have := (s.finite_toSet.image u).to_subtype
  obtain ⟨K, _, hK⟩ : ∃ K : IntermediateField ka kb, FiniteDimensional ka K ∧ ∀ x, x ∈ K ↔ ∃ a, u a = x :=
    ⟨_, IntermediateField.finiteDimensional_adjoin (S := u '' s) fun x _ => Algebra.IsIntegral.isIntegral x, fun x => by
      rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun y _ => Algebra.IsAlgebraic.isAlgebraic y,
        ← AlgHom.map_adjoin, hs, Algebra.map_top]; rfl⟩
  have := Module.finite_of_finite ka (M := K)
  letI := Fintype.ofFinite K
  refine ⟨Module.finrank ka K, Module.finrank_pos, fun x => ?_⟩
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card, ← hK]
  refine ⟨fun hx => ?_, fun hx => congrArg Subtype.val (FiniteField.pow_card (⟨x, hx⟩ : K))⟩
  have h1 : (Polynomial.X ^ Fintype.card K - Polynomial.X : Polynomial K).Splits := by
    rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]; rfl
  obtain ⟨y, rfl⟩ := h1.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card) (i := algebraMap K kb) (x := x) (by simp [hx])
  exact y.2
theorem geo_iff {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] (e : FractionFieldClosure A →+* FractionFieldClosure B) (f3 : ∀ x : FractionFieldClosure A, ∃ N, 2 ≤ N ∧ x ^ N = x) (g : FractionFieldGaloisGroup B) : Geo g ↔ g ∈ ImageFixingElements e := by
  refine ⟨fun hg x => ?_, fun hg x hx => ?_⟩
  · by_cases h0 : x = 0
    · simp [h0]
    · obtain ⟨N, hN, e'⟩ := f3 x
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
      refine hg _ (isOfFinOrder_iff_pow_eq_one.2 ⟨N + 1, Nat.succ_pos _, ?_⟩)
      rw [← map_pow, mul_right_cancel₀ h0 ((pow_succ x (N + 1)).symm.trans (e'.trans (one_mul _).symm)), map_one]
  · obtain ⟨n, hn, e'⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
    obtain ⟨c, rfl⟩ := const_of e x fun V _ => (SpecializationValuationComparison.pow_mem_iff V x hn.ne').1 (e' ▸ V.one_mem)
    exact hg c
theorem trdeg_eq_add_of_injective {k A B : Type} [Field k] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (h : Function.Injective (algebraMap A B)) : Algebra.trdeg k B = Algebra.trdeg k A + Algebra.trdeg A B := by
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).2 h
  exact (trdeg_add_eq k A).symm
theorem loc {ka kb B : Type} [Field ka] [Field kb] [Algebra ka kb] [CommRing B] [IsDomain B] [Algebra ka B] {b : B} (h : Nice ka B b) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra ka D) (f : B →ₐ[ka] D) (q : FractionFieldGaloisGroup D →* FractionFieldGaloisGroup B), Nice ka D 1 ∧ Algebra.trdeg ka D = Algebra.trdeg ka B ∧
      (∀ n, Set.BijOn (fun z : D →ₐ[ka] kb => z.comp f) (RationalPointsOfBasicOpen ka kb 1 n) (RationalPointsOfBasicOpen ka kb b n)) ∧ Continuous q ∧ q '' {g | Geo g} = {g | Geo g} ∧
      ∀ n (z : D →ₐ[ka] kb) g, Frb z n g → Frb (z.comp f) n (q g) := by
  obtain ⟨hb, hB, hN⟩ := h
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hb
  have hb0 : algebraMap B (FractionFieldClosure B) b ≠ 0 := fun h => hb (inj (h.trans (map_zero _).symm))
  obtain ⟨D, _, _, _, _, _, _⟩ : ∃ (D : Type) (_ : CommRing D) (_ : Algebra B D) (_ : Algebra ka D) (_ : IsScalarTower ka B D) (_ : IsLocalization.Away b D), IsIntegrallyClosed D :=
    ⟨Localization.Away b, _, _, _, inferInstance, inferInstance, hN⟩
  have : IsDomain D := IsLocalization.isDomain_of_le_nonZeroDivisors D hle
  have hi := IsLocalization.injective D hle
  have hsu : ∀ t : D, ∃ (k : ℕ) (y : B), t * algebraMap B _ (b ^ k) = algebraMap B _ y := fun t => by
    obtain ⟨⟨c, _, k, rfl⟩, hc⟩ := IsLocalization.surj (Submonoid.powers b) t
    exact ⟨k, c, hc⟩
  obtain ⟨η, hη⟩ : ∃ η : FractionFieldClosure B ≃+* FractionFieldClosure D, ∀ y, η (algebraMap B _ y) = algebraMap D _ (algebraMap B D y) := by
    letI : Algebra D (FractionFieldClosure B) := (IsLocalization.Away.lift b hb0.isUnit).toAlgebra
    have h1 : ∀ y, algebraMap D (FractionFieldClosure B) (algebraMap B D y) = algebraMap B _ y := IsLocalization.Away.lift_eq _ _
    obtain ⟨η, hη⟩ := clo (D := D) (κ := FractionFieldClosure B) ((IsLocalization.lift_injective_iff _).2 fun x y => ⟨fun h => by rw [hi h], fun h => by rw [inj h]⟩) ⟨fun t => by
      obtain ⟨P, hP, e⟩ := (isAlgebraic_fractionField_closure (A := B)).1 t
      exact ⟨P.map (algebraMap B D), (Polynomial.map_ne_zero_iff hi).2 hP, by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, show (algebraMap D (FractionFieldClosure B)).comp (algebraMap B D) = algebraMap B _ from RingHom.ext h1]; exact e⟩⟩
    exact ⟨η, fun y => by rw [← h1, hη]⟩
  obtain ⟨q, qc, hq⟩ := res η.toRingHom fun g x => by change g (η _) = η _; rw [hη, galois_apply_algebraMap]
  replace hq : ∀ g x, η (q g x) = g (η x) := hq
  have hgeo : ∀ g, Geo (q g) ↔ Geo g := fun g => ⟨fun h x hx => by
    obtain ⟨x, rfl⟩ := η.surjective x
    rw [← hq, h x (η.injective.isOfFinOrder_iff (f := η.toMonoidHom) |>.1 hx)], fun h x hx => η.injective ((hq _ _).trans (h _ (η.toMonoidHom.isOfFinOrder hx)))⟩
  have := IsLocalization.isAlgebraic D (Submonoid.powers b)
  have := IsLocalization.Away.finitePresentation b (S := D)
  refine ⟨D, _, inferInstance, _, IsScalarTower.toAlgHom ka B D, q, ⟨one_ne_zero, Algebra.FiniteType.trans (S := B) hB inferInstance,
    isIntegrallyClosed_of_isLocalization _ _ (powers_le_nonZeroDivisors_of_noZeroDivisors (one_ne_zero (α := D)))⟩, by rw [trdeg_eq_add_of_injective (k := ka) hi, trdeg_eq_zero (R := B), add_zero],
    fun n => ⟨fun z hz => ⟨((IsLocalization.Away.algebraMap_isUnit b).map z).ne_zero, fun a => hz.2 _⟩, fun z _ z' _ h =>
      AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers b) (RingHom.ext fun y => AlgHom.congr_fun h y)), fun z hz => ?_⟩, qc,
    Set.ext fun g => ⟨by rintro ⟨k, hk, rfl⟩; exact (hgeo k).2 hk, fun hg => ?_⟩, fun n z g ⟨ph, h1, h2⟩ => ?_⟩
  · obtain ⟨z', hz'⟩ : ∃ z' : D →+* kb, ∀ t, z' (algebraMap B _ t) = z t :=
      ⟨IsLocalization.Away.lift b (g := z.toRingHom) hz.1.isUnit, IsLocalization.Away.lift_eq _ _⟩
    refine ⟨⟨z', fun t => by rw [IsScalarTower.algebraMap_apply ka B D]; exact (hz' _).trans (z.commutes t)⟩, ⟨by simp, fun t => ?_⟩, AlgHom.ext hz'⟩
    obtain ⟨k, y, e⟩ := hsu t
    have := congrArg z' e
    rw [map_mul, hz', hz', ← eq_div_iff (by rw [map_pow]; exact pow_ne_zero _ hz.1)] at this
    change z' t ^ _ = z' t
    rw [this, div_pow, hz.2, hz.2]
  · obtain ⟨k, hk⟩ := aut ((η.toRingHom.comp (g : FractionFieldClosure B →+* FractionFieldClosure B)).comp η.symm.toRingHom) (RingHom.congr_fun (g := algebraMap D (FractionFieldClosure D))
      (IsLocalization.ringHom_ext (Submonoid.powers b) (j := RingHom.comp ((η.toRingHom.comp (g : FractionFieldClosure B →+* FractionFieldClosure B)).comp η.symm.toRingHom) (algebraMap D (FractionFieldClosure D))) (RingHom.ext fun y => by
        change η (g (η.symm (algebraMap D _ (algebraMap B D y)))) = algebraMap D _ (algebraMap B D y)
        rw [← hη, η.symm_apply_apply, galois_apply_algebraMap])))
    have : q k = g := AlgEquiv.ext fun x => η.injective ((hq _ _).trans ((hk _).trans (congrArg (fun t => η (g t)) (η.symm_apply_apply x))))
    exact ⟨k, (hgeo k).1 (this ▸ hg), this⟩
  · let σ : Ab B →+* Ab D := (η.toRingHom.comp (Ab B).val.toRingHom).codRestrict (Ab D) fun y =>
      IsIntegral.map_of_comp_eq (algebraMap B D) η.toRingHom (RingHom.ext fun t => (hη t).symm) y.2
    exact ⟨ph.comp σ, fun a => (congrArg ph (Subtype.ext (hη a))).trans (h1 _), fun x y hxy => h2 (σ x) (σ y) ((hq g x).symm.trans (congrArg η hxy))⟩
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra ka B]
  {e : FractionFieldClosure A →+* FractionFieldClosure B} {O : ValuationSubring (FractionFieldClosure A)} {w : ValuationSubring (FractionFieldClosure B)} {r : O →+* kb} {Q : ℕ} {A₀ B₀ : Type} [CommRing A₀] [IsDomain A₀] [Algebra ka A₀]
  [CommRing B₀] [IsDomain B₀] [Algebra ka B₀] [Algebra A₀ B₀] {u₀ : A₀ →ₐ[ka] kb} {β : B →ₐ[ka] B₀} {e₀ : FractionFieldClosure A₀ →+* FractionFieldClosure B₀} {θ : kb ≃+* FractionFieldClosure A₀} {s : w →+* FractionFieldClosure B₀}
  (F : NormalisedFibreData e w r Q u₀ β e₀ θ s) (hs : Function.Surjective r) {b : B} (hw : IsGaussRingOnChart b e O w)
  {H : Subgroup (FractionFieldGaloisGroup B)} {π : H →* FractionFieldGaloisGroup B₀} (hH : H ≤ st w) (hπ : ∀ (g : H) (a : w) h, π g (s a) = s ⟨g.1 a, h⟩)
  [IsScalarTower ka A₀ B₀] [Algebra.IsAlgebraic ka kb] [Algebra A B] (ph : Ab A →+* kb) (hA : ∀ x : Ab A, x.1 ∈ O) (hph : ∀ x, ph x = r ⟨x.1, hA x⟩) (hon : Function.Surjective ph)
include F hs hw hph hon hH hπ
theorem fibre_points_comp (hpr : ∀ g : FractionFieldGaloisGroup A₀, ∃ g' : FractionFieldGaloisGroup B₀, ∀ x, g' (e₀ x) = e₀ (g x)) (hN : ∀ g ∈ ImageFixingElements e, g ∈ st w → g ∈ H)
    (he : ∀ x : A, e (algebraMap A _ x) = algebraMap B _ (algebraMap A B x)) (u : A → kb) (hu : ∀ x, ph (algebraMap A _ x) = u x)
    (hx : ∀ z : B₀ →ₐ[ka] kb, z (β b) ≠ 0 → ∃ ph : Ab B₀ →+* kb, ∀ y, ph (algebraMap B₀ _ y) = z y)
    (hl : ∀ z : B →ₐ[ka] kb, z b ≠ 0 → (∀ x, z (algebraMap A B x) = ph (algebraMap A _ x)) →
      ∃ O₁, ∀ O', (O' ≤ w ∧ O'.comap e = O ∧ IsValuationCenteredAtZeroLocus b O' ∧ ∀ (y : B) (x : Ab A), O'.valuation (algebraMap B (FractionFieldClosure B) y - e x) < 1 ↔ z y = ph x) ↔
        ∃ g ∈ ImageFixingElements e, act g w = w ∧ act g O₁ = O') :
    Set.BijOn (fun z : B₀ →ₐ[ka] kb => z.comp β) {z | z (β b) ≠ 0 ∧ ∀ x, z (algebraMap A₀ B₀ x) = u₀ x}
      {z | z b ≠ 0 ∧ ∀ x, z (algebraMap A B x) = u x} := by
  have hu' := fun {W : ValuationSubring (FractionFieldClosure B₀)} (hW : ∀ c, e₀ c ∈ W) {y c c'} => uq (e₀.comp θ.toRingHom) (W := W) (fun c => hW _) (y := y) (c := c) (c' := c')
  have key : ∀ z : B₀ →ₐ[ka] kb, z (β b) ≠ 0 → (∀ x, z (algebraMap A₀ B₀ x) = u₀ x) → ∃ (W : ValuationSubring (FractionFieldClosure B₀)) (V : ValuationSubring (FractionFieldClosure B)),
      (∀ a : w, a.1 ∈ V ↔ s a ∈ W) ∧ (∀ c, e₀ c ∈ W) ∧ (∀ y, W.valuation (algebraMap B₀ _ y - e₀ (θ (z y))) < 1) ∧
      V ≤ w ∧ V.comap e = O ∧ IsValuationCenteredAtZeroLocus b V ∧ ∀ (y : B) (x : Ab A), V.valuation (algebraMap B (FractionFieldClosure B) y - e x) < 1 ↔ z (β y) = ph x := fun z h1 h2 => by
    obtain ⟨p, hp⟩ := hx z h1
    obtain ⟨W, a1, a2⟩ := exists_valuationSubring_centred_fibre_point F hpr z h2 p hp
    obtain ⟨V, hV, h⟩ := SpecializationValuationComparison.pre s F.ker W
    have := (centred_and_comap_eq_iff F hs hw hV h).2 ⟨⟨fun y => mem_of_lt (a2 y) (a1 _), (SpecializationValuationComparison.eq_iff _ _).2 ⟨mem_of_lt (a2 _) (a1 _), fun a =>
      h1 (hu' a1 (a2 _) (by simpa using a))⟩⟩, eq_top_iff.2 fun c _ => a1 c⟩
    exact ⟨W, V, h, a1, a2, hV, this.2, this.1, fun y x => (rel_val F hw ph hA hph hV h y x).trans ⟨fun a => hu' a1 (a2 _) a, fun a => a ▸ a2 _⟩⟩
  have hm : ∀ z : B₀ →ₐ[ka] kb, z (β b) ≠ 0 → (∀ x, z (algebraMap A₀ B₀ x) = u₀ x) → ∀ x, z (β (algebraMap A B x)) = ph (algebraMap A _ x) := fun z h1 h2 x => by
    obtain ⟨W, V, -, -, -, -, -, -, h⟩ := key z h1 h2
    exact (h _ _).1 (by rw [← he]; exact (congrArg V.valuation (sub_self _)).trans_lt (by simp))
  have hinj : ∀ z z' : B₀ →ₐ[ka] kb, z (β b) ≠ 0 → (∀ x, z (algebraMap A₀ B₀ x) = u₀ x) → (∀ x, z' (algebraMap A₀ B₀ x) = u₀ x) → (∀ y, z' (β y) = z (β y)) → z = z' :=
    fun z z' h1 h2 h2' h => by
    obtain ⟨W, V, a1, a2, a3, a4⟩ := key z h1 h2
    obtain ⟨W', V', b1, b2, b3, b4⟩ := key z' (h b ▸ h1) h2'
    simp only [h] at b4
    obtain ⟨O₁, hO⟩ := hl (z.comp β) h1 (hm z h1 h2)
    obtain ⟨g, g1, g2, g3⟩ := (hO V).1 a4
    obtain ⟨k, k1, k2, k3⟩ := (hO V').1 b4
    rw [act_iff] at g2 g3 k2 k3
    have t1 : k * g⁻¹ ∈ ImageFixingElements e := (fx e).mul_mem k1 ((fx e).inv_mem g1)
    have t2 : k * g⁻¹ ∈ st w := (st w).mul_mem k2 ((st w).inv_mem g2)
    have t3 : ∀ a, π ⟨_, hN _ t1 t2⟩ a ∈ W' ↔ a ∈ W := fun a => by
      obtain ⟨a, rfl⟩ := F.sur a
      rw [hπ _ a ((t2 _).2 a.2), ← b1, ← a1]
      refine (k3 _).trans ((g3 _).symm.trans (Iff.of_eq (congrArg (· ∈ V) (g.apply_symm_apply _))))
    ext y
    have := (SpecializationValuationComparison.lt_of (π ⟨_, hN _ t1 t2⟩ : FractionFieldClosure B₀ →+* FractionFieldClosure B₀) t3 _).2 (a3 y)
    rw [RingHom.coe_coe, map_sub, galois_apply_algebraMap, PushforwardInertiaCocycle.nf_map F hs hw hH hπ _ t1] at this
    exact hu' b2 this (b3 y)
  refine ⟨fun z hz => ⟨hz.1, fun x => (hm z hz.1 hz.2 x).trans (hu x)⟩,
    fun z hz z' hz' h => hinj z z' hz.1 hz.2 hz'.2 fun y => (DFunLike.congr_fun h y).symm, fun z hz => ?_⟩
  obtain ⟨V, hO⟩ := hl z hz.1 fun x => (hz.2 x).trans (hu x).symm
  obtain ⟨a1, a2, a3, a4⟩ := (hO V).2 ⟨1, fun _ => rfl, (act_iff _ _ _).2 fun _ => Iff.rfl, (act_iff _ _ _).2 fun _ => Iff.rfl⟩
  obtain ⟨W, h⟩ := SpecializationValuationComparison.img s F.sur F.ker V a1
  have b1 : ∀ c, e₀ c ∈ W := fun c => show c ∈ W.comap e₀ from ((centred_and_comap_eq_iff F hs hw a1 h).1 ⟨a3, a2⟩).2 ▸ trivial
  have b2 : ∀ y, W.valuation (algebraMap B₀ _ (β y) - e₀ (θ (z y))) < 1 := fun y => by
    obtain ⟨x, hx⟩ := hon (z y)
    rw [← hx, ← rel_val F hw ph hA hph a1 h, a4, hx]
  obtain ⟨z₀, h0⟩ := exists_ringHom_valuation_sub_lt_one (e₀.comp θ.toRingHom) (W := W) (fun c => b1 _) (algebraMap B₀ _) fun y => by
    obtain ⟨c, -, hc⟩ := (cst e₀ (O := ⊤) (w := W) (fun c => ⟨fun _ => trivial, fun _ => b1 c⟩) (algebraMap B₀ _ y)).2 fun V' c1 c2 =>
      F.int V' (fun c => c2 c trivial) (fun y => mem_of_lt (SpecializationValuationComparison.lt_mono c1 (b2 y)) (c2 _ trivial)) y
    obtain ⟨c, rfl⟩ := θ.surjective c
    exact ⟨c, hc⟩
  have b3 : ∀ y, z₀ (β y) = z y := fun y => hu' b1 (h0 _) (b2 y)
  have b4 : ∀ x, z₀ (algebraMap A₀ B₀ x) = u₀ x := fun x => hu' b1 (h0 _) (by
    change W.valuation (_ - e₀ (θ _)) < 1
    rw [F.th, F.he]; simp)
  let z₁ : B₀ →ₐ[ka] kb := ⟨z₀, fun t => by rw [← β.commutes, ← z.commutes]; exact b3 _⟩
  exact ⟨z₁, ⟨fun a => hz.1 ((b3 b).symm.trans a), b4⟩, AlgHom.ext b3⟩
end PadicSections.G.FunctionFieldLanglands.RestrictionFibrePoints
