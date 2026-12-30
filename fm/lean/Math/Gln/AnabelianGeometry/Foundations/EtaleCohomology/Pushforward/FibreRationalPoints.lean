import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.FibreCocycles
noncomputable section
open Classical IsLocalRing Matrix
namespace PadicSections.G.FunctionFieldLanglands.PushforwardPointValuation
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity SpecializationCocycleGluing PushforwardCocycleRestriction PushforwardModel PushforwardNormalization PushforwardGeometricGaloisGroup LocalSystemEquidistribution HE
theorem uq {k M : Type} [Field k] [Field M] (f : k →+* M) {W : ValuationSubring M} (hW : ∀ c, f c ∈ W) {y : M} {c c' : k}
    (h : W.valuation (y - f c) < 1) (h' : W.valuation (y - f c') < 1) : c = c' := by
  have := lt_trans' (lt_symm h) h'
  rw [← map_sub, SpecializationValuationComparison.lt_iff, ← map_inv₀] at this
  exact sub_eq_zero.1 (f.injective ((this.resolve_right fun a => a (hW _)).trans (map_zero f).symm))
theorem exists_ringHom_valuation_sub_lt_one {k M D : Type} [Field k] [Field M] [CommRing D] (f : k →+* M) {W : ValuationSubring M} (hW : ∀ c, f c ∈ W) (j : D →+* M)
    (h : ∀ y, ∃ c, W.valuation (j y - f c) < 1) : ∃ z : D →+* k, ∀ y, W.valuation (j y - f (z y)) < 1 := by
  choose z hz using h
  exact ⟨{ toFun := z
           map_one' := uq f hW (hz 1) (by simp)
           map_zero' := uq f hW (hz 0) (by simp)
           map_mul' := fun a b => uq f hW (hz _) (by rw [map_mul, map_mul]; exact lt_mul (hz a) (hz b) (hW _) (hW _))
           map_add' := fun a b => uq f hW (hz _) (by rw [map_add, map_add, add_sub_add_comm]; exact Valuation.map_add_lt _ (hz a) (hz b)) }, hz⟩
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra ka B]
  {e : FractionFieldClosure A →+* FractionFieldClosure B} {O : ValuationSubring (FractionFieldClosure A)} {w : ValuationSubring (FractionFieldClosure B)} {r : O →+* kb} {Q : ℕ} {A₀ B₀ : Type} [CommRing A₀] [IsDomain A₀] [Algebra ka A₀]
  [CommRing B₀] [IsDomain B₀] [Algebra ka B₀] [Algebra A₀ B₀] {u₀ : A₀ →ₐ[ka] kb} {β : B →ₐ[ka] B₀} {e₀ : FractionFieldClosure A₀ →+* FractionFieldClosure B₀} {θ : kb ≃+* FractionFieldClosure A₀} {s : w →+* FractionFieldClosure B₀}
  (F : NormalisedFibreData e w r Q u₀ β e₀ θ s) (hs : Function.Surjective r) {b : B} (hw : IsGaussRingOnChart b e O w)
  {H : Subgroup (FractionFieldGaloisGroup B)} {π : H →* FractionFieldGaloisGroup B₀} (hH : H ≤ st w) (hπ : ∀ (g : H) (a : w) h, π g (s a) = s ⟨g.1 a, h⟩)
include F
include hw hπ in
theorem frb (z : B₀ →ₐ[ka] kb) (n : ℕ) (g : H) (h : Frb z n (π g)) : Frb (z.comp β) n g.1 := by
  obtain ⟨ph, h1, h2⟩ := h
  let i : Ab B →+* w := (Ab B).val.toRingHom.codRestrict w fun y => ab_mem hw.1.1 y.2
  let σ : Ab B →+* Ab B₀ := (s.comp i).codRestrict (Ab B₀) fun y =>
    (integralClosure.isIntegral y).map_of_comp_eq β.toRingHom (s.comp i) (RingHom.ext fun t => (F.sB t _).symm)
  refine ⟨ph.comp σ, fun a => (congrArg ph (Subtype.ext (F.sB a _))).trans (h1 _), fun x y hxy => h2 _ _ ?_⟩
  exact (hπ g (i x) (hxy ▸ (i y).2)).trans (congrArg s (Subtype.ext hxy))
variable [IsScalarTower ka A₀ B₀] [Algebra.IsAlgebraic ka kb]
theorem exists_valuationSubring_centred_fibre_point (hpr : ∀ g : FractionFieldGaloisGroup A₀, ∃ g' : FractionFieldGaloisGroup B₀, ∀ x, g' (e₀ x) = e₀ (g x)) (z : B₀ →ₐ[ka] kb) (hz : ∀ a, z (algebraMap A₀ B₀ a) = u₀ a)
    (ph : Ab B₀ →+* kb) (hph : ∀ y, ph (algebraMap B₀ _ y) = z y) :
    ∃ W : ValuationSubring (FractionFieldClosure B₀), (∀ c, e₀ c ∈ W) ∧ ∀ y, W.valuation (algebraMap B₀ _ y - e₀ (θ (z y))) < 1 := by
  have hi : ∀ x, e₀ x ∈ Ab B₀ := fun x => by
    obtain ⟨x, rfl⟩ := θ.surjective x
    exact (Algebra.IsIntegral.isIntegral (R := ka) x).map_of_comp_eq (algebraMap ka B₀) (e₀.comp θ.toRingHom) (RingHom.ext fun t => by
      change algebraMap B₀ _ (algebraMap ka B₀ t) = e₀ (θ (algebraMap ka kb t))
      rw [← u₀.commutes, F.th, F.he, ← IsScalarTower.algebraMap_apply ka A₀ B₀])
  obtain ⟨g, hg⟩ := aut (θ.toRingHom.comp (ph.comp (e₀.codRestrict (Ab B₀) hi))) fun a => by
    rw [← F.th a, ← hz, ← hph]
    exact congrArg (fun t => θ (ph t)) (Subtype.ext ((congrArg e₀ (by rw [hph, hz, F.th])).trans (F.he a)))
  obtain ⟨g', hg'⟩ := hpr g
  obtain ⟨W, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (Ab B₀).toSubring) (RingHom.ker ph) (RingHom.ker_ne_top ph)
  have h3 := (act_iff g' _ W).1 rfl
  refine ⟨act g' W, fun c => ?_, fun y => ?_⟩
  · obtain ⟨c, rfl⟩ := g.surjective c
    rw [← hg', h3]; exact h1 (hi c)
  · obtain ⟨x, hx⟩ := g.surjective (θ (z y))
    rw [← hx, ← hg', ← galois_apply_algebraMap g', ← map_sub]
    refine (SpecializationValuationComparison.lt_of (g' : FractionFieldClosure B₀ →+* FractionFieldClosure B₀) h3 _).2 (W.mem_nonunits_iff.1 (h2 ⟨algebraMap B₀ (Ab B₀) y - ⟨_, hi x⟩, ?_, rfl⟩))
    change ph (algebraMap B₀ (Ab B₀) y - ⟨_, hi x⟩) = 0
    rw [map_sub, hph, sub_eq_zero]
    exact θ.injective (hx.symm.trans (hg x))
variable [Algebra A B] (ph : Ab A →+* kb) (hA : ∀ x : Ab A, x.1 ∈ O) (hph : ∀ x, ph x = r ⟨x.1, hA x⟩) (hon : Function.Surjective ph)
include hs hw hph hon
omit [IsScalarTower ka A₀ B₀] [Algebra.IsAlgebraic ka kb] [Algebra A B] hs hon in
theorem rel_val {V : ValuationSubring (FractionFieldClosure B)} {W : ValuationSubring (FractionFieldClosure B₀)} (hV : V ≤ w) (h : ∀ a : w, a.1 ∈ V ↔ s a ∈ W) (y : B) (x : Ab A) :
    V.valuation (algebraMap B _ y - e x) < 1 ↔ W.valuation (algebraMap B₀ _ (β y) - e₀ (θ (ph x))) < 1 := by
  rw [hph, ← F.sB y (hw.1.1 y), ← F.sO _ ((wO hw _).2 (hA x)), ← map_sub, ← SpecializationValuationComparison.rel_lt s F.ker hV h]; rfl
include hH hπ in
theorem pts [Finite ka] (n : ℕ) (hQ : Q = Nat.card ka ^ n) (hpr : ∀ g : FractionFieldGaloisGroup A₀, ∃ g' : FractionFieldGaloisGroup B₀, ∀ x, g' (e₀ x) = e₀ (g x)) (hN : ∀ g ∈ ImageFixingElements e, g ∈ st w → g ∈ H)
    (he : ∀ x : A, e (algebraMap A _ x) = algebraMap B _ (algebraMap A B x)) (u : A → kb) (hu : ∀ x, ph (algebraMap A _ x) = u x)
    (hx : ∀ z : B₀ →ₐ[ka] kb, z (β b) ≠ 0 → ∃ ph : Ab B₀ →+* kb, ∀ y, ph (algebraMap B₀ _ y) = z y)
    (hl : ∀ z : B →ₐ[ka] kb, z b ≠ 0 → (∀ x, z (algebraMap A B x) = ph (algebraMap A _ x)) →
      ∃ O₁, ∀ O', (O' ≤ w ∧ O'.comap e = O ∧ IsValuationCenteredAtZeroLocus b O' ∧ ∀ (y : B) (x : Ab A), O'.valuation (algebraMap B (FractionFieldClosure B) y - e x) < 1 ↔ z y = ph x) ↔
        ∃ g ∈ ImageFixingElements e, act g w = w ∧ act g O₁ = O') :
    Set.BijOn (fun z : B₀ →ₐ[ka] kb => z.comp β) {z | z (β b) ≠ 0 ∧ Rat n z ∧ ∀ x, z (algebraMap A₀ B₀ x) = u₀ x}
      {z | z b ≠ 0 ∧ Rat n z ∧ ∀ x, z (algebraMap A B x) = u x} := by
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
  refine ⟨fun z hz => ⟨hz.1, fun a => hz.2.1 _, fun x => (hm z hz.1 hz.2.2 x).trans (hu x)⟩,
    fun z hz z' hz' h => hinj z z' hz.1 hz.2.2 hz'.2.2 fun y => (DFunLike.congr_fun h y).symm, fun z hz => ?_⟩
  obtain ⟨V, hO⟩ := hl z hz.1 fun x => (hz.2.2 x).trans (hu x).symm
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
  letI := Fintype.ofFinite ka
  have hf : ∀ x, (FiniteField.frobeniusAlgHom ka kb ^ n) x = x ^ Nat.card ka ^ n := fun x => by
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, Nat.card_eq_fintype_card]
  have b5 : z₁ (β b) ≠ 0 := fun a => hz.1 ((b3 b).symm.trans a)
  have := hinj z₁ ((FiniteField.frobeniusAlgHom ka kb ^ n).comp z₁) b5 b4 (fun x => (hf _).trans (hQ ▸ (congrArg (· ^ Q) (b4 x)).trans ((F.rg _).2 ⟨x, rfl⟩)))
    fun y => (hf _).trans (show z₀ (β y) ^ _ = z₀ (β y) from (b3 y).symm ▸ hz.2.1 y)
  exact ⟨z₁, ⟨b5, fun y => (hf _).symm.trans (DFunLike.congr_fun this y).symm, b4⟩, AlgHom.ext b3⟩
end PadicSections.G.FunctionFieldLanglands.PushforwardPointValuation
