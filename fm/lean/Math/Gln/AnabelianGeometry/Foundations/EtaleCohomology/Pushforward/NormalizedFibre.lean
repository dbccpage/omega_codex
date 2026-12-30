import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.Places
noncomputable section
open Classical IsLocalRing
namespace PadicSections.G.FunctionFieldLanglands.PushforwardNormalization
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity PushforwardModel LocalSystemEquidistribution HE
theorem clo {D κ : Type} [CommRing D] [IsDomain D] [Field κ] [IsAlgClosed κ] [Algebra D κ] (hi : Function.Injective (algebraMap D κ)) (ha : Algebra.IsAlgebraic D κ) :
    ∃ θ : κ ≃+* FractionFieldClosure D, ∀ d, θ (algebraMap D κ d) = algebraMap D _ d := by
  letI : Algebra (FractionRing D) κ := (IsFractionRing.lift hi).toAlgebra
  have : IsScalarTower D (FractionRing D) κ := IsScalarTower.of_algebraMap_eq fun d => (IsFractionRing.lift_algebraMap hi d).symm
  have := isAlgClosure_of_isAlgebraic (ha.extendScalars (IsFractionRing.injective D (FractionRing D)))
  refine ⟨(IsAlgClosure.equiv (FractionRing D) κ (FractionFieldClosure D)).toRingEquiv, fun d => ?_⟩
  rw [IsScalarTower.algebraMap_apply D (FractionRing D) κ, IsScalarTower.algebraMap_apply D (FractionRing D) (FractionFieldClosure D)]
  exact (IsAlgClosure.equiv (FractionRing D) κ (FractionFieldClosure D)).commutes _
theorem exists_finite_normalization (k : Type) {D κ : Type} [Field k] [PerfectField k] [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D] [Field κ] (f : D →+* κ) (hf : Function.Injective f) :
    ∃ (E : Type) (_ : CommRing E) (_ : IsDomain E) (_ : Algebra D E) (f' : E →+* κ), Module.Finite D E ∧ IsIntegrallyClosed E ∧ Function.Injective f' ∧
      (∀ d, f' (algebraMap D E d) = f d) ∧ ∀ y, ∃ p q, f' y = f p / f q := by
  refine ⟨integralClosure D (FractionRing D), _, inferInstance, _, (IsFractionRing.lift hf).comp (Subalgebra.val _).toRingHom, Mv.fN_of k D _,
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing D), (IsFractionRing.lift (K := FractionRing D) hf).injective.comp Subtype.val_injective,
    fun d => IsFractionRing.lift_algebraMap hf d, fun y => ?_⟩
  obtain ⟨p, q, -, e⟩ := IsFractionRing.div_surjective (A := D) y.1
  exact ⟨p, q, (congrArg (IsFractionRing.lift hf) e.symm).trans (by rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap])⟩
theorem base (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] [Finite ka] [Algebra.IsAlgebraic ka kb] (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Subalgebra ka kb, Finite S ∧ IsField S ∧ ∀ x, x ∈ S ↔ x ^ Nat.card ka ^ n = x := by
  letI := Fintype.ofFinite ka
  have h : ∀ x, x ∈ AlgHom.equalizer (FiniteField.frobeniusAlgHom ka kb ^ n) (AlgHom.id ka kb) ↔ x ^ Nat.card ka ^ n = x := fun x => by
    rw [AlgHom.mem_equalizer, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, Nat.card_eq_fintype_card]; rfl
  refine ⟨_, ?_, Subalgebra.isField_of_algebraic _, h⟩
  refine Set.Finite.subset (Polynomial.X ^ Nat.card ka ^ n - Polynomial.X : Polynomial kb).roots.toFinset.finite_toSet fun x hx => ?_
  have := FiniteField.X_pow_card_pow_sub_X_ne_zero kb (show n ≠ 0 by omega) (Finite.one_lt_card (α := ka))
  have h2 := (h x).1 hx
  generalize Nat.card ka ^ n = N at *
  simp [this, h2]
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra ka B]
structure NormalisedFibreData (e : FractionFieldClosure A →+* FractionFieldClosure B) {O : ValuationSubring (FractionFieldClosure A)} (w : ValuationSubring (FractionFieldClosure B)) (r : O →+* kb) (Q : ℕ) {A₀ B₀ : Type} [CommRing A₀] [IsDomain A₀] [Algebra ka A₀]
    [CommRing B₀] [IsDomain B₀] [Algebra ka B₀] [Algebra A₀ B₀] (u₀ : A₀ →ₐ[ka] kb) (β : B →ₐ[ka] B₀) (e₀ : FractionFieldClosure A₀ →+* FractionFieldClosure B₀) (θ : kb ≃+* FractionFieldClosure A₀) (s : w →+* FractionFieldClosure B₀) : Prop where
  fld : IsField A₀
  fin : Finite A₀
  ft : Algebra.FiniteType ka B₀
  nm : IsIntegrallyClosed B₀
  th : ∀ a, θ (u₀ a) = algebraMap A₀ _ a
  rg : ∀ x, x ^ Q = x ↔ ∃ a, u₀ a = x
  he : ∀ a : A₀, e₀ (algebraMap A₀ _ a) = algebraMap B₀ _ (algebraMap A₀ B₀ a)
  sur : Function.Surjective s
  ker : ∀ a, s a = 0 ↔ w.valuation a.1 < 1
  sB : ∀ (y : B) h, s ⟨algebraMap B _ y, h⟩ = algebraMap B₀ _ (β y)
  sO : ∀ (c : O) h, s ⟨e c, h⟩ = e₀ (θ (r c))
  int : ∀ W : ValuationSubring (FractionFieldClosure B₀), (∀ c, e₀ c ∈ W) → (∀ y, algebraMap B₀ _ (β y) ∈ W) → ∀ y : B₀, algebraMap B₀ _ y ∈ W
  fix : ∀ τ : FractionFieldClosure B₀ →+* FractionFieldClosure B₀, (∀ a : A₀, τ (e₀ (algebraMap A₀ _ a)) = e₀ (algebraMap A₀ _ a)) → (∀ y, τ (algebraMap B₀ _ (β y)) = algebraMap B₀ _ (β y)) →
    ∀ y : B₀, τ (algebraMap B₀ _ y) = algebraMap B₀ _ y
theorem core {κ : Type} [Field κ] [IsAlgClosed κ] [Algebra ka κ] [Finite ka] [Algebra.FiniteType ka B] {S : Type} [CommRing S] [Algebra ka S] [Finite S] (φ : S →ₐ[ka] κ) (γ : B →ₐ[ka] κ) :
    ∃ (E : Type) (_ : CommRing E) (_ : IsDomain E) (_ : Algebra ka E) (_ : Algebra S E) (_ : IsScalarTower ka S E) (β : B →ₐ[ka] E) (f : E →+* κ),
      Algebra.FiniteType ka E ∧ IsIntegrallyClosed E ∧ Function.Injective f ∧ (∀ a, f (algebraMap S E a) = φ a) ∧ (∀ y, f (β y) = γ y) ∧
      (∀ W : ValuationSubring κ, (∀ a, φ a ∈ W) → (∀ y, γ y ∈ W) → ∀ y, f y ∈ W) ∧ ∀ K : Subfield κ, (∀ a, φ a ∈ K) → (∀ y, γ y ∈ K) → ∀ y, f y ∈ K := by
  let D := φ.range ⊔ γ.range
  have hD : D.FG := by
    have : Algebra.FiniteType ka S := inferInstance
    simp only [D, ← Algebra.map_top]
    exact (Algebra.FiniteType.out.map φ).sup (Algebra.FiniteType.out.map γ)
  have := (Subalgebra.fg_iff_finiteType _).1 hD
  have hT : ∀ T : Subring κ, (∀ a, φ a ∈ T) → (∀ y, γ y ∈ T) → ∀ d : D, d.1 ∈ T := fun T h1 h2 d =>
    (sup_le (by rintro _ ⟨a, rfl⟩; exact h1 a) (by rintro _ ⟨a, rfl⟩; exact h2 a) : D ≤ { T with algebraMap_mem' := fun r => φ.commutes r ▸ h1 _ }) d.2
  obtain ⟨E, _, _, _, f, h1, h2, h3, h4, h5⟩ := exists_finite_normalization ka D.val.toRingHom Subtype.val_injective
  letI : Algebra ka E := ((algebraMap D E).comp (algebraMap ka D)).toAlgebra
  have : IsScalarTower ka D E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ' := (IsScalarTower.toAlgHom ka D E).comp (φ.codRestrict D fun a => (le_sup_left : φ.range ≤ D) ⟨a, rfl⟩)
  letI : Algebra S E := φ'.toRingHom.toAlgebra
  refine ⟨E, _, inferInstance, _, _, IsScalarTower.of_algebraMap_eq fun r => (φ'.commutes r).symm,
    (IsScalarTower.toAlgHom ka D E).comp (γ.codRestrict D fun a => (le_sup_right : γ.range ≤ D) ⟨a, rfl⟩), f,
    Algebra.FiniteType.trans (S := D) inferInstance inferInstance, h2, h3, fun a => h4 _, fun y => h4 _, fun W a b y => ?_, fun K a b y => ?_⟩
  · obtain ⟨P, hP, e⟩ := Algebra.IsIntegral.isIntegral (R := D) y
    refine ValConjDet.mem_of_int W.toSubring W le_rfl ⟨P.map (D.val.toRingHom.codRestrict W.toSubring (hT _ a b)), hP.map _, ?_⟩
    have := congrArg f e
    rw [Polynomial.hom_eval₂, map_zero, show f.comp (algebraMap D E) = D.val.toRingHom from RingHom.ext h4] at this
    rw [Polynomial.eval₂_map]; exact this
  · obtain ⟨p, q, e⟩ := h5 y
    exact e ▸ K.div_mem (hT K.toSubring a b p) (hT K.toSubring a b q)
theorem fibre [Finite ka] [IsAlgClosed kb] [Algebra.IsAlgebraic ka kb] [Algebra.FiniteType ka B] (e : FractionFieldClosure A →+* FractionFieldClosure B) {O : ValuationSubring (FractionFieldClosure A)} (w : ValuationSubring (FractionFieldClosure B)) (r : O →+* kb)
    (hs : Function.Surjective r) (hr : ∀ c, r c = 0 ↔ O.valuation c.1 < 1) (hw : ∀ c, e c ∈ w ↔ c ∈ O) (hB : ∀ y : B, algebraMap B (FractionFieldClosure B) y ∈ w)
    (hk : ∀ x : ka, ∃ c : O, e c = algebraMap B _ (algebraMap ka B x) ∧ r c = algebraMap ka kb x) (hal : HasAlgebraicResidueField e w) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (A₀ B₀ : Type) (_ : CommRing A₀) (_ : IsDomain A₀) (_ : Algebra ka A₀) (_ : CommRing B₀) (_ : IsDomain B₀) (_ : Algebra ka B₀) (_ : Algebra A₀ B₀) (_ : IsScalarTower ka A₀ B₀)
      (u₀ : A₀ →ₐ[ka] kb) (β : B →ₐ[ka] B₀) (e₀ : FractionFieldClosure A₀ →+* FractionFieldClosure B₀) (θ : kb ≃+* FractionFieldClosure A₀) (s : w →+* FractionFieldClosure B₀), NormalisedFibreData e w r (Nat.card ka ^ n) u₀ β e₀ θ s := by
  obtain ⟨κ, _, _, π, hπ, hres⟩ : ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (π : w →+* κ), Function.Surjective π ∧ ∀ a, π a = 0 ↔ w.valuation a.1 < 1 :=
    ⟨_, _, GrdNineADropBasic_res_algClosed w, residue w, residue_surjective, fun a => by rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : kb →+* κ, ∀ (c : O) h, π ⟨e c, h⟩ = φ (r c) := ⟨r.liftOfSurjective hs ⟨π.comp (e.restrict O w fun x hx => (hw x).2 hx), fun a ha =>
    (hres _).2 ((SpecializationValuationComparison.lt_of _ hw _).2 ((hr a).1 ha))⟩, fun c h => by rw [RingHom.liftOfRightInverse_comp_apply]; rfl⟩
  obtain ⟨S, h1, h2, h3⟩ := base ka kb n hn
  letI : Algebra ka κ := (φ.comp (algebraMap ka kb)).toAlgebra
  let φ' : kb →ₐ[ka] κ := ⟨φ, fun _ => rfl⟩
  let γ : B →ₐ[ka] κ := ⟨π.comp ((algebraMap B (FractionFieldClosure B)).codRestrict w hB), fun x => by
    obtain ⟨c, a, b⟩ := hk x
    exact (congrArg π (Subtype.ext a.symm)).trans ((hφ c ((hw c).2 c.2)).trans (congrArg φ b))⟩
  obtain ⟨E, _, _, _, _, _, β, f, a1, a2, a3, a4, a5, a6, a7⟩ := core (φ'.comp S.val) γ
  letI := f.toAlgebra
  have : IsScalarTower ka E κ := IsScalarTower.of_algebraMap_eq fun x => by
    rw [← β.commutes, ← γ.commutes]; exact (a5 _).symm
  obtain ⟨η, hη⟩ := clo (D := E) a3 ⟨fun y => by
    obtain ⟨y, rfl⟩ := hπ y
    refine hal κ E π a3 hres (fun c h => ?_) (fun y h => ?_) y
    · rw [hφ ⟨c, (hw c).1 h⟩]
      exact ((Algebra.IsIntegral.isIntegral (R := ka) _).map φ').tower_top.isAlgebraic
    · exact (show _ = π ⟨_, h⟩ from a5 y) ▸ isAlgebraic_algebraMap (β y)⟩
  obtain ⟨θ, hθ⟩ := clo (D := S) (κ := kb) Subtype.val_injective ⟨fun y => (Algebra.IsIntegral.isIntegral (R := ka) y).tower_top.isAlgebraic⟩
  have b1 : ∀ a : S, η (φ a) = algebraMap E _ (algebraMap S E a) := fun a => by rw [← hη]; exact congrArg η (a4 a).symm
  have b2 : ∀ y, η (γ y) = algebraMap E _ (β y) := fun y => by rw [← hη]; exact congrArg η (a5 y).symm
  have b3 : ∀ a : S, θ.symm (algebraMap S _ a) = a := fun a => by rw [← hθ, θ.symm_apply_apply]; rfl
  refine ⟨S, E, _, inferInstance, _, _, inferInstance, _, _, inferInstance, S.val, β, (η.toRingHom.comp φ).comp θ.symm.toRingHom, θ, η.toRingHom.comp π, h2, h1, a1, a2, hθ,
    fun x => (h3 x).symm.trans ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, h⟩ => h ▸ a.2⟩, fun a => (congrArg (fun t => η (φ t)) (b3 a)).trans (b1 a), η.surjective.comp hπ,
    fun a => by rw [← hres]; simp, fun y h => b2 y, fun c h => by simp [hφ], fun W c1 c2 y => ?_, fun τ c1 c2 y => ?_⟩
  · rw [← hη]
    exact a6 (W.comap η.toRingHom) (fun a => show η (φ a) ∈ W by simpa using c1 (θ a)) (fun y => show η _ ∈ W from b2 y ▸ c2 y) y
  · rw [← hη]
    refine a7 ((τ.comp η.toRingHom).eqLocusField η.toRingHom) (fun a => ?_) (fun y => show τ (η _) = η _ from (b2 y).symm ▸ c2 y) y
    have := c1 a
    change τ (η (φ (θ.symm _))) = η (φ (θ.symm _)) at this
    rw [b3] at this; exact this
end PadicSections.G.FunctionFieldLanglands.PushforwardNormalization
