import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.Cocycles
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.NormalizedFibre
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.Part01
noncomputable section
open Classical IsLocalRing
namespace PadicSections.G.FunctionFieldLanglands.PushforwardGeometricGaloisGroup
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity SpecializationCocycleGluing PushforwardModel PushforwardNormalization LocalSystemEquidistribution HE
theorem bar {M A' : Type} [Field M] [Field A'] {w : ValuationSubring M} (s : w →+* A') (hs : Function.Surjective s) (hr : ∀ a, s a = 0 ↔ w.valuation a.1 < 1)
    (g : M →+* M) (hg : ∀ a, g a ∈ w ↔ a ∈ w) : ∃ τ : A' →+* A', ∀ (a : w) h, τ (s a) = s ⟨g a, h⟩ :=
  ⟨s.liftOfSurjective hs ⟨s.comp (g.restrict w w fun x hx => (hg x).2 hx), fun a ha => (hr _).2 ((SpecializationValuationComparison.lt_of g hg _).2 ((hr a).1 ha))⟩,
    fun a _ => s.liftOfRightInverse_comp_apply _ _ _ a⟩
theorem aut {B : Type} [CommRing B] [IsDomain B] (τ : FractionFieldClosure B →+* FractionFieldClosure B) (h : ∀ y : B, τ (algebraMap B _ y) = algebraMap B _ y) : ∃ g : FractionFieldGaloisGroup B, ∀ x, g x = τ x := by
  let ψ : FractionFieldClosure B →ₐ[FractionRing B] FractionFieldClosure B := ⟨τ, fun k => by
    obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A := B) k
    change τ _ = _
    simp only [map_div₀, ← IsScalarTower.algebraMap_apply, h]⟩
  exact ⟨AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ), fun _ => rfl⟩
theorem dense {A : Type} [CommRing A] [IsDomain A] [Finite A] (hA : IsField A) (K : Subgroup (FractionFieldGaloisGroup A)) (hK : IsClosed (K : Set (FractionFieldGaloisGroup A))) (φ : FractionFieldGaloisGroup A) (hφ : φ ∈ K)
    (h : ∀ x, φ x = x → ∃ a, algebraMap A _ a = x) (g : FractionFieldGaloisGroup A) : g ∈ K := by
  have : Finite (FractionRing A) := Finite.of_surjective _ (IsFractionRing.surjective_iff_isField.2 hA)
  have : IsGalois (FractionRing A) (FractionFieldClosure A) := {}
  have := InfiniteGalois.fixingSubgroup_fixedField (⟨K, hK⟩ : ClosedSubgroup (FractionFieldGaloisGroup A))
  refine this.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
  obtain ⟨a, rfl⟩ := h x ((IntermediateField.mem_fixedField_iff _ _).1 hx φ hφ)
  exact galois_apply_algebraMap g a
theorem td1 {Ω M : Type} [Field Ω] [Field M] [Algebra Ω M] {x : M} (hx : Transcendental Ω x) (ha : ∀ y : M, IsAlgebraic (Algebra.adjoin Ω {x}) y) : Algebra.trdeg Ω M = 1 := by
  have h : IsTranscendenceBasis Ω ![x] := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨algebraicIndependent_iff_transcendental.2 hx, by
    rw [Set.range_unique]; exact ⟨ha⟩⟩
  rw [← h.cardinalMk_eq_trdeg]; simp
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra ka B]
  {e : FractionFieldClosure A →+* FractionFieldClosure B} {O : ValuationSubring (FractionFieldClosure A)} {w : ValuationSubring (FractionFieldClosure B)} {r : O →+* kb} {Q : ℕ} {A₀ B₀ : Type} [CommRing A₀] [IsDomain A₀] [Algebra ka A₀]
  [CommRing B₀] [IsDomain B₀] [Algebra ka B₀] [Algebra A₀ B₀] {u₀ : A₀ →ₐ[ka] kb} {β : B →ₐ[ka] B₀} {e₀ : FractionFieldClosure A₀ →+* FractionFieldClosure B₀} {θ : kb ≃+* FractionFieldClosure A₀} {s : w →+* FractionFieldClosure B₀}
  (F : NormalisedFibreData e w r Q u₀ β e₀ θ s) (hs : Function.Surjective r) {b : B} (hw : IsGaussRingOnChart b e O w)
include F hs hw
omit F hs [Algebra ka B] in
theorem wO (c) : e c ∈ w ↔ c ∈ O := hw.2.1 ▸ Iff.rfl
theorem con (x : FractionFieldClosure A₀) : ∃ c : O, s ⟨e c, (wO hw _).2 c.2⟩ = e₀ x ∧ θ (r c) = x := by
  obtain ⟨c, hc⟩ := (θ.surjective.comp hs) x
  exact ⟨c, (F.sO c _).trans (congrArg e₀ hc), hc⟩
theorem centred_and_comap_eq_iff {V : ValuationSubring (FractionFieldClosure B)} {W : ValuationSubring (FractionFieldClosure B₀)} (hV : V ≤ w) (h : ∀ a : w, a.1 ∈ V ↔ s a ∈ W) :
    (IsValuationCenteredAtZeroLocus b V ∧ V.comap e = O) ↔ (IsValuationCenteredAtZeroLocus (β b) W ∧ W.comap e₀ = ⊤) := by
  have h1 : V.comap e = O ↔ ∀ x, e₀ x ∈ W := ⟨fun h' x => by
    obtain ⟨c, hc, -⟩ := con F hs hw x
    rw [← hc, ← h]; exact (show c.1 ∈ V.comap e from h' ▸ c.2), fun h' => ValuationSubring.ext _ _ (pull e (wO hw) hV fun c hc =>
      (h ⟨_, (wO hw c).2 hc⟩).2 (F.sO ⟨c, hc⟩ _ ▸ h' _))⟩
  have h2 : ∀ y : B, algebraMap B _ y ∈ V ↔ algebraMap B₀ _ (β y) ∈ W := fun y => by rw [← F.sB y (hw.1.1 y), ← h]
  have h3 : V.valuation (algebraMap B _ b) = 1 ↔ W.valuation (algebraMap B₀ _ (β b)) = 1 := by
    rw [SpecializationValuationComparison.eq_iff, SpecializationValuationComparison.eq_iff, h2, ← F.sB b (hw.1.1 b), ← SpecializationValuationComparison.rel_lt s F.ker hV h]
  rw [h1, eq_top_iff]
  exact ⟨fun ⟨a, c⟩ => ⟨⟨F.int W c fun y => (h2 y).1 (a.1 y), h3.1 a.2⟩, fun x _ => c x⟩, fun ⟨a, c⟩ => ⟨⟨fun y => (h2 y).2 (a.1 _), h3.2 a.2⟩, fun x => c trivial⟩⟩
theorem dim (hal : HasAlgebraicResidueField e w) {x : FractionFieldClosure B} (hx : ∀ V : ValuationSubring (FractionFieldClosure B), (∀ c ∈ O, e c ∈ V) → (x ∈ V ↔ IsValuationCenteredAtZeroLocus b V)) : Algebra.trdeg A₀ B₀ = 1 := by
  letI := e₀.toAlgebra
  have hxw := (hx w fun c => (wO hw c).2).2 hw.1
  rw [← td inj inj isAlgebraic_fractionField_closure isAlgebraic_fractionField_closure F.he]
  refine td1 (x := s ⟨x, hxw⟩) (fun h => ?_) fun y => ?_
  · obtain ⟨c, e'⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    obtain ⟨c, hc, -⟩ := con F hs hw c
    have := e'.symm.trans hc.symm
    rw [← sub_eq_zero, ← map_sub, F.ker] at this
    exact this.ne (((gauss_valuation_iff e hx w).1 hw).2 c c.2)
  · obtain ⟨y, rfl⟩ := F.sur y
    refine hal _ _ s Subtype.val_injective F.ker (fun c h => ?_) (fun y h => IsIntegral.isAlgebraic (int_of (Algebra.adjoin (FractionFieldClosure A₀) {s ⟨x, hxw⟩}).toSubring _ fun W hW => ?_)) y
    · rw [F.sO ⟨c, (wO hw c).1 h⟩]
      exact isAlgebraic_algebraMap (R := Algebra.adjoin (FractionFieldClosure A₀) {s ⟨x, hxw⟩}) ⟨_, Subalgebra.algebraMap_mem _ _⟩
    · obtain ⟨V, hV, h'⟩ := SpecializationValuationComparison.pre s F.ker W
      exact (h' _).1 (((hx V fun c hc => (h' ⟨_, (wO hw c).2 hc⟩).2 (F.sO ⟨c, hc⟩ _ ▸ hW (Subalgebra.algebraMap_mem _ _))).1
        ((h' ⟨x, hxw⟩).2 (hW (Algebra.subset_adjoin rfl)))).1 y)
theorem grp (hkl : PlacesDifferByGeometricGroup e w) (g₁ : FractionFieldGaloisGroup B) (h1 : ∀ a, g₁ a ∈ w ↔ a ∈ w) (h2 : ∀ c ∈ O, w.valuation (g₁ (e c) - e c ^ Q) < 1) :
    ∃ (H : Subgroup (FractionFieldGaloisGroup B)) (π : H →* FractionFieldGaloisGroup B₀) (h₁ : g₁ ∈ H), IsClosed (H : Set (FractionFieldGaloisGroup B)) ∧ Continuous π ∧ Function.Surjective π ∧ H ≤ st w ∧
      (∀ (g : H) (a : w) h, π g (s a) = s ⟨g.1 a, h⟩) ∧ (∀ g ∈ ImageFixingElements e, g ∈ st w → g ∈ H) ∧ (∀ τ ∈ ImageFixingElements e₀, ∃ g : H, g.1 ∈ ImageFixingElements e ∧ π g = τ) ∧
      (∀ x, π ⟨g₁, h₁⟩ (e₀ x) = e₀ x ^ Q) ∧ ∀ g : FractionFieldGaloisGroup A₀, ∃ g' : FractionFieldGaloisGroup B₀, ∀ x, g' (e₀ x) = e₀ (g x) := by
  have : CompactSpace (FractionFieldGaloisGroup B) := absoluteGaloisCompact_holds _
  let H : Subgroup (FractionFieldGaloisGroup B) :=
    { carrier := {g | g ∈ st w ∧ ∃ τ : FractionFieldGaloisGroup B₀, ∀ (a : w) h, τ (s a) = s ⟨g a, h⟩}
      one_mem' := ⟨one_mem _, 1, fun _ _ => rfl⟩
      mul_mem' := fun {g g'} ⟨a, τ, h⟩ ⟨a', τ', h'⟩ => ⟨mul_mem a a', τ * τ', fun x hx => by
        rw [AlgEquiv.mul_apply, h' x ((a' x).2 x.2)]; exact h ⟨g' x, _⟩ hx⟩
      inv_mem' := fun {g} ⟨a, τ, h⟩ => ⟨inv_mem a, τ⁻¹, fun x hx => τ.injective (by
        have e1 : g (g⁻¹ x) = x := g.apply_symm_apply _
        rw [h ⟨_, hx⟩ (e1.symm ▸ x.2)]
        exact (τ.apply_symm_apply _).trans (congrArg s (Subtype.ext e1.symm)))⟩ }
  have hm : ∀ g : FractionFieldGaloisGroup B, g ∈ H ↔ ∀ x, (g x ∈ w ↔ x ∈ w) ∧ ((∃ (c : O) (a : A₀), e c = x ∧ r c = u₀ a) → w.valuation (g x - x) < 1) := fun g => by
    have k : ∀ (c : O) a h, r c = u₀ a → s ⟨e c, h⟩ = e₀ (algebraMap A₀ _ a) := fun c a h e' => by rw [F.sO, e', F.th]
    refine ⟨fun ⟨a, τ, h⟩ x => ⟨a x, ?_⟩, fun h => ⟨fun x => (h x).1, ?_⟩⟩
    · rintro ⟨c, a', rfl, e'⟩
      have h3 := (wO hw _).2 c.2
      have := h ⟨_, h3⟩ ((a _).2 h3)
      rw [k c a' h3 e', F.he, galois_apply_algebraMap, ← F.he, ← k c a' h3 e', eq_comm, ← sub_eq_zero, ← map_sub, F.ker] at this
      exact this
    · obtain ⟨τ, hτ⟩ := bar s F.sur F.ker (g : FractionFieldClosure B →+* FractionFieldClosure B) fun x => (h x).1
      obtain ⟨τ', hτ'⟩ := aut τ (F.fix τ (fun a => by
        obtain ⟨c, hc⟩ := hs (u₀ a)
        have h3 := (wO hw _).2 c.2
        rw [← k c a h3 hc, hτ _ ((h _).1.2 h3), ← sub_eq_zero, ← map_sub, F.ker]
        exact (h _).2 ⟨c, a, rfl, hc⟩) fun y => by
        rw [← F.sB y (hw.1.1 y), hτ _ ((h _).1.2 (hw.1.1 y))]; exact congrArg s (Subtype.ext (galois_apply_algebraMap g y)))
      exact ⟨τ', fun a h => (hτ' _).trans (hτ a h)⟩
  have hcl : IsClosed (H : Set (FractionFieldGaloisGroup B)) := by
    rw [show (H : Set (FractionFieldGaloisGroup B)) = _ from Set.ext hm]
    exact ev_closed fun x y => (y ∈ w ↔ x ∈ w) ∧ ((∃ (c : O) (a : A₀), e c = x ∧ r c = u₀ a) → w.valuation (y - x) < 1)
  have : CompactSpace H := isCompact_iff_compactSpace.1 hcl.isCompact
  choose τ hτ using fun g : H => g.2.2
  obtain ⟨π, hπ⟩ : ∃ π : H →* FractionFieldGaloisGroup B₀, ∀ (g : H) (a : w) h, π g (s a) = s ⟨g.1 a, h⟩ := ⟨MonoidHom.mk' τ fun a a' => AlgEquiv.ext fun y => by
    obtain ⟨y, rfl⟩ := F.sur y
    rw [AlgEquiv.mul_apply, hτ _ _ (((a * a').2.1 _).2 y.2), hτ _ _ ((a'.2.1 _).2 y.2)]; exact (hτ a ⟨_, _⟩ _).symm, hτ⟩
  have hc : Continuous π := SpecializationFixedPointsVariant.cont π fun y => by
    obtain ⟨y, rfl⟩ := F.sur y
    refine Subgroup.isOpen_mono (H₁ := (fx fun _ : Unit => (y : FractionFieldClosure B)).comap H.subtype) (H₂ := (MulAction.stabilizer (FractionFieldGaloisGroup B₀) (s y)).comap π) (fun h hh => ?_) ?_
    · exact (hπ h y ((h.2.1 _).2 y.2)).trans (congrArg s (Subtype.ext (hh ())))
    · convert (stab_open (K := FractionRing B) (y : FractionFieldClosure B)).preimage (continuous_subtype_val (p := (· ∈ H))) using 1
      exact Set.ext fun g => ⟨fun h => h (), fun h _ => h⟩
  have hN : ∀ g ∈ ImageFixingElements e, g ∈ st w → g ∈ H := fun g a a' => (hm g).2 fun x => ⟨a' x, by rintro ⟨c, -, rfl, -⟩; simp [a c]⟩
  have hsQ : ∀ (c : O) h, s ⟨g₁ (e c), h⟩ = e₀ (θ (r c)) ^ Q := fun c h => by
    rw [← F.sO c ((wO hw _).2 c.2), ← map_pow, ← sub_eq_zero, ← map_sub, F.ker]; exact h2 c c.2
  have h₁ : g₁ ∈ H := (hm g₁).2 fun x => ⟨h1 x, by
    rintro ⟨c, a, rfl, e'⟩
    have h3 := (wO hw _).2 c.2
    refine (F.ker (⟨_, (h1 _).2 h3⟩ - ⟨_, h3⟩)).1 ?_
    rw [map_sub, hsQ, F.sO, ← map_pow, ← map_pow, (F.rg _).2 ⟨a, e'.symm⟩, sub_self]⟩
  have hF : ∀ x, π ⟨g₁, h₁⟩ (e₀ x) = e₀ x ^ Q := fun x => by
    obtain ⟨c, hc, rfl⟩ := con F hs hw x
    rw [← hsQ c ((h1 _).2 ((wO hw _).2 c.2)), ← hc]; exact hπ _ _ _
  have hN0 : ∀ τ ∈ ImageFixingElements e₀, ∃ g : H, g.1 ∈ ImageFixingElements e ∧ π g = τ := fun τ hτ => by
    obtain ⟨g, a1, a2, a3⟩ := hkl _ ((τ : FractionFieldClosure B₀ →+* FractionFieldClosure B₀).comp s) s (fun a => by rw [← F.ker]; simp) F.ker
      (fun c h => by rw [RingHom.comp_apply, F.sO ⟨c, (wO hw c).1 h⟩]; exact hτ _) fun y h => by rw [RingHom.comp_apply, F.sB]; exact galois_apply_algebraMap τ _
    refine ⟨⟨g, hN g a1 a2⟩, a1, AlgEquiv.ext fun y => ?_⟩
    obtain ⟨y, rfl⟩ := F.sur y
    exact (hπ _ y ((a2 _).2 y.2)).trans (a3 y _)
  obtain ⟨q, qc, hq⟩ := PushforwardCocycleRestriction.res e₀ fun g x => by rw [F.he, galois_apply_algebraMap]
  have := F.fin
  have : T2Space (FractionFieldGaloisGroup A₀) := krullTopology_t2
  have hd := dense F.fld (q.comp π).range (isCompact_range (qc.comp hc)).isClosed _ ⟨⟨g₁, h₁⟩, rfl⟩ fun x hx => by
    obtain ⟨x, rfl⟩ := θ.surjective x
    have := congrArg e₀ hx
    rw [MonoidHom.comp_apply, hq, hF, ← map_pow, ← map_pow] at this
    obtain ⟨a, rfl⟩ := (F.rg x).1 (θ.injective (e₀.injective this))
    exact ⟨a, (F.th a).symm⟩
  refine ⟨H, π, h₁, hcl, hc, fun σ => ?_, fun g hg => hg.1, hπ, hN, hN0, hF, fun g => ?_⟩
  · obtain ⟨h, hh⟩ := hd (q σ)
    obtain ⟨g, -, hg⟩ := hN0 (σ * (π h)⁻¹) fun x => by rw [← hq, map_mul, map_inv, ← hh, MonoidHom.comp_apply, mul_inv_cancel]; rfl
    exact ⟨g * h, by rw [map_mul, hg, inv_mul_cancel_right]⟩
  · obtain ⟨h, rfl⟩ := hd g
    exact ⟨π h, fun x => (hq _ x).symm⟩
end PadicSections.G.FunctionFieldLanglands.PushforwardGeometricGaloisGroup
