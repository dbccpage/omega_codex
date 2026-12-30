import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Restriction
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.FibrationGenerators
open LocalSystemEquidistribution SpecializationOpenStabilizer
theorem top {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosure F M] (H : Subgroup (M ≃ₐ[F] M)) (hH : IsClosed (H : Set (M ≃ₐ[F] M)))
    (p : ℕ) [ExpChar F p] (h : ∀ v : M, (∀ g ∈ H, g v = v) → ∃ (n : ℕ) (y : F), algebraMap F M y = v ^ p ^ n) : H = ⊤ := by
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic (perfectClosure F M) M := Algebra.IsAlgebraic.tower_top (K := F) _
  have : IsAlgClosure (perfectClosure F M) M := ⟨inferInstance, inferInstance⟩
  have : IsGalois (perfectClosure F M) M := {}
  have : ExpChar M p := expChar_of_injective_algebraMap (algebraMap F M).injective p
  let t : (M ≃ₐ[perfectClosure F M] M) →* (M ≃ₐ[F] M) := MonoidHom.mk' (fun g => g.restrictScalars F) fun _ _ => rfl
  have hc : Continuous t := SpecializationFixedPoints.cont t fun x => stab_open (K := perfectClosure F M) x
  have hs : Function.Surjective t := fun g => ⟨AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun y => by
    obtain ⟨n, x, hx⟩ := (mem_perfectClosure_iff_pow_mem p).1 y.2
    refine iterateFrobenius_inj _ p n ?_
    change (g y.1) ^ p ^ n = y.1 ^ p ^ n
    rw [← map_pow, ← hx, g.commutes], rfl⟩
  have h1 := InfiniteGalois.fixingSubgroup_fixedField (⟨H.comap t, hH.preimage hc⟩ : ClosedSubgroup _)
  rw [eq_top_iff]
  intro g _
  obtain ⟨g, rfl⟩ := hs g
  change g ∈ H.comap t
  refine h1.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun v hv => ?_)
  obtain ⟨n, y, hy⟩ := h v fun k hk => by
    obtain ⟨k, rfl⟩ := hs k
    exact hv ⟨k, hk⟩
  exact g.commutes ⟨v, (mem_perfectClosure_iff_pow_mem p).2 ⟨n, y, hy⟩⟩
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
instance cpt : CompactSpace (FractionFieldGaloisGroup A) := absoluteGaloisCompact_holds _
instance t2 : T2Space (FractionFieldGaloisGroup A) := krullTopology_t2
theorem onto (K : Type) [Field K] [Algebra B K] [IsFractionRing B K] (f : A →+* B) (e : FractionFieldClosure A →+* FractionFieldClosure B) (he : ∀ x, e (algebraMap A _ x) = algebraMap B _ (f x))
    (H : ∀ (y : K) (P : Polynomial A), P ≠ 0 → P.eval₂ ((algebraMap B K).comp f) y = 0 → ∃ x x', y = algebraMap B K (f x) / algebraMap B K (f x')) (g : FractionFieldGaloisGroup A) :
    ∃ g' : FractionFieldGaloisGroup B, ∀ x, g' (e x) = e (g x) := by
  obtain ⟨r, hc, hr⟩ := GaloisGroupRestriction.res e fun g x => by rw [he, galois_apply_algebraMap]
  have hp : ExpChar (FractionFieldClosure B) (ringExpChar (FractionRing B)) := expChar_of_injective_algebraMap (algebraMap (FractionRing B) _).injective _
  have hp' : ExpChar (FractionRing A) (ringExpChar (FractionRing B)) := (e.comp (algebraMap (FractionRing A) _)).expChar (RingHom.injective _) _
  have := top r.range (isCompact_range hc).isClosed (ringExpChar (FractionRing B)) fun v hv => by
    obtain ⟨n, y, hy⟩ := SpecializationDescent.inv_pow (F := FractionRing B) (ringExpChar (FractionRing B)) (e v) fun g => by rw [hr, hv _ ⟨g, rfl⟩]
    let φ := FractionRing.algEquiv B K
    let ψ : K →+* FractionFieldClosure B := (algebraMap (FractionRing B) _).comp (φ.symm : K →+* FractionRing B)
    have hψ : ∀ b, ψ (algebraMap B K b) = algebraMap B _ b := fun b => by
      simp [ψ, ← IsScalarTower.algebraMap_apply]
    have hy' : ψ (φ y) = e (v ^ ringExpChar (FractionRing B) ^ n) := by simp [ψ, hy]
    obtain ⟨P, hP, h0⟩ := isAlgebraic_fractionField_closure.1 (v ^ ringExpChar (FractionRing B) ^ n)
    obtain ⟨x, x', h⟩ := H (φ y) P hP (ψ.injective (by
      rw [Polynomial.hom_eval₂, hy', map_zero, ← e.map_zero, ← h0, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1; ext a; simp [hψ, he]))
    refine ⟨n, algebraMap A _ x / algebraMap A _ x', e.injective ?_⟩
    rw [← hy', h]
    simp only [map_div₀, ← IsScalarTower.algebraMap_apply, he, hψ]
  obtain ⟨g', rfl⟩ : g ∈ r.range := this ▸ Subgroup.mem_top g
  exact ⟨g', hr g'⟩
variable {ka : Type} [Field ka] [Algebra ka A] [Algebra ka B]
theorem dom {a : A} (ha : a ≠ 0) : IsDomain (Localization.Away a) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
theorem algebraMap_localizationAway_injective {a : A} (ha : a ≠ 0) : Function.Injective (algebraMap A (Localization.Away a)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
theorem nice_dvd {a a' : A} (h : Nice ka A a) (hd : a ∣ a') (h0 : a' ≠ 0) : Nice ka A a' := by
  obtain ⟨c, rfl⟩ := hd
  refine ⟨h0, h.2.1, ?_⟩
  have := dom h.1
  have := h.2.2
  have hc : algebraMap A (Localization.Away a) c ≠ 0 := (map_ne_zero_iff _ (algebraMap_localizationAway_injective h.1)).2 (right_ne_zero_of_mul h0)
  have := IsLocalization.Away.mul' (Localization.Away a) (Localization.Away (algebraMap A (Localization.Away a) c)) a c
  have := isIntegrallyClosed_of_isLocalization (Localization.Away (algebraMap A (Localization.Away a) c)) _ (powers_le_nonZeroDivisors_of_noZeroDivisors hc)
  exact IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv (Submonoid.powers (a * c)) (Localization.Away (algebraMap A (Localization.Away a) c)) _).toRingEquiv
theorem nice_loc {a : A} (h : Nice ka A a) [IsDomain (Localization.Away a)] : Nice ka (Localization.Away a) 1 := by
  have := h.2.1
  have := h.2.2
  exact ⟨one_ne_zero, Algebra.FiniteType.trans h.2.1 inferInstance, isIntegrallyClosed_of_isLocalization _ _ (powers_le_nonZeroDivisors_of_noZeroDivisors (one_ne_zero (α := Localization.Away a)))⟩
theorem td (ka S T : Type) [Field ka] [CommRing S] [CommRing T] [IsDomain T] [Algebra ka S] [Algebra S T] [Algebra ka T] [IsScalarTower ka S T] [FaithfulSMul S T]
    [Algebra.IsAlgebraic S T] : Algebra.trdeg ka S = Algebra.trdeg ka T := by
  have := (algebraMap S T).domain_nontrivial
  rw [← trdeg_add_eq ka S (A := T), trdeg_eq_zero (R := S), add_zero]
theorem trdeg_localization_away₂ {a : A} (ha : a ≠ 0) : Algebra.trdeg ka (Localization.Away a) = Algebra.trdeg ka A := by
  have := dom ha
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap_localizationAway_injective ha)
  have := IsLocalization.isAlgebraic (Localization.Away a) (Submonoid.powers a)
  exact (td ka A _).symm
open IntermediateField.algebraAdjoinAdjoin in
theorem core (K : Type) [Field K] [Algebra B K] [IsFractionRing B K] [Algebra ka K] [IsScalarTower ka B K] (T : Set B)
    (h : ∀ y : K, IsAlgebraic (IntermediateField.adjoin ka (algebraMap B K '' T)) y → y ∈ IntermediateField.adjoin ka (algebraMap B K '' T)) :
    Algebra.trdeg ka (Algebra.adjoin ka T) = Algebra.trdeg ka (IntermediateField.adjoin ka (algebraMap B K '' T)) ∧
    ∃ e : FractionFieldClosure (Algebra.adjoin ka T) →+* FractionFieldClosure B, (∀ x : Algebra.adjoin ka T, e (algebraMap _ _ x) = algebraMap B _ (algebraMap _ B x)) ∧
      ∀ g : FractionFieldGaloisGroup (Algebra.adjoin ka T), ∃ g' : FractionFieldGaloisGroup B, ∀ x, g' (e x) = e (g x) := by
  have hm : (Algebra.adjoin ka T).map (IsScalarTower.toAlgHom ka B K) = Algebra.adjoin ka (algebraMap B K '' T) := AlgHom.map_adjoin _ _
  let E := ((Algebra.adjoin ka T).equivMapOfInjective (IsScalarTower.toAlgHom ka B K) (IsFractionRing.injective B K)).trans (Subalgebra.equivOfEq _ _ hm)
  refine ⟨E.trdeg_eq.trans (td ka _ _), ?_⟩
  obtain ⟨e, he⟩ := GaloisGroupRestriction.ex (algebraMap (Algebra.adjoin ka T) B) Subtype.val_injective
  refine ⟨e, he, onto K _ e he fun y P hP h0 => ?_⟩
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (h y (IntermediateField.isAlgebraic_adjoin_iff.2
    ⟨P.map (E : _ →+* _), (Polynomial.map_ne_zero_iff E.injective).2 hP, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h0⟩))
  rw [← hm] at hr hs
  obtain ⟨r, hr, rfl⟩ := hr
  obtain ⟨s, hs, rfl⟩ := hs
  exact ⟨⟨r, hr⟩, ⟨s, hs⟩, rfl⟩
theorem gens (K : Type) [Field K] [Algebra ka K] [Algebra.EssFiniteType ka K] (F : IntermediateField ka K) (hF : F.FG) :
    ∃ T : Finset K, (∀ y : K, IsAlgebraic (IntermediateField.adjoin ka (T : Set K)) y → y ∈ IntermediateField.adjoin ka (T : Set K)) ∧
      Algebra.trdeg ka (IntermediateField.adjoin ka (T : Set K)) = Algebra.trdeg ka F ∧ ∀ t ∈ T, IsAlgebraic F t := by
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp ka F K
  have := finiteDimensional_algebraicClosure_of_essFiniteType (K := F) (F := K)
  have := IntermediateField.essFiniteType_iff.2 hF
  have : Algebra.EssFiniteType ka ((algebraicClosure F K).restrictScalars ka) := Algebra.EssFiniteType.comp ka F (algebraicClosure F K)
  obtain ⟨T, hT⟩ := IntermediateField.essFiniteType_iff.1 this
  refine ⟨T, ?_, ?_, fun t ht => ?_⟩
  · rw [hT]
    intro y hy
    have hy : IsAlgebraic (algebraicClosure F K) y := hy
    exact mem_algebraicClosure_iff.2 (hy.restrictScalars F)
  · rw [hT]; exact (td ka F (algebraicClosure F K)).symm
  · exact mem_algebraicClosure_iff.1 (hT.le (IntermediateField.subset_adjoin _ _ ht))
end PadicSections.G.FunctionFieldLanglands.FibrationGenerators
