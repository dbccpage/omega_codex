import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part02
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Places.IntegralAtPlace

noncomputable section
open NumberField IsDedekindDomain
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (Qb ComplexAutomorphismsOver Fix Fr ValuationLiesOverPrime residueFieldSize₂ AutomorphismCondition₂)
section
variable (F : IntermediateField ℚ Qb) (b : Qa ≃+* Qb)
def rw_K : IntermediateField ℚ Qa := (F.toSubfield.comap b.toRingHom).toIntermediateField fun q => by
  show b _ ∈ F
  rw [eq_ratCast, map_ratCast]; exact SubfieldClass.ratCast_mem F q
def rw_i : rw_K F b ≃+* F where
  toFun x := ⟨b x, x.2⟩
  invFun y := ⟨b.symm y, by show b _ ∈ F; rw [b.apply_symm_apply]; exact y.2⟩
  left_inv _ := Subtype.ext (b.symm_apply_apply _)
  right_inv _ := Subtype.ext (b.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (b.map_mul _ _)
  map_add' _ _ := Subtype.ext (b.map_add _ _)
def rw_s : (Qb ≃ₐ[F] Qb) →* (rw_K F b).fixingSubgroup where
  toFun g := ⟨AlgEquiv.ofRingEquiv (f := b.trans (g.toRingEquiv.trans b.symm)) fun q => by rw [eq_ratCast, map_ratCast],
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => b.symm_apply_eq.2 (g.commutes ⟨_, hx⟩)⟩
  map_one' := Subtype.ext (AlgEquiv.ext fun x => b.symm_apply_apply x)
  map_mul' g h := Subtype.ext (AlgEquiv.ext fun x => by
    show b.symm (g (h (b x))) = b.symm (g (b (b.symm (h (b x)))))
    rw [b.apply_symm_apply])
theorem rw_s_ap (g : Qb ≃ₐ[F] Qb) (x : Qa) : b ((rw_s F b g).1 x) = g (b x) := b.apply_symm_apply _
theorem auxiliaryMap_surjective : Function.Surjective (rw_s F b) := fun h =>
  ⟨AlgEquiv.ofRingEquiv (f := b.symm.trans (h.1.toRingEquiv.trans b)) fun y => by
    show b (h.1 (b.symm y)) = y
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 h.2 (b.symm y) ((rw_i F b).symm y).2]
    exact b.apply_symm_apply _, Subtype.ext (AlgEquiv.ext fun x => by
      show b.symm (b (h.1 (b.symm (b x)))) = h.1 x
      rw [b.symm_apply_apply, b.symm_apply_apply])⟩
end
theorem exists_finset_fixing_subset_of_mem_nhds₂ (U : Set (Qa ≃ₐ[ℚ] Qa)) (h : U ∈ nhds 1) : ∃ S : Finset Qa, ∀ g : Qa ≃ₐ[ℚ] Qa, (∀ x ∈ S, g x = x) → g ∈ U := by
  classical
  obtain ⟨E, fin, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ Qa U).1 h
  let B := Module.finBasis ℚ E
  refine ⟨Finset.univ.image fun i => (B i : Qa), fun g hg => hE ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)⟩
  have e : g.toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := B.ext fun i => hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact LinearMap.congr_fun e ⟨x, hx⟩
theorem rw_in {A L : Type} [Field A] [Field L] (j : A →+* L) (V : ValuationSubring L) (x : 𝓞 A) : j x ∈ V := by
  have h2 : IsIntegral V.valuation.integer (j (x : A)) := (map_isIntegral_int j (RingOfIntegers.isIntegral_coe x)).tower_top
  exact (V.valuation_le_one_iff _).1 ((Valuation.mem_integer_iff _ _).1 ((Valuation.integer.integers V.valuation).mem_of_integral h2))
theorem rw_P {A L : Type} [Field A] [Field L] (j : A →+* L) (V : ValuationSubring L) : ∃ P : Ideal (𝓞 A), P.IsPrime ∧ ∀ x, x ∈ P ↔ V.valuation (j x) < 1 :=
  ⟨(IsLocalRing.maximalIdeal V).comap ((j.comp (algebraMap (𝓞 A) A)).codRestrict V (rw_in j V)), Ideal.comap_isPrime _ _, fun _ => V.valuation_lt_one_iff _⟩
theorem card_quotient_eq_card_quotient_comap {R S : Type} [CommRing R] [CommRing S] (f : R ≃+* S) (J : Ideal S) : Nat.card (S ⧸ J) = Nat.card (R ⧸ J.comap (f : R →+* S)) :=
  (Nat.card_congr (Ideal.quotientEquiv _ J f (Ideal.map_comap_of_surjective (f : R →+* S) f.surjective J).symm).toEquiv).symm
theorem rw_of : XA → RW := by
  classical
  intro xa F _
  obtain ⟨⟨ν, su, hν⟩, -⟩ := xa F
  have : IsAlgClosure ℚ Qb := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosure ℚ Qa := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  let b : Qa ≃+* Qb := (IsAlgClosure.equiv ℚ Qa Qb).toRingEquiv
  have nf : NumberField (rw_K F b) := NumberField.of_ringEquiv F _ (rw_i F b).symm
  let f := RingOfIntegers.mapRingEquiv (rw_i F b)
  have hs : ∀ σ x, b (((rw_s F b).comp ν σ).1 x) = ν σ (b x) := fun σ x => rw_s_ap F b _ x
  refine ⟨b, rw_K F b, nf, rw_i F b, (rw_s F b).comp ν, (HeightOneSpectrum.equivOfRingEquiv f).symm, fun _ => Iff.rfl, (auxiliaryMap_surjective F b).comp su,
    fun σ x => by rw [hs, hν], fun U hU => ?_, fun v w h => ?_, fun w => ⟨card_quotient_eq_card_quotient_comap f w.asIdeal, fun V ov => ?_⟩, fun p _ e P σ hP => ?_⟩
  · obtain ⟨T, hT, sub⟩ := (mem_nhds_subtype _ _ _).1 hU
    obtain ⟨S, hS⟩ := exists_finset_fixing_subset_of_mem_nhds₂ T hT
    refine ⟨S.image b, fun σ h => sub (hS _ fun x hx => b.injective ?_)⟩
    rw [hs]
    exact Subtype.ext ((hν σ _).trans (h _ (Finset.mem_image_of_mem _ hx)))
  · exact HeightOneSpectrum.ext (Ideal.ext fun x => (h x (f x) rfl).symm)
  · obtain ⟨P, pr, hP⟩ := rw_P b.toRingHom V
    have e : P.comap (algebraMap (𝓞 (rw_K F b)) _) = ((HeightOneSpectrum.equivOfRingEquiv f).symm w).asIdeal :=
      Ideal.ext fun x => (hP _).trans (ov (f x)).symm
    have : Algebra.IsIntegral (𝓞 (rw_K F b)) (𝓞 Qa) := ⟨fun x => (RingOfIntegers.isIntegral x).tower_top⟩
    refine ⟨P, ⟨CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 (rw_K F b)) P (e ▸ HeightOneSpectrum.isMaximal _), e⟩, fun σ q fr x => (hP _).2 ?_⟩
    obtain ⟨y, hy, -, h⟩ := fr (b x)
    have ey : y = ν σ (b x) := Subtype.ext (hy.trans (hν σ _).symm)
    have := h (rw_in b.toRingHom V x)
    rw [ey, ← hs, ← map_pow, ← map_sub] at this
    exact this
  · let j : Qa →+* ℂ_[p] := e.comp b.toRingHom
    constructor
    · intro h x
      rw [pow_one, hP]
      have := h (b x) _ (hν σ _) (AbsoluteGrothendieck.FrobeniusInertiaGalois.norm_embedding_ringOfIntegers_le_one j x)
      rw [← hs, ← map_sub, ← map_sub] at this
      exact this
    · intro h x y hy hx
      obtain ⟨x, rfl⟩ := b.surjective x
      have ey : y = ν σ (b x) := Subtype.ext (hy.trans (hν σ _).symm)
      have hp : ‖(p : ℂ_[p])‖ < 1 := by
        rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
      have := AbsoluteGrothendieck.FrobeniusInertiaGalois.pw_of_forall_smul_sub_pow_mem j Fact.out hp ((rw_s F b).comp ν σ).1 1 (fun c => (hP _).1 (h c)) x hx
      rw [ey, ← hs, ← map_sub, ← map_sub]
      rw [pow_one] at this
      exact this
end ProPGrothendieck.GrothendieckReductions.S
