import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Chart
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Places
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open scoped TensorProduct

structure RationalPlace (k K : Type) [Field k] [Field K] [Algebra k K] where
  ring : ValuationSubring K
  algebraMap_mem : ∀ c, algebraMap k K c ∈ ring
  exists_value : ∀ f ∈ ring, ∃ c, f - algebraMap k K c ∈ ring.nonunits

variable {k K A : Type} [Field k] [Field K] [CommRing A]

namespace RationalPlace
variable [Algebra k K] (z : RationalPlace k K)

def integers : Subalgebra k K := ⟨z.ring.toSubring.toSubsemiring, z.algebraMap_mem⟩

@[simp] theorem mem_integers {f : K} : f ∈ z.integers ↔ f ∈ z.ring := .rfl

instance instValuationRingSubtypeMemSubalgebraIntegers : ValuationRing z.integers := inferInstanceAs (ValuationRing z.ring)

instance instIsFractionRingSubtypeMemSubalgebraIntegers : IsFractionRing z.integers K := inferInstanceAs (IsFractionRing z.ring K)

theorem exists_special : ∃ s : z.integers →ₐ[k] k, ∀ f c, s f = c ↔ f.1 - algebraMap k K c ∈ z.ring.nonunits := by
  let r := IsLocalRing.residue z.ring
  let ι := (algebraMap k K).codRestrict z.ring z.algebraMap_mem
  have key (f c) : r f = r (ι c) ↔ f.1 - algebraMap k K c ∈ z.ring.nonunits :=
    Ideal.Quotient.eq.trans z.ring.coe_mem_nonunits_iff.symm
  let e := RingEquiv.ofBijective (r.comp ι) ⟨RingHom.injective _, IsLocalRing.residue_surjective.forall.2 fun f =>
    (z.exists_value f f.2).imp fun c hc => ((key f c).2 hc).symm⟩
  exact ⟨⟨(e.symm.toRingHom.comp r :), e.symm_apply_apply⟩, fun f c => e.symm_apply_eq.trans (key f c)⟩

def special : z.integers →ₐ[k] k := z.exists_special.choose

theorem special_eq_iff {f : z.integers} {c : k} : z.special f = c ↔ f.1 - algebraMap k K c ∈ z.ring.nonunits :=
  z.exists_special.choose_spec f c

instance instIsLocalHomSubtypeMemSubalgebraIntegersRingHomToRingHomAlgHomSpecial : IsLocalHom (z.special : z.integers →+* k) := ⟨fun f h => by_contra fun hf =>
  h.ne_zero (z.special_eq_iff.2 (by simpa using (z.ring.coe_mem_nonunits_iff (a := ⟨f.1, f.2⟩)).2 hf))⟩

abbrev trait [IsAlgClosed K] [CharZero K] : Trait k where
  O := z.integers
  K := K
  special := z.special

open IsLocalRing in
theorem exists_ring_le [IsAlgClosed k] (V₀ : ValuationSubring K) (h₀ : ∀ c, algebraMap k K c ∈ V₀) :
    ∃ z : RationalPlace k K, z.ring ≤ V₀ := by
  obtain ⟨V, le, hV, minimal⟩ : ∃ V ≤ V₀, Minimal (fun V : ValuationSubring K => ∀ c, algebraMap k K c ∈ V) V := by
    refine zorn_le_nonempty₀ (α := (ValuationSubring K)ᵒᵈ) {V | ∀ c, algebraMap k K c ∈ OrderDual.ofDual V}
      (fun s hs chain _ _ => ⟨⟨⨅ V : s, (OrderDual.ofDual V.1).toSubring, fun f => ?_⟩,
        fun c => Subring.mem_iInf.2 fun V => hs V.2 c,
        fun V hV => iInf_le (fun V : s => (OrderDual.ofDual V.1).toSubring) ⟨V, hV⟩⟩) V₀ h₀
    simp only [Subring.mem_carrier, Subring.mem_iInf]
    by_contra! ⟨⟨U, hU⟩, V, hV⟩
    obtain h | h := chain.total U.2 V.2
    · exact ((OrderDual.ofDual V.1).mem_or_inv_mem f).elim (fun hf => hU (h hf)) hV
    · exact ((OrderDual.ofDual U.1).mem_or_inv_mem f).elim hU fun hf => hV (h hf)
  let _ := ((algebraMap k K).codRestrict V hV).toAlgebra
  refine ⟨⟨V, hV, fun f hf => by_contra fun h => ?_⟩, le⟩
  obtain ⟨u, hu⟩ := Rigidity.Place.exists_notMem (k := k) (x := residue V ⟨f, hf⟩) <|
    Rigidity.transcendental_iff_notMem_range.2 fun ⟨c, hc⟩ => h ⟨c, V.coe_mem_nonunits_iff.2 (Ideal.Quotient.eq.1 hc.symm)⟩
  let U := (u.ring.toSubring.comap (residue V)).map V.subtype
  have key (a : V) : a.1 ∈ U ∨ a.1⁻¹ ∈ U := by
    by_cases ha : residue V a = 0
    · exact .inl ⟨a, by simp [ha], rfl⟩
    obtain ⟨a, rfl⟩ := (residue_ne_zero_iff_isUnit a).1 ha
    exact (u.ring.mem_or_inv_mem (residue V a)).imp (⟨a, ·, rfl⟩) fun h => ⟨↑a⁻¹, by simpa, map_units_inv V.subtype a⟩
  obtain ⟨a, ha, rfl⟩ := minimal (y := ⟨U, fun a => (V.mem_or_inv_mem a).elim (key ⟨a, ·⟩)
    fun h => by simpa [or_comm] using key ⟨_, h⟩⟩) (fun c => ⟨algebraMap k V c, u.algebraMap_mem c, rfl⟩)
    (by rintro _ ⟨a, -, rfl⟩; exact a.2) hf
  exact hu ha

theorem exists_centre [IsAlgClosed k] [Algebra k A] (η : A →ₐ[k] K) (t : A →ₐ[k] k) (h : ∀ a, η a = 0 → t a = 0) :
    ∃ (z : RationalPlace k K) (ψ : A →ₐ[k] z.integers), z.integers.val.comp ψ = η ∧ z.special.comp ψ = t := by
  obtain ⟨V, hV, small⟩ := Ideal.image_subset_nonunits_valuationSubring
    ((RingHom.ker t).map η.toRingHom.rangeRestrict) fun e => by
      obtain ⟨a, ha : t a = 0, h₁⟩ := (Ideal.mem_map_iff_of_surjective _ η.toRingHom.rangeRestrict_surjective).1
        ((Ideal.eq_top_iff_one _).1 e)
      simpa [ha] using h (a - 1) (by simp [show η a = 1 from congrArg Subtype.val h₁])
  obtain ⟨z, hz⟩ := exists_ring_le V fun c : k => hV ⟨_, η.commutes c⟩
  have key (a) : η a - algebraMap k K (t a) ∈ z.ring.nonunits := ValuationSubring.nonunits_le_nonunits.2 hz <|
    small ⟨_, Ideal.mem_map_of_mem _ (x := a - algebraMap k A (t a)) (by simp), show η _ = _ by simp⟩
  exact ⟨z, η.codRestrict _ fun a => by simpa using add_mem (z.ring.nonunits_subset (key a)) (z.algebraMap_mem (t a)),
    rfl, AlgHom.ext fun a => z.special_eq_iff.2 (key a)⟩

end RationalPlace

variable (k) in
theorem exists_geometricPoint [Algebra k A] (Q : Ideal A) [Q.IsPrime] :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra k L) (η : A →ₐ[k] L), ∀ a, η a = 0 ↔ a ∈ Q :=
  ⟨AlgebraicClosure Q.ResidueField, inferInstance, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom k Q.ResidueField _).comp (IsScalarTower.toAlgHom k A _), by simp⟩

theorem exists_trait [IsAlgClosed k] [CharZero k] (η : A →+* K) (t : A →+* k) (h : ∀ a, η a = 0 → t a = 0) :
    ∃ (T : Trait k) (ψ : A →+* T.O) (σ : K →+* T.K),
      (algebraMap T.O T.K).comp ψ = σ.comp η ∧ (T.special : T.O →+* k).comp ψ = t := by
  let f : k ⊗[ℤ] A →ₐ[k] k ⊗[ℤ] K := Algebra.TensorProduct.map (.id k k) η.toIntAlgHom
  let t' : k ⊗[ℤ] A →ₐ[k] k := Algebra.TensorProduct.productLeftAlgHom (.id k k) t.toIntAlgHom
  have := RingHom.ker_isPrime t'
  obtain ⟨Q, -, _, hQ⟩ := Ideal.exists_ideal_comap_le_prime (f := f) (RingHom.ker t') ⊥ fun b hb => by
    obtain ⟨b, rfl⟩ := (Module.Flat.lTensor_exact k η.toIntAlgHom.toLinearMap.exact_subtype_ker_map b).1 hb
    clear hb
    induction b with
    | tmul c a => exact mul_eq_zero_of_right c (h a a.2)
    | add a b ha hb => simpa only [map_add] using add_mem ha hb
  obtain ⟨L, _, _, _, σ, hσ⟩ := exists_geometricPoint k Q
  have := Algebra.charZero_of_charZero k L
  obtain ⟨z, ψ, h₁, h₂⟩ := RationalPlace.exists_centre (σ.comp f) t' fun b hb => hQ ((hσ _).1 hb)
  exact ⟨z.trait, ψ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom,
    σ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom, RingHom.ext fun a => congr($h₁ (1 ⊗ₜ a)),
    RingHom.ext fun a => congr($h₂ (1 ⊗ₜ a)).trans (one_mul _)⟩

end Moduli

namespace Transfer.Point
variable {K A : Type} [Field K] [Algebra Qbar K] [CommRing A] [Algebra Qbar A] (w : Point K)

def rationalPlace : Moduli.RationalPlace Qbar K := ⟨w.ring, w.algebraMap_mem, w.exists_value⟩

@[simp] theorem ring_rationalPlace : w.rationalPlace.ring = w.ring := rfl

@[simp] theorem special_rationalPlace (f : w.rationalPlace.integers) : w.rationalPlace.special f = w f :=
  w.rationalPlace.special_eq_iff.2 <| by
    rw [value, dite_eq_left (show f.1 ∈ w.ring from f.2)]
    exact (w.exists_value f f.2).choose_spec

abbrev trait [IsAlgClosed K] [CharZero K] : Moduli.Trait Qbar := w.rationalPlace.trait

theorem exists_lift_trait_iff (η : A →ₐ[Qbar] K) (t : A →ₐ[Qbar] Qbar) :
    (∃ ψ : A →ₐ[Qbar] w.rationalPlace.integers, w.rationalPlace.integers.val.comp ψ = η ∧
      w.rationalPlace.special.comp ψ = t) ↔ ∀ a, η a ∈ w.ring ∧ w (η a) = t a :=
  ⟨by rintro ⟨ψ, rfl, rfl⟩ a; exact ⟨(ψ a).2, by simp⟩,
    fun h => ⟨η.codRestrict _ fun a => (h a).1, rfl, AlgHom.ext fun a => (w.special_rationalPlace _).trans (h a).2⟩⟩

theorem exists_of_specializes (η : A →ₐ[Qbar] K) (t : A →ₐ[Qbar] Qbar) (h : ∀ a, η a = 0 → t a = 0) :
    ∃ w : Point K, ∀ a, η a ∈ w.ring ∧ w (η a) = t a :=
  let ⟨z, hz⟩ := Moduli.RationalPlace.exists_centre η t h
  ⟨_, (exists_lift_trait_iff ⟨z.ring, z.algebraMap_mem, z.exists_value⟩ η t).1 hz⟩

end Transfer.Point
end MainClauses.AnabelianReciprocity.Forms
