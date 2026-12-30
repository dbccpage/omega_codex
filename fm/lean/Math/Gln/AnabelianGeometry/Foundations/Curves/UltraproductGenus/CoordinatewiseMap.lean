import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {U : Ultrafilter ℕ} {k M A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (M i)]
  [∀ i, Algebra (k i) (M i)] [∀ i, Field (A i)]

def PiCoordinatewiseHom (ι : ∀ i, M i →+* A i) : (∀ i, M i) →+* (∀ i, A i) :=
  RingHom.pi fun i => (ι i).comp (Pi.evalRingHom M i)

theorem eventuallyZeroIdeal_le_comap (ι : ∀ i, M i →+* A i) :
    eventuallyZeroIdeal U M ≤ (eventuallyZeroIdeal U A).comap (PiCoordinatewiseHom ι) := by
  intro f hf
  show ∀ᶠ i in (U : Filter ℕ), (PiCoordinatewiseHom ι f) i = 0
  filter_upwards [hf] with i hi
  show ι i (f i) = 0
  rw [hi, map_zero]

def UltraproductInducedHom (U : Ultrafilter ℕ) (ι : ∀ i, M i →+* A i) : UP U M →+* UP U A :=
  Ideal.quotientMap _ (PiCoordinatewiseHom ι) (eventuallyZeroIdeal_le_comap (U := U) ι)

theorem ultraproductInducedHom_mk (ι : ∀ i, M i →+* A i) (f : ∀ i, M i) :
    UltraproductInducedHom U ι (mk U f) = mk U (fun i => ι i (f i)) := rfl

theorem ultraproductInducedHom_inj (ι : ∀ i, M i →+* A i) : Function.Injective (UltraproductInducedHom U ι) := by
  refine Ideal.quotientMap_injective' ?_
  intro f hf
  have hf' : ∀ᶠ i in (U : Filter ℕ), (PiCoordinatewiseHom ι f) i = 0 := hf
  show ∀ᶠ i in (U : Filter ℕ), f i = 0
  filter_upwards [hf'] with i hi
  exact (map_eq_zero_iff (ι i) (ι i).injective).1 hi

theorem boundedDegreeClasses_equiv (Ms : Type) [Field Ms] [Algebra (UP U k) Ms] (Jm : Ms →+* UP U A)
    (ι : ∀ i, M i →+* A i)
    (hR : Set.range Jm = {x | ∃ f : ∀ i, M i, (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (M i) (f i) ≤ N) ∧
      x = mk U (fun i => ι i (f i))})
    (hC : ∀ c : ∀ i, k i, Jm (algebraMap (UP U k) Ms (mk U c)) =
      mk U (fun i => ι i (algebraMap (k i) (M i) (c i))))
    (S' : IntermediateField (UP U k) (UP U M)) (hS : (S' : Set (UP U M)) = BoundedDegreeClasses (k := k) U) :
    Nonempty (S' ≃ₐ[UP U k] Ms) := by
  let f1 : S' →+* UP U A := (UltraproductInducedHom U ι).comp (algebraMap S' (UP U M))
  have hf1 : Function.Injective f1 := (ultraproductInducedHom_inj ι).comp Subtype.val_injective
  have hran : f1.range = Jm.range := by
    apply SetLike.coe_injective
    rw [RingHom.coe_range, RingHom.coe_range, hR]
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      have hs : (s : UP U M) ∈ BoundedDegreeClasses (k := k) U := hS ▸ s.2
      obtain ⟨f, hf, N, hN⟩ := hs
      refine ⟨f, ⟨N, hN⟩, ?_⟩
      show UltraproductInducedHom U ι (s : UP U M) = _
      rw [← hf]; rfl
    · rintro ⟨f, ⟨N, hN⟩, rfl⟩
      have hs : mk U f ∈ (S' : Set (UP U M)) := hS ▸ ⟨f, rfl, N, hN⟩
      exact ⟨⟨mk U f, hs⟩, rfl⟩
  let e1 : S' ≃+* f1.range := RingEquiv.ofBijective f1.rangeRestrict
    ⟨fun a b h => hf1 (congrArg Subtype.val h), f1.rangeRestrict_surjective⟩
  let e2 : Ms ≃+* Jm.range := RingEquiv.ofBijective Jm.rangeRestrict
    ⟨fun a b h => Jm.injective (congrArg Subtype.val h), Jm.rangeRestrict_surjective⟩
  let e : S' ≃+* Ms := e1.trans ((RingEquiv.subringCongr hran).trans e2.symm)
  have key : ∀ s, Jm (e s) = f1 s := by
    intro s
    have := congrArg Subtype.val (e2.apply_symm_apply (RingEquiv.subringCongr hran (e1 s)))
    exact this
  refine ⟨AlgEquiv.ofRingEquiv (f := e) fun c => ?_⟩
  apply Jm.injective
  rw [key]
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [hC]
  rfl

end UltralimitFunctionField
end G
end PadicSections
