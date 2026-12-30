import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.LiftsDifferByInner

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
  {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))} {D : SdDatum l}
  {Φ : D.E ≃ₜ* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
  {eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))}

def PushLiftOfExtension (hExt : ∀ g : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)), ∃ si : A ≃ₐ[L] A, cntRes si g) (hNe : ∀ (si : A ≃ₐ[L] A) (h : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))), (InducedLiftAutomorphisms io D Φ si h).Nonempty) (g : DatumQuotientGroup D) : D.E ≃ₜ* D.E :=
  (hNe (Classical.choose (hExt (eb g))) (eb g)).some

theorem pushLiftOfExtension_mem (hExt : ∀ g : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)), ∃ si : A ≃ₐ[L] A, cntRes si g) (hNe : ∀ (si : A ≃ₐ[L] A) (h : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))), (InducedLiftAutomorphisms io D Φ si h).Nonempty) (g : DatumQuotientGroup D) :
    PushLiftOfExtension (eb := eb) hExt hNe g ∈ InducedLiftAutomorphisms io D Φ (Classical.choose (hExt (eb g))) (eb g) :=
  (hNe _ _).some_mem

theorem sdPush0_pushLift (hRes : ∀ (x' : D.E) (y : twT k L A l (∅ : Set (HPlace k L))), Φ x' (io y) = io (eb (sdPi D x') y)) (hLeviIwahoriFactorization : ∀ si : A ≃ₐ[L] A, (∀ y : twT k L A l (∅ : Set (HPlace k L)), si (y : A) = (y : A)) →
      ∀ α ∈ InducedLiftAutomorphisms io D Φ si 1, ∃ j ∈ sdJ D, ∀ x, α x = j * x * j⁻¹) (hExt : ∀ g : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)), ∃ si : A ≃ₐ[L] A, cntRes si g) (hNe : ∀ (si : A ≃ₐ[L] A) (h : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))), (InducedLiftAutomorphisms io D Φ si h).Nonempty) (hDe : ∀ (si : A ≃ₐ[L] A) (g : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))), cntRes si g → ∀ α ∈ InducedLiftAutomorphisms io D Φ si g, ∃ j ∈ sdJ D, α D.de = j * D.de * j⁻¹) (hCont : ∀ U : Subgroup D.E, U.Normal → IsOpen (U : Set D.E) →
      ∃ Vg : Subgroup (A ≃ₐ[L] A), IsOpen (Vg : Set (A ≃ₐ[L] A)) ∧ ∀ si ∈ Vg,
        ∀ g : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)), cntRes si g → ∃ α ∈ InducedLiftAutomorphisms io D Φ si g, ∀ x' : D.E, α x' * x'⁻¹ ∈ U) (hOpen : ∀ Vg : Subgroup (A ≃ₐ[L] A), IsOpen (Vg : Set (A ≃ₐ[L] A)) →
      ∃ V : Set (towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))), IsOpen V ∧ (1 : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))) ∈ V ∧ ∀ g ∈ V, ∃ si ∈ Vg, cntRes si g)
    (hl : l.Prime) (hr : D.r = 0) : sdPush0 D (PushLiftOfExtension (eb := eb) hExt hNe) := by
  have hid : (⇑(ContinuousMulEquiv.refl (DatumQuotientGroup D))) = id := rfl
  have hsp : ∀ g : DatumQuotientGroup D, cntRes (Classical.choose (hExt (eb g))) (eb g) :=
    fun g => Classical.choose_spec (hExt (eb g))
  refine ⟨Nat.mod_eq_of_lt hl.one_lt, ?_, ?_, ?_, ?_, ?_⟩
  · intro g g' s s'
    rw [hid, Function.iterate_id]
    have hm := inducedLiftAutomorphisms_comp (pushLiftOfExtension_mem (eb := eb) hExt hNe g) (pushLiftOfExtension_mem (eb := eb) hExt hNe g')
    have hres : cntRes (Classical.choose (hExt (eb g)) * Classical.choose (hExt (eb g')))
        (eb g * eb g') := by
      intro y
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      show ((eb g) ((eb g') y) : A) = _
      rw [hsp g, hsp g' y]
    have hgg := hsp (g * id g')
    have hmm := pushLiftOfExtension_mem (eb := eb) hExt hNe (g * id g')
    simp only [id, map_mul] at hgg hmm
    obtain ⟨j, hj, hj'⟩ := inducedLiftAutomorphisms_same hRes hLeviIwahoriFactorization hgg hres hmm hm
    exact ⟨j, hj, fun x => hj' x⟩
  · intro g s x
    rw [hid, Function.iterate_id]
    apply eb.injective
    rw [inducedLiftAutomorphisms_pi hRes (pushLiftOfExtension_mem (eb := eb) hExt hNe g) x, map_mul, map_mul, map_inv]
    rfl
  · intro g s
    obtain ⟨j, hj, hj'⟩ := hDe _ _ (hsp g) _ (pushLiftOfExtension_mem (eb := eb) hExt hNe g)
    exact ⟨j, hj, by rw [one_pow, pow_one]; exact hj'⟩
  · intro g s i
    exact (Fin.cast hr i).elim0
  · intro U hU hUo
    obtain ⟨Vg, hVgo, hVg⟩ := hCont U hU hUo
    obtain ⟨V', hV'o, h1, hV'⟩ := hOpen Vg hVgo
    refine ⟨eb ⁻¹' V', hV'o.preimage eb.continuous, by simpa using h1, fun g hg => ?_⟩
    obtain ⟨si, hsi, hres⟩ := hV' (eb g) hg
    obtain ⟨α, hα, hαU⟩ := hVg si hsi (eb g) hres
    obtain ⟨j, hj, hj'⟩ := inducedLiftAutomorphisms_same hRes hLeviIwahoriFactorization hres (hsp g) hα (pushLiftOfExtension_mem (eb := eb) hExt hNe g)
    refine ⟨j, hj, fun x => ?_⟩
    rw [hj' x]
    have := hU.conj_mem _ (hαU x) j
    convert this using 1
    group
end

end G
end PadicSections

end
