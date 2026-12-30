import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.IntegralPolynomial

noncomputable section

namespace PadicSections
namespace G

open Polynomial

open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K E : Type} [Field k] [IsAlgClosed k] [Field K] [Field E] [Algebra k K] [Algebra K E]
  [Algebra k E] [IsScalarTower k K E]

theorem transcendental_of_transcendental_over_extension {t : E} (ht : Transcendental K t) : Transcendental k t := by
  intro h
  exact ht (h.extendScalars (algebraMap k K).injective)

theorem mem_adjoin_singleton_of_mem_adjoin_subfield (t : E) {y : E} (hy : y ∈ Algebra.adjoin k ({t} : Set E)) :
    y ∈ Algebra.adjoin K ({t} : Set E) := by
  have : Algebra.adjoin k ({t} : Set E) ≤ (Algebra.adjoin K ({t} : Set E)).restrictScalars k :=
    Algebra.adjoin_le (by simpa using Algebra.subset_adjoin (R := K) (s := ({t} : Set E)) rfl)
  exact this hy

theorem exists_mul_isIntegral_adjoin (t : E) {z : E}
    (hz : IsIntegral (IntermediateField.adjoin k ({t} : Set E)) z) :
    ∃ y : Algebra.adjoin k ({t} : Set E), y ≠ 0 ∧
      IsIntegral (Algebra.adjoin k ({t} : Set E)) ((y : E) * z) := by
  have h1 : IsAlgebraic (IntermediateField.adjoin k ({t} : Set E)) z := hz.isAlgebraic
  have h2 : IsAlgebraic (Algebra.adjoin k ({t} : Set E)) z :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k ({t} : Set E))
      (IntermediateField.adjoin k ({t} : Set E)) E).2 h1
  obtain ⟨y, hy, hi⟩ := h2.exists_integral_multiple
  exact ⟨y, hy, by simpa [Algebra.smul_def] using hi⟩


theorem isIntegral_of_subalgebra_subset {R : Subalgebra k E} {S : Subalgebra K E} (h : ∀ x ∈ R, x ∈ S) {w : E}
    (hw : IsIntegral R w) : IsIntegral S w := by
  obtain ⟨P, hm, hP⟩ := hw
  let f : R →+* S :=
    { toFun := fun r => ⟨r, h _ r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨P.map f, hm.map f, ?_⟩
  rw [eval₂_map]
  exact hP

theorem coe_algEquivOfTranscendental {F0 : Type} [Field F0] [Algebra F0 E] {t : E} (ht : Transcendental F0 t)
    (q : F0[X]) : ((Polynomial.algEquivOfTranscendental F0 t ht q : Algebra.adjoin F0 ({t} : Set E)) : E) =
      aeval t q := by
  rw [Polynomial.algEquivOfTranscendental_apply]
  exact (Polynomial.aeval_algHom_apply (Algebra.adjoin F0 ({t} : Set E)).val _ q).symm

theorem exists_eq_aeval_of_isIntegral_adjoin {t : E} (ht : Transcendental K t) (s : Algebra.adjoin K ({t} : Set E))
    (hs : IsIntegral (Algebra.adjoin k ({t} : Set E)) (s : E)) :
    ∃ q : k[X], (s : E) = aeval t q := by
  classical
  obtain ⟨P, hm, hP⟩ := hs
  let φ := (Polynomial.algEquivOfTranscendental k t (transcendental_of_transcendental_over_extension ht)).symm
  let ψ := (Polynomial.algEquivOfTranscendental K t ht).symm
  let θ : K[X] →+* E := (aeval t : K[X] →ₐ[K] E).toRingHom
  have hθ : Function.Injective θ := by
    intro a b hab
    have : aeval t (a - b) = 0 := by simp only [map_sub]; exact sub_eq_zero.2 hab
    exact sub_eq_zero.1 (by_contra fun hne => ht ⟨a - b, hne, this⟩)
  have hθψ : ∀ u : Algebra.adjoin K ({t} : Set E), θ (ψ u) = (u : E) := by
    intro u
    obtain ⟨p, rfl⟩ : ∃ p, u = ψ.symm p := ⟨ψ u, by simp⟩
    rw [AlgEquiv.apply_symm_apply]
    exact (coe_algEquivOfTranscendental ht p).symm
  have hcomp : (θ.comp (mapRingHom (algebraMap k K))).comp φ.toRingHom =
      algebraMap (Algebra.adjoin k ({t} : Set E)) E := by
    refine RingHom.ext fun r => ?_
    obtain ⟨p, rfl⟩ : ∃ p, r = φ.symm p := ⟨φ r, by simp⟩
    simp only [RingHom.comp_apply]
    rw [show φ.toRingHom (φ.symm p) = p from φ.apply_symm_apply p]
    have e2 : φ.symm p = Polynomial.algEquivOfTranscendental k t (transcendental_of_transcendental_over_extension ht) p := by simp [φ]
    have := coe_algEquivOfTranscendental (transcendental_of_transcendental_over_extension (k := k) ht) p
    rw [e2]
    simp only [θ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_mapRingHom,
      Polynomial.aeval_map_algebraMap]
    exact this.symm
  let _ : Algebra k[X] K[X] := (mapRingHom (algebraMap k K)).toAlgebra
  have hpi : (mapRingHom (algebraMap k K)).IsIntegralElem (ψ s) := by
    refine ⟨P.map φ.toRingHom, hm.map _, ?_⟩
    apply hθ
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hcomp, hθψ]
    exact hP
  obtain ⟨q, hq⟩ := exists_map_eq_of_isIntegralElem (ψ s) hpi
  refine ⟨q, ?_⟩
  rw [← hθψ s, ← hq]
  simp [θ, Polynomial.aeval_map_algebraMap]

theorem mem_adjoin_of_isIntegral_of_mem_adjoin_extension {t : E} (ht : Transcendental K t) {z : E}
    (hzK : z ∈ IntermediateField.adjoin K ({t} : Set E))
    (hz : IsIntegral (IntermediateField.adjoin k ({t} : Set E)) z) :
    z ∈ IntermediateField.adjoin k ({t} : Set E) := by
  classical
  obtain ⟨y, hy0, hyi⟩ := exists_mul_isIntegral_adjoin t hz
  set w := (y : E) * z with hwdef
  have hyS : (y : E) ∈ Algebra.adjoin K ({t} : Set E) := mem_adjoin_singleton_of_mem_adjoin_subfield t y.2
  have hwT : w ∈ IntermediateField.adjoin K ({t} : Set E) :=
    mul_mem (IntermediateField.algebra_adjoin_le_adjoin K _ hyS) hzK
  have hwS_int : IsIntegral (Algebra.adjoin K ({t} : Set E)) w :=
    isIntegral_of_subalgebra_subset (fun x hx => mem_adjoin_singleton_of_mem_adjoin_subfield t hx) hyi
  have hw' : IsIntegral (Algebra.adjoin K ({t} : Set E))
      (⟨w, hwT⟩ : IntermediateField.adjoin K ({t} : Set E)) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin K ({t} : Set E))
      (IntermediateField.adjoin K ({t} : Set E)) E) Subtype.val_injective]
    exact hwS_int
  have := ht.uniqueFactorizationMonoid_adjoin
  obtain ⟨s, hs⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Algebra.adjoin K ({t} : Set E))
    (K := IntermediateField.adjoin K ({t} : Set E))).1 hw'
  have hwS : (s : E) = w := congrArg Subtype.val hs
  obtain ⟨q, hq⟩ := exists_eq_aeval_of_isIntegral_adjoin ht s (by rw [hwS]; exact hyi)
  have hwK1 : w ∈ IntermediateField.adjoin k ({t} : Set E) := by
    rw [← hwS, hq]
    exact IntermediateField.algebra_adjoin_le_adjoin k _ (Polynomial.aeval_mem_adjoin_singleton k t)
  have hyE : (y : E) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hyK1 : (y : E) ∈ IntermediateField.adjoin k ({t} : Set E) :=
    IntermediateField.algebra_adjoin_le_adjoin k _ y.2
  have : z = w * (y : E)⁻¹ := by rw [hwdef]; field_simp
  rw [this]
  exact mul_mem hwK1 (inv_mem hyK1)

end G
end PadicSections
