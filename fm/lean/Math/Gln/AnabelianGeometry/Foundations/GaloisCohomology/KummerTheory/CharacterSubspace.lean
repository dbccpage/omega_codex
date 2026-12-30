import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.PicardTorsionComparison

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE LFunctionModPrime KummerReductionSourceData
open Classical

variable {K : Type} [Field K] {l p : ℕ} [NeZero l]

section Sub
variable {kk : Type} [Field kk] [Fact p.Prime] [CharP (Cl K) p]

theorem zero_mem_HH (om : TeichmullerMapData kk p) {Q : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Cl K → AlgebraicClosure kk) (y : Cl K) (S' : Set (ValuationSubring K)) :
    (0 : GK K → ZMod l) ∈ ContinuousModLCharacterSet om io ep y S' :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => (add_zero 0).symm, ⟨⊥, inferInstance, fun _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ => zero_mul _⟩

theorem add_mem_characterSubspace (om : TeichmullerMapData kk p) {Q : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Cl K → AlgebraicClosure kk) (y : Cl K) (S' : Set (ValuationSubring K))
    (a b : GK K → ZMod l) (ha : a ∈ ContinuousModLCharacterSet om io ep y S') (hb : b ∈ ContinuousModLCharacterSet om io ep y S') :
    a + b ∈ ContinuousModLCharacterSet om io ep y S' := by
  obtain ⟨a1, a2, ⟨E1, hE1, a3⟩, a4, a5⟩ := ha
  obtain ⟨b1, b2, ⟨E2, hE2, b3⟩, b4, b5⟩ := hb
  refine ⟨fun g hg => ?_, fun h1 h2 hh1 hh2 => ?_, ⟨E1 ⊔ E2, ?_, fun h hh => ?_⟩,
    fun w hw hS h hi => ?_, fun g h hg hh => ?_⟩
  · simp [a1 g hg, b1 g hg]
  · simp only [Pi.add_apply]; rw [a2 h1 h2 hh1 hh2, b2 h1 h2 hh1 hh2]; ring
  · haveI := hE1; haveI := hE2; infer_instance
  · simp only [Pi.add_apply]
    rw [a3 h (fun x hx => hh x (le_sup_left (a := E1) hx)),
      b3 h (fun x hx => hh x (le_sup_right (a := E1) hx)), add_zero]
  · simp only [Pi.add_apply]; rw [a4 w hw hS h hi, b4 w hw hS h hi, add_zero]
  · simp only [Pi.add_apply]; rw [add_mul, a5 g h hg hh, b5 g h hg hh]

theorem smul_mem_characterSubspace (om : TeichmullerMapData kk p) {Q : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Cl K → AlgebraicClosure kk) (y : Cl K) (S' : Set (ValuationSubring K))
    (c : ZMod l) (a : GK K → ZMod l) (ha : a ∈ ContinuousModLCharacterSet om io ep y S') :
    c • a ∈ ContinuousModLCharacterSet om io ep y S' := by
  obtain ⟨a1, a2, ⟨E1, hE1, a3⟩, a4, a5⟩ := ha
  refine ⟨fun g hg => ?_, fun h1 h2 hh1 hh2 => ?_, ⟨E1, hE1, fun h hh => ?_⟩,
    fun w hw hS h hi => ?_, fun g h hg hh => ?_⟩
  · simp [a1 g hg]
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [a2 h1 h2 hh1 hh2]; ring
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [a3 h hh, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [a4 w hw hS h hi, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_assoc, a5 g h hg hh]

def KummerCharacterSubmodule (om : TeichmullerMapData kk p) {Q : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Cl K → AlgebraicClosure kk) (y : Cl K) (S' : Set (ValuationSubring K)) :
    Submodule (ZMod l) (GK K → ZMod l) where
  carrier := ContinuousModLCharacterSet om io ep y S'
  zero_mem' := zero_mem_HH om io ep y S'
  add_mem' := fun ha hb => add_mem_characterSubspace om io ep y S' _ _ ha hb
  smul_mem' := fun c _ ha => smul_mem_characterSubspace om io ep y S' c _ ha

end Sub


section PhS
variable {kk : Type} [Field kk] [Fact p.Prime] [CharP (Cl K) p]

theorem comap_ne_top (s : GK K) {w : ValuationSubring (Cl K)} (hw : w ≠ ⊤) :
    w.comap (s : Cl K →+* Cl K) ≠ ⊤ := by
  intro h
  apply hw
  rw [eq_top_iff]
  intro a _
  have h1 : s⁻¹ a ∈ w.comap (s : Cl K →+* Cl K) := by rw [h]; exact ValuationSubring.mem_top _
  have h2 : s (s⁻¹ a) ∈ w := h1
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2

theorem twistedConjugation_mem (om : TeichmullerMapData kk p) {Q : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Cl K → AlgebraicClosure kk) {b : K} {y : Cl K} (hY : IsKummerRootData p Q b y) (ga : GK K)
    (hga : ∀ x ∈ kSet (K := K) p, ga x = x ^ Q) (ka : GK K → ZMod l)
    (hka : ka ∈ ContinuousModLCharacterSet om io ep y ∅) : TwistedConjugationOperator om io ep y ga ka ∈ ContinuousModLCharacterSet om io ep y ∅ := by
  obtain ⟨m, hm, hQm⟩ := hY.m_ex
  obtain ⟨k1, k2, ⟨E, hE, k3⟩, k4, k5⟩ := hka
  have gc : ∀ h : GK K, h ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y) → ga * h * ga⁻¹ ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y) := fun h hh => by
    have := geo_conj hm hQm hY.hQ hY.hb hY.hy ga⁻¹ h hh
    rwa [inv_inv] at this
  have gc' : ∀ h : GK K, ga * h * ga⁻¹ ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y) → h ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y) := fun h hh => by
    have := geo_conj hm hQm hY.hQ hY.hb hY.hy ga _ hh
    have e : ga⁻¹ * (ga * h * ga⁻¹) * ga = h := by group
    rwa [e] at this
  haveI := hE
  refine ⟨fun h hh => ?_, fun h1 h2 hh1 hh2 => ?_, ⟨E.map (ga⁻¹ : GK K).toAlgHom, inferInstance,
    fun h hh => ?_⟩, fun w hw _ h hi => ?_, fun g h hg hh => ?_⟩
  · rw [twistedConjugation_apply, k1 _ (fun H => hh ((fixes_iff_mem_geometricGroupOfSubfield y h).2 (gc' h ((fixes_iff_mem_geometricGroupOfSubfield y _).1 H)))), mul_zero]
  · rw [twistedConjugation_apply, twistedConjugation_apply, twistedConjugation_apply]
    have e : ga * (h1 * h2) * ga⁻¹ = (ga * h1 * ga⁻¹) * (ga * h2 * ga⁻¹) := by group
    rw [e, k2 _ _ ((fixes_iff_mem_geometricGroupOfSubfield y _).2 (gc h1 ((fixes_iff_mem_geometricGroupOfSubfield y h1).1 hh1)))
      ((fixes_iff_mem_geometricGroupOfSubfield y _).2 (gc h2 ((fixes_iff_mem_geometricGroupOfSubfield y h2).1 hh2)))]
    ring
  · rw [twistedConjugation_apply, k3 (ga * h * ga⁻¹) ?_, mul_zero]
    intro x hx
    have hm' : ga⁻¹ x ∈ E.map (ga⁻¹ : GK K).toAlgHom := ⟨x, hx, rfl⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hh _ hm', ← AlgEquiv.mul_apply, mul_inv_cancel,
      AlgEquiv.one_apply]
  · have hi' := inert_conj ga⁻¹ h w hi
    rw [inv_inv] at hi'
    rw [twistedConjugation_apply, k4 _ (comap_ne_top ga⁻¹ hw) (fun h => h) _ hi', mul_zero]
  · rw [twistedConjugation_apply, twistedConjugation_apply]
    have hg' : ∀ x ∈ kSet (K := K) p, (ga * g * ga⁻¹) x = x := fun x hx => by
      have hx' : ga⁻¹ x ∈ kSet (K := K) p := (kSet_map (ga⁻¹ : GK K).toRingEquiv x).2 hx
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg _ hx', ← AlgEquiv.mul_apply, mul_inv_cancel,
        AlgEquiv.one_apply]
    have hh' := (fixes_iff_mem_geometricGroupOfSubfield y _).2 (gc h ((fixes_iff_mem_geometricGroupOfSubfield y h).1 hh))
    have := k5 (ga * g * ga⁻¹) (ga * h * ga⁻¹) hg' hh'
    have e : ga * (g * h * g⁻¹) * ga⁻¹ =
        (ga * g * ga⁻¹) * (ga * h * ga⁻¹) * (ga * g * ga⁻¹)⁻¹ := by group
    rw [e, ← chi_conj om io m hm hQm hY.hQ hY.hb hY.hy ga g hga hg, mul_assoc, this]

end PhS

end KummerConstantField
end G
end PadicSections
