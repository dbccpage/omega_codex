import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.FibreTraces.ValuationUniqueness
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusPoints.ConjugatePoints
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.PlaceFrobeniusPoints
open SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity PlaceResidueUniqueness LocalSystemEquidistribution HE LocalSystemEquidistribution.PtsA LocalSystemEquidistribution.RigA LocalSystemEquidistribution.RigD LocalSystemEquidistribution.FrobeniusDegreeDensity
variable {ka kb B : Type} [Field ka] [Field kb] [Algebra ka kb] [CommRing B] [IsDomain B] [Algebra ka B] [Algebra kb (FractionFieldClosure B)]
def IsCentredAtPoint (z : B → kb) (s : ValuationSubring (FractionFieldClosure B)) : Prop := ∀ y, s.valuation (algebraMap B (FractionFieldClosure B) y - algebraMap kb _ (z y)) < 1
def IsCentredAtIntegralPoint (z : Ab B → kb) (s : ValuationSubring (FractionFieldClosure B)) : Prop := ∀ y : Ab B, s.valuation (y.1 - algebraMap kb _ (z y)) < 1
variable (hk : ∀ (s : ValuationSubring (FractionFieldClosure B)) c, algebraMap kb (FractionFieldClosure B) c ∈ s) (ht : Algebra.trdeg kb (FractionFieldClosure B) = 1) [IsAlgClosed kb]
theorem intg {t : FractionFieldClosure B} (h : ∀ s : ValuationSubring (FractionFieldClosure B), (∀ y, algebraMap B (FractionFieldClosure B) y ∈ s) → t ∈ s) : IsIntegral B t := by
  obtain ⟨P, hP, e⟩ := GenericValuationFilter.int_of (algebraMap B (FractionFieldClosure B)).range t fun V hV => h V fun y => hV ⟨y, rfl⟩
  obtain ⟨Q, a, -, c⟩ := lifts_and_degree_eq_and_monic (f := (algebraMap B (FractionFieldClosure B)).rangeRestrict)
    ((lifts_iff_coeff_lifts P).2 fun n => RingHom.rangeRestrict_surjective _ _) hP
  exact ⟨Q, c, by rw [← a, eval₂_map] at e; exact e⟩
omit [IsAlgClosed kb] in
theorem act_lt (g : FractionFieldGaloisGroup B) (s : ValuationSubring (FractionFieldClosure B)) (t : FractionFieldClosure B) : (act g s).valuation (g t) < 1 ↔ s.valuation t < 1 :=
  SpecializationValuationComparison.lt_of (g : FractionFieldClosure B →+* FractionFieldClosure B) ((act_iff g _ s).1 rfl) t
include ht in
theorem exists_not_mem_range_constants : ∃ x : B, algebraMap B (FractionFieldClosure B) x ∉ Set.range (algebraMap kb (FractionFieldClosure B)) := by
  by_contra h
  push Not at h
  have : Algebra.IsAlgebraic kb (FractionFieldClosure B) := ⟨fun t => by
    obtain ⟨P, hP, e⟩ := (isAlgebraic_fractionField_closure (A := B)).1 t
    obtain ⟨Q, hQ⟩ : P.map (algebraMap B (FractionFieldClosure B)) ∈ lifts (algebraMap kb (FractionFieldClosure B)) := (lifts_iff_coeff_lifts _).2 fun n => by rw [coeff_map]; exact h _
    rw [coe_mapRingHom] at hQ
    refine ⟨Q, ?_, by rw [← eval_map_algebraMap, hQ, eval_map_algebraMap, e]⟩
    rintro rfl
    exact (Polynomial.map_ne_zero_iff inj).2 hP (by simpa using hQ.symm)⟩
  rw [trdeg_eq_zero] at ht; exact zero_ne_one ht
include hk
omit [IsAlgClosed kb] in
theorem one {s : ValuationSubring (FractionFieldClosure B)} {t : FractionFieldClosure B} {c c' : kb} (h : s.valuation (t - algebraMap kb _ c) < 1) (h' : s.valuation (t - algebraMap kb _ c') < 1) : c = c' :=
  sub_eq_zero.1 (cz (hk s) (by rw [map_sub]; exact lt_trans' (lt_symm h) h'))
omit [IsAlgClosed kb] in
theorem algebraMap_mem_of_isCentredAtPoint {z : B → kb} {s} (h : IsCentredAtPoint z s) (y : B) : algebraMap B (FractionFieldClosure B) y ∈ s := mem_of_lt (h y) (hk _ _)
omit [IsAlgClosed kb] in
theorem iff_value_ne_zero_of_isCentredAtPoint {z : B → kb} {s} (h : IsCentredAtPoint z s) (b : B) : IsValuationCenteredAtZeroLocus b s ↔ z b ≠ 0 := by
  rw [IsValuationCenteredAtZeroLocus, SpecializationValuationComparison.eq_iff, and_iff_right (algebraMap_mem_of_isCentredAtPoint hk h), and_iff_right (algebraMap_mem_of_isCentredAtPoint hk h b)]
  exact not_congr ⟨fun a => one hk (h b) (by simpa using a), fun a => by simpa [a] using h b⟩
def cs : kb →+* Ab B := (algebraMap kb (FractionFieldClosure B)).codRestrict (Ab B) fun c => intg fun s _ => hk s c
omit [IsAlgClosed kb] in
theorem apply_cs_eq_of_Rp {ph : Ab B → kb} {s} (h : IsCentredAtIntegralPoint ph s) (c : kb) : ph (cs hk c) = c := one hk (h _) ((SpecializationValuationComparison.lt_iff _ _).2 (Or.inl (sub_self _)))
omit [IsAlgClosed kb] in
theorem exs (ph : Ab B →+* kb) (h : ∀ c, ph (cs hk c) = c) : ∃ s, IsCentredAtIntegralPoint ph s := by
  obtain ⟨s, -, hs⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (Ab B).toSubring) (RingHom.ker ph) (RingHom.ker_ne_top ph)
  exact ⟨s, fun y => s.mem_nonunits_iff.1 (hs ⟨y - cs hk (ph y), show ph _ = 0 by rw [map_sub, h, sub_self], rfl⟩)⟩
include ht
omit hk in
theorem ne_top_of_isCentredAtPoint {z : B → kb} {s} (h : IsCentredAtPoint z s) : s ≠ ⊤ := by
  rintro rfl
  obtain ⟨x, hx⟩ := exists_not_mem_range_constants ht
  exact ((SpecializationValuationComparison.lt_iff _ _).1 (h x)).elim (fun e => hx ⟨_, (sub_eq_zero.1 e).symm⟩) fun h => h trivial
theorem exp {s : ValuationSubring (FractionFieldClosure B)} (hs : s ≠ ⊤) (h : ∀ y, algebraMap B (FractionFieldClosure B) y ∈ s) : ∃ ph : Ab B →+* kb, IsCentredAtIntegralPoint ph s := by
  obtain ⟨r, hr⟩ := res ht (hk s) hs
  exact ⟨r.comp ((Ab B).val.toRingHom.codRestrict s fun y => ab_mem h y.2), fun y => hr ⟨y, ab_mem h y.2⟩⟩
theorem exists_centredAtIntegralPoint_extension {z : B → kb} {s} (h : IsCentredAtPoint z s) : ∃ ph : Ab B →+* kb, IsCentredAtIntegralPoint ph s ∧ ∀ y, ph (algebraMap B _ y) = z y :=
  (exp hk ht (ne_top_of_isCentredAtPoint ht h) (algebraMap_mem_of_isCentredAtPoint hk h)).imp fun _ a => ⟨a, fun y => one hk (a _) (h y)⟩
theorem le_of_centredAtIntegralPoint {ph : Ab B → kb} {s s'} (h : IsCentredAtIntegralPoint ph s) (h' : IsCentredAtIntegralPoint ph s') : s ≤ s' := by
  obtain ⟨x, hx⟩ := exists_not_mem_range_constants ht
  refine uniq ht (hk s) (hk s') (fun e => hx ⟨_, (sub_eq_zero.1 e).symm⟩) (h (algebraMap B _ x)) (mem_lt (h' _)) fun t a c => ?_
  have hi : IsIntegral B t := intg fun U hU => a U (hk U) (sub_mem (hU x) (hk U _))
  have := one hk (c' := 0) (h' ⟨t, hi⟩) (by simpa using c)
  simpa [this] using h ⟨t, hi⟩
theorem conjugation₂ [Finite ka] {b : B} (hN : Nice ka B b) (hst : ∀ (g : FractionFieldGaloisGroup B) c, ∃ c', g (algebraMap kb (FractionFieldClosure B) c) = algebraMap kb _ c') {z : B → kb} (hz : z b ≠ 0) {s s'}
    (h : IsCentredAtPoint z s) (h' : IsCentredAtPoint z s') : ∃ g : FractionFieldGaloisGroup B, (∀ c, g (algebraMap kb (FractionFieldClosure B) c) = algebraMap kb _ c) ∧ act g s' = s := by
  obtain ⟨ph, a1, a2⟩ := exists_centredAtIntegralPoint_extension hk ht h
  obtain ⟨ph', b1, b2⟩ := exists_centredAtIntegralPoint_extension hk ht h'
  obtain ⟨g, hg⟩ := conj hN ph ph' (fun r => by rw [a2, b2]) (a2 b ▸ hz)
  have hc : ∀ c, g (algebraMap kb (FractionFieldClosure B) c) = algebraMap kb _ c := fun c => by
    obtain ⟨c', e⟩ := hst g c
    have := hg (cs hk c)
    rw [show ab g (cs hk c) = cs hk c' from Subtype.ext e, apply_cs_eq_of_Rp hk a1, apply_cs_eq_of_Rp hk b1] at this
    rw [e, this]
  have : IsCentredAtIntegralPoint ph (act g s') := fun y => by
    have := (act_lt g s' _).2 (b1 (ab g⁻¹ y))
    rwa [map_sub, hc, ← hg, ← ab_mul, ← ab_coe, ← ab_mul, mul_inv_cancel, ab_one] at this
  exact ⟨g, hc, le_antisymm (le_of_centredAtIntegralPoint hk ht this a1) (le_of_centredAtIntegralPoint hk ht a1 this)⟩
omit hk ht [IsAlgClosed kb] in
theorem isCentredAtPoint_act {z z' : B → kb} {s} (h : IsCentredAtPoint z s) {g : FractionFieldGaloisGroup B} (hg : ∀ y, g (algebraMap kb (FractionFieldClosure B) (z y)) = algebraMap kb _ (z' y)) : IsCentredAtPoint z' (act g s) := fun y => by
  have := (act_lt g s _).2 (h y)
  rwa [map_sub, hg, galois_apply_algebraMap] at this
theorem frb {z : B →ₐ[ka] kb} {s} (h : IsCentredAtPoint z s) {n : ℕ} {g : FractionFieldGaloisGroup B} (hg : ∀ c, g (algebraMap kb (FractionFieldClosure B) c) = algebraMap kb _ c ^ Nat.card ka ^ n) (hs : act g s = s) :
    Rat n z ∧ Frb z n g := by
  obtain ⟨ph, a1, a2⟩ := exists_centredAtIntegralPoint_extension hk ht h
  have : ∀ x, ph (ab g x) = ph x ^ Nat.card ka ^ n := fun x => by
    have := (act_lt g s _).2 (a1 x)
    rw [hs, map_sub, hg, ← map_pow] at this
    exact one hk (a1 _) this
  exact ⟨fun y => by rw [← a2, ← this, ab_alg], Frb_iff_exists_ringHom.2 ⟨ph, a2, this⟩⟩
omit ht in
theorem exists_isCentredAtPoint (z : B → kb) (ph : Ab B →+* kb) (hp : ∀ y, ph (algebraMap B _ y) = z y) (h : ∀ τ : kb →+* kb, (∀ c y, algebraMap kb (FractionFieldClosure B) c = algebraMap B _ y → τ c = z y) → ∃ g : FractionFieldGaloisGroup B, ∀ c, ∃ c', g (algebraMap kb (FractionFieldClosure B) c) = algebraMap kb _ c' ∧ τ c' = c) :
    ∃ s, IsCentredAtPoint z s := by
  obtain ⟨g, hg⟩ := h (ph.comp (cs hk)) fun c y e => by rw [← hp]; exact congrArg ph (Subtype.ext e)
  obtain ⟨s, hs⟩ := exs hk (ph.comp (ab g : Ab B →+* Ab B)) fun c => by
    obtain ⟨c', a, e⟩ := hg c
    exact (congrArg ph (Subtype.ext a)).trans e
  refine ⟨s, fun y => ?_⟩
  have := hs (algebraMap B _ y)
  rwa [show (ph.comp (ab g : Ab B →+* Ab B)) (algebraMap B _ y) = z y from (congrArg ph (ab_alg g y)).trans (hp y)] at this
end PadicSections.G.FunctionFieldLanglands.PlaceFrobeniusPoints
