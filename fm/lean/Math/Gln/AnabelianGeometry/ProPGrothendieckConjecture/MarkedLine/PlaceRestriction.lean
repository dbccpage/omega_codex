import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.LocalPlaneModel
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MarkedLine
open Polynomial IntermediateField LaurentSeries
open scoped PowerSeries
section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {V : ValuationSubring F} (h : IsPlaceTrivialOnConstants K V) {O : ValuationSubring K}
include h
attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
theorem exists_integral_plane_model_smooth_at_origin [CharZero K] [Algebra.EssFiniteType K F] (d : Algebra.trdeg K F = 1) (r : ∀ f ∈ V, ∃ c : K, HasValueAtPlace₄ V f c) : ∃ (α : O[X][X] →+* F) (g : _), (∀ a, α (C (C a)) = algebraMap K F a) ∧
    α (C X) ≠ 0 ∧ HasValueAtPlace₄ V (α (C X)) (0 : K) ∧ HasValueAtPlace₄ V (α X) (0 : K) ∧ α g = 0 ∧ bivariateEvalRingHom (.id O) 0 0 (derivative g) ≠ 0 ∧ ∀ f, ∃ P Q, α Q ≠ 0 ∧ f * α Q = α P := by
  obtain ⟨t, y, g, t0, t1, y1, g0, g1, s⟩ := exists_smooth_planeModel_at_place h d r
  obtain ⟨G, _, ⟨b, b0, rfl⟩, o⟩ : ∃ G : O[X][X], ∃ b ∈ (nonZeroDivisors O).map C, G.map (algebraMap ..) = C (algebraMap _ K[X] b) * g :=
    ⟨_, (IsLocalization.integerNormalization_spec _ g).imp fun b o => ⟨o.1, o.2.trans (@Algebra.smul_def _ _ _ _ algebraOfAlgebra b g)⟩⟩
  replace o : G.map (mapRingHom O.subtype) = C (C b.1) * g := o.trans (by simp)
  let α := (bivariateEvalRingHom (algebraMap K F) t y).comp (mapRingHom (mapRingHom O.subtype))
  have c : ∀ a, α (C (C a)) = algebraMap K F a := by simp [α]
  have m : ∀ P, α P ∈ Subfield.closure (α.range : Set F) := fun P => Subfield.subset_closure ⟨P, rfl⟩
  refine ⟨α, G, c, by simpa [α], by simpa [α], by simpa [α], by simp [α, o, g0], fun z => ?_, fun f => ?_⟩
  · have := DFunLike.congr_fun (show O.subtype.comp (bivariateEvalRingHom (.id O) 0 0) = (bivariateEvalRingHom (.id K) 0 0).comp (mapRingHom (mapRingHom O.subtype)) from
      ringHom_ext' (ringHom_ext (by simp) (by simp)) (by simp)) (derivative G)
    rw [RingHom.comp_apply, z, RingHom.comp_apply, coe_mapRingHom, ← Polynomial.derivative_map, o] at this
    simp [g1, nonZeroDivisors.ne_zero b0] at this
  obtain ⟨_, a, _, b, rfl⟩ := Subfield.mem_closure_iff.1 (s (.closure α.range) (fun x => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := O) x
    simpa [c] using div_mem (m (C (C a))) (m (C (C b)))) (by simpa [α] using m (C X)) (by simpa [α] using m X) f)
  rw [Subring.closure_eq] at a b
  obtain ⟨⟨P, rfl⟩, Q, rfl⟩ := And.intro a b
  exact (em (α Q = 0)).elim (fun z => ⟨0, 1, by simp, by simp [z]⟩) fun z => ⟨P, Q, z, div_mul_cancel₀ _ z⟩
theorem mem_valuationSubring_and_exists_fraction_at_point [IsNoetherianRing O] {α : O[X][X] →+* F} {g} (c : ∀ a, α (C (C a)) = algebraMap K F a) (g0 : α g = 0) (s : ∀ f, ∃ P Q, α Q ≠ 0 ∧ f * α Q = α P) {φ : O[X][X] →+* O}
    (e : ∀ a, φ (C (C a)) = a) (a : HasValueAtPlace₄ V (α (C X)) (φ (C X)).1) (b : HasValueAtPlace₄ V (α X) (φ X).1) : (∀ P, HasValueAtPlace₄ V (α P) (φ P).1) ∧ φ g = 0 ∧ (∀ v, φ v ≠ 0 → α v ≠ 0) ∧ (∀ u v, φ v ≠ 0 → α u / α v ∈ V) ∧
      (φ (derivative g) ≠ 0 → ∀ f, ∃ u v k, φ v ≠ 0 ∧ (k = 0 ∨ φ u ≠ 0) ∧ f * α (C (X - C (φ (C X))) ^ k * v) = α u) := by
  have l : ∀ P, HasValueAtPlace₄ V (α P) (φ P).1 := vl_map_bivariate h (φ := O.subtype.comp φ) (by simp [c, e]) a b
  have z : ∀ P, α P = 0 → φ P = 0 := fun P o => Subtype.ext ((l P).uniq h (by simp [o, HasValueAtPlace₄]))
  exact ⟨l, z g g0, fun v => mt (z v), fun u v o => (V.valuation_le_one_iff _).1 (by simpa [(l v).one h (by simpa using o)] using (l u).le h),
    fun o => exists_local_fraction_form (fun v => mt (z v)) (exists_mul_eq_pow_mul_add_of_derivative_ne_zero e (z g g0) o) g0 s⟩
end
theorem exists_powerSeries_hom_parametrizing_plane_curve {O : Type} [CommRing O] {g : O[X][X]} {b : O} (g0 : bivariateEvalRingHom (.id O) 0 0 g = 0) (g1 : bivariateEvalRingHom (.id O) 0 0 (derivative g) = b) (e : O) : ∃ ψ : O[X][X] →+* O⟦X⟧,
    (∀ a, ψ (C (C a)) = .C a) ∧ ψ (C X) = .C (b * (b * e)) * .X ∧ ψ g = 0 ∧ ∀ P, .C (b * e) * .X ∣ ψ P - .C (bivariateEvalRingHom (.id O) 0 0 P) := by
  have c : ∀ x y z : O⟦X⟧, z ∣ x → z ∣ y → ∀ P, z ∣ bivariateEvalRingHom PowerSeries.C x y P - .C (bivariateEvalRingHom (.id O) 0 0 P) := fun x y z a b P => Ideal.mem_span_singleton.1
    (bivariate_ringHom_sub_mem_ideal _ (σ := PowerSeries.C.comp (bivariateEvalRingHom (.id O) 0 0)) (by simp) (by simpa [Ideal.mem_span_singleton]) (by simpa [Ideal.mem_span_singleton]) P)
  obtain ⟨a, h0⟩ := c (.C (b * (b * e)) * .X) 0 _ dvd_rfl (dvd_zero _) g
  obtain ⟨u, h1⟩ := c (.C (b * (b * e)) * .X) 0 _ dvd_rfl (dvd_zero _) (derivative g)
  obtain ⟨w, i⟩ := (PowerSeries.isUnit_iff_constantCoeff (φ := 1 + .C (b * e) * .X * u).2 (by simp)).exists_right_inv
  obtain ⟨z, o⟩ := exists_powerSeries_root_hensel (g.map (eval₂RingHom PowerSeries.C (.C (b * (b * e)) * .X))) (b := .C b) (e := .C e) (a := a) (by rw [g0] at h0; simpa [bivariateEvalRingHom] using h0) (by
    rw [g1] at h1; simp [bivariateEvalRingHom, coeff_derivative] at h1 ⊢; linear_combination h1) i
  exact ⟨bivariateEvalRingHom PowerSeries.C _ _, by simp, by simp, (eval_map ..).symm.trans o, c _ _ _ ⟨.C b, by simp only [map_mul]; ring⟩ ⟨z, by simp⟩⟩
theorem place_comap_and_hasValueAtPlace_comap_iff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (U : ValuationSubring Ω) :
    (IsPlaceTrivialOnConstants K U → IsPlaceTrivialOnConstants K (U.comap (algebraMap F Ω))) ∧ ∀ (f : F) (c : K), HasValueAtPlace₄ (U.comap (algebraMap F Ω)) f c ↔ HasValueAtPlace₄ U f.1 c :=
  ⟨fun h => ⟨fun t => h.1 (top_unique fun z _ => mem_valuationSubring_of_isIntegral_base (K := F) U (fun c => t.ge (ValuationSubring.mem_top c)) (Algebra.IsIntegral.isIntegral z)), fun x a => h.2 _ a.algebraMap⟩, fun f c => by
    rw [HasValueAtPlace₄, HasValueAtPlace₄, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← (algebraMap F Ω).injective.eq_iff]; rfl⟩
end ProPGrothendieck.MarkedLine
