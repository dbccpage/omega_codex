import Gln.AnabelianGeometry.TeichmullerForms.Prym.ComplexPoints
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannRoch

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.AbelPrym
open Filter Topology Rigidity Prym.RiemannSurface WithZero

variable {F A B : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] [CommRing A] [CommRing B] [Algebra A B]

def IsHolomorphicAt (p : ℂ → Place ℂ F) (u : ℂ) : Prop :=
  ∀ f ∈ (p u).ring, AnalyticAt ℂ (fun w => (p w).eval f) u

structure IsAffineModel (t : A →+* ℂ) (ρ : B →+* F) (ξ : B) : Prop where
  surjective : Function.Surjective t
  finite : (Polynomial.aeval (R := A) ξ).Finite
  map_algebraMap : ∀ a, ρ (algebraMap A B a) = algebraMap ℂ F (t a)
  transcendental : Transcendental ℂ (ρ ξ)
  exists_eq : ∀ f, (∀ P : Place ℂ F, ρ ξ ∈ P.ring → f ∈ P.ring) → ∃ b, ρ b = f
  ker_le : RingHom.ker ρ ≤ (RingHom.ker t).map (algebraMap A B)

namespace IsAffineModel
variable {t : A →+* ℂ} {ρ : B →+* F} {ξ : B} (H : IsAffineModel t ρ ξ) {P Q : Place ℂ F}
include H

omit [IsFunctionField ℂ F] in
theorem finiteType : Algebra.FiniteType A B := by
  rw [← RingHom.finiteType_algebraMap, ← (Polynomial.aeval (R := A) ξ).comp_algebraMap]
  exact (RingHom.Finite.finiteType H.finite).comp (RingHom.finiteType_algebraMap.2 inferInstance)

omit [IsFunctionField ℂ F] in
theorem mem (hP : ρ ξ ∈ P.ring) (b : B) : ρ b ∈ P.ring := by
  have h (q : Polynomial A) : ρ (q.aeval ξ) ∈ P.ring := by
    induction q using Polynomial.induction_on' with
    | add _ _ h h' => simpa using add_mem h h'
    | monomial k a => simpa [H.map_algebraMap] using mul_mem (P.algebraMap_mem (t a)) (pow_mem hP k)
  obtain ⟨q, hq, e⟩ := (RingHom.Finite.to_isIntegral H.finite b).map ρ
  obtain ⟨f, hf⟩ := (IsIntegrallyClosed.isIntegral_iff (R := P.ring) (x := ρ b)).1
    ⟨q.map ((ρ.comp (Polynomial.aeval ξ).toRingHom).codRestrict P.ring h), hq.map _,
      by rw [Polynomial.eval₂_map]; exact e⟩
  exact hf ▸ f.2

@[simps] def value (hP : ρ ξ ∈ P.ring) : B →+* ℂ where
  toFun b := P.eval (ρ b)
  map_one' := by simp
  map_zero' := by simp
  map_mul' a b := by rw [map_mul, eval_mul (H.mem hP a) (H.mem hP b)]
  map_add' a b := by rw [map_add, eval_add (H.mem hP a) (H.mem hP b)]

theorem value_comp (hP : ρ ξ ∈ P.ring) : (H.value hP).comp (algebraMap A B) = t := by
  ext
  simp [H.map_algebraMap]

theorem exists_fraction (hP : ρ ξ ∈ P.ring) {f : F} (hf : f ∈ P.ring) :
    ∃ a s, P.eval (ρ s) ≠ 0 ∧ ρ a = f * ρ s := by
  obtain ⟨Q, hQ⟩ := Place.exists_notMem H.transcendental
  let D := (principalDivisor ℂ f)⁻
  let N : Divisor ℂ F := .single Q (2 * genus ℂ F + D.degree)
  have hN {R : Place ℂ F} (hR : ρ ξ ∈ R.ring) : N R = 0 :=
    Finsupp.single_eq_of_ne fun e => hQ (e ▸ hR)
  have key {h} (hh : h ∈ sections N) : ∃ b, ρ b = h :=
    H.exists_eq _ fun R hR => R.valuation_le_one_iff.1 (by simpa [hN hR] using hh R)
  obtain ⟨s, hs, e⟩ := exists_mem_sections_valuation_eq (D := N - D)
    (by rw [map_sub, Finsupp.degree_single, add_sub_cancel_right]) P
  obtain ⟨s, rfl⟩ := key (sections_mono (sub_le_self _ (negPart_nonneg _)) hs)
  obtain ⟨a, ha⟩ := key (add_sub_cancel D N ▸ mul_mem_sections (mem_sections_negPart f) hs)
  refine ⟨a, s, eval_ne_zero_iff_valuation.2 ?_, ha⟩
  rw [e, Finsupp.sub_apply, hN hP, negPart_principalDivisor_apply]
  simp [P.ord_nonneg_iff.2 hf]

theorem eq_of_eval_eq (hP : ρ ξ ∈ P.ring) (hQ : ρ ξ ∈ Q.ring) (h : ∀ b, P.eval (ρ b) = Q.eval (ρ b)) :
    P = Q := P.eq_of_ring_le fun f hf => by
  obtain ⟨a, s, hs, e⟩ := H.exists_fraction hP hf
  rw [h, eval_ne_zero_iff_valuation] at hs
  have := H.mem hQ a
  rwa [e, ← Q.valuation_le_one_iff, map_mul, hs, mul_one, Q.valuation_le_one_iff] at this

theorem exists_place (φ : B →+* ℂ) (hφ : φ.comp (algebraMap A B) = t) :
    ∃ P : Place ℂ F, ρ ξ ∈ P.ring ∧ ∀ b, P.eval (ρ b) = φ b := by
  have hφ (a) : φ (algebraMap A B a) = t a := congr($hφ a)
  have hk : RingHom.ker ρ ≤ RingHom.ker φ :=
    H.ker_le.trans (Ideal.map_le_iff_le_comap.2 fun a ha => (hφ a).trans ha)
  obtain ⟨V, h₁, h₂⟩ := ((RingHom.ker φ).map ρ.rangeRestrict).image_subset_nonunits_valuationSubring
    (have := RingHom.ker_isPrime φ
    (Ideal.map_isPrime_of_surjective ρ.rangeRestrict_surjective (by rwa [RingHom.ker_rangeRestrict])).ne_top)
  have hc : ∀ c, algebraMap ℂ F c ∈ V := H.surjective.forall.2 fun a => h₁ ⟨_, H.map_algebraMap a⟩
  have key (b) : ρ b - algebraMap ℂ F (φ b) ∈ V.nonunits := by
    obtain ⟨a, ha⟩ := H.surjective (φ b)
    exact h₂ ⟨_, Ideal.mem_map_of_mem _ (x := b - algebraMap A B a) (by simp [hφ, ha]),
      by simp [H.map_algebraMap, ha]⟩
  simp only [ValuationSubring.mem_nonunits_iff_or] at key
  let P : Place ℂ F := ⟨V, by
    rintro rfl
    exact (key ξ).elim (sub_algebraMap_ne_zero H.transcendental _) (· trivial), hc⟩
  refine ⟨P, h₁ ⟨ξ, rfl⟩, fun b => ?_⟩
  rw [← sub_eq_zero, ← eval_algebraMap P (φ b), ← eval_sub (v := P) (h₁ ⟨b, rfl⟩) (hc _)]
  obtain h | h := key b
  · simp [h]
  · simpa [eval_inv] using eval_of_notMem (v := P) h

theorem exists_generator (hP : ρ ξ ∈ P.ring) : ∃ y, P.eval (ρ y) = 0 ∧ ∀ b, ∃ c s a, P.eval (ρ s) ≠ 0 ∧
    s * (b - algebraMap A B c) - a * y ∈ (RingHom.ker t).map (algebraMap A B) := by
  obtain ⟨y, r, hr, hy⟩ := H.exists_fraction hP (uniformizer_mem P)
  refine ⟨y, by simp [hy, eval_mul_of_ne_zero hr], fun b => ?_⟩
  obtain ⟨c, hc⟩ := H.surjective (P.eval (ρ b))
  obtain ⟨f, hf, e, -⟩ := exists_eq_eval_add_mul (ord_uniformizer P) (H.mem hP b)
  obtain ⟨a, s, hs, ha⟩ := H.exists_fraction hP hf
  refine ⟨c, s * r, a, by simp [eval_mul_of_ne_zero hr, hr, hs], H.ker_le ?_⟩
  simp only [RingHom.mem_ker, map_sub, map_mul, H.map_algebraMap, hc, e, ha, hy]
  ring

theorem isHolomorphicAt {p : ℂ → Place ℂ F} {u : ℂ} (hP : ρ ξ ∈ (p u).ring)
    (h : ∀ b, AnalyticAt ℂ (fun w => (p w).eval (ρ b)) u) : IsHolomorphicAt p u := fun f hf => by
  obtain ⟨a, s, hs, e⟩ := H.exists_fraction hP hf
  refine ((h a).fun_div (h s) hs).congr (((h s).continuousAt.eventually_ne hs).mono fun w hw => ?_)
  simp [e, eval_mul_of_ne_zero hw, hw]

theorem exists_continuation {y : B} {U : Set ℂ} (hU : IsPreconnected U) {f : B → ℂ → ℂ}
    (hf : ∀ b, AnalyticOnNhd ℂ (f b) U) (hP : ρ ξ ∈ P.ring) (hPU : P.eval (ρ y) ∈ U)
    (h : ∀ᶠ Q in 𝓝 P, ∀ b, Q.eval (ρ b) = f b (Q.eval (ρ y))) {u : ℂ} (hu : u ∈ U) :
    ∃ Q : Place ℂ F, ρ ξ ∈ Q.ring ∧ Q.eval (ρ y) = u ∧ ∀ b, Q.eval (ρ b) = f b u := by
  have hy : Transcendental ℂ (ρ y) := transcendental_iff_notMem_range.2 fun ⟨c, hc⟩ =>
    infinite_of_mem_nhds _ (image_eval_mem_nhds H.transcendental hP h) <|
      (Set.finite_singleton (f ξ c)).subset <| Set.image_subset_iff.2 fun Q hQ => by simpa [← hc] using hQ ξ
  have key {a a' : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a U) (ha' : AnalyticOnNhd ℂ a' U)
      (e : ∀ (φ : B →+* ℂ), φ.comp (algebraMap A B) = t → (∀ b, f b (φ y) = φ b) → a (φ y) = a' (φ y)) :
      a u = a' u := by
    refine ha.eqOn_of_preconnected_of_eventuallyEq ha' hU hPU ?_ hu
    filter_upwards [image_eval_mem_nhds hy (H.mem hP y) ((eventually_mem_ring hP).and h)]
    rintro _ ⟨Q, ⟨hQ, h⟩, rfl⟩
    exact e (H.value hQ) (H.value_comp hQ) fun b => (h b).symm
  have hc (a) : f (algebraMap A B a) u = t a :=
    key (hf _) analyticOnNhd_const fun φ h e => (e _).trans congr($h a)
  obtain ⟨Q, hQ, e⟩ := H.exists_place
    { toFun := (f · u)
      map_one' := by simpa using hc 1
      map_zero' := by simpa using hc 0
      map_mul' := fun a b => key (hf _) ((hf a).mul (hf b)) fun φ _ e => by simp [e]
      map_add' := fun a b => key (hf _) ((hf a).add (hf b)) fun φ _ e => by simp [e] } (RingHom.ext hc)
  exact ⟨Q, hQ, (e y).trans (key (hf y) analyticOnNhd_id fun φ _ e => e y), e⟩

end IsAffineModel
end MainClauses.AnabelianReciprocity.Forms.Hecke.AbelPrym
