import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios

noncomputable section
namespace ProPGrothendieck.MarkedLine
open Polynomial
open scoped PowerSeries
section
variable {A B : Type} [CommRing A] [CommRing B]
theorem exists_mul_eq_pow_mul_add_mul [IsNoetherianRing A] [IsDomain B] (φ : A →+* B) {g τ : A} (t0 : φ τ = 0) (h : ∀ a, φ a = 0 → ∃ v b r, φ v ≠ 0 ∧ v * a = τ * b + g * r) (a : A) :
    ∃ u v r k, φ v ≠ 0 ∧ (u = 0 ∨ φ u ≠ 0) ∧ v * a = τ ^ k * u + g * r := by
  let I : A → Ideal A := fun a =>
    { carrier := {x | ∃ v r r', φ v ≠ 0 ∧ v * x = a * r + g * r'}
      add_mem' := fun ⟨v, r, r', o, e⟩ ⟨w, s, s', o', e'⟩ => ⟨v * w, w * r + v * s, w * r' + v * s', by simp [o, o'], by linear_combination w * e + v * e'⟩
      zero_mem' := ⟨1, 0, 0, by simp, by simp⟩
      smul_mem' := fun c x ⟨v, r, r', o, e⟩ => ⟨v, c * r, c * r', o, by rw [smul_eq_mul]; linear_combination c * e⟩ }
  induction a using (InvImage.wf I (wellFounded_gt (α := Ideal A))).induction with | _ a ih =>
  by_cases n : φ a = 0
  swap
  · exact ⟨a, 1, 0, 0, by simp, .inr n, by simp⟩
  obtain ⟨v, b, r, o, e⟩ := h a n
  by_cases m : b ∈ I a
  · obtain ⟨w, s, s', o', e'⟩ := m
    exact ⟨0, w * v - τ * s, τ * s' + w * r, 0, by simp [o, o', t0], .inl rfl, by linear_combination w * e + τ * e'⟩
  obtain ⟨u, w, s, k, o', z, e'⟩ := ih b (lt_of_le_of_ne (fun x ⟨w, s, s', o', e'⟩ => ⟨v * w, τ * s, r * s + v * s', by simp [o, o'], by linear_combination v * e' + s * e⟩)
    fun q => m (q ▸ (⟨1, 1, 0, by simp, by simp⟩ : b ∈ I b)))
  exact ⟨u, w * v, τ * s + w * r, k + 1, by simp [o, o'], z, by linear_combination w * e + τ * e'⟩
def bivariateEvalRingHom (φ : A →+* B) (x y : B) : A[X][X] →+* B := eval₂RingHom (eval₂RingHom φ x) y
@[simp] theorem bivariateEvalRingHom_C (φ : A →+* B) (x y : B) (a) : bivariateEvalRingHom φ x y (C a) = eval₂ φ x a := by simp [bivariateEvalRingHom]
@[simp] theorem bivariateEvalRingHom_X (φ : A →+* B) (x y : B) : bivariateEvalRingHom φ x y X = y := by simp [bivariateEvalRingHom]
theorem bivariate_ringHom_sub_mem_ideal (I : Ideal B) {ρ σ : A[X][X] →+* B} (h : ∀ a, ρ (C (C a)) = σ (C (C a))) (h1 : ρ (C X) - σ (C X) ∈ I) (h2 : ρ X - σ X ∈ I) (P) : ρ P - σ P ∈ I :=
  Ideal.Quotient.eq.1 (DFunLike.congr_fun (show (Ideal.Quotient.mk I).comp ρ = (Ideal.Quotient.mk I).comp σ from
    ringHom_ext' (ringHom_ext (fun a => by simp [h]) (Ideal.Quotient.eq.2 h1)) (Ideal.Quotient.eq.2 h2)) P)
variable {φ : A[X][X] →+* A} (h : ∀ a, φ (C (C a)) = a)
include h
theorem exists_bivariate_decomposition_map_eq_derivative {g} (o : φ g = 0) : ∃ q r, g = C (X - C (φ (C X))) * q + (X - C (C (φ X))) * r ∧ φ r = φ (derivative g) := by
  obtain ⟨q, r, e⟩ := Ideal.mem_span_pair.1 (bivariate_ringHom_sub_mem_ideal (Ideal.span {C (X - C (φ (C X))), X - C (C (φ X))}) (ρ := .id _) (σ := C.comp (C.comp φ)) (by simp [h])
    (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)) g)
  have e : g = C (X - C (φ (C X))) * q + (X - C (C (φ X))) * r := by simp [o] at e ⊢; linear_combination -e
  exact ⟨q, r, e, by rw [congrArg derivative e]; simp [h]⟩
variable [IsDomain A]
theorem derivative_ne_zero_and_root_unique {ψ χ : A[X][X] →+* A} (h1 : ∀ a, ψ (C (C a)) = a) (h2 : ∀ a, χ (C (C a)) = a) (I : Ideal A) {g} (o : φ g = 0) (o1 : ψ g = 0) (n : χ (derivative g) ∉ I)
    (e : ψ (C X) = φ (C X)) (a : φ (C X) - χ (C X) ∈ I) (b : φ X - χ X ∈ I) (c : ψ X - χ X ∈ I) : φ (derivative g) ≠ 0 ∧ ψ X = φ X := by
  obtain ⟨q, r, d, f⟩ := exists_bivariate_decomposition_map_eq_derivative h o
  have u := bivariate_ringHom_sub_mem_ideal I (fun a => (h a).trans (h2 a).symm) a b
  have w := bivariate_ringHom_sub_mem_ideal I (fun a => (h1 a).trans (h2 a).symm) (e ▸ a) c r
  refine ⟨fun z => n (by simpa [z] using u (derivative g)), ?_⟩
  rw [d] at o1
  simp [h1, e, sub_eq_zero] at o1
  exact o1.resolve_right fun z => n (by simpa [z, f] using sub_mem (sub_mem (u r) (u (derivative g))) w)
theorem exists_mul_eq_pow_mul_add_of_derivative_ne_zero [IsNoetherianRing A] {g} (o : φ g = 0) (n : φ (derivative g) ≠ 0) (P) :
    ∃ u v r k, φ v ≠ 0 ∧ (u = 0 ∨ φ u ≠ 0) ∧ v * P = C (X - C (φ (C X))) ^ k * u + g * r := by
  obtain ⟨q, r, d, f⟩ := exists_bivariate_decomposition_map_eq_derivative h o
  refine exists_mul_eq_pow_mul_add_mul φ (by simp [h]) (fun a z => ?_) P
  obtain ⟨q', r', d', -⟩ := exists_bivariate_decomposition_map_eq_derivative h z
  exact ⟨r, r * q' - q * r', r', f ▸ n, by linear_combination r * d' - r' * d⟩
end
section
variable {A B F : Type} [CommRing A] [CommRing B] [IsDomain B] [Field F] {φ : A →+* B} {α : A →+* F} {g τ : A} (n : ∀ v, φ v ≠ 0 → α v ≠ 0)
include n
theorem exists_local_fraction_form (h : ∀ P, ∃ u v r k, φ v ≠ 0 ∧ (u = 0 ∨ φ u ≠ 0) ∧ v * P = τ ^ k * u + g * r) (g0 : α g = 0) (s : ∀ f, ∃ P Q, α Q ≠ 0 ∧ f * α Q = α P) (f : F) :
    ∃ u v k, φ v ≠ 0 ∧ (k = 0 ∨ φ u ≠ 0) ∧ f * α (τ ^ k * v) = α u := by
  obtain ⟨P, Q, q, e⟩ := s f
  obtain ⟨u, v, r, k, o, z, d⟩ := h P
  obtain ⟨u', v', r', l, o', z', d'⟩ := h Q
  replace d := congrArg α d
  replace d' := congrArg α d'
  simp only [map_mul, map_add, map_pow, g0, zero_mul, add_zero] at d d'
  have w := d' ▸ mul_ne_zero (n _ o') q
  replace z' := z'.resolve_left (by rintro rfl; simp at w)
  obtain rfl | z := z
  · exact ⟨0, 1, 0, by simp, .inl rfl, by simpa [n _ o, q, ← e] using d⟩
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = l + j ∨ l = k + j := (le_total l k).elim (fun a => ⟨k - l, by omega⟩) fun a => ⟨l - k, by omega⟩
  · refine ⟨τ ^ j * u * v', u' * v, 0, by simp [o, z'], .inl rfl, mul_left_cancel₀ (left_ne_zero_of_mul w) ?_⟩
    simp only [map_mul, map_pow]
    linear_combination α v' * d - f * α v * d' + α v * α v' * e
  · refine ⟨u * v', u' * v, j, by simp [o, z'], .inr (by simp [o', z]), mul_left_cancel₀ (left_ne_zero_of_mul (pow_add (α τ) k j ▸ left_ne_zero_of_mul w)) ?_⟩
    simp only [map_mul, map_pow]
    linear_combination α v' * d - f * α v * d' + α v * α v' * e
omit [IsDomain B] in
theorem valuationSubring_eq_of_fractions_mem (h : ∀ f, ∃ u v k, φ v ≠ 0 ∧ (k = 0 ∨ φ u ≠ 0) ∧ f * α (τ ^ k * v) = α u) {U U' : ValuationSubring F} (t : U ≠ ⊤) (t' : U' ≠ ⊤)
    (m : ∀ u v, φ v ≠ 0 → α u / α v ∈ U) (m' : ∀ u v, φ v ≠ 0 → α u / α v ∈ U') : U = U' := by
  suffices ∀ {U U' : ValuationSubring F}, U ≠ ⊤ → (∀ u v, φ v ≠ 0 → α u / α v ∈ U) → (∀ u v, φ v ≠ 0 → α u / α v ∈ U') → U ≤ U' from le_antisymm (this t m m') (this t' m' m)
  intro U U' t m m' f a
  have i : ∀ f u v k, φ v ≠ 0 → (k = 0 ∨ φ u ≠ 0) → f * α (τ ^ k * v) = α u → f = (α τ)⁻¹ ^ k * (α u / α v) := fun f u v k o z e => by
    have : α τ ^ k ≠ 0 := z.elim (by rintro rfl; simp) fun z c => n _ z (by simp [← e, c])
    have := n _ o
    rw [← e, map_mul, map_pow, inv_pow]; field_simp
  obtain ⟨u, v, _ | k, o, z, e⟩ := h f
  · rw [i f u v 0 o z e]; simpa using m' u v o
  refine (t (top_unique fun f' _ => ?_)).elim
  obtain ⟨u', v', k', o', z', e'⟩ := h f'
  rw [i f' u' v' k' o' z' e']
  refine mul_mem (pow_mem ?_ _) (m _ _ o')
  replace z := z.resolve_left k.succ_ne_zero
  convert mul_mem a (m (τ ^ k * v) u z)
  refine inv_eq_of_mul_eq_one_right ?_
  have := n _ z
  field_simp
  simp only [← e, map_mul, map_pow]; ring
end
theorem exists_ringHom_fraction_lift_of_ker_iff {A F L : Type} [CommRing A] [Field F] [Field L] (α : A →+* F) (β : A →+* L) (h : ∀ a, α a = 0 ↔ β a = 0) (s : ∀ f, ∃ P Q, α Q ≠ 0 ∧ f * α Q = α P) :
    ∃ ε : F →+* L, ∀ a, ε (α a) = β a := by
  have : IsFractionRing α.range F := .of_field _ _ fun f => let ⟨P, Q, q, e⟩ := s f; ⟨α.rangeRestrict P, α.rangeRestrict Q, eq_div_of_mul_eq q e⟩
  let γ := α.rangeRestrict.liftOfSurjective α.rangeRestrict_surjective ⟨β, fun a o => (h a).1 (congrArg Subtype.val o)⟩
  have e : ∀ a, γ (α.rangeRestrict a) = β a := fun a => RingHom.liftOfRightInverse_comp_apply ..
  have i : Function.Injective γ := (injective_iff_map_eq_zero γ).2 (α.rangeRestrict_surjective.forall.2 fun a o => Subtype.ext ((h a).2 (e a ▸ o)))
  exact ⟨IsFractionRing.lift i, fun a => (IsFractionRing.lift_algebraMap i (α.rangeRestrict a)).trans (e a)⟩
theorem exists_fixedPoint_powerSeries_of_X_mul_sub_dvd {R : Type} [CommRing R] (Φ : R⟦X⟧ → R⟦X⟧) (h : ∀ a b, PowerSeries.X * (a - b) ∣ Φ a - Φ b) : ∃ z, Φ z = z := by
  have s : ∀ n a b, PowerSeries.X ^ n ∣ a - b → PowerSeries.X ^ (n + 1) ∣ Φ a - Φ b := fun n a b o => (pow_succ' (PowerSeries.X : R⟦X⟧) n ▸ mul_dvd_mul_left _ o).trans (h a b)
  have t : ∀ n a, PowerSeries.X ^ n ∣ Φ^[n] a - Φ^[n] 0 := fun n a => by
    induction n with
    | zero => simp
    | succ n i => simpa only [Function.iterate_succ_apply'] using s n _ _ i
  let z : R⟦X⟧ := .mk fun n => (Φ^[n + 1] 0).coeff n
  have u : ∀ n, PowerSeries.X ^ n ∣ z - Φ^[n] 0 := fun n => PowerSeries.X_pow_dvd_iff.2 fun m o => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt o
    have := PowerSeries.X_pow_dvd_iff.1 (t (m + 1) (Φ^[j] 0)) m m.lt_succ_self
    rw [← Function.iterate_add_apply, add_right_comm, map_sub, sub_eq_zero] at this
    rw [map_sub, PowerSeries.coeff_mk, this, sub_self]
  refine ⟨z, PowerSeries.ext fun n => ?_⟩
  have := PowerSeries.X_pow_dvd_iff.1 (s n _ _ (u n)) n n.lt_succ_self
  rwa [map_sub, sub_eq_zero, ← Function.iterate_succ_apply' Φ, ← PowerSeries.coeff_mk n fun n => (Φ^[n + 1] 0).coeff n] at this
theorem exists_powerSeries_root_hensel {R : Type} [CommRing R] (G : R⟦X⟧[X]) {b e a u w} (h0 : G.coeff 0 = b * (b * e) * .X * a) (h1 : G.coeff 1 = b * u) (i : u * w = 1) : ∃ z, G.eval (b * e * .X * z) = 0 := by
  let H : R⟦X⟧[X] := C (-w * e) * X ^ 2 * G.divX.divX.comp (C (b * e * .X) * X)
  obtain ⟨z, o⟩ := exists_fixedPoint_powerSeries_of_X_mul_sub_dvd (fun z => -w * a + .X * H.eval z) fun x y => by rw [add_sub_add_left_eq_sub, ← mul_sub]; exact mul_dvd_mul_left _ (sub_dvd_eval_sub ..)
  refine ⟨z, ?_⟩
  rw [← G.divX_mul_X_add, ← G.divX.divX_mul_X_add, coeff_divX, h0, zero_add, h1]
  simp only [H, eval_mul, eval_C, eval_X, eval_pow, eval_comp, eval_add] at o ⊢
  generalize eval _ G.divX.divX = k at o ⊢
  linear_combination (-b * b * e * .X * u) * o - (b * b * e * .X * (a + e * .X * z ^ 2 * k)) * i
end ProPGrothendieck.MarkedLine
