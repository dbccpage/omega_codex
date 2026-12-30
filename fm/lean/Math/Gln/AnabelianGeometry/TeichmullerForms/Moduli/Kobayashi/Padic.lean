import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.PadicDiscs
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.Equations
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Specialization

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Polynomial Filter Topology
open scoped NNReal

namespace Kobayashi.Padic
variable {A F : Type} [CommRing A] [Field F] (w : Valuation F ℝ≥0) (a : A →+* F) {x : F} {c ε : ℝ≥0}

theorem valuation_eval₂_eq {p : A[X]} (hp : p.Monic) (hx : c < w x)
    (h : ∀ i < p.natDegree, w (a (p.coeff i)) ≤ c ^ (p.natDegree - i)) : w (p.eval₂ a x) = w x ^ p.natDegree := by
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul, ← map_pow]
  refine w.map_add_eq_of_lt_right ?_
  rw [map_pow]
  refine w.map_sum_lt (pow_pos hx.pos _).ne' fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow, ← pow_sub_mul_pow (w x) hi.le]
  exact mul_lt_mul_of_pos_right ((h i hi).trans_lt (pow_lt_pow_left₀ hx bot_le (by omega))) (pow_pos hx.pos _)

theorem valuation_eval₂_le {p : A[X]} (h : ∀ i, w (a (p.coeff i)) ≤ c) {N : ℕ} (hN : p.natDegree ≤ N) :
    w (p.eval₂ a x) ≤ c * max 1 (w x) ^ N := by
  rw [eval₂_eq_sum_range' a (Nat.lt_succ_of_le hN)]
  refine w.map_sum_le fun i hi => ?_
  rw [map_mul, map_pow]
  exact mul_le_mul' (h i) (pow_le_pow (le_max_right ..) (le_max_left ..) (Finset.mem_range_succ_iff.1 hi))

theorem valuation_root_le (hc : 1 ≤ c) {p : A[X][X]} (hp : p.Monic) {N : ℕ}
    (hN : ∀ i, (p.coeff i).natDegree ≤ N * (p.natDegree - i))
    (h : ∀ i < p.natDegree, ∀ j, w (a ((p.coeff i).coeff j)) ≤ c) {y : F} (hy : p.eval₂ (eval₂RingHom a x) y = 0) :
    w y ≤ c * max 1 (w x) ^ N := by
  by_contra! H
  refine (pow_pos H.pos p.natDegree).ne' ?_
  rw [← valuation_eval₂_eq w (eval₂RingHom a x) hp H fun i hi => ?_, hy, map_zero]
  rw [mul_pow, ← pow_mul]
  exact (valuation_eval₂_le w a (h i hi) (hN i)).trans (mul_le_mul' (le_self_pow₀ hc (by omega)) le_rfl)

theorem le_valuation_eval₂ (hc : 1 ≤ c) (hε : ∀ p : A[X], w (p.derivative.eval₂ a x) * ε ≤ w (p.eval₂ a x))
    {Δ : A[X]} (hΔ : Δ.Monic) {N m : ℕ} (hN : Δ.natDegree = N + 2) (hΔc : ∀ j, w (a (Δ.coeff j)) ≤ c)
    {α : Fin 3 → A[X]} (hα : ∑ i, α i * derivative^[i] Δ = 1) (hm : ∀ i, (α i).natDegree ≤ m)
    (hαc : ∀ i j, w (a ((α i).coeff j)) ≤ c) :
    max 1 (w x) ^ N * ε ^ 2 ≤ c ^ (N + (m + 3)) * w (Δ.eval₂ a x) := by
  have hx : ε ≤ w x := by simpa using hε X
  rcases lt_or_ge c (w x) with h | h
  · refine le_mul_of_one_le_of_le (one_le_pow₀ hc) ?_
    rw [valuation_eval₂_eq w a hΔ h fun i hi => (hΔc i).trans (le_self_pow₀ hc (by omega)), hN, pow_add,
      max_eq_right (hc.trans h.le)]
    gcongr
  rw [pow_add, mul_assoc]
  refine mul_le_mul' (pow_le_pow_left' (max_le hc h) N) ?_
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, 1 ≤ w ((α i * derivative^[i] Δ).eval₂ a x) := by
    by_contra! H
    have := w.map_sum_lt (s := .univ) one_ne_zero fun i _ => H i
    rw [← eval₂_finsetSum, hα] at this
    simp at this
  have key (n : ℕ) : w ((derivative^[n] Δ).eval₂ a x) * ε ^ n ≤ w (Δ.eval₂ a x) := by
    induction n with
    | zero => simp
    | succ n ih => grw [Function.iterate_succ_apply', pow_succ', ← mul_assoc, hε, ih]
  calc ε ^ 2 ≤ _ := le_mul_of_one_le_left' hi
    _ = w ((α i).eval₂ a x) * ε ^ (2 - i.1) * (w ((derivative^[i] Δ).eval₂ a x) * ε ^ i.1) := by
      rw [eval₂_mul, map_mul, ← pow_sub_mul_pow ε i.is_le]; ring
    _ ≤ c * c ^ m * c ^ 2 * w (Δ.eval₂ a x) := by
      grw [key, valuation_eval₂_le w a (hαc i) (hm i), max_le hc h, pow_le_pow (hx.trans h) hc (Nat.sub_le 2 i)]
    _ = _ := by ring

open Series in
theorem exists_valuation_bound {G : Type} [Group G] [Fintype G] {n g : ℕ} [Algebra ℚ A] {W : Cover G n A} {Δ : A[X]}
    (hg : 2 ≤ g) (hW : W.IsStable g Δ) {σ : Series G n A} (hσ : σ ∈ W.differentials 2) :
    ∃ (s : Finset A) (m : ℕ), ∀ (t : A →+* Qbar) (F : Type) [Field F] [Algebra Qbar F]
      (j : F →ₐ[Qbar] Series G n Qbar) (x u : F) (w : Valuation F ℝ≥0) (ε c : ℝ≥0), j x = coord →
      j u = Series.map t σ → (∀ p : Qbar[X], w (aeval x p.derivative) * ε ≤ w (aeval x p)) → 1 ≤ c →
      (∀ a ∈ s, w (algebraMap Qbar F (t a)) ≤ c) → w u * ε ^ 2 ≤ c ^ m := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, Δ.natDegree = N + 2 := Nat.exists_eq_add_of_le' (by have := hW.natDegree; omega)
  obtain ⟨p, hp, hpN, hp0⟩ := exists_equation W hW.pos (hW.poly_mul_mem hσ.1) (N := N)
    (degreeLE_mono (by omega) (mul_mem_degreeLE (poly_mem_degreeLE Δ) hσ.2))
  obtain ⟨α, hα⟩ : ∃ α : Fin 3 → A[X], ∑ i, α i * derivative^[i] Δ = 1 := by
    obtain ⟨a, b, c, h⟩ := Submodule.mem_span_triple.1 ((Ideal.eq_top_iff_one _).1 hW.nodal)
    exact ⟨![a, b, c], by simpa [Fin.sum_univ_three] using h⟩
  obtain ⟨m, hm⟩ := Finite.exists_le fun i => (α i).natDegree
  let T := insert Δ (Finset.univ.image α ∪ (Finset.range p.natDegree).image p.coeff)
  refine ⟨T.biUnion coeffs, N + (m + 3) + 1, fun t F _ _ j x u w ε c hx hu hε hc hs => ?_⟩
  let a := (algebraMap Qbar F).comp t
  have ha (P : A[X]) : P.eval₂ a x = aeval x (P.map t) := (eval₂_map ..).symm
  have hT (P) (hP : P ∈ T) (i) : w (a (P.coeff i)) ≤ c := by
    by_cases h : P.coeff i = 0
    · simp [h]
    · exact hs _ (Finset.mem_biUnion.2 ⟨P, hP, coeff_mem_coeffs h⟩)
  have hj (P : A[X]) : j (P.eval₂ a x) = Series.map t (poly P) := by
    rw [ha, ← aeval_algHom_apply, hx, map_poly]
  have : Nontrivial (Series G n Qbar) := (sheet (1, ⟨0, hW.pos⟩)).domain_nontrivial
  have h₁ := valuation_root_le w a (x := x) hc hp hpN (fun i hi => hT _ (by grind))
    (y := Δ.eval₂ a x * u) <| j.injective <| by
      simpa [eval₂_eq_sum_range (p := p), hj, hu] using congrArg (Series.map t) hp0
  have h₂ := le_valuation_eval₂ w a (x := x) (ε := ε) hc (fun P => by simpa only [ha, derivative_map] using hε (P.map t))
    hW.monic hN (hT _ (by simp [T])) hα hm fun i => hT _ (by simp [T])
  refine le_of_mul_le_mul_right ?_ (show 0 < max 1 (w x) ^ N by positivity)
  calc _ = max 1 (w x) ^ N * ε ^ 2 * w u := by ring
    _ ≤ _ := by grw [h₂, mul_assoc, ← map_mul, h₁, ← mul_assoc, ← pow_succ]

end Kobayashi.Padic

open Kobayashi.Padic in
theorem Slice.exists_padic_bound {g : ℕ} {G : Type} [Group G] [Fintype G] (hg : 2 ≤ g) (S : Slice Qbar g G) :
    ∃ (s : Finset S.A) (m : ℕ),
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]) t (C : Curve g) (q : C.Frame) (c : ℝ), S.HasFrame t q →
      1 ≤ c → (∀ a ∈ s, ‖ι (t a)‖ ≤ c) → ∀ φ : Arc C.F ι, φ.IsDisc →
        ∀ i, ‖(differential ι 2 (q.u i) q.x φ).coeff 0‖ ≤ c ^ m := by
  classical
  let := ((algebraMap Qbar S.A).comp (algebraMap ℚ Qbar)).toAlgebra
  let := ((algebraMap Qbar S.chart.A).comp (algebraMap ℚ Qbar)).toAlgebra
  choose s m h using fun i => exists_valuation_bound hg (S.chart.isStable.map (S.restrict : S.chart.A →+* S.A))
    (S.span_frame.le (Submodule.subset_span (Set.mem_range_self i))).1
  obtain ⟨M, hM⟩ := Finite.exists_le m
  refine ⟨Finset.univ.biUnion s, M, fun ℓ _ ι t C q c ⟨_, j, _, hx, hu⟩ hc hs φ hφ i => ?_⟩
  refine le_trans ?_ (pow_le_pow_right₀ hc (hM i))
  refine le_of_tendsto (x := 𝓝[<] 1) (f := fun r : ℝ => ‖(differential ι 2 (q.u i) q.x φ).coeff 0‖ * r ^ 2)
    ((Continuous.tendsto' (by fun_prop) 1 _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with r ⟨hr, hr'⟩
  lift r to ℝ≥0 using hr.le
  lift c to ℝ≥0 using zero_le_one.trans hc
  obtain ⟨w, ε, hw, hε, H⟩ := exists_valuation (r := r) hr hr' hφ (q.transcendental hg)
  exact (H 2 _ ((q.span_eq hg).le (Submodule.subset_span ⟨i, rfl⟩))).trans <|
    h i t C.F j q.x (q.u i) w ε c hx (hu i)
      (fun p => by simpa [Rigidity.derivative_self (q.transcendental hg)] using hε (aeval q.x p)) hc
      fun a ha => (hw _).trans_le (hs a (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ha⟩))

end MainClauses.AnabelianReciprocity.Forms.Moduli
