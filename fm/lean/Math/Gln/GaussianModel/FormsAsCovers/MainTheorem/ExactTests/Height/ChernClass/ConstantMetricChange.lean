import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.MonadMetricIndependence

noncomputable section
namespace FormsAsCovers.Summit.Height
open scoped PowerSeries Ring TensorProduct
open PowerSeries (X coeff)
open Finset
open Matrix
variable {C C' A R V ι : Type} [CommRing C] [CommRing C'] [CommRing A] [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι] {j : ℕ}

def shifted (v c : C → R) (ξ η : R) (H M N : Matrix ι ι C) : R := letI x := (H * M).trace; letI y := (N * H).trace
  (1 - η) * (v x - c x) + (1 + ξ) * (v y + c y) + ∑ i, ∑ j,
    (c (N j i) * v ((x • M - H * M - M * H) i j) + c (M i j) * (v ((N * H - y • N + H * N) j i) - c (((x + y) • N - H * N - N * H) j i)))

theorem map_shifted (π : R →+* A) (v c : C → R) (ξ η) (H M N : Matrix ι ι C) : π (shifted v c ξ η H M N) = shifted (π ∘ v) (π ∘ c) (π ξ) (π η) H M N := by simp [shifted]

theorem shifted_map [DecidableEq ι] (φ : C →+* C') (v c : C' → R) (ξ η a b) (M N : Matrix ι ι C) :
    shifted v c ξ η (single a b 1) (M.map φ) (N.map φ) = shifted (v ∘ φ) (c ∘ φ) ξ η (single a b 1) M N := by
  rw [← map_one φ, ← map_single]; generalize single a b (1 : C) = H; simp [shifted, trace, mul_apply]

variable [Algebra ℂ C] [Algebra ℂ A] [Algebra ℂ R]

namespace Model

theorem coeff_first (m : Model R V ι) (f f' : ι → R) {n : R} (nil : n * n = 0) {D S T : R⟦X⟧} (one : D.constantCoeff = 1) (le : Fintype.card ι ≤ j + 1)
    (h : ∀ n j, n * n = 0 → (1 + n * m.series.inner (PowerSeries.C ∘ f) (PowerSeries.C ∘ f')) * j = 1 →
      D + n * S = (1 + n * T) * j * m.series.gram (PowerSeries.C ∘ f) (PowerSeries.C ∘ f') (n * j)) : n * coeff j (X * D⁻¹ʳ * T - X * D⁻¹ʳ ^ 2 * S) = 0 := by
  have zero : PowerSeries.C n * .C n = 0 := by rw [← map_mul, nil, map_zero]
  have unit := isUnit_series (F := D + X * .C n * S) (by simpa)
  have first := m.coeff_eq_zero f f' n unit le fun j => h _ j (by linear_combination X ^ 2 * zero)
  have second := m.coeff_eq_zero f f' 0 (isUnit_series one) (E := 1) le fun j e => by simpa using h _ j (by simp) e
  have inv := Ring.mul_inverse_cancel _ (isUnit_series one); have inv' := Ring.mul_inverse_cancel _ unit
  rw [← PowerSeries.coeff_C_mul, ← sub_eq_zero.2 (first.trans second.symm), ← map_sub]
  refine congrArg _ ?_
  generalize D⁻¹ʳ = x at inv; generalize (D + X * .C n * S)⁻¹ʳ = y at inv'; generalize (X : R⟦X⟧) = s, PowerSeries.C n = e at zero inv'
  clear * - inv inv' zero; grobner

variable [DecidableEq ι] (m : Model R V ι) {ξ η n : R} (left : ∑ i, m.B (m.γ i) (m.γ' i) = ξ) (right : ∑ i, m.B (m.β i) (m.β' i) = η) (nil : n * n = 0) (a b : ι)
include left right nil

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem gram_eq {j} (h : (1 + n * m.inner (Pi.single a 1) (Pi.single b 1)) * j = 1) : letI M := m.ray m.α m.a m.γ m.γ' ξ; letI N := (m.ray m.p m.q m.β m.β' η)ᵀ
    (1 + ξ) * (1 - η) - mixed Jet.D M N + n * shifted Jet.v Jet.D ξ η (single a b 1) M N = (1 + n * (1 : Matrix ι ι R) a b) * j * m.gram (Pi.single a 1) (Pi.single b 1) (n * j) := by
  have : IsAddTorsionFree R := .of_isTorsionFree ℂ R
  obtain rfl : j = 1 - n * m.inner (Pi.single a 1) (Pi.single b 1) := by clear * - h nil; grobner
  have mul a b (α q : ι → R) γ γ' c : single a b 1 * m.ray α q γ γ' c = m.ray α (Pi.single a (q b)) γ (Pi.single a (γ' b)) c := by
    ext1 i k; obtain rfl | e := eq_or_ne i a
    · simp [Pairing.ray]
    · ext <;> simp [Pairing.ray, e]
  have form (H M N : Matrix ι ι m.Jet) : letI τ : m.Jet := ⟨0, 0, 1⟩; letI x := (H * M).trace; letI y := (Hᵀ * N).trace
      shifted Jet.v Jet.D ξ η H M Nᵀ = (1 - η) * (x.v - x.D) + (1 + ξ) * (y.v + y.D) + (mixed Jet.D ((τ * x) • M) ((1 : m.Jet) • Nᵀ) - mixed Jet.D (τ • (H * M)) ((1 : m.Jet) • Nᵀ) +
        mixed Jet.D ((1 : m.Jet) • M) ((τ + 1) • (Hᵀ * N)ᵀ) - mixed Jet.D ((1 : m.Jet) • M) ((τ * y + x + y) • Nᵀ) + mixed Jet.D ((1 : m.Jet) • M) ((τ + 1) • (N * Hᵀ)ᵀ) -
        mixed Jet.D (τ • (M * H)) ((1 : m.Jet) • Nᵀ)) := by
    simp only [shifted, mixed, ← sum_sub_distrib, ← sum_add_distrib, ← trace_transpose (Hᵀ * N), transpose_mul, transpose_transpose]
    congr! 3; simp; ring
  have mul' a b (α q : ι → R) γ γ' c : m.ray α q γ γ' c * single b a 1 = m.ray (Pi.single a (α b)) q (Pi.single a (γ b)) γ' c := by
    ext1 i k; obtain rfl | e := eq_or_ne k a
    · simp [Pairing.ray]
    · ext <;> simp [Pairing.ray, e]
  have sum {W : Type} [AddCommGroup W] (F : ι → V → W) (z : ∀ i, F i 0 = 0) k x : ∑ i, F i (Pi.single (M := fun _ => V) k x i) = F k x := by simp [Pi.apply_single F z]
  have d₁ k (r : R) (γ : ι → V) : dot (Pi.single k r) γ = r • γ k := by simp [dot, Pi.single_apply]
  have d₂ (w : ι → R) k (x : V) : dot w (Pi.single k x) = w k • x := sum (w · • ·) (by simp) k x
  have plain := m.mixed_ray m.α m.a m.p m.q m.γ m.γ' m.β m.β' ξ η 1 1
  rw [one_smul, one_smul] at plain
  simp only [form, plain, transpose_single, mul, mul', Pairing.mixed_ray, Pairing.trace_ray, gram, inner, d₁, d₂, dotProduct_single, single_dotProduct, m.half.unit, m.half.dot,
    m.half'.unit, m.half'.dot, left, right, show Pi.single (M := fun _ => R) b 1 a = (1 : Matrix ι ι R) a b by simp [one_apply, Pi.single_apply],
    sum (fun i x => m.B (m.γ i) x) (by simp), sum (fun i x => m.B (m.β i) x) (by simp), sum (fun i x => x ⊗ₜ[R] m.β' i) (by simp), sum (m.γ · ⊗ₜ[R] ·) (by simp),
    sum (m.γ' · ⊗ₜ[R] ·) (by simp), sum (fun i x => x ⊗ₜ[R] m.β i) (by simp)]
  generalize ∑ i, m.γ i ⊗ₜ[R] m.β i = ω, ∑ i, m.γ' i ⊗ₜ[R] m.β' i = ω', m.γ a = l, m.γ' b = l', m.β b = β, m.β' a = β', m.θ = θ, m.θ' = θ', (1 : Matrix ι ι R) a b = t
  clear * - nil this
  sort_forms m.toPairing, θ l β θ' l' β' <;> clear * - nil <;> grobner

omit left right nil [DecidableEq ι] in
theorem series_rays : m.series.ray m.series.α m.series.a m.series.γ m.series.γ' (X * .C ξ) = (m.ray m.α m.a m.γ m.γ' ξ).map m.jet ∧
    m.series.ray m.series.p m.series.q m.series.β m.series.β' (X * .C η) = (m.ray m.p m.q m.β m.β' η).map m.jet := by rw [map_ray, map_ray]; exact ⟨rfl, rfl⟩

omit left right nil [DecidableEq ι] in
theorem mixed_jet (M N : Matrix ι ι m.Jet) : mixed Jet.D (M.map m.jet) (N.map m.jet) = X ^ 2 * .C (mixed Jet.D M N) := by simp [mixed, mul_mul_mul_comm X _ X, mul_sum, sq]

omit left right nil in
theorem shifted_jet (ξ η) (M N : Matrix ι ι m.Jet) :
    shifted Jet.v Jet.D ξ η (single a b 1) (M.map m.jet) (N.map m.jet) = shifted (.C ·.v) (X * .C ·.D) ξ η (single a b (1 : m.Jet)) M N :=
  (shifted_map m.jet.toRingHom Jet.v Jet.D ξ η a b M N).trans (by congr 1)

set_option maxHeartbeats 400000 in
theorem coeff_shifted (le : Fintype.card ι ≤ j + 1) : letI M := m.ray m.α m.a m.γ m.γ' ξ; letI N := (m.ray m.p m.q m.β m.β' η)ᵀ
    letI Θ := (lin ξ * lin (-η) - X ^ 2 * .C (mixed Jet.D M N))⁻¹ʳ
    n * coeff j (X * Θ * .C ((1 : Matrix ι ι R) a b) - X * Θ ^ 2 * shifted (.C ·.v) (X * .C ·.D) (X * .C ξ) (X * .C η) (single a b (1 : m.Jet)) M N) = 0 := by
  have main n j := m.series.gram_eq (ξ := X * .C ξ) (η := X * .C η) (n := n) (j := j) (a := a) (b := b) ((sum_congr rfl fun _ _ => m.series_B ..).trans (by rw [← mul_sum, ← map_sum, left]))
    ((sum_congr rfl fun _ _ => m.series_B ..).trans (by rw [← mul_sum, ← map_sum, right]))
  have rays := m.series_rays (ξ := ξ) (η := η)
  rw [rays.1, rays.2, ← transpose_map, mixed_jet, shifted_jet] at main
  have single a : PowerSeries.C ∘ (Pi.single a 1 : ι → R) = Pi.single a 1 := by ext1; simp [Pi.single_apply]
  refine m.coeff_first (Pi.single a 1) (Pi.single b 1) nil (by simp) le ?_
  rw [single, single, lin, lin, map_neg, mul_neg, ← sub_eq_add_neg, show PowerSeries.C ((1 : Matrix ι ι R) a b) = (1 : Matrix ι ι R⟦X⟧) a b by simp [one_apply]]
  exact main

end Model

variable {G : GreenClassMap C A} {M N H : Matrix ι ι C} {ξ η : A}

def moved (Θ : A⟦X⟧) (ξ η t x y w : A) : A⟦X⟧ := X * Θ * .C t - X * Θ ^ 2 * (lin (-η) * .C x + lin ξ * .C y + X * .C w)

open TrivSqZeroExt in
theorem snd_chern {z ξ η σ ν : DualNumber A} {t} (hz : z.snd = 0 ∧ z.fst * z.fst = 0) (e : ν.fst = z.fst * t)
    (h : z.fst * ξ.snd = 0 ∧ z.fst * η.snd = 0 ∧ z.fst * σ.snd = 0 ∧ z.fst * ν.snd = 0) (j) : (coeff j (lin ν * chern z ξ η σ)).snd =
    -coeff j (moved (lin ξ.fst * lin (-η.fst) - X ^ 2 * .C σ.fst)⁻¹ʳ ξ.fst η.fst (-ν.snd) (-ξ.snd) η.snd σ.snd) := by
  let φ := PowerSeries.map (fstHom ℂ A A : DualNumber A →+* A)
  obtain ⟨δ, val, mul, const, var, log⟩ : ∃ δ : (DualNumber A)⟦X⟧ →+ A⟦X⟧, (∀ F, (coeff j F).snd = coeff j (δ F)) ∧ (∀ F G, δ (F * G) = φ F * δ G + δ F * φ G) ∧
      (∀ x, δ (.C x) = .C x.snd) ∧ δ X = 0 ∧ ∀ x : DualNumber A, z.fst * x.snd = 0 → .C z.fst * δ (logLin x) = 0 :=
    ⟨.mk' (fun F => .mk fun j => (coeff j F).snd) fun _ _ => by ext; simp, by simp, fun _ _ => by ext; simp [φ, PowerSeries.coeff_mul, snd_sum, sum_add_distrib],
      fun _ => by ext (_ | _) <;> simp, by ext (_ | _ | _) <;> simp [PowerSeries.coeff_X], fun x h => by ext; simp [logLin, mul_left_comm z.fst, h]⟩
  have one : δ 1 = 0 := by simpa using const 1
  have inv {F} (h : IsUnit F) : δ F⁻¹ʳ = -(φ F)⁻¹ʳ ^ 2 * δ F := by
    have := mul F F⁻¹ʳ
    rw [Ring.mul_inverse_cancel _ h, one, map_inverse φ h] at this; linear_combination -(φ F)⁻¹ʳ * this - δ F⁻¹ʳ * Ring.mul_inverse_cancel _ (h.map φ)
  have unit : IsUnit (lin ξ * lin (-η) - X * X * .C σ) := isUnit_series (by simp)
  have line x : δ (lin x) = X * .C x.snd := by simp [lin, one, mul, var, const, φ]
  rw [val, ← map_neg]; congr 1
  have x := log ξ h.1; have y := log (-η) (by simp [h])
  have zero {x} (h : z.fst * x = 0) : PowerSeries.C z.fst * .C x = 0 := by rw [← map_mul, h, map_zero]
  replace h := h.imp zero (And.imp zero (And.imp zero zero))
  simp [chern, harmonic, moved, sq, mul, inv, unit, map_inverse, line, one, var, const, hz, e, φ, show lin (z.fst * t) = 1 + X * (.C z.fst * .C t) by simp [lin]]
  clear * - x y h; grobner

variable (G M N ξ η) in
def GreenClassMap.moved (H : Matrix ι ι C) : A⟦X⟧ := Height.moved (lin ξ * lin (-η) - X ^ 2 * .C (mixed G.a M N))⁻¹ʳ ξ η (G.a H.trace) (G.a (H * M).trace) (G.a (N * H).trace)
  (mixed G.a ((H * M).trace • M - H * M) N + mixed G.a M (N * H - (N * H).trace • N))

namespace GreenClassMap.IsFlag
variable (h : G.IsFlag M N ξ η)
include h

set_option maxHeartbeats 800000 in
theorem coeff_single [DecidableEq ι] (le : Fintype.card ι ≤ j + 1) (a b) : coeff j (G.moved M N ξ η (single a b 1)) = 0 := by
  let Θ := (lin ξ * lin (-η) - X ^ 2 * .C (mixed G.a M N))⁻¹ʳ
  obtain ⟨κ, eκ⟩ : ∃ κ, κ = PowerSeries.map (algebraMap A (A ⊗[ℂ] C)) := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v : C → (A ⊗[ℂ] C)⟦X⟧, ∀ f, v f = .C (1 ⊗ₜ f) := ⟨_, fun _ => rfl⟩
  have null : coeff j (κ (X * Θ) * v (single a b 1).trace - κ (X * Θ ^ 2) * shifted v (fun f => κ (X * .C (G.a f))) (κ (X * .C ξ)) (κ (X * .C η)) (single a b 1) M N) ∈ G.null :=
    mem_of_local fun R _ _ _ π kills e nil => by
    obtain ⟨U, _, _, B, J, jet⟩ := G.exists_isJet π kills
    have trace {M : Matrix ι ι C} (h : M.trace = 1) : ∑ i, J (M i i) = 1 := by simpa [Matrix.trace] using congr(J $h)
    have mul {M N : Matrix ι ι C} (h : M * N = 0) : M.map J * N.map J = 0 := (Matrix.map_mul (f := (J : C →+* Jet B))).symm.trans (by simp [h])
    obtain ⟨_, _, _, _, α, _, p, q, ρ, σ, x, y, fρ, fσ, eA, eB, zero⟩ := jet.exists_rays h.left h.right h.agree (.inl ⟨1, (trace h.trace.1).symm⟩) (.inl ⟨1, (trace h.trace.2).symm⟩)
    obtain ⟨V, _, _, m, S, left, right, -⟩ := jet.toIsBracket.exists_model x y (zero (mul h.mul.1) (mul h.mul.2)) ρ σ 1 (fun _ => false)
      (by simpa [eA] using trace h.trace.1) (by simpa [eB] using trace h.trace.2)
    simp only [Bool.cond_false, mul_one, ← eA, ← eB] at left right
    replace left i j := left i j _ trivial fρ; replace right i j := right i j _ trivial fσ
    have main := m.coeff_shifted (j := j) (ξ := π (algebraMap A _ ξ)) (η := π (algebraMap A _ η))
      (by simpa [← (S.same_jet (left _ _)).2, Pairing.ray, ← mul_sum, show ∑ i, m.a i * m.α i = 1 from m.half'.unit.1, sub_eq_zero] using congr(($(trace h.trace.1)).D))
      (by simpa [← (S.same_jet (right _ _)).2, Pairing.ray, ← mul_sum, show ∑ i, m.q i * m.p i = 1 from m.half'.unit.2.1, sub_eq_zero] using congr(($(trace h.trace.2)).D)) nil a b le
    generalize m.ray m.α _ _ _ _ = M' at left main; generalize m.ray m.p _ _ _ _ = N' at right main
    have same (ξ η : R⟦X⟧) : shifted (.C ·.v) (X * .C ·.D) ξ η (single a b (1 : m.Jet)) M' N'ᵀ = shifted (fun f => .C (J f).v) (fun f => X * .C (J f).D) ξ η (single a b 1) M N := by
      have x := shifted_map ((RingHom.fst ..).comp S.jets.val.toRingHom) (.C ·.v) (X * .C ·.D) ξ η a b (of fun i j => ⟨_, left i j⟩) (of fun i j => ⟨_, right j i⟩)
      have y := shifted_map ((RingHom.snd ..).comp S.jets.val.toRingHom) (.C ·.v) (X * .C ·.D) ξ η a b (of fun i j => ⟨_, left i j⟩) (of fun i j => ⟨_, right j i⟩)
      refine y.trans (.trans ?_ (x.symm.trans (shifted_map J.toRingHom _ _ ξ η a b M N)))
      congr 1 <;> ext1 f
      exacts [congrArg _ f.2.1, congrArg (X * PowerSeries.C ·) f.2.2.1]
    simp only [same, mixed, transpose_apply, S.same_jet (left _ _), S.same_jet (right _ _)] at main
    refine .trans (congrArg (e * ·) ((PowerSeries.coeff_map π.toRingHom ..).symm.trans (congrArg _ ?_))) main
    have : (κ Θ).map π.toRingHom = (lin (π (algebraMap A _ ξ)) * lin (-π (algebraMap A _ η)) - X ^ 2 * .C (∑ i, ∑ j, (J (M i j)).D * (J (N j i)).D))⁻¹ʳ :=
      by rw [← RingHom.comp_apply, map_inverse _ (isUnit_series (by simp))]; simp [eκ, mixed, ← jet.D, -Algebra.TensorProduct.algebraMap_apply]
    simp only [map_sub, map_mul, map_pow, this, map_shifted]
    have t : (J (single a b (1 : C)).trace).v = (1 : Matrix ι ι R) a b := by
      obtain rfl | e := eq_or_ne a b
      · rw [trace_single_eq_same]; simp
      · rw [trace_single_eq_of_ne _ _ _ e]; simp [e]
    simp [eκ, ev, Function.comp_def, jet.tmul, jet.D, t, -Algebra.TensorProduct.algebraMap_apply]
  obtain ⟨E, eE, lin, val⟩ : ∃ E : (A ⊗[ℂ] C)⟦X⟧ →+ A⟦X⟧, (∀ F, coeff j (E F) = G.eval (1 * coeff j F)) ∧ (∀ F Z, E (κ F * Z) = F * E Z) ∧ ∀ f, E (v f) = .C (G.a f) :=
    ⟨.mk' (fun F => .mk fun j => G.eval (coeff j F)) fun _ _ => by ext; simp, by simp,
      fun _ _ => by ext; simp [eκ, PowerSeries.coeff_mul, ← Algebra.smul_def, -Algebra.TensorProduct.algebraMap_apply], fun _ => by ext (_ | _) <;> simp [ev, GreenClassMap.eval]⟩
  have closed f : E (κ (X * .C (G.a f))) = 0 := by
    rw [← mul_one (κ _), lin, show 1 = v 1 from (map_one _).symm.trans (ev 1).symm, val, mul_assoc, ← map_mul, mul_comm (G.a f), G.one]; simp
  refine .trans (congrArg _ ?_) ((eE _).trans (null 1))
  simp only [shifted, sub_mul (1 : (A ⊗[ℂ] C)⟦X⟧), add_mul (1 : (A ⊗[ℂ] C)⟦X⟧), one_mul, map_sub E, map_add E, map_sum E, lin, val, closed, sub_zero, add_zero, mul_assoc X, ← mul_add X,
    ← mul_sum, sum_add_distrib, mul_comm (PowerSeries.C (G.a (N _ _)))]
  have stokes (P Q : Matrix ι ι C) : mixed G.a P N + mixed G.a M Q = mixed G.a (P - M * single a b 1) N + mixed G.a M (Q + single a b 1 * N) := by
    simp [mixed, sub_mul, mul_add, sum_add_distrib, mul_apply, single_apply, ite_and, apply_ite G.a]
  rw [GreenClassMap.moved, stokes]
  simp only [Θ, Height.moved, mixed, Height.lin, map_add PowerSeries.C, map_sum PowerSeries.C, map_mul PowerSeries.C, map_neg]; ring

theorem coeff_moved (const : ∀ i j, ∃ c, ∀ f, G.a (H i j * f) = c * G.a f) (le : Fintype.card ι ≤ j + 1) : coeff j (G.moved M N ξ η H) = 0 := by
  classical
  let F : Matrix ι ι C →+ A⟦X⟧ := .mk' (G.moved M N ξ η) fun _ _ => by simp [GreenClassMap.moved, Height.moved, mixed, add_mul, mul_add, sub_mul, mul_sub, sum_add_distrib]; ring
  choose c e using const
  have smul a b (K : Matrix ι ι C) : F (H a b • K) = .C (c a b) * G.moved M N ξ η K := by
    have (x y : Matrix ι ι C) : mixed G.a (H a b • x) y = c a b * mixed G.a x y ∧ mixed G.a x (H a b • y) = c a b * mixed G.a x y := by simp [mixed, e, mul_sum, mul_assoc, mul_left_comm]
    simp only [F, AddMonoidHom.mk'_apply, GreenClassMap.moved, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_smul, ← smul_sub, this, e, Height.moved, map_add, map_mul]; ring
  change coeff j (F H) = 0
  rw [matrix_eq_sum_single H]
  simp only [map_sum]
  exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by rw [← mul_one (H a b), ← smul_eq_mul, ← smul_single, smul, PowerSeries.coeff_C_mul, h.coeff_single le, mul_zero]

set_option maxHeartbeats 800000 in
theorem tangent_eq_zero (const : ∀ i j, ∃ c, ∀ f, G.a (H i j * f) = c * G.a f) (t : A) (le : Fintype.card ι ≤ j + 1) :
    tangent (Sum.elim ![G.a 1, ξ, η, G.a 1 * t] fun v => G.a (cond v.1 N M v.2.1 v.2.2))
      (Sum.elim ![0, -G.a (H * M).trace, G.a (N * H).trace, -G.a H.trace] fun v => G.a (cond v.1 (N * H - (N * H).trace • N) ((H * M).trace • M - H * M) v.2.1 v.2.2))
      (chernPoly ι j) = 0 := by
  rw [tangent, aeval_chern]
  refine (snd_chern (t := t) ?_ ?_ ?_ j).trans (.trans ?_ (neg_eq_zero.2 (h.coeff_moved const le)))
  · simp [G.one]
  · simp
  · simp [G.one, TrivSqZeroExt.snd_sum, mul_sum, mul_add, ← mul_assoc, -Matrix.sub_apply]
  simp [GreenClassMap.moved, mixed, TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_sum, sum_add_distrib, add_comm]

end GreenClassMap.IsFlag
end FormsAsCovers.Summit.Height
