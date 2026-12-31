import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.Chow.Part03
section
open Filter Topology Set MvPolynomial
namespace ArtinSoluble.ThetaChow
open UnitarySimilitudeShimura.ExtensionOfPoints

theorem eval_smul_hom {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {j : ℕ} (hP : P.IsHomogeneous j)
    (t : ℂ) (x : σ → ℂ) : eval (fun i => t * x i) P = t ^ j * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = j := by
    rw [← hP (mem_support_iff.1 hd), ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; rfl
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem eval_zero_of_cone {σ V : Type} [Fintype σ] (θ : σ → V → ℂ) (x : σ → ℂ)
    (hx : ∀ j (P : MvPolynomial σ ℂ), P.IsHomogeneous j → (∀ v, eval (fun i => θ i v) P = 0) → eval x P = 0)
    (P : MvPolynomial σ ℂ) (hP : ∀ t v, eval (fun i => t * θ i v) P = 0) : eval x P = 0 := by
  rw [← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun j hj => hx j _ (homogeneousComponent_isHomogeneous j P) fun v => ?_
  have : ∑ j ∈ Finset.range (P.totalDegree + 1),
      Polynomial.monomial j (eval (fun i => θ i v) (homogeneousComponent j P)) = 0 := by
    refine Polynomial.funext fun t => ?_
    rw [Polynomial.eval_zero, ← hP t v]
    conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_monomial, eval_smul_hom (homogeneousComponent_isHomogeneous j P), mul_comm]
  have := congrArg (Polynomial.coeff · j) this
  simpa [Polynomial.coeff_monomial, Finset.mem_range.1 hj, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)] using this

variable {g k : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) → (Fin g → ℂ) →L[ℂ] ℂ}
  {m : ℕ} {s : Fin k → (Fin g → ℂ) → ℂ}

theorem Sys.onto (h : Sys Λ E m s) {c n}
    {τ : (Fin k → ℂ) → Fin n → ℂ × (Fin g → ℂ)} (hf : Fib (rel Λ s) (AffineConeMap s) c τ) {y₀}
    (h0 : eval (AffineConeMap s y₀) c ≠ 0) {M : ℕ} (θ : Fin M → (Fin g → ℂ) → ℂ)
    (hθ : Submodule.span ℂ (range θ) = Th Λ E m) (x : Fin M → ℂ)
    (hx : ∀ j (P : MvPolynomial (Fin M) ℂ), P.IsHomogeneous j → (∀ v, eval (fun i => θ i v) P = 0) →
      eval x P = 0) : ∃ (v : Fin g → ℂ) (c : ℂ), ∀ i, x i = c * θ i v := by
  classical
  have hA : ∀ i, ∃ A : Fin M → ℂ, ∑ l, A l • θ l = s i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hθ ▸ h.th i)
  choose A hA using hA
  let L : (Fin M → ℂ) → Fin k → ℂ := fun z i => ∑ l, A i l * z l
  have hL : ∀ y, L (AffineConeMap θ y) = AffineConeMap s y := fun y => by
    ext i
    simp only [L, AffineConeMap, ← hA i, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let Z := {z | ∃ y, AffineConeMap s y = L x ∧ AffineConeMap θ y = z}
  have key : ∀ ℓ : Fin M → ℂ, ∃ q : Polynomial ℂ, q ≠ 0 ∧ q.eval (∑ l, ℓ l * x l) = 0 ∧
      (∀ z ∈ Z, q.eval (∑ l, ℓ l * z l) = 0) ∧ ∀ t, q.eval t = 0 → ∃ z ∈ Z, ∑ l, ℓ l * z l = t := by
    intro ℓ
    have hF : ∑ l, ℓ l • θ l ∈ Th Λ E (1 * m) := by
      rw [one_mul, ← hθ]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have gF := h.good hF
    have hFy : (fun y : ℂ × (Fin g → ℂ) => (∑ l, ℓ l • θ l) y.2 * y.1 ^ 1) =
        fun y => ∑ l, ℓ l * AffineConeMap θ y l := by
      ext y
      simp only [AffineConeMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hFy] at gF
    obtain ⟨Q, hQ⟩ := hf.norm gF
    have hr := hf.root h.diff.continuous (fun _ _ hr => hr.2) h.prop gF Q hQ (L x)
    have hz : ∀ y, (Q.map (eval (AffineConeMap s y))).eval (∑ l, ℓ l * AffineConeMap θ y l) = 0 :=
      ident ((diff_eval c).comp h.diff) (diff_ev h.diff gF.diff Q) h0 fun y hy => by
        obtain ⟨i, hi⟩ := (hf.reps _ hy).surj y rfl
        rw [hQ _ hy]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.2 (gF.inv _ _ hi))
    refine ⟨Q.map (eval (L x)), fun hq => ?_, ?_, ?_, fun t ht => ?_⟩
    · obtain ⟨C, D, h1, h2⟩ := gF.pg
      obtain ⟨y, hy, hy'⟩ := hr ((C * (1 + ‖L x‖) ^ D + 1 : ℝ) : ℂ) (by simp [hq])
      have := h2 y
      simp only [hy, hy', Complex.norm_real, Real.norm_eq_abs] at this
      linarith [le_abs_self (C * (1 + ‖L x‖) ^ D + 1)]
    · let ψ : MvPolynomial (Fin k) ℂ →+* MvPolynomial (Fin M) ℂ :=
        eval₂Hom C fun i => ∑ l, C (A i l) * X l
      have hP : ∀ z, eval z (Q.eval₂ ψ (∑ l, C (ℓ l) * X l)) = (Q.map (eval (L z))).eval (∑ l, ℓ l * z l) := by
        intro z
        rw [Polynomial.hom_eval₂, Polynomial.eval_map]
        congr 1
        · ext <;> simp [ψ, L]
        · simp
      rw [← hP]
      refine eval_zero_of_cone θ x hx _ fun t v => ?_
      have := hz (t, v)
      rw [← hL, ← hP] at this
      exact this
    · rintro _ ⟨y, hy, rfl⟩
      rw [← hy]; exact hz y
    · obtain ⟨y, hy, hy'⟩ := hr t ht
      exact ⟨_, ⟨y, hy, rfl⟩, hy'⟩
  have hZ : Z.Finite := by
    choose q q0 _ q2 _ using key
    refine (Set.Finite.pi' fun l => (q (Pi.single l 1)).rootSet_finite ℂ).subset fun z hz l => ?_
    have := q2 (Pi.single l 1) z hz
    rw [Polynomial.mem_rootSet_of_ne (q0 _)]
    simpa [Pi.single_apply] using this
  have hxZ : x ∈ Z := by
    by_contra hxZ
    have := hZ.to_subtype
    obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun z : Z => x - z)
      fun z hz => hxZ (sub_eq_zero.1 hz ▸ z.2)
    obtain ⟨q, -, q1, -, q3⟩ := key fun l => f (Pi.single l 1)
    obtain ⟨z, hz, hz'⟩ := q3 _ q1
    have hf' : ∀ w, f w = ∑ l, f (Pi.single l 1) * w l := fun w => by
      rw [LinearMap.pi_apply_eq_sum_univ]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_eq_mul, mul_comm]
      congr 2
      ext j; simp [Pi.single_apply, eq_comm]
    exact hf ⟨z, hz⟩ (by rw [map_sub, hf' x, hf' z, hz', sub_self])
  obtain ⟨y, -, hy⟩ := hxZ
  exact ⟨y.2, y.1, fun i => (congrFun hy i).symm⟩
end ArtinSoluble.ThetaChow
end

section
open Filter Topology Set MvPolynomial
namespace ArtinSoluble.ThetaChow
open UnitarySimilitudeShimura.ExtensionOfPoints
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) → (Fin g → ℂ) →L[ℂ] ℂ}

theorem exists_sys (hΛ : IsLat Λ) (hS : Sieg Λ E) {w : ℕ} (hb : ∀ v, ∃ θ ∈ Th Λ E w, θ v ≠ 0)
    (hd : ∀ u : (Fin g → ℂ) →L[ℂ] ℂ, ∃ θ, IsTheta Λ E w θ ∧ θ 0 = 0 ∧ fderiv ℂ θ 0 = u) :
    ∃ (M : ℕ) (θ : Fin (M + 1) → (Fin g → ℂ) → ℂ), Submodule.span ℂ (range θ) = Th Λ E w ∧
      Sys Λ E w θ ∧ ∃ (s : Fin (g + 1) → (Fin g → ℂ) → ℂ) (c : MvPolynomial (Fin (g + 1)) ℂ) (n : ℕ)
      (τ : (Fin (g + 1) → ℂ) → Fin n → ℂ × (Fin g → ℂ)), Sys Λ E w s ∧
      Fib (rel Λ s) (AffineConeMap s) c τ ∧ ∃ y, eval (AffineConeMap s y) c ≠ 0 ∧ y.1 ≠ 0 := by
  obtain ⟨C, hC⟩ := id hS
  obtain ⟨M, θ, hθ⟩ := Th.finite (hC w)
  have h : Sys Λ E w θ := ⟨hΛ, fun i => hθ ▸ Submodule.subset_span ⟨i, rfl⟩, fun v => by
    by_contra! hh
    obtain ⟨f, hf, hv⟩ := hb v
    rw [← hθ] at hf
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hf
    exact hv (by simp [hh])⟩
  have hi : Function.Injective (fderiv ℂ (AffineConeMap θ) (1, 0)) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have key : ∀ f ∈ Th Λ E w, z.1 * f 0 + fderiv ℂ f 0 z.2 = 0 := by
      intro f hf
      rw [← hθ] at hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨i, rfl⟩ := hf
        simpa [h.fd] using congrFun hz i
      | zero => simp
      | add f f' hf hf' h1 h2 =>
        rw [hθ] at hf hf'
        rw [fderiv_add (hf.1 0) (hf'.1 0)]
        simp only [Pi.add_apply, add_apply]
        linear_combination h1 + h2
      | smul a f hf h1 =>
        rw [hθ] at hf
        rw [fderiv_const_smul (hf.1 0)]
        simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
        linear_combination a * h1
    have h2 : z.2 = 0 := funext fun j => by
      obtain ⟨f, hf, h1, h2⟩ := hd (ContinuousLinearMap.proj j)
      simpa [h1, h2] using key f hf
    obtain ⟨f, hf, h1⟩ := hb 0
    exact Prod.ext (by simpa [h1, h2] using key f hf) h2
  obtain ⟨s, hs, hi'⟩ := Sys.proj _ θ h hi
  obtain ⟨c, n, τ, h1, h2⟩ := hs.fib hS hi'
  exact ⟨M, θ, hθ, h, s, c, n, τ, hs, h1, h2⟩

theorem Th.mul_le (m n : ℕ) : Th Λ E m * Th Λ E n ≤ Th Λ E (m + n) :=
  Submodule.mul_le.2 fun _ hf _ hh => Th.mul hf hh

theorem gen_add {m d : ℕ} (h : ∀ e ≥ d, Th Λ E ((e + 1) * m) ≤ Th Λ E m * Th Λ E (e * m)) (e : ℕ)
    (he : d ≤ e) (l : ℕ) : Th Λ E ((e + l) * m) ≤ Th Λ E (l * m) * Th Λ E (e * m) := by
  induction l with
  | zero => intro f hf; simpa using Submodule.mul_mem_mul (Th.one (Λ := Λ) (E := E)) hf
  | succ l ih =>
    refine (h (e + l) (by omega)).trans ((mul_le_mul' le_rfl ih).trans ?_)
    rw [← mul_assoc, show (l + 1) * m = m + l * m by ring]
    exact mul_le_mul' (Th.mul_le _ _) le_rfl

theorem gen_hom (hΛ : IsLat Λ) {w M : ℕ} (θ : Fin M → (Fin g → ℂ) → ℂ)
    (hθ : Submodule.span ℂ (range θ) = Th Λ E w)
    (h : ∀ i, Th Λ E ((i + 1 + 1) * w) ≤ Th Λ E w * Th Λ E ((i + 1) * w)) (j : ℕ) :
    Th Λ E (j * w) ≤ (homogeneousSubmodule (Fin M) ℂ j).map (aeval θ).toLinearMap := by
  have h1 : Th Λ E w ≤ (homogeneousSubmodule (Fin M) ℂ 1).map (aeval θ).toLinearMap := by
    rw [← hθ, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, isHomogeneous_X ℂ i, by simp⟩
  rcases j with _ | j
  · intro f hf
    rw [zero_mul] at hf
    exact ⟨C (f 0), isHomogeneous_C _ _, funext fun v => by simp [Th.const hΛ hf v]⟩
  induction j with
  | zero => simpa using h1
  | succ j ih =>
    refine (h j).trans ((mul_le_mul' h1 ih).trans ?_)
    rw [← Submodule.map_mul, add_comm (j + 1) 1]
    exact Submodule.map_mono (homogeneousSubmodule_mul _ _)

theorem aeval_apply' {V σ : Type} (θ : σ → V → ℂ) (P : MvPolynomial σ ℂ) (v : V) :
    aeval θ P v = eval (fun i => θ i v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem main (hΛ : IsLat Λ) (hS : Sieg Λ E) (hsep : Sep Λ E) (hb : ∀ w, 0 < w → ∀ v, ∃ θ ∈ Th Λ E w, θ v ≠ 0)
    (ht : ∀ w, 0 < w → ∀ u : (Fin g → ℂ) →L[ℂ] ℂ, ∃ θ, IsTheta Λ E w θ ∧ θ 0 = 0 ∧ fderiv ℂ θ 0 = u) :
    ∃ (m M : ℕ) (θ : Fin M → (Fin g → ℂ) → ℂ), m ≠ 0 ∧ (∀ i, θ i ∈ Th Λ E m) ∧
      (∀ j, ∀ f ∈ Th Λ E (j * m), ∃ P : MvPolynomial (Fin M) ℂ, P.IsHomogeneous j ∧ ∀ v, f v = eval (fun i => θ i v) P) ∧
      ∀ x : Fin M → ℂ, (∀ j (P : MvPolynomial (Fin M) ℂ), P.IsHomogeneous j → (∀ v, eval (fun i => θ i v) P = 0) →
        eval x P = 0) → ∃ (v : Fin g → ℂ) (c : ℂ), ∀ i, x i = c * θ i v := by
  have sys := fun q (hq : 0 < q) => exists_sys hΛ hS (hb q hq) (ht q hq)
  obtain ⟨d, hd⟩ : ∃ d, ∀ e ≥ d, Th Λ E ((e + 1) * 1) ≤ Th Λ E 1 * Th Λ E (e * 1) := by
    obtain ⟨-, -, -, -, s, c, n, τ, hs, hf, y, h1, h2⟩ := sys 1 one_pos
    obtain ⟨δ, b, h3, h4⟩ := hs.delta one_pos hsep hf h1 h2
    exact hs.gen h3 h4
  obtain ⟨M, θ, hθ, h, s, c, n, τ, hs, hf, y, h1, -⟩ := sys (d + 1) d.succ_pos
  refine ⟨d + 1, _, θ, by simp, h.th, fun j f hf => ?_, fun x hx => hs.onto hf h1 θ hθ x hx⟩
  obtain ⟨P, hP, rfl⟩ := gen_hom hΛ θ hθ (fun i => by
    have := gen_add hd ((i + 1) * (d + 1)) (by nlinarith) (d + 1)
    rwa [mul_one, mul_one, mul_one, ← add_one_mul] at this) j hf
  exact ⟨P, hP, aeval_apply' θ P⟩
end ArtinSoluble.ThetaChow
end
