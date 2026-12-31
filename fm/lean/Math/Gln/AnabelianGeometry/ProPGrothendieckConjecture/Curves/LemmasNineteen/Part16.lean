import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ConjugateValuations

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open PowerSeries IntermediateField
theorem p5_hom {k A I : Type} [CommRing k] [CommRing A] [Algebra k A] {P : MvPolynomial I k} {e : ℕ} (h : P.IsHomogeneous e) (t : A) (m : I → A) :
    MvPolynomial.aeval (fun i => t * m i) P = t ^ e * MvPolynomial.aeval m P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d o => ?_
  have := h (MvPolynomial.mem_support_iff.1 o)
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem p5_th {k : Type} [Field k] (σ : k →+* k) {T T' : k⟦X⟧} (h : constantCoeff T = 0) (h' : constantCoeff T' = 0) (o : coeff 1 T ≠ 0) :
    ∃ (θ : k⟦X⟧ →+* k⟦X⟧) (t : k⟦X⟧), (∀ a, θ (C a) = C (σ a)) ∧ X ∣ θ X ∧ θ T = T' ∧ ∀ f, derivative (R := k) (θ f) = θ (derivative (R := k) f) * t := by
  have u : IsUnit (coeff 1 (map σ T)) := by simpa using o
  have a := HasSubst.substInvOfIsUnit _ u
  have b := HasSubst.of_constantCoeff_zero' h'
  obtain ⟨τ, e⟩ : ∃ τ : k⟦X⟧, τ = subst T' (substInvOfIsUnit _ u) := ⟨_, rfl⟩
  have c : constantCoeff τ = 0 := e ▸ constantCoeff_subst_eq_zero h' _ (constantCoeff_substInvOfIsUnit _ u)
  have d := HasSubst.of_constantCoeff_zero' c
  obtain ⟨θ, g⟩ : ∃ θ : k⟦X⟧ →+* k⟦X⟧, ∀ f, θ f = subst τ (map σ f) := ⟨(substAlgHom d).toRingHom.comp (map σ), fun f => congrFun (coe_substAlgHom d) _⟩
  refine ⟨θ, derivative (R := k) τ, fun a => by rw [g, map_C, subst_C]; rfl, by rw [g, map_X, subst_X d, X_dvd_iff, c], ?_, fun f => ?_⟩
  · rw [g, e, ← subst_comp_subst_apply a b, subst_substInvOfIsUnit_right _ (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h, map_zero]), subst_X b]
  · rw [g, g, derivative_subst d]
    congr 2
    ext n
    simp [coeff_derivative]
section
variable {R G Q : Type} [CommRing R] [Fintype Q] {z : R} {N : ℕ}
theorem p5_rel {χ Y : G → R} {b w : R} (u : IsUnit b) (h : ∀ γ, z ^ N ∣ b * (1 - χ γ) - w * Y γ) (γ δ : G) : z ^ N ∣ (1 - χ γ) * Y δ - (1 - χ δ) * Y γ := by
  rw [← u.dvd_mul_left]
  convert dvd_sub ((h γ).mul_right (Y δ)) ((h δ).mul_right (Y γ)) using 1
  ring
theorem pow_dvd_character_sub_of_isUnit_sum {χ ψ : G → R} {r : Q → G} {a : G → Q → R} {δ : G} (e : χ δ = ψ δ) (o : ∀ γ, z ∣ 1 - ψ γ) (h : ∀ γ, z ^ N ∣ (1 - χ γ) * ∑ q, a δ q * χ (r q) - (1 - χ δ) * ∑ q, a γ q * χ (r q))
    (h' : ∀ γ, z ^ N ∣ (1 - ψ γ) * ∑ q, a δ q * ψ (r q) - (1 - ψ δ) * ∑ q, a γ q * ψ (r q)) (u : IsUnit (∑ q, a δ q * χ (r q))) : ∀ γ, z ^ N ∣ χ γ - ψ γ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have d := pow_dvd_pow z N.le_succ
    have i := ih (fun γ => d.trans (h γ)) fun γ => d.trans (h' γ)
    have y : ∀ γ, z ^ N ∣ ∑ q, a γ q * χ (r q) - ∑ q, a γ q * ψ (r q) := fun γ => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun q _ => by rw [← mul_sub]; exact (i _).mul_left _
    intro γ
    have y1 := mul_dvd_mul (y δ) (o γ)
    have y2 := mul_dvd_mul (y γ) (o δ)
    rw [← pow_succ] at y1 y2
    rw [← u.dvd_mul_right]
    convert dvd_sub (dvd_sub y1 y2) (dvd_sub (h γ) (h' γ)) using 1
    rw [e]
    ring
end
theorem p5_one {k : Type} [Field k] {b u e Y : k⟦X⟧} {N : ℕ} (o : constantCoeff u = 0) (h : X ^ (N + 2) ∣ b * u - X * e * Y) : constantCoeff b * coeff 1 u = constantCoeff e * constantCoeff Y := by
  obtain ⟨u, rfl⟩ := X_dvd_iff.2 o
  have := X_pow_dvd_iff.1 h 1 (by omega)
  rw [mul_left_comm, mul_assoc, ← mul_sub, coeff_succ_X_mul] at this
  simpa [sub_eq_zero] using this
theorem p5_ps {k G Q : Type} [Field k] [Fintype Q] (σ : k →+* k) (c : k) {χ χ' f f' : G → k⟦X⟧} {r : Q → G} {a : G → Q → k} {N : ℕ} (b e b' e' : k⟦X⟧ˣ) (o : ∀ γ, constantCoeff (χ γ) = 1)
    (o' : ∀ γ, constantCoeff (χ' γ) = 1) (d : ∀ γ, derivative (R := k) (χ γ) = -(χ γ * f γ)) (d' : ∀ γ, derivative (R := k) (χ' γ) = -(χ' γ * f' γ))
    (h : ∀ γ, X ^ (N + 2) ∣ b.1 * (1 - χ γ) - X * e.1 * ∑ q, a γ q • χ (r q)) (h' : ∀ γ, X ^ (N + 2) ∣ b'.1 * (1 - χ' γ) - X * e'.1 * ∑ q, (c * σ (a γ q)) • χ' (r q))
    {δ : G} (n : constantCoeff (f' δ) ≠ 0) : ∃ (θ : k⟦X⟧ →+* k⟦X⟧) (t : k⟦X⟧), (∀ a, θ (C a) = C (σ a)) ∧ X ∣ θ X ∧ ∀ γ, X ^ (N + 1) ∣ f' γ - t * θ (f γ) := by
  have un : ∀ b : k⟦X⟧ˣ, constantCoeff b.1 ≠ 0 := fun b => (b.isUnit.map constantCoeff).ne_zero
  have c0 : ∀ γ, constantCoeff (1 - χ γ) = 0 := by simp [o]
  have c1 : ∀ γ, constantCoeff (1 - χ' γ) = 0 := by simp [o']
  have a0 := p5_one (c0 δ) (h δ)
  have a1 := p5_one (c1 δ) (h' δ)
  have a2 : coeff 1 (1 - χ' δ) = constantCoeff (f' δ) := by
    have := congrArg (coeff 0) (d' δ)
    rw [coeff_derivative] at this
    simp [o', coeff_one] at this ⊢
    simp [this]
  simp only [map_sum, smul_eq_C_mul, map_mul, constantCoeff_C, o, o', mul_one, a2, ← Finset.mul_sum] at a0 a1
  have a3 : ∑ q, σ (a δ q) ≠ 0 := fun z => mul_ne_zero (un b') n (by rw [a1, z, mul_zero, mul_zero])
  obtain ⟨θ, t, t1, t2, t3, t4⟩ := p5_th σ (c0 δ) (c1 δ) fun z => mul_ne_zero (un e) (fun y : ∑ q, a δ q = 0 => a3 (by rw [← map_sum, y, map_zero])) (by rw [← a0, z, mul_zero])
  have dv : ∀ {n g}, X ^ n ∣ g → X ^ n ∣ θ g := fun {n g} y => (pow_dvd_pow_of_dvd t2 n).trans (by rw [← map_pow]; exact map_dvd θ y)
  have r1 := p5_rel (z := X) (N := N + 2) (χ := χ') (Y := fun γ => ∑ q, C (σ (a γ q)) * χ' (r q)) b'.isUnit (w := X * e'.1 * C c) fun γ => by
    simpa only [smul_eq_C_mul, map_mul, mul_assoc, ← Finset.mul_sum] using h' γ
  have r2 := p5_rel (z := X) (N := N + 2) (χ := fun γ => θ (χ γ)) (Y := fun γ => ∑ q, C (σ (a γ q)) * θ (χ (r q))) (b.isUnit.map θ) (w := θ (X * e.1)) fun γ => by
    simpa only [smul_eq_C_mul, map_mul, map_sub, map_one, map_sum, t1] using dv (h γ)
  have := pow_dvd_character_sub_of_isUnit_sum (z := X) (N := N + 2) (χ := χ') (ψ := fun γ => θ (χ γ)) (r := r) (a := fun γ q => C (σ (a γ q))) (δ := δ) (by simpa only [map_sub, map_one, sub_right_inj] using t3.symm)
    (fun γ => by simpa only [map_sub, map_one] using t2.trans (map_dvd θ (X_dvd_iff.2 (c0 γ))))
    (r1 · δ) (r2 · δ)
    (isUnit_iff_constantCoeff.2 (by simpa [o'] using a3))
  refine ⟨θ, t, t1, t2, fun γ => ?_⟩
  have y := this γ
  have x : X ^ (N + 1) ∣ derivative (R := k) (χ' γ - θ (χ γ)) := X_pow_dvd_iff.2 fun m l => by rw [coeff_derivative, X_pow_dvd_iff.1 y _ (by omega), zero_mul]
  have w : IsUnit (χ' γ) := isUnit_iff_constantCoeff.2 (by simp [o'])
  rw [map_sub, d', t4, d, map_neg, map_mul] at x
  rw [← w.dvd_mul_left, show χ' γ * (f' γ - t * θ (f γ)) = -(-(χ' γ * f' γ) - -(θ (χ γ) * θ (f γ)) * t + (χ' γ - θ (χ γ)) * (t * θ (f γ))) by ring]
  exact (dvd_add x (((pow_dvd_pow _ (N + 1).le_succ).trans y).mul_right _)).neg_right
section
variable {k E : Type} [Field k] [Field E] [Algebra k E] {W : ValuationSubring E} {s : E} {M : ℕ}
variable (W s M) in
def isExpansionToOrder (a : E) (f : k⟦X⟧) : Prop := ∃ (g : Polynomial k) (w : E) (h : k⟦X⟧), w ∈ W ∧ a = Polynomial.aeval s g + s ^ M * w ∧ f = (g : k⟦X⟧) + X ^ M * h
variable (v : IsPlaceTrivialOnConstants k W) (l : W.valuation s < 1)
include v l
theorem p5_mem (g : Polynomial k) : Polynomial.aeval s g ∈ W := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [Polynomial.aeval_monomial]; exact mul_mem (v.2 _ (isAlgebraic_algebraMap c)) (pow_mem ((W.valuation_le_one_iff _).1 l.le) n)
theorem p5_ev {I : Type} {a : I → E} {f : I → k⟦X⟧} (h : ∀ i, isExpansionToOrder W s M (a i) (f i)) (P : MvPolynomial I k) : isExpansionToOrder W s M (MvPolynomial.aeval a P) (MvPolynomial.aeval f P) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨.C c, 0, 0, zero_mem _, by simp, by simp [PowerSeries.algebraMap_apply]⟩
  | add P P' i j =>
    obtain ⟨g, w, h, i1, i2, i3⟩ := i
    obtain ⟨g', w', h', j1, j2, j3⟩ := j
    exact ⟨g + g', w + w', h + h', add_mem i1 j1, by rw [map_add, map_add, i2, j2]; ring, by rw [map_add, Polynomial.coe_add, i3, j3]; ring⟩
  | mul_X P n i =>
    obtain ⟨g', w', h', j1, j2, j3⟩ := h n
    obtain ⟨g, w, h, i1, i2, i3⟩ := i
    exact ⟨g * g', _, (g : k⟦X⟧) * h' + (g' : k⟦X⟧) * h + X ^ M * h * h', add_mem (add_mem (mul_mem (p5_mem v l g) j1) (mul_mem (p5_mem v l g') i1)) (mul_mem (mul_mem (p5_mem v l (.X ^ M)) i1) j1),
      by rw [map_mul, map_mul, MvPolynomial.aeval_X, map_pow, Polynomial.aeval_X, i2, j2]; ring, by rw [map_mul, Polynomial.coe_mul, MvPolynomial.aeval_X, i3, j3]; ring⟩
theorem p5_iff (s0 : s ≠ 0) {a : E} {f : k⟦X⟧} (h : isExpansionToOrder W s M a f) : a / s ^ M ∈ W ↔ X ^ M ∣ f := by
  obtain ⟨g, w, h, i, rfl, rfl⟩ := h
  have p0 := pow_ne_zero M s0
  rw [add_div, mul_div_cancel_left₀ _ p0, add_mem_cancel_right i, dvd_add_left (dvd_mul_right _ _), X_pow_dvd_iff]
  simp only [Polynomial.coeff_coe, ← Polynomial.X_pow_dvd_iff]
  refine ⟨fun m => ?_, ?_⟩
  · by_cases z : g = 0
    · simp [z]
    have := FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ W s 0 (fun c => v.2 _ (isAlgebraic_algebraMap c)) (by simpa using l) g z
    have s1 : 0 < W.valuation s := by simpa [pos_iff_ne_zero] using s0
    rw [← W.valuation_le_one_iff, map_div₀, this, map_pow, div_le_one₀ (pow_pos s1 _), map_zero, sub_zero, pow_le_pow_iff_right_of_lt_one₀ s1 l, Polynomial.le_rootMultiplicity_iff z] at m
    simpa using m
  · rintro ⟨g, rfl⟩
    rw [map_mul, map_pow, Polynomial.aeval_X, mul_div_cancel_left₀ _ p0]
    exact p5_mem v l g
omit v l
theorem p5_tr (s0 : s ≠ 0) {a : E} {f f' : k⟦X⟧} (h : (a - Polynomial.aeval s (trunc M f)) / s ^ M ∈ W) (d : X ^ M ∣ f - f') : isExpansionToOrder W s M a f' := by
  obtain ⟨y, e⟩ : X ^ M ∣ f' - (trunc M f : Polynomial k).toPowerSeries := X_pow_dvd_iff.2 fun m o => by
    have := X_pow_dvd_iff.1 d m o
    rw [map_sub, sub_eq_zero] at this ⊢
    rw [Polynomial.coeff_coe, coeff_trunc, if_pos o, this]
  exact ⟨_, _, y, h, by field_simp; ring, by rw [← e]; ring⟩
end
end ProPGrothendieck.CurveTowers.S
