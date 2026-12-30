import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part56

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open PowerSeries Finset IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
theorem eq_zero_of_leibniz_of_generator_eq_zero {k K : Type} [Field k] [Field K] [CharZero K] [Algebra k K] {r : K} [Algebra.IsAlgebraic k⟮r⟯ K] (E : K →+ K) (lb : ∀ a b, E (a * b) = a * E b + b * E a)
    (hc : ∀ c, E (algebraMap k K c) = 0) (hr : E r = 0) (a : K) : E a = 0 := by
  have h : ∀ b ∈ k⟮r⟯, E b = 0 := fun b m => by
    induction m using adjoin_induction with
    | mem x h => rwa [h]
    | algebraMap c => exact hc c
    | add x y _ _ h h' => rw [map_add, h, h', add_zero]
    | inv x _ h =>
      rcases eq_or_ne x 0 with rfl | o
      · simp
      have := lb x x⁻¹
      rw [mul_inv_cancel₀ o, ← map_one (algebraMap k K), hc, h, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left o
    | mul x y _ _ h h' => simp [lb, h, h']
  let D : Derivation k⟮r⟯ K K := Derivation.mk' { E with map_smul' := fun c x => by simpa [h c.1 c.2, IntermediateField.smul_def] using lb c x } lb
  have i := (Algebra.IsSeparable.isSeparable k⟮r⟯ a).aeval_derivative_ne_zero (minpoly.aeval _ a)
  have := D.map_aeval (minpoly k⟮r⟯ a) a
  rw [minpoly.aeval, map_zero, smul_eq_mul] at this
  exact (mul_eq_zero.1 this.symm).resolve_left i
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {R : Subalgebra (Qb p) K} {d : Derivation (Qb p) K K} {z : K → ℂ_[p]} {r a b : K}
theorem exists_algebraic_norm_sub_lt (x : ℂ_[p]) {ε : ℝ} (e : 0 < ε) : ∃ c : Qb p, ‖x - c‖ < ε := by
  simpa [dist_eq_norm] using Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := Qb p)) x ε e
theorem exists_algebraic_norm_sub_lt_norm {x : ℂ_[p]} (o : x ≠ 0) : ∃ c : Qb p, ‖x - c‖ < ‖x‖ ∧ ‖c‖ = ‖x‖ := by
  obtain ⟨c, h⟩ := exists_algebraic_norm_sub_lt x (norm_pos_iff.2 o)
  refine ⟨c, h, ?_⟩
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x) (y := -(x - c)) (by rw [norm_neg]; exact h.ne')
  rwa [norm_neg, max_eq_left h.le, neg_sub, add_sub_cancel, PadicComplex.norm_extends] at this
variable (R d z r) in
structure tlP : Prop where
  dm : ∀ a ∈ R, d a ∈ R
  zc : ∀ c : Qb p, z (algebraMap _ _ c) = c
  za : ∀ a ∈ R, ∀ b ∈ R, z (a + b) = z a + z b ∧ z (a * b) = z a * z b
  rm : r ∈ R
  dr : d r = 1
  al : Algebra.IsAlgebraic (Qb p)⟮r⟯ K
  den : ∀ e, ∃ q : Polynomial (Qb p), q ≠ 0 ∧ Polynomial.aeval r q * e ∈ R
variable (d z) in
def seriesExpansionOfElement (a : K) : ℂ_[p]⟦X⟧ := mk fun n => z (d^[n] a) / n.factorial
theorem seriesExpansionOfElement_derivation (a : K) : seriesExpansionOfElement d z (d a) = derivative (R := _) (seriesExpansionOfElement d z a) := by
  ext n
  have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) n
  have : (n.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  simp only [seriesExpansionOfElement, coeff_mk, coeff_derivative, Function.iterate_succ_apply, Nat.factorial_succ]
  push_cast
  field_simp
theorem constantCoeff_seriesExpansionOfElement (a : K) : constantCoeff (seriesExpansionOfElement d z a) = z a := by simp [seriesExpansionOfElement]
namespace tlP
variable (h : tlP R d z r)
include h
theorem it (m : a ∈ R) (n : ℕ) : d^[n] a ∈ R := Function.Iterate.rec _ m h.dm n
theorem add (m : a ∈ R) (m' : b ∈ R) : seriesExpansionOfElement d z (a + b) = seriesExpansionOfElement d z a + seriesExpansionOfElement d z b := by
  ext n
  simp [seriesExpansionOfElement, iterate_map_add, (h.za _ (h.it m n) _ (h.it m' n)).1, add_div]
theorem con (c : Qb p) : seriesExpansionOfElement d z (algebraMap _ _ c) = C (c : ℂ_[p]) := by
  ext (_ | n)
  · simp [seriesExpansionOfElement, h.zc]
  · have := h.zc 0
    simp at this
    simp [seriesExpansionOfElement, Function.iterate_fixed (map_zero d), this]
theorem mul (m : a ∈ R) (m' : b ∈ R) : seriesExpansionOfElement d z (a * b) = seriesExpansionOfElement d z a * seriesExpansionOfElement d z b := by
  ext n
  induction n generalizing a b with
  | zero => simp [constantCoeff_seriesExpansionOfElement, (h.za _ m _ m').2]
  | succ n ih =>
    apply mul_right_cancel₀ (Nat.cast_add_one_ne_zero n)
    rw [← coeff_derivative, ← coeff_derivative, ← seriesExpansionOfElement_derivation, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h.add (mul_mem m (h.dm _ m')) (mul_mem m' (h.dm _ m)),
      map_add, ih m (h.dm _ m'), ih m' (h.dm _ m), seriesExpansionOfElement_derivation, seriesExpansionOfElement_derivation, map_add, smul_eq_mul, smul_eq_mul]
def hom : R →ₐ[Qb p] ℂ_[p]⟦X⟧ where
  toFun a := seriesExpansionOfElement d z a
  map_one' := by simpa [UniformSpace.Completion.coe_one] using h.con 1
  map_mul' a b := h.mul a.2 b.2
  map_zero' := by simpa using h.con 0
  map_add' a b := h.add a.2 b.2
  commutes' c := (h.con c).trans (PowerSeries.algebraMap_apply (R := Qb p)).symm
theorem hom_apply (x : R) : h.hom x = seriesExpansionOfElement d z x := rfl
theorem pow (m : a ∈ R) (n : ℕ) : seriesExpansionOfElement d z (a ^ n) = seriesExpansionOfElement d z a ^ n := by simpa only [hom_apply, SubmonoidClass.coe_pow] using map_pow h.hom ⟨a, m⟩ n
theorem sub (m : a ∈ R) (m' : b ∈ R) : seriesExpansionOfElement d z (a - b) = seriesExpansionOfElement d z a - seriesExpansionOfElement d z b := eq_sub_of_add_eq (by rw [← h.add (sub_mem m m') m', sub_add_cancel])
theorem one : seriesExpansionOfElement d z 1 = 1 := map_one h.hom
theorem smul (m : a ∈ R) (c : Qb p) : seriesExpansionOfElement d z (c • a) = C (c : ℂ_[p]) * seriesExpansionOfElement d z a := by rw [Algebra.smul_def, h.mul (R.algebraMap_mem c) m, h.con]
theorem par : seriesExpansionOfElement d z r = C (z r) + X := derivative.ext (by simp [← seriesExpansionOfElement_derivation, h.dr, h.one]) (by simp [constantCoeff_seriesExpansionOfElement])
theorem nz {q : Polynomial (Qb p)} (o : q ≠ 0) : Polynomial.aeval r q ∈ R ∧ seriesExpansionOfElement d z (Polynomial.aeval r q) ≠ 0 := by
  have e := Polynomial.aeval_algHom_apply R.val ⟨r, h.rm⟩ q
  refine ⟨e ▸ Subtype.property _, fun n => ?_⟩
  have : IsAlgebraic (Qb p) (h.hom ⟨r, h.rm⟩) := ⟨q, o, by rw [Polynomial.aeval_algHom_apply]; exact (congrArg (seriesExpansionOfElement d z) e.symm).trans n⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible this.isIntegral))
  have := congrArg (coeff 1) (hc.trans h.par)
  simp [PowerSeries.algebraMap_apply] at this
theorem inj (m : a ∈ R) (o : a ≠ 0) : seriesExpansionOfElement d z a ≠ 0 := fun n => by
  obtain ⟨q, q0, hq⟩ := h.den a⁻¹
  refine (h.nz q0).2 ?_
  rw [← inv_mul_cancel_right₀ o (Polynomial.aeval r q), h.mul hq m, n, mul_zero]
variable {τ : RingAut K} {g : padicAbsGaloisGroup p} (tR : ∀ a ∈ R, τ a ∈ R) (tc : ∀ c, τ (algebraMap _ _ c) = algebraMap _ _ (g c)) (tz : ∀ a ∈ R, z (τ a) = g • z a)
include tc
theorem chn (a : K) : d (τ a) = d (τ r) * τ (d a) := by
  have := h.al
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap (Qb p) K).injective
  have := eq_zero_of_leibniz_of_generator_eq_zero (k := Qb p) (r := r) (AddMonoidHom.mk' (fun a => τ.symm (d (τ a) - d (τ r) * τ (d a))) fun a b => by rw [← map_add τ.symm]; simp only [map_add τ, map_add d]; congr 1; ring)
    (fun a b => by
      apply τ.injective
      simp only [AddMonoidHom.mk'_apply, map_add, map_mul, RingEquiv.apply_symm_apply, Derivation.leibniz, smul_eq_mul]; ring) (fun c => by simp [tc]) (by simp [h.dr]) a
  simpa [sub_eq_zero, ← map_mul] using congrArg τ this
include tR tz
theorem sb (m : a ∈ R) (n : ℕ) : coeff n (seriesExpansionOfElement d z (τ a)) = coeff n (∑ j ∈ range (n + 1), C (g • coeff j (seriesExpansionOfElement d z a)) * (seriesExpansionOfElement d z (τ r) - C (z (τ r))) ^ j) := by
  have := coeff_eq_coeff_sum_C_mul_pow (S := R) (fun a => ⟨d a, h.dm _ a.2⟩) (fun a => seriesExpansionOfElement d z (τ a)) (fun a => PowerSeries.map (galoisExtendCompletion g) (seriesExpansionOfElement d z a)) (t := seriesExpansionOfElement d z (τ r) - C (z (τ r))) (by simp [constantCoeff_seriesExpansionOfElement])
    (fun a => by ext n; simp [seriesExpansionOfElement_derivation, coeff_derivative]) (fun a => by
      simp only [map_sub, derivative_C, sub_zero]
      rw [← seriesExpansionOfElement_derivation, ← seriesExpansionOfElement_derivation, h.chn tc, h.mul (h.dm _ (tR _ h.rm)) (tR _ (h.dm _ a.2))])
    (fun a => by rw [← coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _), coeff_map, coeff_zero_eq_constantCoeff_apply, constantCoeff_seriesExpansionOfElement, constantCoeff_seriesExpansionOfElement, tz _ a.2]; rfl) (n + 1) ⟨a, m⟩ n (by omega)
  simpa only [coeff_map, padicAbsGalois_smul_def] using this
theorem t1 {M : ℝ} (hM : ∀ n, ‖coeff 1 (seriesExpansionOfElement d z (τ^[n] r))‖ ≤ M) : ‖coeff 1 (seriesExpansionOfElement d z (τ r))‖ ≤ 1 := by
  have e : ∀ n, ‖coeff 1 (seriesExpansionOfElement d z (τ^[n] r))‖ = ‖coeff 1 (seriesExpansionOfElement d z (τ r))‖ ^ n := fun n => by
    induction n with
    | zero => simp [h.par]
    | succ n ih =>
      rw [Function.iterate_succ_apply', h.sb tR tc tz (Function.Iterate.rec (· ∈ R) h.rm tR n), pow_succ, ← ih]
      simp [sum_range_succ, norm_padicAbsGalois_smul]
  by_contra! o
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M o
  exact absurd (hM n) (by rw [e]; exact hn.not_ge)
end tlP
end ProPGrothendieck.CurveTowers.O
