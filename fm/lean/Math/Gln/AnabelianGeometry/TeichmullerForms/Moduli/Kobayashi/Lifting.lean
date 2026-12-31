import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.Discs
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.Equations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
open Series Polynomial Covers Metric

theorem exists_flow {Λ : Type} [CommRing Λ] (D : Λ →+ Λ) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (ψ : Λ →+* ℂ) : ∃ φ : Λ →+* PowerSeries ℂ, (∀ a, (φ a).constantCoeff = ψ a) ∧
      ∀ a, PowerSeries.derivative (φ a) = φ (D a) := by
  let φ : Λ →+ PowerSeries ℂ := .mk' (fun a => .mk fun k => ψ (D^[k] a) / k.factorial) fun a b => by
    ext; simp [add_div]
  have h0 (a) : (φ a).constantCoeff = ψ a := by simp [φ]
  have h1 (a) : PowerSeries.derivative (φ a) = φ (D a) := by
    ext k
    have := Nat.cast_add_one_ne_zero (R := ℂ) k
    simp [φ, PowerSeries.coeff_derivative, Nat.factorial_succ]; field_simp
  clear_value φ
  refine ⟨⟨⟨⟨φ, PowerSeries.derivative.ext ?_ (by simp [h0])⟩, fun a b => PowerSeries.ext fun k => ?_⟩, φ.map_zero,
    φ.map_add⟩, h0, h1⟩
  · simp [h1, show D 1 = 0 by simpa using hD 1 1]
  dsimp only
  induction k generalizing a b with
  | zero => simp [h0]
  | succ k ih =>
    refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero (R := ℂ) k) ?_
    simp only [← PowerSeries.coeff_derivative, Derivation.leibniz, h1, hD, map_add, ih, smul_eq_mul]
    rw [add_comm, mul_comm (φ b)]

theorem exists_complex_points {R Λ L J : Type} [CommRing R] [IsDomain R] [CommRing Λ] [Field L] [Fintype J]
    (P : R →+* Λ) (hP : ∀ a, ∃ r ≠ 0, P.IsIntegralElem (P r * a)) {f : R →+* L} (hf : Function.Injective f)
    {g : R →+* ℂ} (hg : Function.Injective g) (s : J → Λ →+* L) (hs : ∀ j r, s j (P r) = f r) :
    ∃ ψ : J → Λ →+* ℂ, (∀ j r, ψ j (P r) = g r) ∧ ∀ a r, ∑ j, s j a = f r → ∑ j, ψ j a = g r := by
  algebraize [P, f, g]
  have := (faithfulSMul_iff_algebraMap_injective R L).2 hf
  have := (faithfulSMul_iff_algebraMap_injective R ℂ).2 hg
  let s' (j) : Λ →ₐ[R] Subalgebra.algebraicClosure R L := AlgHom.codRestrict ⟨s j, hs j⟩ _ fun a =>
    let ⟨_, h0, h⟩ := hP a
    (IsAlgebraic.of_smul_isIntegral (mt IsNilpotent.eq_zero h0) h).algHom _
  let Ψ : Subalgebra.algebraicClosure R L →ₐ[R] ℂ := IsAlgClosed.lift
  refine ⟨fun j => Ψ.comp (s' j), fun j => (Ψ.comp (s' j)).commutes, fun a r h => ?_⟩
  have : ∑ j, s' j a = algebraMap R _ r := Subtype.ext (by push_cast; exact h)
  exact (map_sum Ψ _ _).symm.trans ((congrArg Ψ this).trans (Ψ.commutes r))

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {W : Cover G n Qbar} {Δ : Qbar[X]} {ι : Qbar →+* ℂ} {z : ℂ}

variable (W) in
def polyFraction : Qbar[X] →+* W.fractions :=
  poly.toRingHom.codRestrict _ fun p => ⟨1, monic_one, by simpa using W.poly_mem p⟩

omit [Fintype G] in
@[simp] theorem coe_polyFraction (p : Qbar[X]) : (polyFraction W p).1 = poly p := rfl

theorem deriv_mem_fractions (f : W.fractions) : Series.deriv f.1 ∈ W.fractions := by
  obtain ⟨p, hp, h⟩ := f.2
  obtain ⟨q, hq, h⟩ := W.fractions.sub_mem (W.dualizing_le_fractions (W.deriv_mem_dualizing h))
    (polyFraction W p.derivative * f).2
  exact ⟨q * p, hq.mul hp, by simpa [Series.deriv_mul, deriv_poly, mul_assoc] using h⟩

variable (hW : W.IsAdmissible Δ) {a : Qbar} {ρ : ℕ}
  (hΔ : ∀ ζ ∈ ball 0 1, Δ.eval₂ ι (ι a + (z - ι a) * Complex.exp (ρ * ζ)) ≠ 0)
include hW hΔ

theorem exists_lift (ψ : W.fractions →+* ℂ) (hψ : ∀ p, ψ (polyFraction W p) = p.eval₂ ι z) :
    ∃ φ : W.fractions →+* PowerSeries ℂ, (∀ c, φ (polyFraction W (C c)) = .C (ι c)) ∧
      (∀ f, (φ f).constantCoeff = ψ f) ∧
      (PowerSeries.derivative (φ (polyFraction W X))).constantCoeff = ρ * (z - ι a) ∧
      ∀ f, f.1 ∈ W.ring → φ f ∈ taylorSeries.range := by
  let d (f : W.fractions) : W.fractions := ⟨_, deriv_mem_fractions f⟩
  have hd (p) : d (polyFraction W p) = polyFraction W p.derivative := Subtype.ext (deriv_poly p)
  obtain ⟨φ, h0, h1⟩ := exists_flow (.mk' (polyFraction W (ρ • (X - C a)) * d ·)
    fun _ _ => Subtype.ext (by simp [d, mul_add])) (fun _ _ => Subtype.ext (by simp [d, Series.deriv_mul]; ring)) ψ
  simp only [AddMonoidHom.mk'_apply] at h1
  have hC (c) : φ (polyFraction W (C c)) = .C (ι c) := PowerSeries.derivative.ext (by simp [h1, hd]) (by simp [h0, hψ])
  let e : discFunctions := ⟨fun ζ => Complex.exp (ρ * ζ), fun _ _ => by fun_prop⟩
  have hX : φ (polyFraction W (X - C a)) = (z - ι a) • taylorSeries e := by
    have : PowerSeries.derivative (φ (polyFraction W (X - C a))) = ρ • φ (polyFraction W (X - C a)) := by
      rw [h1, hd]; simp
    ext k
    simp only [map_smul, coeff_taylorSeries, e, iteratedDeriv_cexp_const_mul]
    induction k with
    | zero => simp [h0, hψ]
    | succ k ih =>
      have hk := Nat.cast_add_one_ne_zero (R := ℂ) k
      rw [← mul_left_inj' hk, ← PowerSeries.coeff_derivative, this, map_nsmul, ih]
      simp [Nat.factorial_succ, pow_succ]; field_simp
  have hP (p) : φ (polyFraction W p) = taylorSeries (aeval (algebraMap ℂ _ (ι a) + (z - ι a) • e) (p.map ι)) := by
    rw [← aeval_algHom_apply, map_add, map_smul, ← hX]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
    | monomial k c => simp [← C_mul_X_pow_eq_monomial, hC]
  have hP' (p) : φ (polyFraction W p) ∈ taylorSeries.range := ⟨_, (hP p).symm⟩
  obtain ⟨u, hu⟩ : ∃ u, taylorSeries u * φ (polyFraction W Δ) = 1 := by
    rw [hP]
    set f := aeval (algebraMap ℂ _ (ι a) + (z - ι a) • e) (Δ.map ι)
    have (ζ) (h : ζ ∈ ball 0 1) : f.1 ζ ≠ 0 := by simpa [f, e, aeval_subalgebra_coe, eval_map] using hΔ ζ h
    exact ⟨⟨_, (analyticOnNhd f).inv this⟩, by
      rw [← map_mul, ← taylorSeries.map_one']; exact taylorSeries_eq_iff.2 fun ζ h => inv_mul_cancel₀ (this ζ h)⟩
  refine ⟨φ, hC, h0, by simp [h1, hd, h0, hψ], ?_⟩
  obtain ⟨J, _, w, w', hw, hw', hdual, -⟩ := exists_isDual W
  let v (j) : W.fractions := ⟨w j, 1, monic_one, by simpa using hw j⟩
  have hv (f : W.fractions) (hf : f.1 ∈ W.ring) : ∃ p : J → Qbar[X], f = ∑ j, polyFraction W (p j) * v j :=
    ⟨fun j => tracePoly (w' j * f.1), Subtype.ext <| (hdual f).symm.trans <| by
      simp [v, sheetTrace_dualizing (dualizing_mul (hw' _) hf), mul_comm (w _)]⟩
  choose Γ hΓ using fun j => hv (polyFraction W Δ * d (v j))
    ((exists_isGenerator hW).choose_spec.poly_mul_mem (W.deriv_mem_dualizing (hw j)))
  have := mem_range_of_derivative_eq (y := fun j => φ (v j))
    (fun j k => mul_mem (mul_mem (taylorSeries.mem_range_self u) (hP' (ρ • (X - C a)))) (hP' (Γ j k))) fun j => by
      simp only [mul_assoc, ← Finset.mul_sum, ← map_mul φ, ← map_sum, ← hΓ]
      rw [mul_left_comm, map_mul φ, ← mul_assoc, hu, one_mul, h1]
  intro f hf
  obtain ⟨p, rfl⟩ := hv f hf
  simpa only [map_sum, map_mul] using sum_mem fun j _ => mul_mem (hP' (p j)) (this j)

theorem norm_trace_le (hn : 0 < n) (hz : z ∉ Set.range ι) {F : Type} [Field F] [Algebra Qbar F]
    (j : F →ₐ[Qbar] Series G n Qbar) (hj : ∀ f, j f ∈ W.fractions) {x u : F} (hx : j x = coord)
    (hu : ∀ φ : Arc F ι, φ.IsDisc → ‖(differential ι 2 u x φ).coeff 0‖ ≤ 1) {Q : Qbar[X]}
    (hQ : sheetTrace (poly Δ * j u) = poly Q) :
    ‖Q.eval₂ ι z * (ρ * (z - ι a)) ^ 2‖ ≤ Fintype.card (G × Fin n) * ‖Δ.eval₂ ι z‖ := by
  have h0 {p : Qbar[X]} (h : p.eval₂ ι z = 0) : p = 0 := by_contra fun hp =>
    hz ((IsAlgClosed.splits p).mem_range_of_isRoot hp (by rwa [IsRoot, eval_map]))
  let i₀ : G × Fin n := (1, ⟨0, hn⟩)
  obtain ⟨ψ, hψ, hs⟩ := exists_complex_points (polyFraction W) (fun f => by
      obtain ⟨p, hp, h⟩ := f.2
      obtain ⟨P, hP, -, e⟩ := exists_equation W hn h (exists_mem_degreeLE _).choose_spec
      exact ⟨p, hp.ne_zero, P, hP, Subtype.ext ((hom_eval₂ _ _ W.fractions.val.toRingHom _).trans e)⟩)
    (f := (sheet i₀).comp poly.toRingHom) (fun p q h => Polynomial.ext fun k => by
      rw [← coeff_poly_neg i₀, ← coeff_poly_neg i₀]; exact congrArg (fun s : LaurentSeries Qbar => s.coeff (-k)) h)
    ((injective_iff_map_eq_zero (eval₂RingHom ι z)).2 fun _ => h0)
    (fun i => (sheet i).comp W.fractions.val.toRingHom) fun i p => (sheet_poly i p).trans (sheet_poly i₀ p).symm
  simp only [coe_eval₂RingHom] at hψ hs
  let j' : F →+* W.fractions := j.toRingHom.codRestrict _ hj
  rw [← hs (polyFraction W Δ * j' u) Q (congrArg (sheet i₀) hQ), Finset.sum_mul, ← nsmul_eq_mul (Fintype.card _)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_)
  rw [map_mul, hψ, mul_assoc, norm_mul]
  obtain ⟨φ, hC, hφ, hφ', h⟩ := exists_lift hW hΔ (ψ i) (hψ i)
  have := hu ⟨((HahnSeries.ofPowerSeries ℤ ℂ).comp φ).comp j', fun c => by
    simp [show j' (algebraMap _ _ c) = polyFraction W (C c) from Subtype.ext (by simp [j']), hC]⟩ fun f => by
      obtain ⟨p, hp, hf⟩ := hj f
      exact ⟨_, _, convergesOnDisc_iff.2 (h (polyFraction W p * j' f) hf),
        convergesOnDisc_iff.2 (h (polyFraction W p) (W.poly_mem p)),
        fun e => hp.ne_zero (h0 (by rw [← hψ i, ← hφ, e, map_zero])), by simp [mul_comm]⟩
  simp only [differential, RingHom.comp_apply, derivative_coe, ← map_pow, ← map_mul, PowerSeries.coeff_coe,
    show j' x = polyFraction W X from Subtype.ext (by simpa [j'])] at this
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [hφ, hφ'] using this)

end MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
