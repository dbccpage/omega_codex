import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Diagonal

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
open Filter
open scoped Pointwise

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}
variable {Ω : Type} [Field Ω] [Algebra Qbar Ω] [Algebra W Ω] (C : Coordinates W d) {Δ : W}

theorem InDifferent.mul (h : InDifferent C.x Δ) {b : W} (hb : b ∈ regular C.x) :
    InDifferent C.x (b * Δ) := by
  obtain ⟨n, f, g, h, h'⟩ := h
  exact ⟨n, fun k => b * f k, g, fun k => ⟨mul_mem hb (h k).1, (h k).2⟩, fun δ => by
    simp only [mul_assoc, h', Finset.mul_sum]⟩

theorem InDifferent.mul_mem (h : InDifferent C.x Δ) {δ : W} (hδ : δ ∈ traceDual C.x) :
    Δ * δ ∈ regular C.x :=
  let ⟨_, _, _, h⟩ := Different.exists_isDiagonal h
  h.mul_mem hδ

theorem Different.eventually_bounded {x : Fin d → W} {s : Ω} (hs : s ∈ integers v (algebraMap W Ω ∘ x)) :
    ∀ᶠ ρ in bounded v x Ω, trace x (ρ s) ∈ polynomials v x :=
  mem_iInf_of_mem s (mem_iInf_of_mem hs (mem_principal_self _))

theorem Different.eventually_ofDegree {x : Fin d → W} {s : Ω} {q m : ℕ} (hq : 0 < q)
    (hs : s ^ q ∈ degreeLE (algebraMap W Ω ∘ x) m) (j : ℕ) : ∀ᶠ ρ in ofDegree x Ω j,
    ∃ Q : MvPolynomial (Fin d) Qbar, Q.totalDegree ≤ m / q + j ∧ MvPolynomial.aeval x Q = trace x (ρ s) :=
  mem_iInf_of_mem s <| mem_iInf_of_mem q <| mem_iInf_of_mem m <| mem_iInf_of_mem hq <|
    mem_iInf_of_mem hs (mem_principal_self _)

theorem tendsto_comp_mulLeft {u : Ω} {m : ℕ} (hu : u ∈ integers v (algebraMap W Ω ∘ C.x))
    (hm : u ∈ degreeLE (algebraMap W Ω ∘ C.x) m) (j : ℕ) :
    Tendsto (· ∘ₗ LinearMap.mulLeft W u) (traces v C.x Ω j) (traces v C.x Ω (j + m)) := by
  refine Tendsto.inf ?_ ?_
  · exact tendsto_iInf.2 fun s => tendsto_iInf.2 fun hs => tendsto_principal.2
      (Different.eventually_bounded (mul_mem hu hs))
  · refine tendsto_iInf.2 fun s => tendsto_iInf.2 fun q => tendsto_iInf.2 fun n => tendsto_iInf.2 fun hq =>
      tendsto_iInf.2 fun hs => tendsto_principal.2 ?_
    have h : (u * s) ^ q ∈ degreeLE (algebraMap W Ω ∘ C.x) (n + m * q) := by
      rw [degreeLE, mul_comm u, mul_pow, pow_add, pow_mul]
      exact mul_mem_sections hs (pow_mem_sections hm q)
    filter_upwards [Different.eventually_ofDegree hq h j] with ρ ⟨Q, hQ, hρ⟩
    rw [Nat.add_mul_div_right _ _ hq] at hQ
    exact ⟨Q, by omega, hρ⟩

variable [Algebra.EssFiniteType Qbar W]

theorem exists_inDifferent :
    ∃ Q : MvPolynomial (Fin d) Qbar, Q ≠ 0 ∧ InDifferent C.x (MvPolynomial.aeval C.x Q) := by
  obtain ⟨Δ, hΔ, h0, h⟩ := Different.exists_ne_zero C
  obtain ⟨Q, rfl⟩ := Different.mem_adjoin_iff.1 hΔ
  exact ⟨Q, by rintro rfl; simp at h0, h⟩

theorem InDifferent.mem_regular (h : InDifferent C.x Δ) : Δ ∈ regular C.x :=
  let ⟨_, _, _, h⟩ := Different.exists_isDiagonal h
  h.mem

theorem InDifferent.mul_deriv_mem (h : InDifferent C.x Δ) {b : W} (hb : b ∈ regular C.x) (i : Fin d) :
    Δ * C.D i b ∈ regular C.x := h.mul_mem C (Different.deriv_mem_traceDual C hb i)

theorem InDifferent.exists_idempotent (h : InDifferent C.x Δ) {z : Point W} (hx : ∀ i, C.x i ∈ z.ring)
    (hz : z Δ ≠ 0) : ∃ e ∈ regular C.x, z e = 1 ∧
      (∀ δ ∈ traceDual C.x, z (trace C.x (e * δ)) = z δ) ∧
      ∀ b ∈ regular C.x, ∃ a : Fin d → W, (∀ i, a i ∈ regular C.x) ∧
        e * (b - algebraMap Qbar W (z b)) = ∑ i, a i * (C.x i - algebraMap Qbar W (z (C.x i))) := by
  obtain ⟨n, f, g, h⟩ := Different.exists_isDiagonal h
  let ev := z.eval _ (Different.regular_le hx)
  let e : regular C.x := ∑ k, algebraMap Qbar _ (z (f k) / z Δ) * ⟨g k, h.right k⟩
  have he : e.1 = ∑ k, algebraMap Qbar W (z (f k) / z Δ) * g k := by simp only [e]; push_cast; rfl
  refine ⟨e, e.2, ?_, fun δ hδ => ?_, fun b hb => ?_⟩
  · have h1 : ev (∑ k, ⟨f k, h.left k⟩ * ⟨g k, h.right k⟩) = z Δ :=
      congrArg z.value (by push_cast; exact h.sum_eq)
    change ev e = 1
    simp only [e, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      div_mul_eq_mul_div, ← Finset.sum_div] at h1 ⊢
    exact (div_eq_one_iff_eq hz).2 h1
  · rw [he]
    exact h.value_trace hx hz (fun _ => Subalgebra.algebraMap_mem _ _) (fun _ => z.value_algebraMap _) hδ
  let X (i) : regular C.x := ⟨C.x i, Different.x_mem_regular i⟩
  let I : Ideal (regular C.x) := .span (Set.range fun i => X i - algebraMap Qbar _ (z (C.x i)))
  let ψ := Ideal.Quotient.mkₐ Qbar I
  let φ := ψ.comp ((Algebra.ofId Qbar _).comp ev)
  have h1 := h.mul_sub φ.toRingHom ψ.toRingHom (fun b hb => by
    obtain ⟨Q, hQ⟩ := Different.mem_adjoin_iff.1 hb
    obtain rfl : MvPolynomial.aeval X Q = b :=
      Subtype.ext ((MvPolynomial.comp_aeval_apply _ (regular C.x).val Q).trans hQ)
    refine AlgHom.congr_fun (φ₁ := φ.comp (MvPolynomial.aeval X)) (φ₂ := ψ.comp (MvPolynomial.aeval X))
      (MvPolynomial.algHom_ext fun i => ?_) Q
    rw [AlgHom.comp_apply φ, AlgHom.comp_apply ψ (MvPolynomial.aeval X), MvPolynomial.aeval_X]
    exact (Ideal.Quotient.eq.2 (show X i - algebraMap Qbar _ (z (C.x i)) ∈ I from
      Ideal.subset_span ⟨i, rfl⟩)).symm) ⟨b, hb⟩
  have h2 : algebraMap Qbar (regular C.x) (z Δ) * (∑ k, algebraMap Qbar _ (z (f k)) * ⟨g k, h.right k⟩) *
      (⟨b, hb⟩ - algebraMap Qbar _ (z b)) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← h1]
    simp only [map_mul, map_sum, map_sub]
    rfl
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1
    (I.mul_mem_left (algebraMap Qbar _ ((z Δ)⁻¹ ^ 2)) h2)
  refine ⟨fun i => a i, fun i => (a i).2, ?_⟩
  have h3 := congrArg (regular C.x).val ha
  simp only [map_sum, map_mul, map_sub, AlgHom.commutes] at h3
  refine Eq.trans ?_ h3.symm
  have h4 : algebraMap Qbar W (z Δ) ≠ 0 := by simpa using hz
  simp only [he, map_div₀, map_pow, map_inv₀, div_mul_eq_mul_div, ← Finset.sum_div, Subalgebra.coe_val]
  field_simp

theorem eventually_mem_traceDual [IsScalarTower Qbar W Ω] (hv : IsAbove v ℓ) {u : Ω}
    (hu : u ∈ regular (algebraMap W Ω ∘ C.x)) : ∀ᶠ ρ in bounded v C.x Ω, ρ u ∈ traceDual C.x := by
  obtain ⟨n, g, hg, hgen⟩ := exists_generators C
  have h (k) : ∀ᶠ ρ in bounded v C.x Ω, trace C.x (g k * ρ u) ∈ Algebra.adjoin Qbar (Set.range C.x) := by
    obtain ⟨c, hc, h⟩ := exists_smul_mem_integers hv (mul_mem (Different.map_mem_regular Ω (hg k)) hu)
    filter_upwards [Different.eventually_bounded h] with ρ hρ
    obtain ⟨Q, -, hQ⟩ := (mem_polynomials_iff hv).1 hρ
    refine Different.mem_adjoin_iff.2 ⟨c⁻¹ • Q, ?_⟩
    rw [map_smul, hQ, ρ.map_smul_of_tower, map_smul, inv_smul_smul₀ hc, ← Algebra.smul_def, map_smul,
      smul_eq_mul]
  filter_upwards [eventually_all.2 h] with ρ hρ
  refine Different.traceDual_iff.2 fun b hb => ?_
  obtain ⟨Q, rfl⟩ := hgen b hb
  rw [Finset.sum_mul, map_sum]
  refine sum_mem fun k _ => ?_
  have hQ := (Different.mem_adjoin_iff (x := C.x)).2 ⟨Q k, rfl⟩
  rw [mul_assoc, Different.trace_polynomial_mul hQ]
  exact mul_mem hQ (hρ k)

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
