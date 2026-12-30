import Gln.ForMathlib.NumberTheory.NumberField.Primes

noncomputable section
namespace AlgebraicNumberTheory
open NumberField
open scoped Classical

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem mem_of_mapRingHom_mem_map {E : Type} [Field E] [Algebra K E] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : 𝓞 K)
    (hx : RingOfIntegers.mapRingHom (algebraMap K E) x ∈ m.map (RingOfIntegers.mapRingHom (algebraMap K E))) : x ∈ m := by
  set g := RingOfIntegers.mapRingHom (algebraMap K E) with hg
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  obtain ⟨J, hJ⟩ := Ideal.dvd_span_singleton.2 hc
  have hJ0 : J ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hJ
    exact hc0 (Ideal.span_singleton_eq_bot.1 hJ)
  have hcK : (c : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc0
  have hle : Ideal.span {x} * J ≤ m * J := by
    rw [Ideal.span_singleton_mul_le_iff, ← hJ]
    intro j hj
    have h1 : g (x * j) ∈ (Ideal.span {c}).map g := by
      rw [hJ, Ideal.map_mul, map_mul]
      exact Ideal.mul_mem_mul hx (Ideal.mem_map_of_mem g hj)
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at h1
    obtain ⟨s, hs⟩ := h1
    have h2 : (s : E) * algebraMap K E (c : K) = algebraMap K E ((x * j : 𝓞 K) : K) := congrArg Subtype.val hs
    have h3 : IsIntegral ℤ (algebraMap K E (((x * j : 𝓞 K) : K) / (c : K))) := by
      rw [map_div₀, ← h2, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hcK)]
      exact s.2
    have h4 : IsIntegral ℤ (((x * j : 𝓞 K) : K) / (c : K)) :=
      (isIntegral_algHom_iff (algebraMap K E).toIntAlgHom (algebraMap K E).injective).1 h3
    refine Ideal.mem_span_singleton'.2 ⟨⟨_, h4⟩, RingOfIntegers.coe_injective ?_⟩
    simp only [map_mul]
    exact div_mul_cancel₀ _ hcK
  have := (mul_dvd_mul_iff_right hJ0).1 (Ideal.dvd_iff_le.2 hle)
  exact Ideal.dvd_span_singleton.1 this

theorem exists_coe_eq_norm_and_sub_one_mem (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (a : 𝓞 L) (ha : a - 1 ∈ extendIdeal L m) :
    ∃ c : 𝓞 K, (c : K) = Algebra.norm K (a : L) ∧ c - 1 ∈ m := by
  let E := AlgebraicClosure K
  let c : 𝓞 K := ⟨Algebra.norm K (a : L), Algebra.isIntegral_norm K a.isIntegral_coe⟩
  refine ⟨c, rfl, mem_of_mapRingHom_mem_map (E := E) m hm _ ?_⟩
  set g := RingOfIntegers.mapRingHom (algebraMap K E) with hg
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_one, map_one, sub_eq_zero]
  have hprod : g c = ∏ σ : L →ₐ[K] E, RingOfIntegers.mapRingHom σ.toRingHom a := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap (∏ _, _), map_prod]
    exact Algebra.norm_eq_prod_embeddings K E (a : L)
  rw [hprod, map_prod]
  refine Finset.prod_eq_one fun σ _ => ?_
  have hcomp : (RingOfIntegers.mapRingHom σ.toRingHom).comp (algebraMap (𝓞 K) (𝓞 L)) = g := by
    ext y
    exact σ.commutes (y : K)
  have := Ideal.mem_map_of_mem (RingOfIntegers.mapRingHom σ.toRingHom) ha
  rw [extendIdeal, Ideal.map_map, hcomp, map_sub, map_one] at this
  rw [← map_one (Ideal.Quotient.mk (m.map g))]
  exact Ideal.Quotient.eq.2 this

theorem norm_intCast_eq_of_sub_mem_span (r : ℕ) {x y : 𝓞 K} (h : x - y ∈ Ideal.span {(r : 𝓞 K)}) :
    ((Algebra.norm ℤ x : ℤ) : ZMod r) = ((Algebra.norm ℤ y : ℤ) : ZMod r) := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 h
  have e : x = y + r • z := by rw [nsmul_eq_mul, ← hz]; ring
  let b := RingOfIntegers.basis K
  have h : (Algebra.leftMulMatrix b x).map (Int.castRingHom (ZMod r)) =
      (Algebra.leftMulMatrix b y).map (Int.castRingHom (ZMod r)) := by
    rw [e, map_add, map_nsmul]
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, map_nsmul]
    simp
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b]
  exact ((Int.castRingHom (ZMod r)).map_det _).trans
    ((congrArg Matrix.det h).trans ((Int.castRingHom (ZMod r)).map_det _).symm)

theorem map_norm_pos (φ : K →+* ℝ) (x : L) (hx0 : x ≠ 0)
    (hx : ∀ ψ : L →+* ℝ, ψ.comp (algebraMap K L) = φ → 0 < ψ x) : 0 < φ (Algebra.norm K x) := by
  let : Algebra K ℂ := (Complex.ofRealHom.comp φ).toAlgebra
  have hn := Algebra.norm_eq_prod_embeddings K ℂ x
  have hne : ∀ σ : L →ₐ[K] ℂ, σ x ≠ 0 := fun σ => (map_ne_zero σ).2 hx0
  let g : (L →ₐ[K] ℂ) → (L →ₐ[K] ℂ) := fun σ =>
    { (starRingEnd ℂ).comp σ.toRingHom with
      commutes' := fun k => by
        show starRingEnd ℂ (σ (algebraMap K L k)) = _
        rw [σ.commutes]
        exact Complex.conj_ofReal (φ k) }
  have hg : ∀ σ y, g σ y = starRingEnd ℂ (σ y) := fun _ _ => rfl
  have h1 : ∏ σ : L →ₐ[K] ℂ, σ x / (‖σ x‖ : ℂ) = 1 := by
    refine Finset.prod_ninvolution g (fun σ => ?_) (fun σ hσ heq => hσ ?_) (fun _ => Finset.mem_univ _)
      (fun σ => AlgHom.ext fun y => by rw [hg, hg, Complex.conj_conj])
    · rw [hg, Complex.norm_conj, div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, sq, div_self (mul_ne_zero (by simpa using hne σ) (by simpa using hne σ))]
    · have hr : ComplexEmbedding.IsReal σ.toRingHom := RingHom.ext fun y => by
        show starRingEnd ℂ (σ y) = σ y
        rw [← hg, heq]
      have hpos := hx hr.embedding (RingHom.ext fun k => Complex.ofReal_injective
        ((hr.coe_embedding_apply _).trans (σ.commutes k)))
      have he : (hr.embedding x : ℂ) = σ x := hr.coe_embedding_apply x
      rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      exact div_self (Complex.ofReal_ne_zero.2 hpos.ne')
  rw [Finset.prod_div_distrib, ← Complex.ofReal_prod, ← norm_prod, ← hn] at h1
  have h2 : algebraMap K ℂ (Algebra.norm K x) = ((φ (Algebra.norm K x) : ℝ) : ℂ) := rfl
  rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
  have hne' : φ (Algebra.norm K x) ≠ 0 := by
    rw [_root_.map_ne_zero, Algebra.norm_ne_zero_iff]
    exact hx0
  have h3 := Complex.ofReal_injective (eq_of_div_eq_one h1)
  exact (h3 ▸ abs_pos.2 hne' : 0 < φ (Algebra.norm K x))

end AlgebraicNumberTheory
