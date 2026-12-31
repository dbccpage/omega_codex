import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

theorem no_small {z : ℂ} (hz : ‖z‖ = 1) (h : ∀ k : ℕ, ‖z ^ k - 1‖ < 1) : z = 1 := by
  have key : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖z - 1‖ ≤ ‖z ^ (2 ^ k) - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := h (2 ^ k)
      have h2 : ‖z ^ (2 ^ k)‖ = 1 := by rw [norm_pow, hz, one_pow]
      rw [pow_succ 2 k, pow_mul]
      generalize z ^ (2 ^ k) = u at h1 h2 ih
      have h3 := parallelogram_law_with_norm ℂ u 1
      rw [h2, norm_one] at h3
      have h4 : 3 / 2 ≤ ‖u + 1‖ := by
        have := norm_nonneg (u + 1); have := norm_nonneg (u - 1); nlinarith
      rw [show u ^ 2 - 1 = (u + 1) * (u - 1) by ring, norm_mul, pow_succ]
      have := norm_nonneg (u - 1)
      nlinarith
  by_contra hne
  have hp : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖z - 1‖⁻¹) (show (1 : ℝ) < 3 / 2 by norm_num)
  have := (key k).trans_lt (h _)
  rw [inv_lt_iff_one_lt_mul₀ hp] at hk
  linarith

theorem char_triv {v : Pl F} (χ : AddChar (Fv F v) Circle) (hc : Continuous χ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x, ‖x‖ ≤ η → χ x = 1 := by
  have h0 : Continuous fun x => (χ x : ℂ) := continuous_subtype_val.comp hc
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (h0.continuousAt (x := 0)) 1 one_pos
  refine ⟨δ / 2, by positivity, fun x hx => Circle.ext (no_small (Circle.norm_coe _) fun k => ?_)⟩
  have h1 : ‖k • x‖ ≤ ‖x‖ := IsUltrametricDist.norm_nsmul_le x k
  have := @h (k • x) (by rw [dist_zero_right]; linarith)
  rwa [AddChar.map_nsmul_eq_pow, AddChar.map_zero_eq_one, dist_eq_norm, Circle.coe_pow,
    Circle.coe_one] at this

theorem exists_psi (ψ : Psi F S0) : ∃ ψ' : CellEstimates.Psi S0, ∀ q, ψ'.f q = ψ.f q := by
  choose η hη h using fun v => char_triv (ψ.ψS v) (ψ.cont v)
  obtain ⟨η₀, h₀, h₁⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ v, η₀ ≤ η v := by
    by_cases hS : Nonempty S0
    · obtain ⟨v, hv⟩ := Finite.exists_min η
      exact ⟨η v, hη v, hv⟩
    · exact ⟨1, one_pos, fun v => absurd ⟨v⟩ hS⟩
  refine ⟨⟨fun σ => ψ.α ((plE F).symm σ),
    ⟨fun x => ∏ v, ψ.ψS v (x v), by simp, fun x y => by
      simp [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]⟩, η₀, h₀,
    fun x hx => Finset.prod_eq_one fun v _ => h v _ ((hx v).trans (h₁ v))⟩, fun q => ?_⟩
  have e : ∑ σ : CellEstimates.RPl F, ψ.α ((plE F).symm σ) * σ q = ∑ w, ψ.α w * re w q :=
    (Fintype.sum_equiv (plE F) _ _ fun w => by rw [Equiv.symm_apply_apply, placeEquiv_apply_eq_realEmbedding]).symm
  simp only [CellEstimates.Psi.f, CellEstimates.Psi.R, Psi.f, e, map_neg, mul_neg, Finset.sum_neg_distrib,
    Complex.ofReal_neg, Complex.exp_neg, mul_inv, AddChar.map_neg_eq_inv, Circle.coe_inv,
    Finset.prod_inv_distrib, toCompletion_eq_finitePlace_embedding]
  congr 2
  exact map_prod Circle.coeHom _ _

theorem psi_good (ψ : Psi F S0) {ψ' : CellEstimates.Psi S0} (h : ∀ q, ψ'.f q = ψ.f q)
    (hc : ∃ f0 : SIntegerRing F S0, f0 ≠ 0 ∧ ∀ y : F, (∀ z ∈ SIntegerRing F S0, ψ.f (y * z) = 1) →
      (f0 : F) * y ∈ SIntegerRing F S0) : ψ'.Good := by
  refine ⟨fun q hq => by rw [h]; exact ψ.triv _ (neg_mem hq), ?_⟩
  obtain ⟨f0, hf, hc⟩ := hc
  have hf' : (f0 : F) ≠ 0 := by simpa using hf
  obtain ⟨e, he, he'⟩ := CellEstimates.exists_primeTo_den S0 (f0 : F)⁻¹
  refine ⟨e, he, fun x hx => ?_⟩
  have := mul_mem he' (hc x fun z hz => by rw [← h]; exact hx z hz)
  rwa [mul_assoc, inv_mul_cancel_left₀ hf'] at this

theorem per_congr {φ : (Fin n → SIntegerRing F S0) → ℂ} {z z' : Fin n → SIntegerRing F S0}
    (h : ∀ i, z i - z' i ∈ per φ) : φ z = φ z' := by
  classical
  have key : ∀ s : Finset (Fin n), φ (z' + ∑ i ∈ s, (z i - z' i) • Pi.single i 1) = φ z' := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, add_comm (_ • _), ← add_assoc, h i, ih]
  rw [← key Finset.univ]
  congr 1; funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem hatInt_eq (φ : (Fin n → SIntegerRing F S0) → ℂ) {M : 𝓞 F} (hM : M ≠ 0)
    (hp : algebraMap (𝓞 F) (SIntegerRing F S0) M ∈ per φ) :
    hatInt φ = CellEstimates.mean fun z => φ (CellEstimates.toSIntegers S0 z) := by
  have hP : CellEstimates.Per M fun z => φ (CellEstimates.toSIntegers S0 z) := fun z w => hp (CellEstimates.toSIntegers S0 z) (CellEstimates.toSIntegers S0 w)
  have := CellEstimates.finite_quot hM
  let π₁ : 𝓞 F ⧸ Ideal.span {M} →+* SIntegerRing F S0 ⧸ per φ :=
    Ideal.quotientMap (per φ) (algebraMap (𝓞 F) (SIntegerRing F S0))
      (by rw [Ideal.span_le]; rintro _ rfl; exact hp)
  have hs : Function.Surjective π₁ := by
    intro q
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨q₀, q', hq', e⟩ := CellEstimates.sIntegers_exists_integer_add_mul q.2 hM
    refine ⟨Ideal.Quotient.mk _ q₀, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    have : algebraMap (𝓞 F) (SIntegerRing F S0) q₀ - q = algebraMap (𝓞 F) (SIntegerRing F S0) M * (-⟨q', hq'⟩) := by
      apply Subtype.ext
      change (q₀ : F) - q = M * (-q')
      rw [e]; ring
    rw [this]; exact Ideal.mul_mem_right _ _ hp
  have := Finite.of_surjective _ hs
  rw [CellEstimates.mean_eq hM hP, CellEstimates.avgMod, hatInt, inv_mul_eq_div,
    ← CellEstimates.avg_hom (π₁.toAddMonoidHom.compLeft (Fin n)) (hs.comp_left)]
  congr 1
  refine finsum_congr fun q => per_congr fun i => ?_
  rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
  change π₁ (q i) = π₁ (Ideal.Quotient.mk _ (q i).out)
  rw [Ideal.Quotient.mk_out]

theorem gaussFourierIntegral_eq (ψ : Psi F S0) {ψ' : CellEstimates.Psi S0} (h : ∀ q, ψ'.f q = ψ.f q) (hg : ψ'.Good)
    (β : Matrix (Fin n) (Fin n) F) (r' : Fin n → F) {N : 𝓞 F} (hN : PrimeTo S0 N) (y : Fin n → F) :
    gaussFourierIntegral ψ β r' N y = CellEstimates.gauss ψ' β r' N y := by
  obtain ⟨D, hD, hx⟩ := CellEstimates.exists_common_den (S := S0)
    (Sum.elim (Sum.elim (fun p : Fin n × Fin n => β p.1 p.2) fun _ : Unit => (2 : F)⁻¹)
      (Sum.elim r' y))
  have hβ : ∀ i j, (D : F) * β i j ∈ SIntegerRing F S0 := fun i j => hx (.inl (.inl (i, j)))
  have h2 : (D : F) * 2⁻¹ ∈ SIntegerRing F S0 := hx (.inl (.inr ()))
  have hr : ∀ i, (D : F) * r' i ∈ SIntegerRing F S0 := fun i => hx (.inr (.inl i))
  have hy : ∀ i, (D : F) * y i ∈ SIntegerRing F S0 := fun i => hx (.inr (.inr i))
  have hD' : (D : F) ∈ SIntegerRing F S0 := CellEstimates.coe_ringOfIntegers_mem_sIntegerRing D
  have hN' : (N : F) ∈ SIntegerRing F S0 := CellEstimates.coe_ringOfIntegers_mem_sIntegerRing N
  rw [gaussFourierIntegral, CellEstimates.gauss, hatInt_eq _ (pow_ne_zero 3 hD), absR_eq hN]
  · push_cast
    simp only [h, dotProduct_mulVec]
    rfl
  · intro z w
    simp only [← h]
    set x : Fin n → F := fun i => r' i + (N : F) * z i with hxd
    have hX : ∀ i, (D : F) * x i ∈ SIntegerRing F S0 := fun i => by
      rw [hxd, mul_add]; exact add_mem (hr i) (mul_mem hD' (mul_mem hN' (z i).2))
    have e : (fun i => r' i + (N : F) * ((z + algebraMap (𝓞 F) (SIntegerRing F S0) (D ^ 3) • w) i : F)) =
        x + fun i => (N : F) * D ^ 3 * w i := by
      funext i
      change _ + _ * ((z i : F) + ((D ^ 3 : 𝓞 F) : F) * w i) = _
      simp only [hxd, Pi.add_apply]; push_cast; ring
    rw [e, ← hg.f_add_mem (x ᵥ* β ⬝ᵥ x / 2 + x ⬝ᵥ y) (b := ∑ j, ∑ i, ((D : F) * 2⁻¹) * ((D : F) * β i j) *
      ((N : F) * (w i : F) * ((D : F) * x j) + (N : F) * (w j : F) * ((D : F) * x i) +
        (N : F) * (N : F) * (D : F) ^ 4 * (w i : F) * (w j : F)) +
        ∑ i, (N : F) * (D : F) ^ 2 * (w i : F) * ((D : F) * y i))]
    · congr 1
      simp only [dotProduct, vecMul, Pi.add_apply, Finset.sum_mul, Finset.sum_div]
      rw [add_add_add_comm]
      congr 1 <;> rw [← Finset.sum_add_distrib]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    · refine add_mem (sum_mem fun j _ => sum_mem fun i _ => mul_mem (mul_mem h2 (hβ i j))
        (add_mem (add_mem (mul_mem (mul_mem hN' (w i).2) (hX j)) (mul_mem (mul_mem hN' (w j).2) (hX i)))
          (mul_mem (mul_mem (mul_mem (mul_mem hN' hN') (pow_mem hD' 4)) (w i).2) (w j).2)))
        (sum_mem fun i _ => mul_mem (mul_mem (mul_mem hN' (pow_mem hD' 2)) (w i).2) (hy i))

theorem lemma43_of {𝓕 : Frames F S0 n} {b0 b1 ς κ : ℝ} (𝒟 : Data 𝓕 b0 b1 ς κ)
    {fr : CellEstimates.Frames S0 n 𝓕.Lag} (hc : Compat 𝓕 fr) : CellEstimates.FrameIndicatorProperties fr 𝒟.Ω := by
  refine ⟨fun r' N y hN => ?_, ?_⟩
  · have hN0 : (N : F) ≠ 0 := hN.coe_ne_zero
    have e : (∀ i, ∃ z ∈ CellEstimates.SIntegerRing₂ S0, y i = r' i + N * z) ↔ ∀ i, (y i - r' i) / (N : F) ∈ SIntegerRing F S0 :=
      forall_congr' fun i => ⟨fun ⟨z, hz, e⟩ => by
        rwa [e, add_sub_cancel_left, mul_div_cancel_left₀ _ hN0],
        fun hz => ⟨_, hz, by field_simp; ring⟩⟩
    rw [hc.2.2, 𝒟.ΩX r' N y hN, e]
    exact ⟨fun h => if_pos h, fun h => if_neg h⟩
  · obtain ⟨e0, C, he, h⟩ := 𝒟.l43
    refine ⟨e0, C, he, fun L r' N N' y hN hN' hd hr => ?_⟩
    have := h N N' hN' hd r' hr L y
    rwa [absR_eq hN, absR_eq hN'] at this
end AdelicSymplecticBasics
