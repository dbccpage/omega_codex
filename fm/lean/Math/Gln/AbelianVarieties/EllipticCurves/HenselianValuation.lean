import Gln.AbelianVarieties.EllipticCurves.MaximalUnramifiedSubfield
import Gln.ForMathlib.Compatibility.MemLp

namespace Map
open Polynomial IsLocalRing WeierstrassCurve
open scoped Classical
variable {F Ω Γ : Type*} [Field F] [Field Ω] [Algebra F Ω] [LinearOrderedCommGroupWithZero Γ]
  {w : Valuation Ω Γ} [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]

lemma mem_aroots_minpoly {x r : Ω} : r ∈ (minpoly F x).aroots Ω ↔ ∃ σ : Gal(Ω/F), σ x = r := by
  have : IsAlgClosure F Ω := ⟨‹_›, ‹_›⟩
  rw [mem_aroots, and_iff_right (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))]
  refine ⟨minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x), ?_⟩
  rintro ⟨σ, rfl⟩
  simp [aeval_algEquiv]

variable (hmax : IsMaxUnram F w) (harch : ∀ c x : Ω, w c < 1 → x ≠ 0 → ∃ n, w c ^ n < w x)
include hmax harch

open IntermediateField in
lemma IsMaxUnram.mem_range {y : Ω}
    (hs : IsSeparable F y) (h : ∀ σ : Gal(Ω/F), σ y = y ∨ w (σ y) < w y) :
    y ∈ (algebraMap F Ω).range := by
  obtain rfl | h0 := eq_or_ne y 0
  · exact zero_mem _
  have hi := hs.isIntegral
  have := adjoin.finiteDimensional hi
  have := (isSeparable_adjoin_simple_iff_isSeparable F Ω).2 hs
  have hy : 0 < w y := by simpa [pos_iff_ne_zero]
  have key (α : F⟮y⟯) (α0 : α ≠ 0) : ∀ᶠ n in Filter.atTop, ∃ k, w α * w y ^ n = w (algebraMap F Ω k) := by
    have (σ : F⟮y⟯ →ₐ[F] Ω) : ∀ᶠ n in Filter.atTop, σ ≠ F⟮y⟯.val →
        w (σ (α * AdjoinSimple.gen F y ^ n)) < w α * w y ^ n := by
      obtain ⟨τ, hτ⟩ := (mem_aroots_minpoly (F := F) (x := y) (r := σ (AdjoinSimple.gen F y))).1 (by
        simp [minpoly.ne_zero hi, aeval_algHom_apply, aeval_gen_minpoly])
      obtain e | e := hτ ▸ h τ
      · exact .of_forall fun n hσ => (hσ ((adjoin.powerBasis hi).algHom_ext e)).elim
      obtain ⟨n, hn⟩ := harch (σ (AdjoinSimple.gen F y) / y) (α / σ α)
        (by rwa [map_div₀, div_lt_one₀ hy]) (by simpa)
      filter_upwards [Filter.eventually_ge_atTop n] with m hm _
      have := (pow_le_pow_right_of_le_one' (by rw [map_div₀, div_le_one₀ hy]; exact e.le) hm).trans_lt hn
      rwa [map_div₀, map_div₀, div_pow, div_lt_div_iff₀ (pow_pos hy _) (by simpa [pos_iff_ne_zero]),
        mul_comm, ← map_pow, ← map_pow, ← map_mul, ← map_mul] at this
    filter_upwards [Filter.eventually_all.2 this] with n hn
    refine ⟨Algebra.trace F _ (α * AdjoinSimple.gen F y ^ n), ?_⟩
    rw [trace_eq_sum_embeddings Ω, w.map_sum_eq_of_lt (Finset.mem_univ F⟮y⟯.val)
      fun σ hσ => by simpa using hn σ (by simpa using hσ)]
    simp
  refine hmax y hi fun G _ _ => ?_
  rw [show aeval y G = (aeval (AdjoinSimple.gen F y) G).1 from
    aeval_algebraMap_apply Ω (AdjoinSimple.gen F y) G]
  generalize aeval (AdjoinSimple.gen F y) G = α
  obtain rfl | e := eq_or_ne α 0
  · exact ⟨0, by simp⟩
  obtain ⟨n, ⟨k, hk⟩, k', hk'⟩ := ((key _ e).and (key 1 one_ne_zero)).exists
  refine ⟨k / k', ?_⟩
  rw [map_div₀, map_div₀, ← hk, ← hk']
  simp [h0]

theorem IsMaxUnram.val_map_lt_one (σ : Gal(Ω/F)) {x : Ω} (hx : w x < 1) : w (σ x) < 1 := by
  wlog hs : IsSeparable F x generalizing x
  · obtain ⟨q, hq⟩ := ExpChar.exists F
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure F Ω) q x
    have hq := (expChar_pow_pos F q n).ne'
    have := this (x := x ^ q ^ n) (by rwa [map_pow, pow_lt_one_iff hq]) (hy ▸ y.2)
    rwa [map_pow, map_pow, pow_lt_one_iff hq] at this
  obtain rfl | h0 := eq_or_ne x 0
  · simp
  let S := ((minpoly F x).aroots Ω).toFinset
  have hS {r} : r ∈ S ↔ ∃ τ : Gal(Ω/F), τ x = r := Multiset.mem_toFinset.trans mem_aroots_minpoly
  obtain ⟨x₀, hx₀, hm⟩ := S.exists_max_image w ⟨x, hS.2 ⟨1, rfl⟩⟩
  let T := S.filter (w · = w x₀)
  have hT {r} (hr : r ∈ T) : ∃ τ : Gal(Ω/F), τ x = r := hS.1 (Finset.mem_filter.1 hr).1
  have key (τ : Gal(Ω/F)) : (∀ r ∈ T, τ r ∈ T) ∨ w (τ (∏ r ∈ T, r)) < w (∏ r ∈ T, r) := by
    have hτ (r) (hr : r ∈ T) : τ r ∈ S := have ⟨ρ, e⟩ := hT hr; hS.2 ⟨τ * ρ, congrArg τ e⟩
    refine or_iff_not_imp_left.2 fun H => ?_
    push Not at H
    simp only [map_prod]
    refine Finset.prod_lt_prod₀ (fun r hr => ?_)
      (fun r hr => (hm _ (hτ r hr)).trans_eq (Finset.mem_filter.1 hr).2.symm)
      (H.imp fun r hr => ⟨hr.1, ((hm _ (hτ r hr.1)).lt_of_ne fun e =>
        hr.2 (Finset.mem_filter.2 ⟨hτ r hr.1, e⟩)).trans_eq (Finset.mem_filter.1 hr.1).2.symm⟩)
    obtain ⟨ρ, rfl⟩ := hT hr
    simpa [zero_lt_iff]
  obtain ⟨a, ha⟩ := hmax.mem_range harch (y := ∏ r ∈ T, r)
    (prod_mem (S := separableClosure F Ω) fun r hr => by
      obtain ⟨ρ, rfl⟩ := hT hr
      exact hs.map (ρ : Ω →ₐ[F] Ω) ρ.injective)
    fun τ => (key τ).imp_left fun h => by
      rw [map_prod, ← Finset.prod_image (f := fun r => r) τ.injective.injOn,
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 h)
          (Finset.card_image_of_injective _ τ.injective).ge]
  obtain ⟨ρ, rfl⟩ := hS.1 hx₀
  have e (τ : Gal(Ω/F)) : w (τ x) = w (ρ x) := by
    have := (key (τ * ρ⁻¹)).resolve_right (by simp [← ha]) _ (Finset.mem_filter.2 ⟨hx₀, rfl⟩)
    simpa using (Finset.mem_filter.1 this).2
  exact ((e σ).trans (e 1).symm).trans_lt hx

end Map
