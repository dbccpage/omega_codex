import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.Steps

open NumberField Topology
open QuaternionForms (WeilGroup)
open QuaternionForms.Weil.Numbers
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

namespace GeneralLinearForms.Langlands
open GeneralLinearForms.Local

theorem s_deg' : St_deg := by
  intro p ι
  have inj : Function.Injective (res ι) := (QuaternionForms.Weil.restrict_injective ι).comp QuaternionForms.Local.gal_injective
  have mem (σ : GalQ) (x : 𝓞 Qbar) (N M : ℕ) : (σ • x) ^ N - x ^ M ∈ place ι ↔ ‖ι (σ x) ^ N - ι x ^ M‖ < 1 := by
    rw [mem_place, ← coe_smul]
    simp
  refine ⟨inj, fun f σ m hf => ⟨?_, ?_⟩, fun U hU => ?_⟩
  · rintro ⟨a, b, e, h⟩
    obtain ⟨s, hs⟩ := mem_range (ι := ι) (g := σ) fun x hx => by
      have := (place ι).add_mem (h x) ((place ι).pow_mem_of_mem hx _ (pow_pos (pow_pos p.2.pos f) a))
      rw [sub_add_cancel] at this
      have := mem_place.1 (Ideal.IsPrime.mem_of_pow_mem inferInstance _ this)
      rwa [← coe_smul]
    refine ⟨⟨(s, Multiplicative.ofAdd (f * m)), f * a, f * b, by simp [e, mul_sub, mul_comm], fun y hy => ?_⟩, rfl, hs⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 (mem_closure_int (τ := ι) (denseRange ι y) hy) 1 one_pos
    rw [dist_eq_norm] at hx
    have h1 := (mem σ x _ _).1 (h x)
    rw [← hs, QuaternionForms.PadicAbsoluteGaloisGroup.restrict_apply, ← pow_mul, ← pow_mul] at h1
    have x1 := norm_le_one ι x
    have h2 := QuaternionForms.PadicAbsoluteGaloisGroup.norm_pow_sub_le ((QuaternionForms.PadicAbsoluteGaloisGroup.norm_apply s y).trans_le hy) ((QuaternionForms.PadicAbsoluteGaloisGroup.norm_apply s _).trans_le x1) ((p : ℕ) ^ (f * b))
    rw [← map_sub, QuaternionForms.PadicAbsoluteGaloisGroup.norm_apply] at h2
    have h3 := QuaternionForms.PadicAbsoluteGaloisGroup.norm_pow_sub_le x1 hy ((p : ℕ) ^ (f * a))
    rw [norm_sub_rev (ι x)] at h3
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h2.trans_lt hx) h1)) (h3.trans_lt hx))
    rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this
  · rintro ⟨w, d, rfl⟩
    obtain ⟨a, b, e, h⟩ := w.2
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_one.2 hf
    have e' : ((f + 1 : ℕ) : ℤ) * (m + b) = (a + f * b : ℕ) := by
      have : ((f + 1 : ℕ) : ℤ) * m = a - b := d.symm.trans e
      rw [mul_add, this]
      push_cast
      ring
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (a := m + b) (nonneg_of_mul_nonneg_right (e' ▸ Int.natCast_nonneg _) (by positivity) )
    have e2 : (f + 1) * c = a + f * b := by rw [hc] at e'; exact_mod_cast e'
    refine ⟨c, b, by omega, fun x => (mem _ x _ _).2 ?_⟩
    have x1 := norm_le_one ι x
    have := (QuaternionForms.PadicAbsoluteGaloisGroup.norm_pow_sub_le ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) ((QuaternionForms.PadicAbsoluteGaloisGroup.norm_apply w.1.1 _).trans_le x1)))
      ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) x1)) ((p : ℕ) ^ (f * b))).trans_lt (h _ x1)
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← e2, show b + f * b = (f + 1) * b by ring, pow_mul (p : ℕ), pow_mul (p : ℕ)] at this
    rw [res_apply]
    exact this
  · have em := (((continuous_res ι).comp continuous_subtype_val).isClosedEmbedding (inj.comp (Subtype.val_injective (p := (· ∈ WeilGroup.inertia p))))).isInducing
    have hV : Subtype.val ⁻¹' U ∈ 𝓝 (1 : WeilGroup.inertia p) := continuous_subtype_val.continuousAt.preimage_mem_nhds hU
    rw [em.nhds_eq_comap] at hV
    obtain ⟨V, hV, sub⟩ := hV
    rw [show (res ι ∘ Subtype.val) (1 : WeilGroup.inertia p) = 1 from map_one _] at hV
    obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar V).1 hV
    let b := Module.finBasis ℚ E
    refine ⟨Finset.univ.image fun i => (b i : Qbar), fun w d h => sub (a := ⟨w, d⟩) (hE fun y => ?_)⟩
    exact LinearMap.congr_fun (b.ext (f₁ := (res ι w).toLinearMap ∘ₗ E.val.toLinearMap) (f₂ := E.val.toLinearMap) fun i => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) y

end GeneralLinearForms.Langlands
