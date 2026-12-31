import Gln.AnabelianGeometry.SectionConjecture.MovingPointSpecialisation.Places

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.MovingPointSpecialisation
open scoped IntermediateField Classical
open Polynomial

theorem resid {Ω Λ : Type} [Field Ω] [Field Λ] (z : Red Ω Λ) : ∃ (κ : Type) (_ : Field κ) (ρ : Red Ω κ) (j : κ →+* Λ),
    Function.Surjective ρ.r ∧ ρ.W = z.W ∧ ∀ a b, ρ.Sends a b → z.Sends a (j b) := by
  let ρ : Red Ω (IsLocalRing.ResidueField z.W) := ⟨z.W, IsLocalRing.residue z.W, fun x => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.coe_mem_nonunits_iff]⟩
  obtain ⟨j, hj⟩ := factor (R := ρ) IsLocalRing.residue_surjective z rfl
  exact ⟨_, _, ρ, j, IsLocalRing.residue_surjective, rfl, hj⟩

section agree
variable {B F Λ : Type} [CommRing B] [Field F] [Field Λ] [Algebra B F]

theorem denom (E : Red F Λ) {a : F} (ha : a ∈ E.W) (m : ℕ) : ∀ p : (integralClosure B F)[X], p.natDegree ≤ m → aeval a p = 0 →
    (∃ i, ¬ E.Sends (p.coeff i : F) 0) → ∃ n : F, IsIntegral B n ∧ IsIntegral B (n * a) ∧ ¬ E.Sends n 0 := by
  have lead (p : (integralClosure B F)[X]) (hp : aeval a p = 0) : IsIntegral B ((p.leadingCoeff : F) * a) :=
    isIntegral_trans (A := integralClosure B F) _ (isIntegral_leadingCoeff_smul p a hp)
  induction m with
  | zero =>
    rintro p hd hp ⟨i, hi⟩
    refine ⟨p.leadingCoeff, p.leadingCoeff.2, lead p hp, fun h => hi ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rwa [leadingCoeff, Nat.le_zero.1 hd] at h
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h0)]; exact zero
  | succ m ih =>
    rintro p hd hp ⟨i, hi⟩
    by_cases hc : E.Sends (p.leadingCoeff : F) 0
    swap
    · exact ⟨p.leadingCoeff, p.leadingCoeff.2, lead p hp, hc⟩
    rcases hd.lt_or_eq with hd | hd
    · exact ih p (Nat.lt_succ_iff.1 hd) hp ⟨i, hi⟩
    obtain ⟨α, hα⟩ := ex ha
    have hca : E.Sends ((p.leadingCoeff : F) * a) 0 := by simpa using mul hc hα
    refine ih (p.eraseLead + monomial m ⟨_, lead p hp⟩) ?_ ?_ ⟨i, fun h => hi ?_⟩
    · refine natDegree_add_le_of_degree_le ?_ (natDegree_monomial_le _)
      have := eraseLead_natDegree_le p
      omega
    · rw [← eraseLead_add_monomial_natDegree_leadingCoeff p, map_add, aeval_monomial, hd] at hp
      rw [map_add, aeval_monomial, ← hp]
      congr 1
      change (p.leadingCoeff : F) * a * a ^ m = (p.leadingCoeff : F) * a ^ (m + 1)
      ring
    · have hi' : i ≠ p.natDegree := by rintro rfl; exact hi hc
      rw [coeff_add, eraseLead_coeff_of_ne _ hi', coeff_monomial] at h
      split_ifs at h
      · simpa using sub h hca
      · simpa using h

theorem agree [IsDomain B] [IsPrincipalIdealRing B] [FaithfulSMul B F] [Algebra.IsAlgebraic B F] (E E' : Red F Λ)
    (h : ∀ a, IsIntegral B a → ∃ b, E.Sends a b ∧ E'.Sends a b) (a : F) (b : Λ) (hab : E.Sends a b) : E'.Sends a b := by
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := B) a
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range p.coeff))).principal
  obtain ⟨q, rfl⟩ : C d ∣ p := (C_dvd_iff_dvd_coeff d p).2 fun i =>
    Ideal.mem_span_singleton.1 (by
      have : p.coeff i ∈ Ideal.span (Set.range p.coeff) := Ideal.subset_span ⟨i, rfl⟩
      rwa [hd] at this)
  have hd0 : d ≠ 0 := by rintro rfl; simp at hp0
  have hq : aeval a q = 0 := by simpa [hd0] using hp
  have hu : ∃ i, ¬ E.Sends (algebraMap B F (q.coeff i)) 0 := by
    by_contra hn
    push Not at hn
    have h1 : ∀ c ∈ Ideal.span (Set.range (C d * q).coeff), ∃ e, c = d * e ∧ E.Sends (algebraMap B F e) 0 := by
      intro c hc
      induction hc using Submodule.span_induction with
      | mem c hc => obtain ⟨i, rfl⟩ := hc; exact ⟨_, coeff_C_mul _, hn i⟩
      | zero => exact ⟨0, by simp, by simpa using zero⟩
      | add _ _ _ _ h1 h2 =>
        obtain ⟨e, rfl, he⟩ := h1; obtain ⟨e', rfl, he'⟩ := h2
        exact ⟨e + e', by ring, by simpa using add he he'⟩
      | smul s _ _ h1 =>
        obtain ⟨e, rfl, he⟩ := h1
        obtain ⟨s', hs, -⟩ := h _ (isIntegral_algebraMap (x := s))
        exact ⟨s * e, by rw [smul_eq_mul]; ring, by simpa using mul hs he⟩
    obtain ⟨e, he, he'⟩ := h1 d (by rw [hd]; exact Submodule.mem_span_singleton_self d)
    obtain rfl : e = 1 := mul_left_cancel₀ hd0 (by rw [← he, mul_one])
    rw [map_one] at he'
    exact one_ne_zero (uniq one he')
  obtain ⟨n, hn, hna, hn0⟩ := denom (B := B) E hab.1 _ (q.map (algebraMap B _)) le_rfl (by rwa [aeval_map_algebraMap])
    (by obtain ⟨i, hi⟩ := hu; exact ⟨i, by rwa [coeff_map]⟩)
  obtain ⟨n', h1, h2⟩ := h _ hn
  obtain ⟨c, h3, h4⟩ := h _ hna
  have h5 : n' ≠ 0 := by rintro rfl; exact hn0 h1
  have h6 := div h3 h1 h5
  have h7 := div h4 h2 h5
  rw [mul_div_cancel_left₀ _ (ne_zero h1 h5)] at h6 h7
  rwa [uniq hab h6]
end agree

theorem const_unique {k F Ω F₁ Λ T : Type} [Field k] [Field F] [Field Ω] [Field F₁] [Field Λ] [Field T] [Algebra k F] [Algebra k Ω]
    [Algebra Ω F₁] [Algebra Λ T] {i₁ : F →+* F₁} (h₁ : IsConstExt k F Ω F₁ i₁) (z : Red Ω Λ) (i₂ : F →+* T)
    (hli : ∀ (n : ℕ) (b : Fin n → F), LinearIndependent k b → LinearIndependent Λ (i₂ ∘ b)) (Z Z' : Red F₁ T)
    (hz : ∀ a b, z.Sends a b → Z.Sends (algebraMap Ω F₁ a) (algebraMap Λ T b))
    (hz' : ∀ a b, z.Sends a b → Z'.Sends (algebraMap Ω F₁ a) (algebraMap Λ T b))
    (hF : ∀ a, Z.Sends (i₁ a) (i₂ a)) (hF' : ∀ a, Z'.Sends (i₁ a) (i₂ a)) (y : F₁) (y' : T) (hy : Z.Sends y y') : Z'.Sends y y' := by
  let β := Module.Basis.ofVectorSpace k F
  have hβ : LinearIndependent Λ (i₂ ∘ β) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hli _ (β ∘ Subtype.val ∘ s.equivFin.symm) (β.linearIndependent.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    exact (linearIndependent_equiv s.equivFin.symm).1 this
  have hspan : ∀ r ∈ Algebra.adjoin Ω (Set.range i₁), r ∈ Submodule.span Ω (Set.range (i₁ ∘ β)) := by
    intro r hr
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hr
    refine Submodule.span_le.2 ?_ hr
    intro c hc
    obtain ⟨a, rfl⟩ : c ∈ MonoidHom.mrange i₁ := Submonoid.closure_le.2 (fun _ h => h) hc
    rw [← β.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def, map_mul, h₁.comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have key : ∀ r ∈ Algebra.adjoin Ω (Set.range i₁), r ≠ 0 →
      ∃ (l : Ω) (u : F₁) (u' : T), r = algebraMap Ω F₁ l * u ∧ u' ≠ 0 ∧ Z.Sends u u' ∧ Z'.Sends u u' := by
    intro r hr hr0
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hspan r hr)
    have hc : c.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]; rintro rfl; simp at hr0
    obtain ⟨j₀, hj₀, hmax⟩ := c.support.exists_max_image (fun j => z.W.valuation (c j)) hc
    have h0 : c j₀ ≠ 0 := Finsupp.mem_support_iff.1 hj₀
    have hm : ∀ j, ∃ b, j ∈ c.support → z.Sends (c j / c j₀) b := by
      intro j
      by_cases hj : j ∈ c.support
      · obtain ⟨b, hb⟩ := ex (R := z) (x := c j / c j₀) (by
          rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
          exact div_le_one_of_le₀ (hmax j hj) zero_le)
        exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun h => (hj h).elim⟩
    choose μ hμ using hm
    refine ⟨c j₀, ∑ j ∈ c.support, algebraMap Ω F₁ (c j / c j₀) * i₁ (β j), ∑ j ∈ c.support, algebraMap Λ T (μ j) * i₂ (β j), ?_, ?_,
      sum _ fun j hj => mul (hz _ _ (hμ j hj)) (hF _), sum _ fun j hj => mul (hz' _ _ (hμ j hj)) (hF' _)⟩
    · rw [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ h0, Algebra.smul_def]; rfl
    · intro h
      have h1 := linearIndependent_iff'.1 hβ c.support μ (by simpa only [Algebra.smul_def, Function.comp_apply] using h) j₀ hj₀
      have h2 := hμ j₀ hj₀
      rw [div_self h0, h1] at h2
      exact one_ne_zero (uniq one h2)
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (h₁.top ▸ IntermediateField.mem_top : y ∈ _)
  by_cases h0 : r / s = 0
  · rw [h0] at hy ⊢; rw [uniq hy zero]; exact zero
  rw [div_eq_zero_iff, not_or] at h0
  obtain ⟨l, u, u', rfl, hu, h2, h2'⟩ := key r hr h0.1
  obtain ⟨m, v, v', rfl, hv, h3, h3'⟩ := key s hs h0.2
  rw [mul_div_mul_comm, ← map_div₀] at hy ⊢
  have h4 := div h2 h3 hv
  have h5 := div hy h4 (div_ne_zero hu hv)
  rw [mul_div_cancel_right₀ _ (ne_zero h4 (div_ne_zero hu hv))] at h5
  obtain ⟨b, hb⟩ := ex (R := z) (x := l / m) (by rw [← (over_of hz).1]; exact h5.1)
  rw [uniq hy (mul (hz _ _ hb) h4)]
  exact mul (hz' _ _ hb) (div h2' h3' hv)

theorem cont_of_comm {F L F' T : Type} [Field F] [Field L] [Field F'] [Field T] [Algebra F L] [Algebra F' T] [Algebra.IsIntegral F' T]
    (f : (T ≃ₐ[F'] T) →* (L ≃ₐ[F] L)) (u : L →+* T) (h : ∀ σ x, u (f σ x) = σ (u x)) : Continuous f := by
  refine continuous_of_continuousAt_one f fun N hN => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨E, hE, hN⟩ := hN
  let β := Module.finBasis F E
  have h1 : ∀ᶠ σ in nhds (1 : T ≃ₐ[F'] T), ∀ j, σ (u (β j)) = u (β j) :=
    Filter.eventually_all.2 fun j => (stabilizer_isOpen_of_isIntegral (K := F') (u (β j))).mem_nhds (one_mem _)
  refine Filter.mem_map.2 (Filter.mem_of_superset h1 fun σ hσ => hN ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h2 : (f σ).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := β.ext fun j => u.injective ((h σ _).trans (hσ j))
  exact LinearMap.congr_fun h2 ⟨x, hx⟩

theorem pf (F L : Type) [Field F] [Field L] [Algebra F L] [IsGalois F L] : Pf (L ≃ₐ[F] L) := {}

theorem trdeg_one {k F : Type} [Field k] [Field F] [Algebra k F] (h : IsCurve k F) : Algebra.trdeg k F = 1 := by
  obtain ⟨t, ht, hf⟩ := h.finite
  have h1 : IsTranscendenceBasis k ![t] := by
    rw [(algebraicIndependent_iff_transcendental.2 ht).isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    rw [show Set.range ![t] = {t} by simp]
    infer_instance
  simpa using h1.cardinalMk_eq_trdeg.symm

end SectionsAndComplements.FunctionField₂.MovingPointSpecialisation
