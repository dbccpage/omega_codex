import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL)
open AbsoluteGrothendieck.L0 (Qb)

theorem u3_of (_rc : ReductionBasicStatement) (_rf : ReductionExists) (_hs : HS) (_rk : RiemannRochWithForms) (_pb : CurvePullbackStatement) (_rd : ReductionDivisorsAndGenus) (u1 : U1) (u2 : U2) : U3 := by
  intro p _ F _ _ v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ σ0 b0 hb0
  by_contra hne
  obtain ⟨hSm', _⟩ := u1 p F v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ
  obtain ⟨_, hU2⟩ := u2 p F v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ
  obtain ⟨i1, i2, i3, _⟩ := hgn'
  have hxL : x ∈ L := hGd.1.1.1
  have hxL' : x ∈ L' := hLL hxL
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hxc : ∀ d : Qb p, 1 ≤ v (x - algebraMap _ F d) := fun d => by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq d (Nat.pos_of_ne_zero hp0)
    have := hGd.1.1.2.2 (algebraMap _ F r) (L.algebraMap_mem r)
    rwa [← map_pow, hr] at this
  have hx1 : v x = 1 := le_antisymm hGd.1.1.2.1 (by simpa using hxc 0)
  have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx1; exact zero_ne_one hx1
  have hu : ∀ c d : Qb p, ‖c + d‖ ≤ max ‖c‖ ‖d‖ := fun c d => by
    rw [← hc, ← hc, ← hc, map_add]; exact hv _ _
  have hvs : ∀ a b : F, v a < 1 → v b < 1 → v (a - b) < 1 := fun a b ha hb => by
    rw [sub_eq_add_neg]
    exact lt_of_le_of_lt (hv _ _) (max_lt ha (by rw [v.map_neg]; exact hb))
  have hτc : ∀ (τ : F ≃ₐ[L] F) (c : Qb p), τ (algebraMap _ F c) = algebraMap _ F c := fun τ c =>
    τ.commutes ⟨_, L.algebraMap_mem c⟩
  have hle : ∀ z, IsIntegral (elementSubring p x) z → v z ≤ 1 := fun z hz =>
    (mem_normValuationSubring_iff hv).1 (mem_valuationSubring_of_isIntegral₆ hz (normValuationSubring hv) fun r => (Subring.closure_le (t := (normValuationSubring hv).toSubring)).2 (by
      rintro w (h | ⟨c, hc', rfl⟩)
      · rw [h]; exact (mem_normValuationSubring_iff hv).2 hx1.le
      · exact (mem_normValuationSubring_iff hv).2 (by rw [hc]; exact hc')) r.2)
  obtain ⟨e, he, he1, heg⟩ := hU2 x (Or.inl rfl) 1 L'.one_mem (fun W _ _ => one_mem _)
  obtain ⟨e', he', he1', heg'⟩ := hU2 x⁻¹ (Or.inr rfl) 1 L'.one_mem (fun W _ _ => one_mem _)
  have hbad : ¬ ∀ b ∈ L', v (σ0 b) = v b := fun h => hne (h b0 hb0)
  have hRL : ∀ r ∈ elementSubring p x, r ∈ L := fun r hr => u3_S_L L hxL r (u3_R_S x hr)
  have hτe : ∀ τ : F ≃ₐ[L] F, v (τ e) ≤ 1 := fun τ => hle _ (u3_conj L _ hRL τ he.2)
  have hs : σ0 e ∈ ModelChart L' x := ⟨(hσ σ0).1 e he.1, u3_conj L _ hRL σ0 he.2⟩
  have hsmall : ∀ τ : F ≃ₐ[L] F, v (τ (e * σ0 e)) < 1 := by
    intro τ
    rw [map_mul, map_mul]
    rcases heg τ with h1 | h1
    · rcases heg (τ * σ0) with h3 | h3
      · exact absurd (fun b hb => (h1 (σ0 b) ((hσ σ0).1 b hb)).symm.trans (h3 b hb)) hbad
      · exact mul_lt_one_of_nonneg_of_lt_one_right (hτe τ) (v.nonneg _) h3
    · exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) h1 (hτe (τ * σ0))
  have ve : v e = 1 := by
    have := d1_eq hv (a := 1) (b := e) (by rw [map_one, v.map_sub]; exact he1)
    rw [this, map_one]
  have e0 : e ≠ 0 := fun h => by rw [h, map_zero] at ve; exact zero_ne_one ve
  have a0 : e * σ0 e ≠ 0 := mul_ne_zero e0 ((map_ne_zero σ0).2 e0)
  obtain ⟨z, ⟨τ1, rfl⟩, hmax⟩ := Set.exists_max_image _ v (u3_fin L (e * σ0 e)) ⟨_, ⟨1, rfl⟩⟩
  have hval : ∀ a ∈ L', a ≠ 0 → ∃ l : Qb p, l ≠ 0 ∧ v a = ‖l‖ := by
    intro a ha ha0
    obtain ⟨N, ϖ, _, hA, _, hN⟩ := hSm'.2.1 {⟨a, ha⟩}
    obtain ⟨n, hn⟩ := (hN a (hA ⟨a, ha⟩ (Finset.mem_singleton_self _))).1 ha0
    exact ⟨ϖ ^ n, by rw [← norm_ne_zero_iff, norm_zpow, ← hn]; exact v.ne_zero_iff.2 ha0, by rw [norm_zpow, hn]⟩
  obtain ⟨l, hl0, hl⟩ := hval _ ((hσ τ1).1 _ (L'.mul_mem he.1 hs.1)) ((map_ne_zero τ1).2 a0)
  have hl1 : ‖l‖ < 1 := hl ▸ hsmall τ1
  have ha1 : l⁻¹ • (e * σ0 e) ∈ ModelChart L' x := by
    refine ⟨L'.smul_mem (L'.mul_mem he.1 hs.1), isIntegral_elementSubring_of_abs_conj_le_one hv L hxL (hGd.2.1 x (Or.inl rfl)) ?_ ?_⟩
    · refine isIntegral_of_forall_valuationSubring_mem fun W hW => ?_
      rw [Algebra.smul_def]
      exact mul_mem (hW ⟨_, Subring.subset_closure (Set.mem_insert_of_mem _ ⟨l⁻¹, rfl⟩)⟩)
        (mul_mem (mem_valuationSubring_of_isIntegral₆ he.2 W fun r => hW ⟨r.1, u3_R_S x r.2⟩) (mem_valuationSubring_of_isIntegral₆ hs.2 W fun r => hW ⟨r.1, u3_R_S x r.2⟩))
    · intro τ
      have := hmax _ ⟨τ, rfl⟩
      rw [hl] at this
      rw [Algebra.smul_def, map_mul, hτc, map_mul, hc, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hl0), mul_one]
      exact this
  obtain ⟨U, hU⟩ := u3_zero (⟨x, hxL'⟩ : L') (fun c h => by
    have h1 : x = algebraMap (Qb p) F c := by
      have h9 := congrArg (fun z : L' => (z : F)) h
      exact h9
    have := hxc c
    rw [h1, sub_self, map_zero] at this
    linarith)
  obtain ⟨ce, _, hce⟩ := u3_B_int L' hu U hxL' hU he
  obtain ⟨cs, _, hcs⟩ := u3_B_int L' hu U hxL' hU hs
  obtain ⟨c1, hc11, hc1⟩ := u3_B_int L' hu U hxL' hU ha1
  have hcst : ∀ c : Qb p, U.1.valuation (algebraMap _ L' c) ≤ 1 := fun c => (U.1.valuation_le_one_iff _).2 (U.2.1 c)
  have hrel : ce * cs = l * c1 := by
    by_contra h
    have h5 := u3_vc U (sub_ne_zero.2 h)
    have hS' : U.1.valuation (⟨σ0 e, hs.1⟩ : L') ≤ 1 := by
      have : (⟨σ0 e, hs.1⟩ : L') = (⟨σ0 e, hs.1⟩ - algebraMap _ L' cs) + algebraMap _ L' cs := by ring
      rw [this]
      exact (Valuation.map_add _ _ _).trans (max_le hcs.le (hcst cs))
    have e1 : algebraMap _ L' l * (⟨l⁻¹ • (e * σ0 e), ha1.1⟩ : L') = ⟨e, he.1⟩ * ⟨σ0 e, hs.1⟩ := Subtype.ext (by
      show algebraMap _ F l * (l⁻¹ • (e * σ0 e)) = e * σ0 e
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hl0, map_one, one_mul])
    have e2 : algebraMap _ L' (ce * cs - l * c1) =
        ((⟨l⁻¹ • (e * σ0 e), ha1.1⟩ : L') - algebraMap _ L' c1) * algebraMap _ L' l -
        (((⟨e, he.1⟩ : L') - algebraMap _ L' ce) * ⟨σ0 e, hs.1⟩ + ((⟨σ0 e, hs.1⟩ : L') - algebraMap _ L' cs) * algebraMap _ L' ce) := by
      rw [map_sub, map_mul, map_mul]
      linear_combination (-1 : L') * e1
    rw [e2] at h5
    have h6 : U.1.valuation (((⟨l⁻¹ • (e * σ0 e), ha1.1⟩ : L') - algebraMap _ L' c1) * algebraMap _ L' l -
        (((⟨e, he.1⟩ : L') - algebraMap _ L' ce) * ⟨σ0 e, hs.1⟩ + ((⟨σ0 e, hs.1⟩ : L') - algebraMap _ L' cs) * algebraMap _ L' ce)) < 1 := by
      refine Valuation.map_sub_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_)
      · rw [map_mul]; exact mul_lt_one_of_lt_of_le hc1 (hcst l)
      · rw [map_mul]; exact mul_lt_one_of_lt_of_le hce hS'
      · rw [map_mul]; exact mul_lt_one_of_lt_of_le hcs (hcst ce)
    rw [h5] at h6
    exact lt_irrefl _ h6
  have hprod : ‖ce‖ * ‖cs‖ < 1 := by
    rw [← norm_mul, hrel, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hl1 hc11
  obtain ⟨U0, c0, hc0, hxU0, heU0⟩ : ∃ (U0 : Place (Qb p) L') (c0 : Qb p), ‖c0‖ < 1 ∧
      U0.1.valuation (⟨x, hxL'⟩ : L') < 1 ∧ U0.1.valuation ((⟨e, he.1⟩ : L') - algebraMap _ L' c0) < 1 := by
    by_cases h : ‖ce‖ < 1
    · exact ⟨U, ce, h, hU, hce⟩
    · have h' : ‖cs‖ < 1 := by
        by_contra h2
        have := mul_le_mul (not_lt.1 h) (not_lt.1 h2) zero_le_one (norm_nonneg _)
        linarith
      let φ : L' →+* L' :=
        { toFun := fun z => ⟨σ0 z, (hσ σ0).1 z z.2⟩, map_one' := Subtype.ext (map_one σ0),
          map_mul' := fun a b => Subtype.ext (map_mul σ0 _ _), map_zero' := Subtype.ext (map_zero σ0),
          map_add' := fun a b => Subtype.ext (map_add σ0 _ _) }
      have hφs : Function.Surjective φ := fun z =>
        ⟨⟨σ0.symm z, (hσ σ0.symm).1 z z.2⟩, Subtype.ext (σ0.apply_symm_apply z)⟩
      have hφc : ∀ c : Qb p, φ (algebraMap _ L' c) = algebraMap _ L' c := fun c => Subtype.ext (hτc σ0 c)
      refine ⟨u3T U φ hφs hφc, cs, h', ?_, ?_⟩
      · rw [valuation_comap_place_lt_one_iff]
        have : φ ⟨x, hxL'⟩ = ⟨x, hxL'⟩ := Subtype.ext (σ0.commutes ⟨x, hxL⟩)
        rw [this]; exact hU
      · rw [valuation_comap_place_lt_one_iff, map_sub, hφc]; exact hcs
  have ht0 : e - algebraMap _ F c0 ∈ ModelChart L' x := ⟨L'.sub_mem he.1 (L'.algebraMap_mem c0), he.2.sub
    (isIntegral_algebraMap (x := (⟨_, Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c0, hc0.le, rfl⟩)⟩ : elementSubring p x)))⟩
  have h01 : v (e - algebraMap _ F c0 - 1) < 1 := by
    have : e - algebraMap _ F c0 - 1 = (e - 1) - algebraMap _ F c0 := by ring
    rw [this]; exact hvs _ _ he1 (by rw [hc]; exact hc0)
  have star := u3_star L' hv hc L hxL hxL' hx0 hGd.2.1 U0 hxU0 ht0 he' heU0 h01 he1' (fun σ => by
    rcases heg σ with h | h
    · exact Or.inl h
    · rcases heg' σ with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨by rw [map_sub, hτc]; exact hvs _ _ h (by rw [hc]; exact hc0), h'⟩)
  obtain ⟨gg, hg0, hgV⟩ := exists_denominator_regular_off_place U0 (⟨x, hxL'⟩ : L') (fun h => hx0 (congrArg Subtype.val h))
  obtain ⟨lg, hlg0, hlg⟩ := hval gg gg.2 (fun h => hg0 (Subtype.ext h))
  have v1 : v (algebraMap _ F lg⁻¹ * gg) = 1 := by
    rw [map_mul, hc, norm_inv, hlg, inv_mul_cancel₀ (norm_ne_zero_iff.2 hlg0)]
  obtain ⟨cg, hcg⟩ := star (algebraMap _ L' lg⁻¹ * gg) (fun V hV => mul_mem (V.2.1 _) (hgV V hV).1) v1.le
  obtain ⟨cf, hcf⟩ := star (algebraMap _ L' lg⁻¹ * (gg * ⟨x, hxL'⟩)) (fun V hV => mul_mem (V.2.1 _) (hgV V hV).2) (by
    show v (algebraMap _ F lg⁻¹ * (gg * x)) ≤ 1
    rw [← mul_assoc, map_mul, v1, hx1, one_mul])
  replace hcg : v (algebraMap _ F lg⁻¹ * gg - algebraMap _ F cg) < 1 := hcg
  replace hcf : v (algebraMap _ F lg⁻¹ * gg * x - algebraMap _ F cf) < 1 := by
    have : algebraMap _ F lg⁻¹ * gg * x = algebraMap _ F lg⁻¹ * (gg * x) := by ring
    rw [this]; exact hcf
  have vcg : ‖cg‖ = 1 := by
    have := d1_eq hv (a := algebraMap _ F lg⁻¹ * gg) (b := algebraMap _ F cg) (by rw [v1]; exact hcg)
    rw [hc, v1] at this; exact this
  have vcf : ‖cf‖ = 1 := by
    have h1 : v (algebraMap _ F lg⁻¹ * gg * x) = 1 := by rw [map_mul, v1, hx1, one_mul]
    have := d1_eq hv (a := algebraMap _ F lg⁻¹ * gg * x) (b := algebraMap _ F cf) (by rw [h1]; exact hcf)
    rw [hc, h1] at this; exact this
  have cg0 : algebraMap (Qb p) F cg ≠ 0 := fun h => by
    have := hc cg
    rw [h, map_zero, vcg] at this; exact zero_ne_one this
  have hfin := hxc (cf / cg)
  have e3 : algebraMap _ F lg⁻¹ * gg * (x - algebraMap _ F (cf / cg)) =
      (algebraMap _ F lg⁻¹ * gg * x - algebraMap _ F cf) -
        algebraMap _ F (cf / cg) * (algebraMap _ F lg⁻¹ * gg - algebraMap _ F cg) := by
    rw [map_div₀]; field_simp; ring
  have h7 : v (algebraMap _ F lg⁻¹ * gg * (x - algebraMap _ F (cf / cg))) < 1 := by
    rw [e3]
    refine hvs _ _ hcf ?_
    rw [map_mul, hc, norm_div, vcf, vcg, div_one, one_mul]; exact hcg
  rw [map_mul, v1, one_mul] at h7
  linarith
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
