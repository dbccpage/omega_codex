import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.WeierstrassDivision

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries Filter Topology

noncomputable section

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

def hasWeierstrassDegree (g : MvPowerSeries (Fin 1) F) (s : ℕ) : Prop :=
  g ≠ 0 ∧ ‖coeff (Finsupp.single 0 s) g‖ = polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) g ∧
    ∀ t : Fin 1 →₀ ℕ, s < t 0 → ‖coeff t g‖ < polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) g

theorem norm_coeff_le_polyradiusGaussNorm_one {g : MvPowerSeries (Fin 1) F} (hg : g ∈ polyradiusTateAlgebra F 1 (fun _ => 1))
    (t : Fin 1 →₀ ℕ) : ‖coeff t g‖ ≤ polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) g := by
  simpa [fin_one_prod_one_pow] using norm_coeff_mul_le_polyradiusGaussNorm hg t

theorem hasWeierstrassDegree_exists {g : MvPowerSeries (Fin 1) F} (hg : g ∈ polyradiusTateAlgebra F 1 (fun _ => 1))
    (hg0 : g ≠ 0) : ∃ s, hasWeierstrassDegree g s := by
  have hrh : ∀ i : Fin 1, (0 : ℝ) < (fun _ : Fin 1 => (1 : ℝ)) i := fun _ => one_pos
  have hfin := attain_finite hrh hg hg0
  obtain ⟨t₀, ht₀⟩ := exists_norm_coeff_mul_eq_polyradiusGaussNorm hrh hg hg0
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun t => t 0)
    ⟨t₀, by simpa using ht₀⟩
  refine ⟨i 0, hg0, ?_, fun t ht => ?_⟩
  · rw [← finsupp_fin_one_eq_single₃ i]
    simpa [fin_one_prod_one_pow] using hi
  · refine lt_of_le_of_ne (norm_coeff_le_polyradiusGaussNorm_one hg t) fun heq => ?_
    have := hmax t (by simpa [fin_one_prod_one_pow] using heq)
    omega

theorem tateAlgebra_weierstrass_division [CompleteSpace F] {g : MvPowerSeries (Fin 1) F}
    (hg : g ∈ polyradiusTateAlgebra F 1 (fun _ => 1)) {s : ℕ} (hs : hasWeierstrassDegree g s)
    {f : MvPowerSeries (Fin 1) F} (hf : f ∈ polyradiusTateAlgebra F 1 (fun _ => 1)) :
    ∃ q ∈ polyradiusTateAlgebra F 1 (fun _ => 1), ∃ r ∈ polyradiusTateAlgebra F 1 (fun _ => 1),
      (∀ t : Fin 1 →₀ ℕ, s ≤ t 0 → coeff t r = 0) ∧ f = q * g + r := by
  obtain ⟨hg0, hgs, hglt⟩ := hs
  set c := coeff (Finsupp.single 0 s) g with hcdef
  have hgpos : 0 < polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) g :=
    polyradiusGaussNorm_pos (fun _ => one_pos) hg hg0
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hgs; linarith
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hCT : (MvPowerSeries.C c⁻¹ : MvPowerSeries (Fin 1) F) ∈ polyradiusTateAlgebra F 1 (fun _ => 1) :=
    MvPowerSeries.isRestricted_C _ _
  set g' := MvPowerSeries.C c⁻¹ * g with hg'def
  have hcoeff : ∀ t, coeff t g' = c⁻¹ * coeff t g := fun t => MvPowerSeries.coeff_C_mul t g c⁻¹
  have hg'T : g' ∈ polyradiusTateAlgebra F 1 (fun _ => 1) := mul_mem hCT hg
  have hnorm : ∀ t, ‖coeff t g'‖ = ‖coeff t g‖ / ‖c‖ := by
    intro t; rw [hcoeff, norm_mul, norm_inv]; ring
  have hg1 : coeff (Finsupp.single 0 s) g' = 1 := by
    rw [hcoeff]; exact inv_mul_cancel₀ hc0
  have hgb : ∀ t, ‖coeff t g'‖ ≤ 1 := by
    intro t; rw [hnorm, div_le_one hcpos, hgs]; exact norm_coeff_le_polyradiusGaussNorm_one hg t
  obtain ⟨δ, hδ0, hδ1, hgδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ t : Fin 1 →₀ ℕ, s < t 0 → ‖coeff t g'‖ ≤ δ := by
    have hE : {t | ¬ ‖coeff t g'‖ < 1 / 2}.Finite :=
      Filter.eventually_cofinite.mp
        (((isRestricted_one_iff_tendsto_norm_coeff g').mp hg'T).eventually (gt_mem_nhds (by norm_num)))
    set E := hE.toFinset.filter (fun t : Fin 1 →₀ ℕ => s < t 0) with hEdef
    rcases E.eq_empty_or_nonempty with hE0 | hEne
    · refine ⟨1 / 2, by norm_num, by norm_num, fun t ht => ?_⟩
      by_contra h
      have hmem : t ∈ E := by
        rw [hEdef, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h' => h h'.le, ht⟩
      rw [hE0] at hmem
      simp at hmem
    · obtain ⟨m, hm, hmax⟩ := E.exists_max_image (fun t => ‖coeff t g'‖) hEne
      have hmE : s < m 0 := (Finset.mem_filter.mp hm).2
      have hm1 : ‖coeff m g'‖ < 1 := by
        rw [hnorm, div_lt_one hcpos, hgs]; exact hglt m hmE
      refine ⟨max (1 / 2) ‖coeff m g'‖, by positivity, max_lt (by norm_num) hm1,
        fun t ht => ?_⟩
      by_cases h : ‖coeff t g'‖ < 1 / 2
      · exact h.le.trans (le_max_left _ _)
      · refine (hmax t ?_).trans (le_max_right _ _)
        rw [hEdef, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨h, ht⟩
  obtain ⟨q, hq, r, hr, hrs, hfqr⟩ := div_normalised hg'T hg1 hgb hgδ hδ0 hδ1 hf
  refine ⟨q * MvPowerSeries.C c⁻¹, mul_mem hq hCT, r, hr, hrs, ?_⟩
  rw [hfqr, hg'def]
  ring

theorem tateAlgebraOneVarPrincipalIdealDomain_thm (F₁ : Type*) [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
    [CompleteSpace F₁] : tateAlgebraOneVarPrincipalIdealDomain F₁ := by
  have hdom : IsDomain (MvPowerSeries (Fin 1) F₁) := NoZeroDivisors.to_isDomain _
  refine ⟨inferInstance, ⟨fun I => ?_⟩⟩
  classical
  by_cases hI : I = ⊥
  · rw [hI]; exact inferInstance
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hex : ∃ s, ∃ y ∈ I, hasWeierstrassDegree (y : MvPowerSeries (Fin 1) F₁) s := by
    obtain ⟨s, hs⟩ := hasWeierstrassDegree_exists x.2 (fun h => hx0 (Subtype.ext h))
    exact ⟨s, x, hxI, hs⟩
  obtain ⟨y, hyI, hy⟩ := Nat.find_spec hex
  refine ⟨⟨y, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hyI)⟩⟩
  intro f hf
  obtain ⟨q, hq, r, hr, hrs, hfqr⟩ := tateAlgebra_weierstrass_division y.2 hy f.2
  have hrI : (⟨r, hr⟩ : tateAlgebraEqualRadius F₁ 1 1) ∈ I := by
    have e : (⟨r, hr⟩ : tateAlgebraEqualRadius F₁ 1 1) = f - ⟨q, hq⟩ * y := by
      apply Subtype.ext
      change r = (f : MvPowerSeries (Fin 1) F₁) - q * y
      rw [hfqr]; ring
    rw [e]
    exact I.sub_mem hf (I.mul_mem_left _ hyI)
  by_cases hr0 : r = 0
  · rw [Ideal.mem_span_singleton']
    refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
    change q * (y : MvPowerSeries (Fin 1) F₁) = f
    rw [hfqr, hr0, add_zero]
  · obtain ⟨s', hs'⟩ := hasWeierstrassDegree_exists hr hr0
    have hlt : s' < Nat.find hex := by
      by_contra hle
      have h0 := hrs (Finsupp.single 0 s') (by simpa using not_lt.mp hle)
      have hpos := polyradiusGaussNorm_pos (fun _ => one_pos) hr hr0
      have h1 := hs'.2.1
      rw [h0, norm_zero] at h1
      linarith
    exact (Nat.find_min hex hlt ⟨⟨r, hr⟩, hrI, hs'⟩).elim

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
