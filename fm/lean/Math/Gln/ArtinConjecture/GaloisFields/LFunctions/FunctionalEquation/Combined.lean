import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.CompletedLFunction
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeromorphicConjFunctionalEquation
open ArtinGalois.Par

theorem prod_one_sub_mul_cpow_ne_zero {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ) (ϑ : ℝ) (hϑ : 0 < ϑ)
    (hqq : ∀ j, 2 ≤ qq j) (hα : ∀ j, ‖α j‖ ≤ (qq j : ℝ) ^ (-ϑ)) (u : ℂ) (hu : 0 < u.re) :
    ∏ j, (1 - α j * (qq j : ℂ) ^ (-u)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j _
  have hq : (1 : ℝ) < qq j := by exact_mod_cast (lt_of_lt_of_le one_lt_two (hqq j))
  have hq0 : 0 < qq j := by have := hqq j; omega
  have h1 : ‖α j * (qq j : ℂ) ^ (-u)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hq0]
    have a1 : (qq j : ℝ) ^ (-ϑ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
    have a2 : (qq j : ℝ) ^ ((-u).re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hq (by simp; linarith)
    have a3 : 0 ≤ (qq j : ℝ) ^ ((-u).re) := by positivity
    calc ‖α j‖ * (qq j : ℝ) ^ ((-u).re) ≤ (qq j : ℝ) ^ (-ϑ) * (qq j : ℝ) ^ ((-u).re) :=
          mul_le_mul_of_nonneg_right (hα j) a3
      _ < 1 * 1 := mul_lt_mul'' a1 a2 (by positivity) a3
      _ = 1 := one_mul 1
  intro h
  have : α j * (qq j : ℂ) ^ (-u) = 1 := by linear_combination -h
  rw [this, norm_one] at h1
  exact lt_irrefl _ h1


theorem right_eq {m J : ℕ} (x linv Lhv Pm : Fin m → ℂ) (G Ls : ℂ) (α : Fin J → ℂ) (qq : Fin J → ℕ)
    (u : ℂ) (hLh : ∀ i, Lhv i = x i / linv i) (hxL : Ls = ∏ i, (x i * Pm i))
    (hP : ∏ i, Pm i = ∏ j, (1 - α j * (qq j : ℂ) ^ (-u))) (hG : G * ∏ i, linv i = 1)
    (hPne : ∏ j, (1 - α j * (qq j : ℂ) ^ (-u)) ≠ 0) :
    ∏ i, Lhv i = G * (∏ j, (1 - α j * (qq j : ℂ) ^ (-u))⁻¹) * Ls := by
  rw [Finset.prod_inv_distrib]
  have hIne : ∏ i, linv i ≠ 0 := by
    intro h; rw [h, mul_zero] at hG; exact zero_ne_one hG
  have hGP : G = (∏ i, linv i)⁻¹ := eq_inv_of_mul_eq_one_left hG
  rw [Finset.prod_congr rfl (fun i _ => hLh i), hxL, Finset.prod_mul_distrib, hP,
    Finset.prod_div_distrib, hGP]
  field_simp

theorem main : ArtinGalois.FamilyConductorBounds.CompletedFEOfFixedDualMatch := by
  intro hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 htemperedMember hyp269 hDC hEps hEM hEL
  intro k k' L K _ _ _ _ hS T Tw hB hd
  obtain ⟨a, ε, r, hL⟩ := hSubgroupTreeOfCharts.llc.2.2.1
  obtain ⟨Bv, hBs, hBn, hBae, e₁, hEM'⟩ :=
    hEM htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 k k' L K hS T Tw hB hd a ε r hL
  obtain ⟨Gs, J₀, ϑ, κ, qmax, hGs, hϑ, e₂, hEL'⟩ :=
    hEL htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 k k' L K hS T Tw hB hd a ε r hL Bv hBs hBn hBae
  refine ⟨Gs, J₀, ϑ, κ, qmax, hGs, hϑ, max e₁ e₂, fun e he t ht => ?_⟩
  obtain ⟨SK, m, c, η, SKp, hinj, hBC, hfam, hSKp, Φ, hΦ, hmatch⟩ := hEM' e (le_of_max_le_left he) t ht
  obtain ⟨⟨J, α, qq, hJ, hqq, hqmax, hα, hprod⟩, ⟨D, cD, hD, hcD, hQb⟩, ⟨μ, hμ, hGam⟩, hdual, hreg⟩ :=
    hEL' e (le_of_max_le_right he) t ht SK m c η SKp hinj hBC hfam hSKp Φ hΦ hmatch
  choose η' hη' using hdual
  have hFEi : ∀ i, FamilySelfFunctionalEquation ε (η i) := fun i =>
    hyp269 a ε r hL K (SK.f (c i)) Bv (η i) (hfam i).1 hBs (hfam i).2
  have hev := Filter.eventually_all.2 fun i => hFEi i D Φ (η' i) hD hΦ (hη' i)
  obtain ⟨S, hS'⟩ := hev.exists
  choose Λi Λi' hΛ using hS'
  have hDCi := fun i => hDC a ε r hL K (SK.f (c i)) Bv (η i) (η' i) (hfam i).1 hBs (hfam i).2 (hη' i)
  have hI0 : ∀ i, invLFactorInfinite (η i) (1 / 2 + 1) ≠ 0 := fun i h => by
    have h1 := hGam 1 (by norm_num)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero] at h1
    exact zero_ne_one h1
  have hfm := fun i => fam_main ε D Φ (η i) (η' i) S (Λi i) (Λi' i) (hΛ i).1 (hΛ i).2.1
    (hΛ i).2.2.1 (hΛ i).2.2.2.1 (hΛ i).2.2.2.2 (fun v s => (hDCi i).1 v (Φ v) s) (hDCi i).2
    (hreg i).1 (1 / 2 + 1) (hI0 i) (fun v => ((hreg i).2 v).1) (fun v => ((hreg i).2 v).2)
  choose x0 hx0 using fun i => (hfm i).2.1
  have hb : ∀ i v, ∃ b : ℂ, ∀ s, ((η i).fin v).eps ε (Φ v) (D v).ψ s = b * ((LocalCorrespondence.lf v).q : ℂ) ^
      (-((((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η i).fin v) : ℤ) + (η i).n * cD v : ℤ) : ℂ) * s)) :=
    fun i v => hEps a ε r hL (LocalCorrespondence.lf v) (D v) (η i).n ((η i).fin v) (Φ v) (cD v) (hΦ v) (hcD v)
  choose b hb using hb
  have hqq2 : ∀ j, 2 ≤ qq j := by
    intro j
    obtain ⟨p, l, hp, hl, hql, -⟩ := hqq j
    rw [hql]
    exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hP1 := (hQb S).1
  have hP2 := (hQb S).2
  rw [← Finset.prod_product'] at hP1 hP2
  refine ⟨Real.sqrt (∏ p ∈ Finset.univ ×ˢ S, ((LocalCorrespondence.lf p.2).q : ℝ) ^
      ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η p.1).fin p.2) : ℤ) + (η p.1).n * cD p.2)), μ, J, α, qq,
    (∏ p ∈ Finset.univ ×ˢ S, b p.1 p.2 * ((LocalCorrespondence.lf p.2).q : ℂ) ^
      (-((((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η p.1).fin p.2) : ℤ) + (η p.1).n * cD p.2 : ℤ) : ℂ) / 2))) *
      ∏ i, epsilonInfinite (η i),
    fun u => ∏ i, CompletedFamilyLFunction Φ S (η i) (Λi i) (1 / 2 + u), 1 + ∑ i, |x0 i|, hμ, ?_, ?_, hJ, hqq, hqmax, hα,
    ?_, ?_, ?_⟩
  · exact Real.one_le_sqrt.2 hP1
  · rw [Real.sq_sqrt (le_trans zero_le_one hP1)]
    exact hP2
  · have hmi : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        MeromorphicOn (fun u => CompletedFamilyLFunction Φ S (η i) (Λi i) (1 / 2 + u)) Set.univ := by
      intro i _ z _
      exact ((hfm i).1 (1 / 2 + z) trivial).comp_analyticAt (g := fun u => 1 / 2 + u) (by fun_prop)
    have := MeromorphicOn.prod hmi
    simpa [Finset.prod_fn] using this
  · intro u hu
    have hsum : 0 ≤ ∑ i, |x0 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hu1 : 1 < u.re := by linarith
    obtain ⟨x, hxp, hxL⟩ := hmatch u hu1
    have hLh : ∀ i, CompletedFamilyLFunction Φ S (η i) (Λi i) (1 / 2 + u) = x i / invLFactorInfinite (η i) (1 / 2 + u) := by
      intro i
      refine hx0 i (1 / 2 + u) ?_ (x i) (hxp i)
      have h1 : x0 i ≤ ∑ j, |x0 j| :=
        le_trans (le_abs_self _) (Finset.single_le_sum (fun j _ => abs_nonneg (x0 j)) (Finset.mem_univ i))
      simp
      linarith
    have hG := hGam u (by linarith)
    have hPne := prod_one_sub_mul_cpow_ne_zero α qq ϑ hϑ hqq2 hα u (by linarith)
    exact right_eq x (fun i => invLFactorInfinite (η i) (1 / 2 + u)) (fun i => CompletedFamilyLFunction Φ S (η i) (Λi i) (1 / 2 + u))
      (fun i => ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u)) _ _ α qq u hLh hxL (hprod u hu1) hG hPne
  · have hall := Filter.eventually_all.2 fun i => (hfm i).2.2
    filter_upwards [hall] with u hu
    rw [Finset.prod_congr rfl (fun i _ => hu i), map_prod, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
    have heps : ∏ i, ∏ v ∈ S, ((η i).fin v).eps ε (Φ v) (D v).ψ (1 / 2 + u) =
        (∏ p ∈ Finset.univ ×ˢ S, b p.1 p.2 * ((LocalCorrespondence.lf p.2).q : ℂ) ^
          (-((((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η p.1).fin p.2) : ℤ) + (η p.1).n * cD p.2 : ℤ) : ℂ) / 2))) *
        ((Real.sqrt (∏ p ∈ Finset.univ ×ˢ S, ((LocalCorrespondence.lf p.2).q : ℝ) ^
          ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η p.1).fin p.2) : ℤ) + (η p.1).n * cD p.2)) : ℝ) : ℂ) ^ (-(2 * u)) := by
      simp_rw [hb]
      rw [← Finset.prod_product' (f := fun i v => b i v * ((LocalCorrespondence.lf v).q : ℂ) ^
        (-((((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η i).fin v) : ℤ) + (η i).n * cD v : ℤ) : ℂ) * (1 / 2 + u))))]
      exact eps_mono (Finset.univ ×ˢ S) (fun p => b p.1 p.2) (fun p => (LocalCorrespondence.lf p.2).q)
        (fun p => localField_q_pos _) (fun p => (ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η p.1).fin p.2) : ℤ) + (η p.1).n * cD p.2) u
    rw [heps]
    ring

end ArtinGaloisProofs.MeromorphicConjFunctionalEquation
