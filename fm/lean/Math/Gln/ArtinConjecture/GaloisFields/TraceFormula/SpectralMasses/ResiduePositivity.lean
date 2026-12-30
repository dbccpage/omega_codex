import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMasses.PairSeriesAtZero
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.IsotypicProjection
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SpectralMassNewtonSums

section loc
open ArtinGalois ArtinGalois.Aut ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Par ArtinGaloisProofs.a12_l1d
open LocalCorrespondence (lf WD)
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem exists_rankinSelberg_self_ne_zero (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (f : RamanujanSelberg.Form k) (hf : IsNormalizedForm f)
    (hn : ArtinGalois.Pair.Near f f) :
    ∃ η E, IsRankinSelbergFamily r f f η ∧ IsFin η (fun s => (s - 1) ^ δ f f) E ∧ ∀ s : ℂ, 1 ≤ s.re → E s ≠ 0 := by
  have one : ∀ h : RamanujanSelberg.Form k, Sph h.φ → ∃ φ, OfForm r h φ := fun h hh => by
    obtain ⟨φ, θ, hθ, -⟩ := (hT.comp a ε r hL k (Par.single h) (fun _ => hh)).1
    exact ⟨θ (0 : Fin 1), hθ (0 : Fin 1)⟩
  obtain ⟨φ, hφ⟩ := one f hf.1
  obtain ⟨ψ', hd⟩ := ArtinGaloisProofs.LocalParameterResInd.ex_dual φ
  obtain ⟨η, ht⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ φ ψ'
  have hη : IsRankinSelbergFamily r f f η := ⟨φ, φ, ψ', hφ, hφ, hd, ht⟩
  have hR := hT.rankinSelbergFinitePart₂ a ε r hL k f f η hf.1 hf.1 hη
  obtain ⟨E, hE, -, hne⟩ := hR.2 0 ((ArtinGaloisProofs.a12_ht.tw_zero f f).2 hn)
  exact ⟨η, E, hη, by simpa [δ, if_pos hn] using hE, hne⟩

theorem loc_ex_self (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hN : ArtinGalois.BaseChangeIntermediate.NearPar) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (R : ℕ) {f : RamanujanSelberg.Form k}
    (hf : IsNormalizedForm f) (hfR : f.n ≤ R) (hn : ArtinGalois.Pair.Near f f) :
    ∃ η E Φ B G, IsRankinSelbergFamily r f f η ∧ Loc f f η E Φ (1 - 2 / ((R : ℝ) ^ 2 + 1)) B G ∧
      ∀ s : ℂ, 1 ≤ s.re → E s ≠ 0 := by
  obtain ⟨η, E, hη, hE, hne⟩ := exists_rankinSelberg_self_ne_zero hT hL f hf hn
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.a12_ht.exists_frobs (F := k) hT
  obtain ⟨hGd, hdim⟩ := ArtinGaloisProofs.a12_ht.rankinSelberg_gd_and_rank_le hT hL hf.1 hf.1 hfR hfR hη
  have hfin : {w : RamanujanSelberg.Pl k | ¬ (Aut.Unr w f.φ ∧ Aut.Unr w f.φ)}.Finite := by
    obtain ⟨φ, ψ, ψ', hφ, hψ, -⟩ := hη
    have h := ((φ.unr.mono fun w hw => ((hN a ε r hL k f φ hφ).2.2.1 w).1 hw).and
      (ψ.unr.mono fun w hw => ((hN a ε r hL k f ψ hψ).2.2.1 w).1 hw))
    exact Filter.eventually_cofinite.1 h
  let G : RamanujanSelberg.Pl k → Multiset ℂ := fun w => rt (η.fin w) (Φ w) - projectionDatum (PW.roots f w) (PW.roots f w)
  have hle := fun w => pairProducts_le_frobeniusRoots hT hN hL hf.1 hf.1 hη (hΦ w)
  refine ⟨η, E, Φ, hfin.toFinset, G, hη, ⟨hE, hΦ, sub_lt_self _ (by positivity), fun w => ?_, fun w c hc => ?_,
    fun w hw => ?_, fun w hw => hfin.mem_toFinset.1 hw⟩, hne⟩
  · exact (add_tsub_cancel_of_le (hle w).1).symm
  · obtain ⟨v, hv, hv0, he⟩ := exists_eigenvector_of_mem_frobeniusRoots _ _ hc
    exact ArtinGaloisProofs.a12_ht.norm_frobenius_eigenvalue_ker_monodromy_le (hGd w _ (hΦ w)) hv0 ((mem_inertiaInvariantKernel_iff _ _).1 hv).2 he
  · simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hw
    show _ - _ = 0
    rw [(hle w).2 hw.1 hw.2, tsub_self]
end loc

section res
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem rank_ge (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n : ℕ) (i : ArtinGalois.PW.Fam Tw)
    (τ : ArtinGalois.PW.Mem Tw i) (π : ArtinGalois.PW.Form k) (hm : ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses.Match T gc Tw n i τ π) : 1 ≤ (ArtinGalois.PW.base T).rank π := by
  show 1 ≤ π.out.1.n
  rw [hm.1]
  show 1 ≤ 2 * n + 1
  omega

theorem resPos : ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.ResPos := by
  intro hH k _ _ k' L K _ _ hS T gc hk n Tw hn hN i τ π hm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hNP, -, hT, -⟩ := hH
  have hr := rank_ge T gc Tw n i τ π hm
  obtain ⟨a, ε, r, hL⟩ := hT.llc.2.2.1
  have hf := π.out.2
  have hn' : ArtinGalois.Pair.Near π.out.1 π.out.1 := by
    have hiff : π = π ↔ ArtinGalois.Pair.Near π.out.1 π.out.1 := Quotient.out_equiv_out.symm
    exact hiff.1 rfl
  obtain ⟨η, E, Φ, B, G, -, hloc, hE1⟩ := loc_ex_self hT hNP hL π.out.1.n hf le_rfl hn'
  let g : ℂ → ℂ := fun z => E (1 + z) *
    (∏ w ∈ Tw.S, ArtinGaloisProofs.a12_l1d.pol (ArtinGaloisProofs.a12_l1d.projectionDatum (ArtinGalois.PW.roots π.out.1 w) (ArtinGalois.PW.roots π.out.1 w))
      (ArtinGaloisProofs.a12_l1d.uq w (1 + z))) * ∏ w ∈ B, ArtinGaloisProofs.a12_l1d.pol (G w) (ArtinGaloisProofs.a12_l1d.uq w (1 + z))
  have hgd : Differentiable ℂ g :=
    ((hloc.fin.1.comp (differentiable_id.const_add 1)).mul
      (Differentiable.fun_finsetProd fun w _ => ArtinGaloisProofs.a12_l1d.pol_diff _ w)).mul
      (Differentiable.fun_finsetProd fun w _ => ArtinGaloisProofs.a12_l1d.pol_diff _ w)
  have hgF : ∀ z : ℂ, 0 < z.re →
      g z = z * D (sh ((W0 T Tw n gc).dat π) z) (st ((W0 T Tw n gc).dat π)) := by
    intro z hz
    have hs : 1 < (1 + z).re := by simpa using hz
    show E (1 + z) * _ * _ = _
    rw [hloc.euler hs (ArtinGaloisProofs.a12_l1d.summable_pair hloc hloc hs) Tw.S, add_sub_cancel_left]
    simp only [ArtinGalois.AutomorphicAnalyticInputs.δ, if_pos hn', pow_one]
    unfold ArtinGalois.AW.Places.D
    have h := ArtinGaloisProofs.a12_l1d.pairSeries_eq_eulerSeries T Tw n gc π π z
    exact congrArg (fun t => z * Complex.exp t) h.symm
  have hDD := continuedPairSeries_zero_eq T Tw n gc π hr g hgd hgF
  have hs1 : 1 ≤ ((1 : ℂ) + 0).re := by simp
  have hg0 : g 0 ≠ 0 := by
    show E (1 + 0) * _ * _ ≠ 0
    refine mul_ne_zero (mul_ne_zero (hE1 _ hs1) ?_) ?_
    · exact Finset.prod_ne_zero_iff.2 fun w _ => (hloc.lsum hs1 w).choose_spec.2.2.1
    · exact Finset.prod_ne_zero_iff.2 fun w _ => (hloc.lsum hs1 w).choose_spec.2.2.2
  show 0 < ‖(W0 T Tw n gc).DD π π 0‖
  rw [hDD]
  exact norm_pos_iff.2 hg0

theorem resId (hL1 : L1D) : ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.ResId := by
  intro hAs k _ _ k' L K _ _ hS T gc hk n Tw hn hN i τ π hm h0
  have hr := rank_ge T gc Tw n i τ π hm
  obtain ⟨C, hC⟩ := hL1 k k' L K hS T gc hk ((ArtinGalois.PW.base T).rank π)
  obtain ⟨K₁, hK⟩ := hC Tw n 1 le_rfl
  obtain ⟨g, hgDE, -⟩ := hK π π le_rfl le_rfl
  have hgF : ∀ z : ℂ, 0 < z.re →
      g z = z * D (sh ((W0 T Tw n gc).dat π) z) (st ((W0 T Tw n gc).dat π)) := fun z hz => by
    rw [hgDE.2 z hz]
    congr 1
    exact if_pos rfl
  have hDD := continuedPairSeries_zero_eq T Tw n gc π hr g hgDE.1 hgF
  have hreal := real_zero _ g hgDE.1.continuous hgF
  have hRes : ((((W0 T Tw n gc).Res π : ℝ)) : ℂ) = g 0 := by
    show ((‖(W0 T Tw n gc).DD π π 0‖ : ℝ) : ℂ) = g 0
    rw [hDD, hreal]
  rw [hRes]
  have s1 : IsAs (W0 T Tw n gc) 1 π (AsC (W0 T Tw n gc) 1 π) := by
    have hx := (hAs k k' L K hS T gc hk Tw n 1 π).1
    unfold AsC
    rw [dif_pos hx]
    exact hx.choose_spec
  have sm : IsAs (W0 T Tw n gc) (-1) π (AsC (W0 T Tw n gc) (-1) π) := by
    have hx := (hAs k k' L K hS T gc hk Tw n (-1) π).1
    unfold AsC
    rw [dif_pos hx]
    exact hx.choose_spec
  set A1 := AsC (W0 T Tw n gc) 1 π with hA1
  set Am := AsC (W0 T Tw n gc) (-1) π with hAm
  set ρ : ℝ := -1 / (((ArtinGalois.PW.base T).rank π : ℝ) ^ 2 + 1) with hρ
  have hρ0 : ρ < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  set Ω : Set ℂ := {z | 2 * ρ < z.re} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hhalf : ∀ z ∈ Ω, (z / 2) ∈ {u : ℂ | -1 / (((ArtinGalois.PW.base T).rank π : ℝ) ^ 2 + 1) < u.re} := by
    intro z hz
    show ρ < (z / 2).re
    have : (z / 2).re = z.re / 2 := by simp
    rw [this]
    have hz' : 2 * ρ < z.re := hz
    linarith
  let Kf : ℂ → ℂ := fun z => 4 * A1 (z / 2) * Am (z / 2)
  let Hf : ℂ → ℂ := fun z => z * g z
  have hKa : AnalyticOnNhd ℂ Kf Ω := by
    refine DifferentiableOn.analyticOnNhd ?_ hΩo
    intro z hz
    have d1 : DifferentiableAt ℂ (fun z : ℂ => A1 (z / 2)) z :=
      (s1.1 _ (hhalf z hz)).differentiableAt.comp z (differentiableAt_id.div_const 2)
    have d2 : DifferentiableAt ℂ (fun z : ℂ => Am (z / 2)) z :=
      (sm.1 _ (hhalf z hz)).differentiableAt.comp z (differentiableAt_id.div_const 2)
    exact ((d1.const_mul 4).mul d2).differentiableWithinAt
  have hHa : AnalyticOnNhd ℂ Hf Ω := by
    refine DifferentiableOn.analyticOnNhd ?_ hΩo
    intro z _
    exact (differentiableAt_id.mul (hgDE.1 z)).differentiableWithinAt
  have ha := dat_bar T gc Tw n i τ π hm
  have hev : Hf =ᶠ[𝓝 (2 : ℂ)] Kf := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz' : (1 : ℝ) < z.re := hz
    have hz2 : (1 / 2 : ℝ) < (z / 2).re := by
      have : (z / 2).re = z.re / 2 := by simp
      rw [this]
      linarith
    have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz'; linarith
    have e := asai_plus_mul_asai_minus (sh ((W0 T Tw n gc).dat π) (z / 2))
    rw [pr_sh_half_sh_half _ ha z hz0] at e
    show z * g z = 4 * A1 (z / 2) * Am (z / 2)
    rw [hgF z (by linarith), s1.2 _ hz2, sm.2 _ hz2]
    unfold ArtinGalois.AW.Places.D
    linear_combination (-(z ^ 2)) * e
  have h2 : (2 : ℂ) ∈ Ω := by
    show 2 * ρ < (2 : ℂ).re
    simp only [Complex.re_ofNat]
    linarith
  have heq := hHa.eqOn_of_preconnected_of_eventuallyEq hKa (convex_halfSpace_re_gt (r := 2 * ρ)).isPreconnected h2 hev
  have h00 : (0 : ℂ) ∈ Ω := by
    show 2 * ρ < (0 : ℂ).re
    simp only [Complex.zero_re]
    linarith
  have hev0 : Hf =ᶠ[𝓝 (0 : ℂ)] Kf := by
    filter_upwards [hΩo.mem_nhds h00] with z hz
    exact heq hz
  have hid : HasDerivAt (fun x : ℂ => x) 1 0 := hasDerivAt_id' (x := (0 : ℂ))
  have hH : HasDerivAt Hf (1 * g 0 + 0 * deriv g 0) 0 := hid.mul (hgDE.1 0).hasDerivAt
  have hd2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) 0 := hid.div_const 2
  have hm0 : (0 : ℂ) / 2 ∈ {u : ℂ | -1 / (((ArtinGalois.PW.base T).rank π : ℝ) ^ 2 + 1) < u.re} := hhalf 0 h00
  rw [zero_div] at hm0
  have c1 : HasDerivAt (fun z : ℂ => A1 (z / 2)) (deriv A1 0 * (1 / 2)) 0 :=
    (s1.1 0 hm0).differentiableAt.hasDerivAt.comp_of_eq 0 hd2 (by simp)
  have c2 : HasDerivAt (fun z : ℂ => Am (z / 2)) (deriv Am 0 * (1 / 2)) 0 :=
    (sm.1 0 hm0).differentiableAt.hasDerivAt.comp_of_eq 0 hd2 (by simp)
  have hKd : HasDerivAt Kf (4 * (deriv A1 0 * (1 / 2)) * Am (0 / 2) + 4 * A1 (0 / 2) * (deriv Am 0 * (1 / 2))) 0 :=
    (c1.const_mul 4).mul c2
  have e1 := hev0.deriv_eq
  rw [hH.deriv, hKd.deriv] at e1
  simp only [zero_div] at e1
  rw [h0] at e1
  linear_combination e1
end res
end ArtinGaloisProofs.SpectralMassNewtonSums
