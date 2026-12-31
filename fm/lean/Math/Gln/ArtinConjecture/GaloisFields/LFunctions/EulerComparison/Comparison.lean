import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerComparison.RemovedPlaces
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4q
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.EulerProductComparison

theorem cond_one_le' {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) : 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  refine one_le_mul_of_one_le_of_one_le ?_ (Finset.one_le_prod₀ fun τ _ => ?_)
  · refine finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl (fun a b => one_le_mul_of_one_le_of_one_le) fun v => ?_
    refine one_le_pow₀ ?_
    exact Nat.one_le_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  · have key : ∀ m : Multiset ℂ, 1 ≤ (m.map fun z => 1 + ‖z‖).prod := fun m => by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons z m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg z)) ih
    exact key _

theorem ec (h0 : I0) (h1 : I1) (h2 : I2) (h3 : I3) (h5 : I5) (h6 : I6) (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) : EulerComparisonStatement := by
  intro k k' L K _ _ _ _ hS T hB
  obtain ⟨a, ε, r, hIs⟩ := hT.llc.2.2.1
  refine ⟨a, ε, r, hIs, ?_⟩
  intro R e he Tw
  obtain ⟨M, hM1, hM⟩ := h3 k a ε r hIs R
  obtain ⟨Kf, hKf⟩ := h6 k M hM1 e he
  obtain ⟨eq, he1, hbb, hpl, hnm, hpv⟩ := h5 k
  set Kset : Set (RamanujanSelberg.Pl k) := {w | pl (eq.symm (w, 1)) ∈ PlacesOfRealSubfield Tw} with hKs
  have hKfin : Kset.Finite := by
    refine Set.Finite.subset ((((PlacesOfRealSubfield Tw).image fun v => v.1) ∪ ((PlacesOfRealSubfield Tw).image fun v => conjOf v.1)).finite_toSet) ?_
    intro w hw
    have hp := hpv (pl (eq.symm (w, 1))) (eq.symm (w, 1)) rfl
    have hwp : wOf (eq.symm (w, 1)) = w := by
      have := (he1 (eq.symm (w, 1))).1
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    rw [hwp] at hp
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
    rcases hp with h | h
    · exact Or.inl ⟨_, hw, h.symm⟩
    · exact Or.inr ⟨_, hw, h.symm⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W, IsGeometricFrobeniusFamily Φ := by
    choose Φ hΦ using fun v : RamanujanSelberg.Pl k => (hT.llc.2.1.1 (LocalCorrespondence.lf v)).2.2
    exact ⟨Φ, hΦ⟩
  refine ⟨M ^ Kset.ncard * (Kf * Kf), fun π π' hπ hπ' => ?_⟩
  have hf : IsNormalizedForm π.out.1 := π.out.2
  have hg : IsNormalizedForm π'.out.1 := π'.out.2
  obtain ⟨η, E, hη, hE⟩ := h1 k a ε r hIs π.out.1 π'.out.1 hf hg
  choose ρ hρa hρe hρb using hM π.out.1 π'.out.1 η hf hg hπ hπ' hη Φ hΦ
  obtain ⟨hrf, hcf⟩ := hKf π.out.1 hf
  obtain ⟨hrg, hcg⟩ := hKf π'.out.1 hg
  set Bad : Finset (RamanujanSelberg.Pl k) := hKfin.toFinset ∪ hrf.toFinset ∪ hrg.toFinset with hBad
  set bw : RamanujanSelberg.Pl k → Bool := fun w => decide (w ∉ Kset) with hbw
  have hth : -1 / ((R : ℝ) ^ 2 + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hMB : M ^ Bad.card ≤ M ^ Kset.ncard * (Kf * Kf) * ((base T).cond π * (base T).cond π') ^ e := by
    have hcard : Bad.card ≤ Kset.ncard + {w | ¬ Unr w π.out.1.φ}.ncard + {w | ¬ Unr w π'.out.1.φ}.ncard := by
      rw [Set.ncard_eq_toFinset_card _ hKfin, Set.ncard_eq_toFinset_card _ hrf, Set.ncard_eq_toFinset_card _ hrg]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have c1 := cond_one_le' π.out.1
    have c2 := cond_one_le' π'.out.1
    have e1 : (base T).cond π = ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 := rfl
    have e2 : (base T).cond π' = ArtinGalois.AutomorphicAnalyticInputs.cond π'.out.1 := rfl
    have h0a : (0 : ℝ) ≤ M ^ Kset.ncard := pow_nonneg (by linarith) _
    have h0b : (0 : ℝ) ≤ M ^ {w | ¬ Unr w π.out.1.φ}.ncard := pow_nonneg (by linarith) _
    have h0c : (0 : ℝ) ≤ M ^ {w | ¬ Unr w π'.out.1.φ}.ncard := pow_nonneg (by linarith) _
    calc M ^ Bad.card ≤ M ^ (Kset.ncard + {w | ¬ Unr w π.out.1.φ}.ncard + {w | ¬ Unr w π'.out.1.φ}.ncard) :=
          pow_le_pow_right₀ hM1 hcard
      _ = M ^ Kset.ncard * M ^ {w | ¬ Unr w π.out.1.φ}.ncard * M ^ {w | ¬ Unr w π'.out.1.φ}.ncard := by
          rw [pow_add, pow_add]
      _ ≤ M ^ Kset.ncard * (Kf * ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 ^ e) * (Kf * ArtinGalois.AutomorphicAnalyticInputs.cond π'.out.1 ^ e) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcf h0a) hcg h0c (mul_nonneg h0a (h0b.trans hcf))
      _ = M ^ Kset.ncard * (Kf * Kf) * ((base T).cond π * (base T).cond π') ^ e := by
          rw [e1, e2, Real.mul_rpow (by linarith) (by linarith)]; ring
  refine ⟨fun z => ∏ w ∈ Bad, ρ w (bw w) z, ?_, ?_, η, E, hη, hE, ?_⟩
  · intro z hz
    exact Finset.analyticAt_fun_prod Bad (fun w _ => hρa w (bw w) z hz)
  · intro z hz
    constructor
    · rw [norm_prod]
      calc ∏ w ∈ Bad, ‖ρ w (bw w) z‖ ≤ ∏ w ∈ Bad, M :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => (hρb w (bw w) z hz).2.1)
        _ = M ^ Bad.card := Finset.prod_const M
        _ ≤ _ := hMB
    · rw [norm_prod, ← Finset.prod_inv_distrib]
      calc ∏ w ∈ Bad, ‖ρ w (bw w) z‖⁻¹ ≤ ∏ w ∈ Bad, M :=
            Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.2 (norm_nonneg _)) (fun w _ => (hρb w (bw w) z hz).2.2)
        _ = M ^ Bad.card := Finset.prod_const M
        _ ≤ _ := hMB
  · intro z hz
    have hs : 1 < (1 + z).re := by simp; linarith
    obtain ⟨x, hx, hEx⟩ := hE.2 Φ hΦ (1 + z) hs
    have hsum := h0 k π.out.1 π'.out.1 hf hg z hz
    have hpr := regroup eq he1 hbb hpl hnm (PlacesOfRealSubfield Tw) π.out.1 π'.out.1 z hsum
    set c : RamanujanSelberg.Pl k → ℂ := fun w => if pl (eq.symm (w, 1)) ∈ PlacesOfRealSubfield Tw then 0 else ls π.out.1 π'.out.1 w z with hc
    have hpt : ∀ w, cexp (c w) = ((η.fin w).WeilDeligneLFactorInv (Φ w) (1 + z))⁻¹ * (if w ∈ Bad then ρ w (bw w) z else 1) := by
      intro w
      by_cases hb : w ∈ Bad
      · rw [if_pos hb]
        obtain ⟨hne, -, -⟩ := hρb w (bw w) z (by linarith)
        have he' := hρe w (bw w) z hz
        have hcw : (if bw w then cexp (ls π.out.1 π'.out.1 w z) else 1) = cexp (c w) := by
          by_cases hk : w ∈ Kset
          · have hk' : pl (eq.symm (w, 1)) ∈ PlacesOfRealSubfield Tw := hk
            simp [hc, hbw, hk, hk']
          · have hk' : pl (eq.symm (w, 1)) ∉ PlacesOfRealSubfield Tw := hk
            simp [hc, hbw, hk, hk']
        rw [hcw] at he'
        have hL : (η.fin w).WeilDeligneLFactorInv (Φ w) (1 + z) ≠ 0 := by
          intro h0'; apply hne; rw [he', h0', mul_zero]
        rw [he']; field_simp
      · rw [if_neg hb, mul_one]
        have hk : w ∉ Kset := fun h => hb (by simp [hBad, h])
        have huf : Unr w π.out.1.φ := by
          by_contra h; exact hb (by simp [hBad, h])
        have hug : Unr w π'.out.1.φ := by
          by_contra h; exact hb (by simp [hBad, h])
        have hone := (h2 k a ε r hIs π.out.1 π'.out.1 η hf hg hη Φ hΦ w huf hug z hz).2
        have hk' : pl (eq.symm (w, 1)) ∉ PlacesOfRealSubfield Tw := hk
        have hcw : c w = ls π.out.1 π'.out.1 w z := by simp only [hc]; rw [if_neg hk']
        rw [hcw]; exact eq_inv_of_mul_eq_one_left hone
    have hP1 := hpr.cexp
    have hfun : (cexp ∘ c) = fun w => ((η.fin w).WeilDeligneLFactorInv (Φ w) (1 + z))⁻¹ * (if w ∈ Bad then ρ w (bw w) z else 1) :=
      funext fun w => hpt w
    rw [hfun] at hP1
    have hfin0 : HasProd (fun w => if w ∈ Bad then ρ w (bw w) z else 1)
        (∏ w ∈ Bad, if w ∈ Bad then ρ w (bw w) z else 1) := hasProd_prod_of_ne_finset_one (fun w hw => if_neg hw)
    have hfin : HasProd (fun w => if w ∈ Bad then ρ w (bw w) z else 1) (∏ w ∈ Bad, ρ w (bw w) z) := by
      rwa [Finset.prod_congr rfl (fun w hw => if_pos hw)] at hfin0
    have hD := hP1.unique (hx.mul hfin)
    have hDdef : Places.D (Places.sh (Places.off (B := (base T).toPlaces) (PlacesOfRealSubfield Tw) ((base T).dat π)) z)
        (Places.st (Places.off (B := (base T).toPlaces) (PlacesOfRealSubfield Tw) ((base T).dat π'))) =
        cexp (pr (sh (off (PlacesOfRealSubfield Tw) (normalizedPowerSumDatum π.out.1)) z) (st (off (PlacesOfRealSubfield Tw) (normalizedPowerSumDatum π'.out.1)))) := rfl
    have hδ : δ π.out.1 π'.out.1 = if π = π' then 1 else 0 := by
      convert delta_eq (k := k) π π' using 2
      exact Iff.rfl
    rw [hDdef, hD, hEx]
    beta_reduce
    simp only [hδ, add_sub_cancel_left]
    by_cases h : π = π'
    · simp only [h, if_true]; ring
    · simp only [h, if_false]; ring

end ArtinGaloisProofs.a4q
