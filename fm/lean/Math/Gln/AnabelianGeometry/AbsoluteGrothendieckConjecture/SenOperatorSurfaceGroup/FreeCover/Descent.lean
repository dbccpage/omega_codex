import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.FromPresentations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.CharacterSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.AnnihilatorAverages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.CharacterDescent

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.BB AbsoluteGrothendieck.SenOperatorClosedSurface Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F Ph : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] [Group Ph] [TopologicalSpace Ph]
  [IsTopologicalGroup Ph] [CompactSpace Ph] [T2Space Ph] [TotallyDisconnectedSpace Ph]

theorem freeCoverDescent_key (pr : Ph →* F) (hpr : Continuous pr) (V : Subgroup F) (hV : IsOpen (V : Set F))
    {d : ℕ} {gt : Fin d → V.comap pr} (hF : IsFreeProPBasis p (V.comap pr) d gt) (n : ℕ)
    (Q : Dist p F) (P : MvPowerSeries (Fin d) ℂ_[p])
    (hPv : ∀ ψ ψ' : LocallyConstant F ℂ_[p], IsChr p V ψ → (∀ x ∈ V, ψ x ^ p ^ n = 1) →
      (∀ x, ψ' x = ψ x⁻¹) →
      evalCpPowerSeries p (fun k => ψ (pr (gt k : Ph)) - 1) P = (V.index : ℂ_[p]) * Q ψ')
    (d0 : F) (hd0 : d0 ∈ V) (dtv : V.comap pr) (hdt : pr dtv = d0)
    (χ : PPowerTorsionChars p V n) :
    (V.index : ℂ_[p]) * Q ((((χ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) • charExtendZero p hV χ.1 χ.2.1) =
      evalCpPowerSeries p (fun k => (((pullbackCharacter p pr hpr V (torsionCharInv p χ)).1 (gt k) : ℂ_[p]ˣ) : ℂ_[p]) - 1) P *
        ∏ k, ((((pullbackCharacter p pr hpr V (torsionCharInv p χ)).1 (gt k) : ℂ_[p]ˣ) : ℂ_[p]) ^
          (Multiplicative.toAdd (basisExponentHom p hF n dtv⁻¹) k).val)⁻¹ := by
  set ψ := torsionCharInv p χ with hψ
  obtain ⟨hc1, hc2⟩ := isChr_charExtendZero_and_pow_eq_one p hV n ψ
  have hv := hPv _ _ hc1 hc2 (charExtendZero_eq_torsionCharInv_inv p hV χ)
  have hg : (fun k => charExtendZero p hV ψ.1 ψ.2.1 (pr (gt k : Ph)) - 1) =
      fun k => (((pullbackCharacter p pr hpr V ψ).1 (gt k) : ℂ_[p]ˣ) : ℂ_[p]) - 1 := by
    funext k
    rw [pullbackCharacter_apply]
    exact congrArg (· - 1) (charExtendZero_apply p hV ψ.1 ψ.2.1 ⟨pr (gt k : Ph), (gt k).2⟩)
  rw [hg] at hv
  have hw : (⟨pr ((dtv⁻¹ : V.comap pr) : Ph), (dtv⁻¹).2⟩ : V) = ⟨d0, hd0⟩⁻¹ :=
    Subtype.ext (by
      show pr ((dtv : Ph)⁻¹) = d0⁻¹
      rw [map_inv, hdt])
  have hd : (((χ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) =
      ∏ k, ((((pullbackCharacter p pr hpr V ψ).1 (gt k) : ℂ_[p]ˣ) : ℂ_[p]) ^
        (Multiplicative.toAdd (basisExponentHom p hF n dtv⁻¹) k).val)⁻¹ := by
    rw [Finset.prod_inv_distrib, ← char_eq_prod_pow_basisExponentHom p hF n (pullbackCharacter p pr hpr V ψ).1
      (pullbackCharacter p pr hpr V ψ).2.1 (pullbackCharacter p pr hpr V ψ).2.2 dtv⁻¹, pullbackCharacter_apply, hw, hψ]
    show (((χ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) =
      ((((χ.1⁻¹) (⟨d0, hd0⟩⁻¹)) : ℂ_[p]ˣ) : ℂ_[p])⁻¹
    rw [MonoidHom.inv_apply, map_inv, inv_inv, Units.val_inv_eq_inv_val]
  rw [map_smul, smul_eq_mul, mul_left_comm, ← hv, hd, mul_comm]

theorem index_mul_distribution_indicator_eq_average (pr : Ph →* F) (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) (hAb : HasAbelianisationCoordinates p V)
    {d : ℕ} {gt : Fin d → V.comap pr} (hF : IsFreeProPBasis p (V.comap pr) d gt) (n : ℕ)
    [Fintype (PPowerTorsionChars p V n)] (Q : Dist p F) (P : MvPowerSeries (Fin d) ℂ_[p])
    (hPv : ∀ ψ ψ' : LocallyConstant F ℂ_[p], IsChr p V ψ → (∀ x ∈ V, ψ x ^ p ^ n = 1) →
      (∀ x, ψ' x = ψ x⁻¹) →
      evalCpPowerSeries p (fun k => ψ (pr (gt k : Ph)) - 1) P = (V.index : ℂ_[p]) * Q ψ')
    (d0 : F) (hd0 : d0 ∈ V) (dtv : V.comap pr) (hdt : pr dtv = d0)
    (f : LocallyConstant F ℂ_[p]) (hf : IsInd p f {x | d0⁻¹ * x ∈ NN p n V})
    (S : Finset (Fin d → ℂ_[p]))
    (hS : ∀ ζ, ζ ∈ S ↔ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])) ∧
       ∀ r : V.comap pr, pr r = 1 → ∏ k, ζ k ^ (Multiplicative.toAdd (basisExponentHom p hF n r) k).val = 1) :
    (V.index : ℂ_[p]) * Q f = ((S.card : ℂ_[p]))⁻¹ * ∑ ζ ∈ S,
      evalCpPowerSeries p (fun k => ζ k - 1) P *
        ∏ k, (ζ k ^ (Multiplicative.toAdd (basisExponentHom p hF n dtv⁻¹) k).val)⁻¹ := by
  have hcard : ((Fintype.card (PPowerTorsionChars p V n) : ℕ) : ℂ_[p]) = (S.card : ℂ_[p]) := by
    have h := char_bij p pr hpr hsurj V hV hF n S hS (fun _ => (1 : ℂ_[p]))
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_one, nsmul_one] at h
    exact h
  rw [indicator_coset_eq_character_average p hV hAb n d0 hd0 f hf, map_smul, map_sum, smul_eq_mul, mul_left_comm, hcard]
  congr 1
  rw [Finset.mul_sum, Finset.sum_congr rfl fun χ _ => freeCoverDescent_key p pr hpr V hV hF n Q P hPv d0 hd0 dtv hdt χ]
  exact ((torsionCharInvEquiv p V n).sum_comp (fun ψ => evalCpPowerSeries p (fun k =>
      (((pullbackCharacter p pr hpr V ψ).1 (gt k) : ℂ_[p]ˣ) : ℂ_[p]) - 1) P *
        ∏ k, ((((pullbackCharacter p pr hpr V ψ).1 (gt k) : ℂ_[p]ˣ) : ℂ_[p]) ^
          (Multiplicative.toAdd (basisExponentHom p hF n dtv⁻¹) k).val)⁻¹)).trans
    (char_bij p pr hpr hsurj V hV hF n S hS (fun ζ => evalCpPowerSeries p (fun k => ζ k - 1) P *
        ∏ k, (ζ k ^ (Multiplicative.toAdd (basisExponentHom p hF n dtv⁻¹) k).val)⁻¹))

theorem norm_index_mul_distribution_indicator_le (pr : Ph →* F) (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) (hAb : HasAbelianisationCoordinates p V)
    {d : ℕ} {gt : Fin d → V.comap pr} (hF : IsFreeProPBasis p (V.comap pr) d gt) (n : ℕ)
    (Q : Dist p F) (P : MvPowerSeries (Fin d) ℂ_[p]) (B : ℝ)
    (hPT : P ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n)) (hPG : polyradiusGaussNorm (fun _ => torsionPointRadius p n) P ≤ B)
    (hPv : ∀ ψ ψ' : LocallyConstant F ℂ_[p], IsChr p V ψ → (∀ x ∈ V, ψ x ^ p ^ n = 1) →
      (∀ x, ψ' x = ψ x⁻¹) →
      evalCpPowerSeries p (fun k => ψ (pr (gt k : Ph)) - 1) P = (V.index : ℂ_[p]) * Q ψ')
    (d0 : F) (hd0 : d0 ∈ V) (f : LocallyConstant F ℂ_[p])
    (hf : IsInd p f {x | d0⁻¹ * x ∈ NN p n V}) :
    ‖(V.index : ℂ_[p]) * Q f‖ ≤ (p : ℝ) ^ d * B := by
  classical
  have := finite_pPowerTorsionChars p pr hpr hsurj V hF n
  have := Fintype.ofFinite (PPowerTorsionChars p V n)
  have hNZ : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨dt, hdt⟩ := hsurj d0
  have hdtV : dt ∈ V.comap pr := by
    show pr dt ∈ V
    rw [hdt]
    exact hd0
  set K : Finset (Fin d → ZMod (p ^ n)) := Finset.univ.filter (fun b =>
    ∃ r : V.comap pr, pr r = 1 ∧ Multiplicative.toAdd (basisExponentHom p hF n r) = b) with hK
  set S : Finset (Fin d → ℂ_[p]) :=
    (Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p]))).filter
      (fun ζ => ∀ b ∈ K, ∏ k, ζ k ^ (b k).val = 1) with hSd
  have hK0 : (0 : Fin d → ZMod (p ^ n)) ∈ K := by
    rw [hK, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, 1, map_one pr, ?_⟩
    rw [map_one, toAdd_one]
  have hKs : ∀ a ∈ K, ∀ b ∈ K, a - b ∈ K := by
    intro a ha b hb
    rw [hK, Finset.mem_filter] at ha hb ⊢
    obtain ⟨r, hr, rfl⟩ := ha.2
    obtain ⟨s, hs, rfl⟩ := hb.2
    refine ⟨Finset.mem_univ _, r * s⁻¹, ?_, ?_⟩
    · show pr ((r : Ph) * (s : Ph)⁻¹) = 1
      rw [map_mul, map_inv, hr, hs, inv_one, mul_one]
    · rw [map_mul, map_inv, toAdd_mul, toAdd_inv, sub_eq_add_neg]
  have hS4 : ∀ ζ, ζ ∈ S ↔ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])) ∧
      ∀ b ∈ K, ∏ k, ζ k ^ (b k).val = 1 := fun ζ => by rw [hSd, Finset.mem_filter]
  have hSb : ∀ ζ, ζ ∈ S ↔ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])) ∧
      ∀ r : V.comap pr, pr r = 1 →
        ∏ k, ζ k ^ (Multiplicative.toAdd (basisExponentHom p hF n r) k).val = 1 := by
    intro ζ
    rw [hS4]
    refine and_congr_right fun _ => ⟨fun h r hr => h _ ?_, fun h b hb => ?_⟩
    · rw [hK, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, r, hr, rfl⟩
    · rw [hK, Finset.mem_filter] at hb
      obtain ⟨r, hr, rfl⟩ := hb.2
      exact h r hr
  rw [index_mul_distribution_indicator_eq_average p pr hpr hsurj V hV hAb hF n Q P hPv d0 hd0 ⟨dt, hdtV⟩ hdt f hf S hSb]
  exact norm_annihilator_fourier_average_le p K hK0 hKs S hS4 P B hPT hPG _
end

theorem surfaceDistributionOrderBound_of_interpolation (hI : InterpS_Cut p) : SurfaceDistributionOrderBound p := by
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e hL Qs hQs γ V hV
  have hpr : Continuous pr := hL.2.2.1
  have hsurj : Function.Surjective pr := hL.2.2.2.1
  have hVt : IsOpen ((V.comap pr : Subgroup Ph) : Set Ph) := hV.preimage hpr
  obtain ⟨d, gt, hgt⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Ph hL.1 ⟨_, _, hL.2.1⟩ (V.comap pr) hVt
  have hF : IsFreeProPBasis p (V.comap pr) d gt := hgt
  have hAb : HasAbelianisationCoordinates p V :=
    AbsoluteGrothendieck.SecondMomentDistributions.MM.hasAbelianisationCoordinates_of_surface p hV (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hG.2.2.1 hG.2.2.2.1 V hV)
  obtain ⟨C, hC⟩ := hI H0 F ρ hG Ph g gen pr ρt e hL Qs hQs γ V d gt hV hF
  generalize (X * (X - 1) * γ).natDegree = j at hC ⊢
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine ⟨d + ⌈max C 0⌉₊, fun n d0 hd0 f hf => ?_⟩
  obtain ⟨P, hPT, hPG, hPv⟩ := hC n
  calc _ ≤ (p : ℝ) ^ d * (p : ℝ) ^ ((j : ℝ) * n + C) :=
        norm_index_mul_distribution_indicator_le p pr hpr hsurj V hV hAb hF n (PolynomialMomentCombination p Qs γ) P _ hPT hPG hPv d0 hd0 f hf
    _ ≤ (p : ℝ) ^ (j * n + (d + ⌈max C 0⌉₊)) := by
      rw [← Real.rpow_natCast (p : ℝ) d, ← Real.rpow_add hp0, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
      push_cast
      have h1 := Nat.le_ceil (max C 0)
      have h2 := le_max_left C 0
      linarith

end
end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
