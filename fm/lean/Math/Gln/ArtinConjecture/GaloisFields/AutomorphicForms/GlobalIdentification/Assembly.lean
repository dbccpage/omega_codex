import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GlobalIdentification.IsobaricData
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalParameterIdentity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
open LocalCorrespondence (lf)

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.LocalStrongMultiplicityOne.GlobId := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalStrongMultiplicityOne.GlobId
  intro hIn hFO hSubgroupTreeOfCharts hSat a ε rec hL k _ _ r Z hr
  beta_reduce
  intro Sg x S f e t V l ρ R H H' sz v σ σ' hE hG hEig hf0 hD hH hH' hexp hX hv hSP hdu
  obtain ⟨ht0, htx, -, hU, -, -⟩ := hD
  have hz0 := cuspidalSupportLocalExponent_holds hIn hSat k r Sg t _ l ρ R H' sz ht0 hU hH' hexp
  simp only [z_eq] at hz0
  set z := ArtinGalois.AutomorphicHeckeAnalysis.zOf k l sz with hzdef
  have hm : ∀ i, 0 < l.m i := fun i => by
    obtain ⟨b, hb⟩ := l.β.surj i
    exact (l.e i ⟨b, hb⟩).pos
  have hF : ∀ i, ∃ F : RamanujanSelberg.G k (l.m i) → ℂ, RamanujanSelberg.IsCuspForm F ∧
      ∀ w, ((ρ i).loc w).Sph → RamanujanSelberg.Sat w F (RamanujanSelberg.satR (ρ i) w) := by
    intro i
    obtain ⟨⟨n, hn, φ, hc⟩, hfn, hfS, -⟩ := RamanujanSelberg.up k ⟨⟨l.m i, ρ i⟩, hm i, ⟨0, Complex.zero_re, R.cen i⟩⟩
    dsimp only at hfn hfS
    subst hfn
    exact ⟨φ, hc, hfS⟩
  choose Fm hFc hFs using hF
  have hχ : ∀ i, ∃ χ : RamanujanSelberg.G k 1 → ℂ, ∃ hc : RamanujanSelberg.IsCuspForm χ,
      (∀ w, RamanujanSelberg.Sat w χ {(RamanujanSelberg.q w : ℂ) ^ (((-(z i).im : ℝ) : ℂ) * I)}) ∧
      ∀ w (y : (lf w).Kˣ), χ (RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal 1 y)) / χ 1 =
        ((‖(y : (lf w).K)‖ : ℝ) : ℂ) ^ (-(((-(z i).im : ℝ) : ℂ) * I)) := by
    intro i
    obtain ⟨⟨m, pos, χ, hc⟩, hn, -, hχ⟩ := ArtinGalois.IdeleNormCharacters.absT_holds k (-(z i).im)
    dsimp only at hn
    subst hn
    exact ⟨χ, hc, fun w => (hχ w).1, fun w y => (hχ w).2 y⟩
  choose χ hχc hχs hχl using hχ
  let G : ∀ i, RamanujanSelberg.G k (l.m i) → ℂ := fun i => ArtinGaloisProofs.e_tw.twist (hχc i) (Fm i)
  let D : ∀ i, RamanujanSelberg.G k (l.m i) → ℂ := fun i => ArtinGaloisProofs.F8B_tw.du (G i)
  have hGc : ∀ i, RamanujanSelberg.IsCuspForm (G i) := fun i => ArtinGaloisProofs.e_tw.cusp_twist _ (hFc i)
  have hDc : ∀ i, RamanujanSelberg.IsCuspForm (D i) := fun i => ArtinGaloisProofs.F8B_tw.isCuspForm_dualForm (hGc i)
  have hGs : ∀ w ∉ Sg, ∀ i, RamanujanSelberg.Sat w (G i)
      ((RamanujanSelberg.satR (ρ i) w).map fun b => (RamanujanSelberg.q w : ℂ) ^ (((-(z i).im : ℝ) : ℂ) * I) * b) :=
    fun w hw i => ArtinGaloisProofs.e_tw.sat_twist _ (hFs i w ((hz0 w hw).1 i)) (hχs i w)
  have hDs : ∀ w ∉ Sg, ∀ i, RamanujanSelberg.Sat w (D i)
      (((RamanujanSelberg.satR (ρ i) w).map fun b => (RamanujanSelberg.q w : ℂ) ^ (((-(z i).im : ℝ) : ℂ) * I) * b).map (·⁻¹)) :=
    fun w hw i => ArtinGaloisProofs.F8B_tw.satake_dualForm (hGs w hw i)
  have hev : ∀ᶠ w in cofinite, w ∉ Sg := Sg.finite_toSet.compl_mem_cofinite
  have hGsph : ∀ i, Sph (G i) := fun i => hev.mono fun w hw => ⟨_, hGs w hw i⟩
  have hDsph : ∀ i, Sph (D i) := fun i => hev.mono fun w hw => ⟨_, hDs w hw i⟩
  let S₀ : RamanujanSelberg.RealIsobaricSum k := ⟨l.β.r, fun i => ⟨l.m i, hm i, D i, hDc i⟩, fun i => -(z i).re⟩
  have hAE : EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum S₀) := by
    filter_upwards [eventually_datS_eq_of_isX hX, hev] with w h1 hw m _
    rw [h1 m, datS_eq_powerSum_of_satake (S₀ := S₀) _ (hDs w hw) m, htx w hw m]
    have hq : (0 : ℝ) < RamanujanSelberg.q w := zero_lt_one.trans (ArtinGaloisProofs.InducedDatumPositivePairing.one_lt_residueCardinality w)
    have e1 : ∑ i, (t w i)⁻¹ ^ m = ps ((Finset.univ.val.map (t w)).map (·⁻¹)) m := by
      unfold ps
      simp only [Multiset.map_map, Function.comp_def]
      rfl
    rw [e1, (hz0 w hw).2, ArtinGaloisProofs.EigenfunctionCuspidalSupport.multiset_map_finset_sum₁₃]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Multiset.map_map, Function.comp_def]
    refine Multiset.map_congr rfl fun b _ => ?_
    show (b * (RamanujanSelberg.q w : ℂ) ^ (-z j))⁻¹ = ((RamanujanSelberg.q w : ℂ) ^ (((-(z j).im : ℝ) : ℂ) * I) * b)⁻¹ *
      ((RamanujanSelberg.q w ^ (-(-(z j).re)) : ℝ) : ℂ)
    rw [ArtinGaloisProofs.EigenfunctionCuspidalSupport.cpow_split _ hq b (z j), mul_comm b]
  obtain ⟨eS, heS⟩ := ArtinGalois.BaseChangeLemmaOfInputs.strongMultiplicityOneOfInputs_holds hIn (↥k) S S₀ hX.1.2 hDsph hAE
  have hre : ∀ j, (z j).re = 0 := fun j => by
    have h1 := (heS (eS.symm j)).1
    rw [Equiv.apply_symm_apply] at h1
    have h0 : S.x (eS.symm j) = 0 := hX.1.1 _
    change -(z j).re = S.x (eS.symm j) at h1
    linarith
  refine ⟨hre, ?_⟩
  obtain ⟨US, hUS, hsum⟩ := hSP
  have hSsph : ∀ a, Sph (S.f a).φ := hX.1.2
  have hloc : ∀ j, ∃ σ₀ : LocalCorrespondence.Irr (lf v) (l.m j), Loc v (D j) σ₀ ∧
      ArtinGaloisProofs.LocalParameterResInd.par (rec _ _ σ₀) = ArtinGaloisProofs.LocalParameterResInd.par (US (eS.symm j)) := by
    intro j
    have hN := (heS (eS.symm j)).2
    rw [Equiv.apply_symm_apply] at hN
    have hn : (S.f (eS.symm j)).n = (S₀.f j).n := (ArtinGaloisProofs.sameFam.near_n _ _ (hSsph _) (hDsph j) hN).symm
    obtain ⟨σ₀, hσ₀, hiso⟩ :=
      ArtinGalois.AutomorphicHeckeAnalysis.LocalStrongMultiplicityOne.nearParF_holds rec (↥k) (S.f (eS.symm j)) (S₀.f j) hn v (US (eS.symm j)) hN (hUS _)
    refine ⟨σ₀, hσ₀, ?_⟩
    rw [(ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).1 hiso, par_cast]
  choose σ₀ hσ₀ hpar using hloc
  have hback : ∀ j, ∃ τ' : LocalCorrespondence.Irr (lf v) (l.m j), Loc v (Fm j) τ' ∧
      ∃ e3 : τ'.V ≃ₗ[ℂ] (ArtinGaloisProofs.InverseTransposeDual.thTw (σ₀ j)).V, ∀ g y, e3 (τ'.π g y) =
        (((‖(g : Matrix (Fin (l.m j)) (Fin (l.m j)) (lf v).K).det‖ : ℝ) : ℂ) ^ (((-(z j).im : ℝ) : ℂ) * I)) •
          (ArtinGaloisProofs.InverseTransposeDual.thTw (σ₀ j)).π g (e3 y) := fun j =>
    loc_tw_back (hχc j) (-(z j).im) (hχs j) (hχl j v) (hGsph j) (hFc j).ne
      (localComponent_inverseTranspose_of_dual (hDsph j) (hGc j).ne (hσ₀ j))
  have hs : ∀ j, ∀ᶠ w in cofinite, ((ρ j).loc w).Sph ∧ RamanujanSelberg.Sat w (Fm j) (RamanujanSelberg.satR (ρ j) w) := fun j =>
    hev.mono fun w hw => ⟨(hz0 w hw).1 j, hFs j w ((hz0 w hw).1 j)⟩
  refine ⟨fun j => rec _ _ (ArtinGaloisProofs.InverseTransposeDual.thTw (σ₀ j)), ?_, fun j τ hτ => ?_⟩
  · rw [sum_par, (ArtinGaloisProofs.LocalParameterResInd.dual_iff _ _).1 (hL.2.2.dual _ _ σ σ' hdu)]
    have hsum0 : LocalCorrespondence.WD.IsSum US (fun _ => 0) (rec _ r σ) := by
      have : (fun a => ((S.x a : ℝ) : ℂ)) = fun _ => (0 : ℂ) := funext fun a => by rw [hX.1.1 a]; simp
      rw [← this]; exact hsum
    rw [(sum_par _ _).1 hsum0]
    calc SymmetricPowerDeduction.Loc.dualP (∑ a, ArtinGaloisProofs.LocalParameterResInd.par (US a)) = ∑ a, SymmetricPowerDeduction.Loc.dualP (ArtinGaloisProofs.LocalParameterResInd.par (US a)) := dualParameter_sum₂ _
      _ = ∑ j, SymmetricPowerDeduction.Loc.dualP (ArtinGaloisProofs.LocalParameterResInd.par (US (eS.symm j))) := (Equiv.sum_comp eS.symm _).symm
      _ = _ := Finset.sum_congr rfl fun j _ => by
        rw [← hpar j]
        exact ((ArtinGaloisProofs.LocalParameterResInd.dual_iff _ _).1 (hL.2.2.dual _ _ _ _
          (ArtinGaloisProofs.GelfandKazhdanDual₂.isDual_of_transposeInverse_twist _ _ (σ₀ j) (ArtinGaloisProofs.InverseTransposeDual.thTw (σ₀ j)) ⟨LinearEquiv.refl _ _, fun g y => rfl⟩))).symm
  · obtain ⟨τ', hτ', e3, he3⟩ := hback j
    have h2 := rho_iso (hm j) (ρ j) (hFc j) (hs j) hτ'
    have hz : z j = ((z j).im : ℂ) * I := by apply Complex.ext <;> simp [hre j]
    rw [hz] at hτ
    exact (hL.2.2.inj _ _ τ _).1 (iso_final _ (z j).im hτ h2 e3 he3)

end ArtinGaloisProofs.GlobalParameterIdentity
