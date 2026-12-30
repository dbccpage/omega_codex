import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodSum
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalPeriods.SymplecticDeterminant
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalPeriods.CasselmanShalikaValues
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnramifiedInertPeriod
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor

theorem one_lt_q {F : Type} [Field F] [NumberField F] (w : RamanujanSelberg.Pl F) : 1 < (LocalCorrespondence.lf w).q := by
  show 1 < Ideal.absNorm w.asIdeal
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem det_grp' {n : ℕ} {sp : Prop} (hsp : ¬ sp) (g : grp n sp) : g.val.val.det = 1 := by
  have e : sp = False := propext ⟨hsp, False.elim⟩
  subst e
  exact det_eq_one_of_mem_nonsplitGroup g

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.I2K := by
  intro hCS hLink hPer hIU hTruncatedLittlewoodIdentity hAs
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.I2
  intro hA4 hL1 hPl hEll hSp hWSU hWSp hH
  have hL := hLink hA4 hL1 hPl hEll hSp hWSU hWSp hH
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, hκ⟩ := hL k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ' Tw hTw S hSY v hv h => ?_⟩
  obtain ⟨hw, -, -, hψQ⟩ := g.hi v h
  have hvS : v ∉ (W0 T Tw n gc).S := (Finset.mem_sdiff.1 hv).2
  have hex : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S x := hSY.2
  have hT0 : ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S = hex.choose.2 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.T0; rw [dif_pos hex]
  obtain ⟨-, -, -, hDiag, -, -, hG⟩ := hex.choose_spec
  have hU := hIU _ _ g.G (g.Qi v h)
  have htd : ((cpt (g.Qi v h).w) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val.IsDiag := by
    rw [hT0]
    intro a b hab
    have := hDiag hab
    simp [ArtinGalois.AutomorphicAnalyticInputs.cpt, this]
  obtain ⟨cP, hcP⟩ := hPer _ _ g.G (g.Qi v h) (2 * n) _ hU htd
  have hq1 : 1 < (g.Qi v h).y.q := one_lt_q _
  refine ⟨cP * (1 - 1 / ((g.Qi v h).y.q : ℂ) ^ (2 * n + 1)), ?_⟩
  intro i τ π hM φ σ hMem hLoc W hW
  obtain ⟨α, hroots, hnorm, hHk⟩ := hκ κ hκ' Tw hTw S hSY v hv h i τ π hM φ σ hMem hLoc W hW
  obtain ⟨D, -, hψE⟩ := hG i 0 (by intro p hp; simp at hp)
  have hwm : (g.Qi v h).w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)) := by rw [hw]; exact Finset.mem_insert_self _ _
  have hψl : ∀ z, (g.Z (2 * n + 1)).ψl (g.Qi v h).w z = (g.Qi v h).Dx.ψ z := by
    intro z
    rw [hψQ]
    unfold Fix.ψl
    rw [AddChar.compAddMonoidHom_apply, g.hψ.1]
    rfl
  have hcond : ∀ a : Fin (2 * n + 1), a.val < 2 * n →
      (∀ y : (g.Qi v h).x.K, ‖y‖ ≤ 1 → (g.Qi v h).Dx.ψ (rat ((cpt (g.Qi v h).w) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) a * y) = 1) ∧
      ∃ y : (g.Qi v h).x.K, ‖y‖ ≤ RamanujanSelberg.q (g.Qi v h).x.v ∧
        (g.Qi v h).Dx.ψ (rat ((cpt (g.Qi v h).w) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) a * y) ≠ 1 := by
    intro a ha
    have hlt : a.val + 1 < 2 * n + 1 := by omega
    obtain ⟨h1, y, hy, h2⟩ := hψE v hvS (g.Qi v h).w hwm a ⟨a.val + 1, hlt⟩ rfl
    simp only [rat, dif_pos hlt, hT0]
    refine ⟨fun y hy => ?_, y, hy, ?_⟩
    · rw [← hψl]; exact h1 y hy
    · rw [← hψl]; exact h2
  have hprod : ∏ j, α j = 1 := by
    have hdet := Matrix.det_eq_prod_roots_charpoly (((W0 T Tw n gc).ev i τ).2 v).val.val
    have hd1 : ((((W0 T Tw n gc).ev i τ).2 v).val.val).det = 1 := det_grp' h _
    rw [hd1] at hdet
    rw [Finset.prod_eq_multiset_prod, hroots]
    exact hdet.symm
  have hcs := fun l => cs_vals hCS σ (g.Qi v h).Dx.ψ _ htd W hW.1 hW.2.1 hW.2.2 hcond α hHk _ hU l
  have hper := hcP α hprod W hW.2.1 hcs
  have hLz := hTruncatedLittlewoodIdentity (2 * n) α ((g.Qi v h).y.q : ℝ) (by exact_mod_cast hq1) (fun j => (hnorm j).le)
  simp only [Complex.ofReal_natCast] at hLz
  have hqx : (places k).q v = (g.Qi v h).y.q ^ 2 := by
    rw [← (g.Qi v h).inert]
    show Ideal.absNorm v.1.asIdeal = Ideal.absNorm (g.Qi v h).w.asIdeal
    rw [hw]
  have hq2 : 2 ≤ (base T).q v := by
    have := one_lt_q v.1
    exact this
  have hdat : ∀ p : (base T).P, pl p = v → (base T).dat π p =
      (∑ j, α j ^ deg p) / (Real.sqrt ((deg p : ℝ) * (nm p : ℝ)) : ℂ) := by
    intro p hp
    have hpS : pl p ∉ (W0 T Tw n gc).S := hp ▸ hvS
    have e := hM.2 p hpS
    simp only [TowerWithFamilies.dat, off, if_neg hpS] at e
    rw [e]
    subst hp
    unfold TowerWithFamilies.tracePowerAtPrime
    rw [if_neg (show ¬ (base T).split (pl p) from h), ArtinGaloisProofs.SpecialUnitaryWeylMoments.trace_pow', ← hroots, Multiset.map_map,
      Finset.sum_eq_multiset_sum]
    rfl
  have hAs' := hAs (base T) v h hq2 (2 * n + 1) α (fun j => (hnorm j).le) _ hdat
  rw [hper, hLz.tsum_eq, show lAs (base T) v π = Apm 1 (fib (base T) v ((base T).dat π)) from rfl, hAs', hprod]
  have hBq : (((base T).q v : ℕ) : ℂ) = ((g.Qi v h).y.q : ℂ) ^ 2 := by
    show (((places k).q v : ℕ) : ℂ) = _
    rw [hqx]; push_cast; ring
  have hsq : (Real.sqrt ((base T).q v : ℝ) : ℂ) = ((g.Qi v h).y.q : ℂ) := by
    show (Real.sqrt (((places k).q v : ℕ) : ℝ) : ℂ) = _
    rw [hqx, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]; push_cast; rfl
  rw [hsq, hBq]
  ring

end ArtinGaloisProofs.UnramifiedInertPeriod

theorem ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.unramifiedInertPeriod_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.I2K := ArtinGaloisProofs.UnramifiedInertPeriod.main
