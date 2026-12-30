import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.ActionLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalRayVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem main : AdelicBasicFactsHold → WhittakerRays.St_nf → St_hpR → HeckePolynomialOnRaySequence → GluedFunctionWhittakerValues → LocalTranslateSumLevel → SeriesCentralEigenfunction → RecurrencesAndSeparation.CoefficientTranslationLinearity → WhittakerRayVectorExists := by
  intro K hnf hpR hray hw hlev descentField1 hL k _ _ _ _ m X c P Φ₀ a Φ' hX hWd hP hMG hInv hLev hSat hA
  obtain ⟨r, hMG⟩ := hMG
  have hc : Continuous Φ' := hMG.1
  have C := K.cmp k (m + 1 + 1)
  obtain ⟨l₀, c', hc', hr⟩ := hray m X.α P hX.α0 hP
  have e2 := act_single (pw X.v X.ϖ l₀) Φ'
  have g0 : ∀ y ∈ (Finsupp.single (pw X.v X.ϖ l₀) (1 : ℂ)).support, Gd X.v y := fun y hy => by
    rw [supp_single hy]; exact gd_uh_jFin C K.mat X.v _
  obtain ⟨M2, hMd2, -, hIsRightInvariantTwoCochainOn⟩ := hlev k (m + 1 + 1) X.S X.v X.M _ hX.mem hX.md (fun y hy => (g0 y hy).1)
  have L2 := hIsRightInvariantTwoCochainOn Φ' hLev
  have c2 := cont_act (Finsupp.single (pw X.v X.ϖ l₀) (1 : ℂ)) hc
  have i2 := inv_act (Finsupp.single (pw X.v X.ϖ l₀) (1 : ℂ)) hInv
  have z2 := zeroCoeff_vanishing_act K hL _ g0 hc hInv (hw k m X c P Φ₀ Φ' hWd hc hA).1
  have n2 := cen_act C _ g0 (localCentreEigen_of_eqOn C descentField1 X hX hA)
  have m2 := moderateGrowth_act₂ (K.ht k _) (Finsupp.single (pw X.v X.ϖ l₀) (1 : ℂ)) hMG
  have s2 : ∀ u ∉ X.S, Sat u (act (Finsupp.single (pw X.v X.ϖ l₀) (1 : ℂ)) Φ') (a u) := fun u hu =>
    sat_act C K.cos (fun e : u = X.v => hu (by rw [e]; exact hX.mem)) _ (fun y hy => (g0 y hy).1) (hSat u hu)
  rw [e2] at L2 c2 i2 z2 n2 m2 s2
  obtain ⟨μ, hμ, hnf'⟩ := hnf k X.v (m + 1) c M2 X.ϖ hWd.un hX.unif (Nat.succ_pos m)
  have g1 : ∀ y ∈ μ.support, Gd X.v y := fun y hy => gd_of_on_of_qs K.mat (hμ y hy).1 (hμ y hy).2
  obtain ⟨N1, N2⟩ := hnf' _ X.α c2 (rationalInvariant_mono (Nat.le_succ _) i2) (lev_sub _ L2)
  obtain ⟨M3, hMd3, deep3, hSystemLevelInductionGL3⟩ := hlev k (m + 1 + 1) X.S X.v M2 μ hX.mem hMd2 (fun y hy => (hμ y hy).1)
  have W : ∀ y ∈ CentreMirabolicLocus X.S, gv X.v y = 1 → co c 0 (act μ fun g => Φ' (g * pw X.v X.ϖ l₀)) y =
      co c 0 (fun g => Φ' (g * pw X.v X.ϖ l₀)) y := fun y hy h1 => by
    have h := N2 y h1 (ray K hpR hw X c P Φ₀ Φ' hX hWd hc hA l₀ c' hr y hy h1) 0
    have p0 := uniformiserPower_zero K.mat X.v X.ϖ (m := m + 1)
    unfold pw at p0
    rw [p0, mul_one, if_pos ⟨le_rfl, fun _ _ => rfl⟩] at h
    simpa using h
  refine ⟨M3, act μ fun g => Φ' (g * pw X.v X.ϖ l₀), ⟨hX.unif, hX.mem, hMd3, deep3, hWd.un, cont_act μ c2, inv_act μ i2,
    hSystemLevelInductionGL3 _ L2, zeroCoeff_vanishing_act K hL μ g1 c2 i2 z2, N1, cen_act C μ g1 n2, fun y hy h1 l => ?_⟩, fun h0 => ?_,
    ⟨r, moderateGrowth_act₂ (K.ht k _) μ m2⟩, fun u hu => sat_act C K.cos (fun e : u = X.v => hu (by rw [e]; exact hX.mem)) μ (fun y hy => (hμ y hy).1) (s2 u hu)⟩
  · have h := N2 y h1 (ray K hpR hw X c P Φ₀ Φ' hX hWd hc hA l₀ c' hr y hy h1) l
    rw [W y hy h1]
    have hp : pw X.v X.ϖ l = up (m + 1).le_succ (finitePlaceEmbedding X.v (dg fun i => X.ϖ ^ l i)) := rfl
    rw [hp, h]
    unfold firstCoordPowerSequence
    split_ifs
    · rfl
    · rw [zero_mul]
  · obtain ⟨y, hy, h1, hne⟩ := hWd.ne
    have b := base K hpR hw X c P Φ₀ Φ' hX hWd hc hA l₀ c' hr y hy h1
    rw [← W y hy h1, h0, co_zero hL, zero_mul] at b
    exact mul_ne_zero hc' hne b.symm

end GeneralLinearForms.Proofs₂.LocalRayVector
