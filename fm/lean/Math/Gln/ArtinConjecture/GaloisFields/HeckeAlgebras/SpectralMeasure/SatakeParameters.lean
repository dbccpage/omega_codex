import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.HeckeRelation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section satpt
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) [Z.μ.IsMulRightInvariant]

theorem reps_left {v : RamanujanSelberg.Pl k} {g kk : GL (Fin r) (v.adicCompletion k)} {J : Finset (GL (Fin r) (v.adicCompletion k))}
    (hk : kk ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin r)) (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup v (Fin r)) g J) :
    DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup v (Fin r)) g (J.map ⟨(kk * ·), mul_right_injective kk⟩) := by
  refine ⟨fun j hj => ?_, fun u hu w hw => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨u, hu, w, hw, rfl⟩ := hJ.1 a ha
    exact ⟨kk * u, mul_mem hk hu, w, hw, by simp [mul_assoc]⟩
  · obtain ⟨a, ⟨ha, hk'⟩, huniq⟩ := hJ.2 (kk⁻¹ * u) (mul_mem (inv_mem hk) hu) w hw
    refine ⟨kk * a, ⟨Finset.mem_map_of_mem _ ha, by simpa [mul_assoc] using hk'⟩, fun j hj => ?_⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 hj.1
    have := huniq a' ⟨ha', by have h2 := hj.2; simpa [mul_assoc] using h2⟩
    simp [this]

variable [NeZero r]

theorem sat_pt {x : PlaceCartanIndex Sg r → ℂ} (hx : Good Z Sg x) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) :
    ∃ s : Fin r → ℂ, (∀ i, s i ≠ 0) ∧ ∀ y, x (ix Sg hv y) = sphericalHeckeEigenvalue₂ v s y := by
  set X : GL (Fin r) (v.adicCompletion k) → ℂ := fun y => x (ix Sg hv y) with hX
  have Xdc : ∀ y {k1 k2 : GL (Fin r) (v.adicCompletion k)}, k1 ∈ RamanujanSelberg.KO v r → k2 ∈ RamanujanSelberg.KO v r →
      X (k1 * y * k2) = X y := fun y k1 k2 h1 h2 =>
    hx.1 _ _ (by rw [← heckeOperator_eq_cartanHeckeOperator, ← heckeOperator_eq_cartanHeckeOperator, heckeOperator_doubleCoset_invariant Z Sg hv y h1 h2])
  have X1 : X 1 = 1 := hx.2.1 _ (by rw [← heckeOperator_eq_cartanHeckeOperator]; exact Top_K Z Sg hv (one_mem _))
  set Ω : GL (Fin r) (v.adicCompletion k) → ℂ := fun y => X y / doubleCosetDegree v y with hΩ
  have Ωdc : ∀ y {k1 k2 : GL (Fin r) (v.adicCompletion k)}, k1 ∈ RamanujanSelberg.KO v r → k2 ∈ RamanujanSelberg.KO v r →
      Ω (k1 * y * k2) = Ω y := fun y k1 k2 h1 h2 => by
    simp only [hΩ, Xdc y h1 h2, doubleCosetDegree_mul_mul v y h1 h2]
  have ΩR : ArtinGaloisProofs.a12_satake.IsRightIntegralInvariant₃ (v := v) Ω := fun y kk hk => by
    rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hk
    have := Ωdc y (one_mem _) hk; rwa [one_mul] at this
  have ΩL : ∀ y, ∀ kk ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin r), Ω (kk * y) = Ω y := fun y kk hk => by
    rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hk
    have := Ωdc y hk (one_mem _); rwa [mul_one] at this
  have rel : ∀ j ≤ r, ∀ J, DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup v (Fin r)) (gi v r j) J → ∀ y,
      ∑ x' ∈ J, Ω (y * x') = X (gi v r j) * Ω y := by
    intro j hj J hJ y
    obtain ⟨k1, h1, k2, h2, e⟩ := cμ_spec v y
    set t := tμ r v (cμ v y)
    have hR : ArtinGaloisProofs.a12_satake.IsRightIntegralInvariant₃ (v := v) (fun u => Ω (y * u)) := fun u kk hk => by
      simp only [← mul_assoc]; exact ΩR _ _ hk
    rw [sum_reps v hJ (isReps_integralGL_Jr v (gi v r j)) hR]
    have hk2 : k2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin r) := by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact h2
    have hR' : ArtinGaloisProofs.a12_satake.IsRightIntegralInvariant₃ (v := v) (fun u => Ω (t * u)) := fun u kk hk => by
      simp only [← mul_assoc]; exact ΩR _ _ hk
    have s1 : ∑ x' ∈ DoubleCosetRepresentatives₈ v (gi v r j), Ω (y * x') = ∑ x' ∈ DoubleCosetRepresentatives₈ v (gi v r j), Ω (t * (k2 * x')) := by
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [e, show k1 * t * k2 * x' = k1 * (t * (k2 * x')) * 1 by group, Ωdc _ h1 (one_mem _)]
    have s2 : ∑ x' ∈ DoubleCosetRepresentatives₈ v (gi v r j), Ω (t * (k2 * x')) =
        ∑ u ∈ (DoubleCosetRepresentatives₈ v (gi v r j)).map ⟨(k2 * ·), mul_right_injective k2⟩, Ω (t * u) := by
      rw [Finset.sum_map]; rfl
    rw [s1, s2, sum_reps v (reps_left hk2 (isReps_integralGL_Jr v (gi v r j))) (isReps_integralGL_Jr v (gi v r j)) hR']
    have hrel := hx.2.2.2.1 v hv (cμ v y) ⟨j, Nat.lt_succ_of_le hj⟩
    unfold HeckeCoordinateRelation at hrel
    have hΩy : Ω y = Ω t := by rw [e]; exact Ωdc _ h1 h2
    rw [hΩy]
    have eL : ∑ u ∈ DoubleCosetRepresentatives₈ v (gi v r j), Ω (t * u) =
        ∑ u ∈ DoubleCosetRepresentatives₈ v (gi v r j), ((doubleCosetDegree v (t * u) : ℂ))⁻¹ * x (ix Sg hv (t * u)) :=
      Finset.sum_congr rfl fun u _ => by
        show X (t * u) / (doubleCosetDegree v (t * u) : ℂ) = _
        rw [div_eq_mul_inv, mul_comm]
    rw [eL]
    erw [hrel]
    show _ = X (gi v r j) * (X t / (doubleCosetDegree v t : ℂ))
    rw [div_eq_mul_inv]; ring
  set δ : ℕ → ℂ := fun j => (δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r j)) : ℂ) with hδ
  have δne : ∀ j, δ j ≠ 0 := fun j => by simp only [hδ]; exact_mod_cast (δnh_pos _).ne'
  have Xr : X (gi v r r) ≠ 0 := fun h => by
    have := hx.2.2.2.2 v hv
    rw [show x (ix Sg hv (gi v r r)) = X (gi v r r) from rfl, h, zero_mul] at this
    exact zero_ne_one this
  have a0 : X (gi v r 0) / δ 0 = 1 := by
    rw [gi_zero, X1]; simp only [hδ, δ_zero]; simp
  obtain ⟨s, hs0, hse⟩ := roots_exist (r := r) (fun j => X (gi v r j) / δ j) a0 (div_ne_zero Xr (δne r))
  have hcc : ∀ j ≤ r, ArtinGaloisProofs.a12_satake.cc v s j = X (gi v r j) := fun j hj => by
    rw [cc_eq, hse j hj]
    show δ j * (X (gi v r j) / δ j) = _
    field_simp [δne j]
  have hEf : ArtinGaloisProofs.a12_satake.IsHeckeEigenfunction₂ (ArtinGaloisProofs.a12_satake.cc v s) Ω :=
    ⟨ΩR, fun j hj J hJ y => by rw [rel j hj J hJ y, hcc j hj]⟩
  have hc : ArtinGaloisProofs.a12_satake.cc v s r ≠ 0 := ArtinGaloisProofs.a12_satake.cc_ne hs0
  refine ⟨s, hs0, fun y => ?_⟩
  have u := ArtinGaloisProofs.a12_satake.uniq hc hEf (ArtinGaloisProofs.a12_satake.isHeckeEigenfunction_sphericalFunction (v := v) hs0) y
  rw [iwasawaSphericalFunction_of_integral (one_mem _), one_mul, avg_bi v ΩL y] at u
  have Ω1 : Ω 1 = 1 := by
    show X 1 / (doubleCosetDegree v 1 : ℂ) = 1
    rw [X1, doubleCosetDegree_one]; simp
  rw [Ω1, one_mul] at u
  have hRK : ArtinGaloisProofs.a12_satake.IsRightIntegralInvariant₃ (v := v) (iwasawaSphericalFunction (v := v) s) := fun g kk hk => (isPhi_iwasawaSphericalFunction s).right kk hk g
  rw [ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction v s y (isReps_integralGL_Jr v y), ArtinGaloisProofs.a12_satake.fib' hRK (isReps_integralGL_Jr v y), ← u]
  show X y = _ * (X y / _)
  rw [show ((DoubleCosetRepresentatives₈ v y).card : ℂ) = (doubleCosetDegree v y : ℂ) from rfl, mul_div_cancel₀ _ (doubleCosetDegree_ne_zero v y)]

end satpt
end ArtinGaloisProofs.HeckeSpectralMeasurePair
