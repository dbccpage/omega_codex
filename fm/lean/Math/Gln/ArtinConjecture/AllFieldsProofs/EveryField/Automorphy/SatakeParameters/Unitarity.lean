import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.UnitarityStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField

theorem S5UnitP_sum_fin (n : ℕ) : ∑ i : Fin n, ((i : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    push_cast
    ring

theorem placeNorm_pos₂ {F : Type} [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) : 0 < SymplecticTransfer.qv v := by
  have h1 := SymplecticTransfer.norm_unif v
  have h2 : 0 < ‖((SymplecticTransfer.unif v : (AdelicSymplecticBasics.Fv F v)ˣ) : AdelicSymplecticBasics.Fv F v)‖ :=
    norm_pos_iff.mpr (Units.ne_zero _)
  rw [h1] at h2
  exact inv_pos.mp h2

theorem cocharacter_indicator_empty {F : Type} [Field F] [NumberField F] (n : ℕ) (v : AdelicSymplecticBasics.Pl F) :
    SymplecticTransfer.tμ n v (LocalHarmonicAnalysis.Sph.ind (∅ : Finset (Fin n))) = 1 := by
  ext i j
  simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, LocalHarmonicAnalysis.Sph.ind, Matrix.one_apply]

theorem cocharacter_indicator_univ {F : Type} [Field F] [NumberField F] (n : ℕ) (v : AdelicSymplecticBasics.Pl F) :
    SymplecticTransfer.tμ n v (LocalHarmonicAnalysis.Sph.ind (Finset.univ : Finset (Fin n))) =
      Matrix.GeneralLinearGroup.scalar (Fin n) (SymplecticTransfer.unif v) := by
  ext i j
  simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, LocalHarmonicAnalysis.Sph.ind, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.diagonal_apply]

theorem modulusFactor_indicator_empty {F : Type} [Field F] [NumberField F] (n : ℕ) (v : AdelicSymplecticBasics.Pl F) :
    SymplecticTransfer.δnh v (LocalHarmonicAnalysis.Sph.ind (∅ : Finset (Fin n))) = 1 := by
  simp [SymplecticTransfer.δnh, LocalHarmonicAnalysis.Sph.ind]

theorem modulusFactor_indicator_univ {F : Type} [Field F] [NumberField F] (n : ℕ) (v : AdelicSymplecticBasics.Pl F) :
    SymplecticTransfer.δnh v (LocalHarmonicAnalysis.Sph.ind (Finset.univ : Finset (Fin n))) = 1 := by
  unfold SymplecticTransfer.δnh
  simp only [LocalHarmonicAnalysis.Sph.ind, Finset.mem_univ, if_true, Int.cast_one, mul_one]
  rw [← Real.rpow_sum_of_pos (placeNorm_pos₂ v)]
  have hs : ∑ i : Fin n, -(((n : ℝ) - 1) / 2 - ((i : ℕ) : ℝ)) = 0 := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, S5UnitP_sum_fin]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hs, Real.rpow_zero]

theorem heckeConstant_empty_eq_univ {F : Type} [Field F] [NumberField F] (n : ℕ) (v : AdelicSymplecticBasics.Pl F) :
    LocalHarmonicAnalysis.Sph.HeckeFormulaConstant v (∅ : Finset (Fin n)) = LocalHarmonicAnalysis.Sph.HeckeFormulaConstant v (Finset.univ : Finset (Fin n)) := by
  have hA := LocalHarmonicAnalysis.Sph.integral_eq_CT_mul_sum_powersetCard (v := v) (∅ : Finset (Fin n)) (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hB := LocalHarmonicAnalysis.Sph.integral_eq_CT_mul_sum_powersetCard (v := v) (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℂ))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rw [Finset.card_empty, Finset.powersetCard_zero, Finset.sum_singleton, modulusFactor_indicator_empty] at hA
  rw [Finset.powersetCard_self, Finset.sum_singleton, modulusFactor_indicator_univ] at hB
  rw [hA] at hB
  simp only [Complex.ofReal_one, inv_one, mul_one] at hB
  exact_mod_cast hB

theorem S5UnitP_cc_unit {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
    {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {ω : (AdelicSymplecticBasics.Fv F v)ˣ →* ℂˣ} (hω : AutomorphicRepresentationsGL.IsLocalCentralCharacter ρ ω)
    {y : ρ.Y} (hy0 : y ≠ 0) (hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ρ.π k y = y)
    (u : (AdelicSymplecticBasics.Fv F v)ˣ) (hu : ‖(u : AdelicSymplecticBasics.Fv F v)‖ = 1) : ω u = 1 := by
  have hmem : Matrix.GeneralLinearGroup.scalar (Fin n) u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
    apply Subgroup.subset_closure
    refine ⟨?_, ?_⟩
    · intro i j
      rcases eq_or_ne i j with rfl | h
      · simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, hu]
      · simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h]
    · intro i j
      rw [← map_inv]
      rcases eq_or_ne i j with rfl | h
      · simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, hu]
      · simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h]
  have h1 := hy _ hmem
  rw [hω u] at h1
  have h2 : ((ω u : ℂ) - 1) • y = 0 := by
    rw [sub_smul, one_smul]
    simpa using sub_eq_zero.mpr h1
  rcases smul_eq_zero.mp h2 with h | h
  · exact Units.ext (by simpa [sub_eq_zero] using h)
  · exact absurd h hy0

theorem S5UnitP_cc_unif {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
    {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {α : Fin n → ℂ} {ω : (AdelicSymplecticBasics.Fv F v)ˣ →* ℂˣ}
    (hs : SymplecticTransfer.Smooth ρ.π) (hα : AutomorphicRepresentationsGL.HeckeM ρ α) (hω : AutomorphicRepresentationsGL.IsLocalCentralCharacter ρ ω)
    {y : ρ.Y} (hy0 : y ≠ 0) (hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ρ.π k y = y) :
    (ω (SymplecticTransfer.unif v) : ℂ) = ∏ a, α a := by
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual ℂ ρ.Y, l y ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 ((Module.forall_dual_apply_eq_zero_iff ℂ y).mp h)
  have h0 := RankinSelbergTheory.hecke_eig hs hα hy l (∅ : Finset (Fin n))
  have hU := RankinSelbergTheory.hecke_eig hs hα hy l (Finset.univ : Finset (Fin n))
  have e0 : (fun k : ↥(SymplecticTransfer.IntegralGLSubgroup v (Fin n)) => l ((ρ.π (↑k * SymplecticTransfer.tμ n v (LocalHarmonicAnalysis.Sph.ind (∅ : Finset (Fin n))))) y)) =
      fun _ => l y := by
    funext k
    rw [cocharacter_indicator_empty, mul_one, hy k k.2]
  have eU : (fun k : ↥(SymplecticTransfer.IntegralGLSubgroup v (Fin n)) =>
      l ((ρ.π (↑k * SymplecticTransfer.tμ n v (LocalHarmonicAnalysis.Sph.ind (Finset.univ : Finset (Fin n))))) y)) =
      fun _ => (ω (SymplecticTransfer.unif v) : ℂ) * l y := by
    funext k
    rw [cocharacter_indicator_univ, map_mul, Module.End.mul_apply, hω, LinearMap.smul_apply, Module.End.one_apply,
      map_smul, hy k k.2, map_smul, smul_eq_mul]
  rw [e0] at h0
  rw [eU, MeasureTheory.integral_const_mul, h0] at hU
  rw [Finset.card_empty] at hU
  rw [Finset.card_univ, Fintype.card_fin] at hU
  have hes0 : LocalHarmonicAnalysis.Sph.es 0 α = 1 := by simp [LocalHarmonicAnalysis.Sph.es]
  have hesU : LocalHarmonicAnalysis.Sph.es n α = ∏ a, α a := by
    unfold LocalHarmonicAnalysis.Sph.es
    have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
    have hp := Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    rw [hc] at hp
    rw [hp, Finset.sum_singleton]
  rw [hes0] at hU
  rw [hesU, ← heckeConstant_empty_eq_univ] at hU
  have hCT : (LocalHarmonicAnalysis.Sph.HeckeFormulaConstant v (∅ : Finset (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast (LocalHarmonicAnalysis.Sph.zero_lt_CT (v := v) (∅ : Finset (Fin n))).ne'
  have key : ((ω (SymplecticTransfer.unif v) : ℂ) - ∏ a, α a) * ((LocalHarmonicAnalysis.Sph.HeckeFormulaConstant v (∅ : Finset (Fin n)) : ℂ) * l y) = 0 := by
    linear_combination hU
  rcases mul_eq_zero.mp key with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (mul_ne_zero hCT hl)

theorem s5Unit_holds : S5Unit := by
  intro E _ π v hsph hsat
  apply AutomorphicTensorProduct.unit_of_ex π (v := v)
  have hgood : (π.f.loc v).Good := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π.f v
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex hgood hsph
  have hsatα : AutomorphicTensorProduct.sat (π.f.loc v) = AutomorphicRepresentationsGL.ms α := AutomorphicTensorProduct.sat_of_hecke hα
  have hαn : ∀ a, ‖α a‖ = 1 := fun a =>
    hsat _ (by rw [hsatα]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ a))
  have hsph' := hsph
  unfold AutomorphicComparison.Rp.Sph at hsph'
  obtain ⟨y, hy0, hy⟩ := hsph'
  let ω : (AdelicSymplecticBasics.Fv (↥E) v)ˣ →* ℂˣ := BaseChangeAndInduction.cc (AutomorphicTensorProduct.localComponentClass π.f v)
  have hcc : AutomorphicRepresentationsGL.IsLocalCentralCharacter (π.f.loc v) ω := BaseChangeAndInduction.cc_spec (x := WeilDeligneTheory.ptV E v) hgood
  have hunif := S5UnitP_cc_unif hgood.1 hα hcc hy0 hy
  have hunit := S5UnitP_cc_unit hcc hy0 hy
  have hall : ∀ u : (AdelicSymplecticBasics.Fv (↥E) v)ˣ, ‖((ω u : ℂˣ) : ℂ)‖ = 1 := by
    intro u
    obtain ⟨k, u', hu', rfl⟩ := SymplecticTransfer.exists_unif_zpow (v := v) u
    rw [map_mul, map_zpow, hunit u' hu', mul_one, Units.val_zpow_eq_zpow_val, norm_zpow, hunif, norm_prod,
      Finset.prod_eq_one (fun a _ => hαn a), one_zpow]
  intro u
  rw [mul_zero, Real.rpow_zero]
  exact hall u

end ArtinAllFieldsProofs.EfAuto
