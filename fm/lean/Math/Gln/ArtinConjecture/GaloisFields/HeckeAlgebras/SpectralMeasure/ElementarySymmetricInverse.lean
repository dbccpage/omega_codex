import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.Support
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Triangularity
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section gen
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem sum_c (r : ℕ) : ∑ i : Fin r, (((r : ℝ) - 1) / 2 - (i : ℕ)) = 0 := by
  have h : ∀ m : ℕ, (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = m * (m - 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun i => (i : ℝ))]
  have := h r
  linarith

def t0 (v : RamanujanSelberg.Pl k) (r : ℕ) : Fin r → ℂ := fun i => ((qv v ^ (((r : ℝ) - 1) / 2 - (i : ℕ)) : ℝ) : ℂ)

theorem t0_ne (v : RamanujanSelberg.Pl k) (i : Fin r) : t0 v r i ≠ 0 := by
  unfold t0; exact_mod_cast (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).ne'

theorem sphF_t0 (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) : iwasawaSphericalFunction (v := v) (t0 v r) y = 1 := by
  obtain ⟨a, ha⟩ := ArtinGaloisProofs.a12_satake.exists_iwasawa_exponent v y
  rw [ArtinGaloisProofs.a12_satake.sphericalFunction_eq_of_iwasawa v _ ha]
  unfold δnh t0
  have hq := residueCard_pos₃ v
  rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Real.rpow_intCast, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
  convert Complex.ofReal_one using 2
  convert Real.rpow_zero (qv v) using 2
  ring

theorem prod_t0 (v : RamanujanSelberg.Pl k) : ∏ i, t0 v r i = 1 := by
  unfold t0
  rw [← Complex.ofReal_prod, ← Real.rpow_sum_of_pos (residueCard_pos₃ v), sum_c, Real.rpow_zero, Complex.ofReal_one]

end gen

section cen
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

abbrev gi (v : RamanujanSelberg.Pl k) (r i : ℕ) : GL (Fin r) (v.adicCompletion k) := tμ r v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i))

theorem indicator_fullIndexSet_eq_one (i : Fin r) : LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r r) i = 1 := by
  simp [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj]

theorem topHeckeGenerator_mul_comm (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) : gi v r r * y = y * gi v r r := by
  have hd : (gi v r r).val = Matrix.diagonal fun _ => (unif v).val := by
    show (dg fun i => unif v ^ LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r r) i).val = _
    rw [diagonalGL_val]; congr 1; funext i; rw [indicator_fullIndexSet_eq_one, zpow_one]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hd]
  ext a b
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem reps_central {H : Type} [Group H] {K : Subgroup H} {g z : H} {J : Finset H} (hz : ∀ y, z * y = y * z)
    (hJ : DefiniteUnitaryGroup.IsReps K g J) : DefiniteUnitaryGroup.IsReps K (g * z) (J.map ⟨(· * z), mul_left_injective z⟩) := by
  have hz' : ∀ y, z⁻¹ * y * z = y := fun y => by rw [mul_assoc, ← hz y, ← mul_assoc, inv_mul_cancel, one_mul]
  refine ⟨fun j hj => ?_, fun u hu w hw => ?_⟩
  · obtain ⟨h, hh, rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨a, ha, b, hb, rfl⟩ := hJ.1 h hh
    exact ⟨a, ha, b, hb, by
      show a * g * b * z = a * (g * z) * b
      rw [mul_assoc (a * g) b z, ← hz b, ← mul_assoc, mul_assoc a g z]⟩
  · obtain ⟨h, ⟨hh, hk⟩, huniq⟩ := hJ.2 u hu w hw
    have key : ∀ h' : H, (h' * z)⁻¹ * (u * (g * z) * w) = h'⁻¹ * (u * g * w) := fun h' => by
      have e : u * (g * z) * w = u * g * w * z := by
        rw [← mul_assoc u g z, mul_assoc (u * g) z w, hz w, ← mul_assoc]
      rw [e, mul_inv_rev, show z⁻¹ * h'⁻¹ * (u * g * w * z) = z⁻¹ * (h'⁻¹ * (u * g * w)) * z by group, hz']
    refine ⟨h * z, ⟨Finset.mem_map_of_mem _ hh, by rw [key]; exact hk⟩, fun j hj => ?_⟩
    obtain ⟨h', hh', rfl⟩ := Finset.mem_map.1 hj.1
    have := huniq h' ⟨hh', by rw [← key]; exact hj.2⟩
    show h' * z = h * z
    rw [this]

theorem cc_r (v : RamanujanSelberg.Pl k) (t : Fin r → ℂ) : ArtinGaloisProofs.a12_satake.cc v t r = ∏ i, t i := by
  unfold ArtinGaloisProofs.a12_satake.cc
  rw [RamanujanSelberg.HeckeCosetSatake.delta (v := v) r le_rfl, Nat.sub_self, mul_zero, pow_zero, Complex.ofReal_one, one_mul,
    show Finset.powersetCard r (Finset.univ : Finset (Fin r)) = {Finset.univ} by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin r)), Finset.sum_singleton]

theorem reps_z (v : RamanujanSelberg.Pl k) : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin r)) (gi v r r) {gi v r r} := by
  refine ⟨fun j hj => ⟨1, one_mem _, 1, one_mem _, by rw [Finset.mem_singleton.1 hj]; group⟩, fun u hu w hw => ?_⟩
  have e : (gi v r r)⁻¹ * (u * gi v r r * w) = u * w := by
    rw [show u * gi v r r * w = gi v r r * (u * w) by rw [← topHeckeGenerator_mul_comm v u, mul_assoc], ← mul_assoc,
      inv_mul_cancel, one_mul]
  refine ⟨gi v r r, ⟨Finset.mem_singleton_self _, by rw [e]; exact mul_mem hu hw⟩, fun j hj => Finset.mem_singleton.1 hj.1⟩

theorem sphericalFunction_central [NeZero r] (v : RamanujanSelberg.Pl k) {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0) (y : GL (Fin r) (v.adicCompletion k)) :
    iwasawaSphericalFunction (v := v) t (y * gi v r r) = (∏ i, t i) * iwasawaSphericalFunction (v := v) t y := by
  have := (ArtinGaloisProofs.a12_satake.isHeckeEigenfunction_sphericalFunction (v := v) ht).2 r le_rfl {gi v r r} (reps_z v) y
  rw [Finset.sum_singleton, cc_r] at this
  exact this

theorem heckeEigenvalue_integralGL_mul (v : RamanujanSelberg.Pl k) (t : Fin r → ℂ) (g : GL (Fin r) (v.adicCompletion k)) {k0 : GL (Fin r) (v.adicCompletion k)}
    (hk0 : k0 ∈ IntegralGLSubgroup v (Fin r)) : sphericalHeckeEigenvalue₂ v t (k0 * g) = sphericalHeckeEigenvalue₂ v t g := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) g
  rw [ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction v t _ (ArtinGaloisProofs.a12_satake.reps_congr hk0 (one_mem _) (by group) hJ),
    ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction v t g hJ]

theorem lamG_mul_gi_inv [NeZero r] (v : RamanujanSelberg.Pl k) {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0) (g : GL (Fin r) (v.adicCompletion k)) :
    sphericalHeckeEigenvalue₂ v t (g * (gi v r r)⁻¹) = (∏ i, t i)⁻¹ * sphericalHeckeEigenvalue₂ v t g := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) g
  have hz : ∀ y, (gi v r r)⁻¹ * y = y * (gi v r r)⁻¹ := fun y => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, topHeckeGenerator_mul_comm v y, mul_assoc, mul_inv_cancel, mul_one]
  rw [ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction v t _ (reps_central hz hJ), ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction v t g hJ,
    Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e := sphericalFunction_central v ht (h * (gi v r r)⁻¹)
  rw [inv_mul_cancel_right] at e
  have h0 : (∏ i, t i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ht i
  rw [e, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  rfl

end cen

section ginv
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem tμ_add (v : RamanujanSelberg.Pl k) (μ ν : Fin r → ℤ) : tμ r v (μ + ν) = tμ r v μ * tμ r v ν := by
  unfold SymplecticTransfer.tμ; rw [← diagonalGL_mul₂]; congr 1; funext j; simp [zpow_add]

theorem tμ_neg (v : RamanujanSelberg.Pl k) (μ : Fin r → ℤ) : tμ r v (-μ) = (tμ r v μ)⁻¹ := by
  unfold SymplecticTransfer.tμ; rw [← diagonalGL_inv₃]; congr 1; funext j; simp [zpow_neg]

theorem gi_inv (v : RamanujanSelberg.Pl k) {i : ℕ} (hi : i ≤ r) : ∃ k1 ∈ IntegralGLSubgroup v (Fin r), ∃ k2 ∈ IntegralGLSubgroup v (Fin r),
    (gi v r i)⁻¹ = k1 * (gi v r (r - i) * (gi v r r)⁻¹) * k2 := by
  obtain ⟨k1, hk1, k2, hk2, e⟩ := UnitarySimilitudeShimura.HeckePolynomialTransfer.exists_ind_Fj_eq_mul_ind_Lj_mul (w := v) (N := r) (j := r - i) (Nat.sub_le r i)
  have hmu : -LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i) = LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.FirstIndices₂ r (r - i)) + -LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r r) := by
    funext j
    simp only [Pi.neg_apply, Pi.add_apply, LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, UnitarySimilitudeShimura.HeckePolynomialTransfer.FirstIndices₂, Finset.mem_filter, Finset.mem_univ,
      true_and]
    split_ifs <;> omega
  have hz : ∀ y, (gi v r r)⁻¹ * y = y * (gi v r r)⁻¹ := fun y => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, topHeckeGenerator_mul_comm v y, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨k1, hk1, k2, hk2, ?_⟩
  show (tμ r v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i)))⁻¹ = _
  rw [← tμ_neg, hmu, tμ_add, tμ_neg, e, mul_assoc (k1 * _) k2, ← hz k2, ← mul_assoc, mul_assoc k1]

theorem heckeEigenvalue_generator_inv [NeZero r] (v : RamanujanSelberg.Pl k) {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0) {i : ℕ} (hi : i ≤ r) :
    sphericalHeckeEigenvalue₂ v t (gi v r i)⁻¹ = (∏ j, t j)⁻¹ * ArtinGaloisProofs.a12_satake.cc v t (r - i) := by
  obtain ⟨k1, hk1, k2, hk2, e⟩ := gi_inv v hi
  rw [e, ArtinGaloisProofs.a12_satake.lamG_mul_integral v t _ hk2, heckeEigenvalue_integralGL_mul v t _ hk1, lamG_mul_gi_inv v ht, heckeEigenvalue_minuscule₂ v ht (Nat.sub_le r i)]

theorem card_lam (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) {J : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup v (Fin r)) g J) : (J.card : ℂ) = sphericalHeckeEigenvalue₂ v (t0 v r) g := by
  rw [ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction v _ g hJ]
  simp [sphF_t0]

theorem esymm_compl {s : Fin r → ℂ} (hs : ∀ i, s i ≠ 0) {i : ℕ} (_hi : i ≤ r) :
    (Finset.univ.val.map s).esymm (r - i) = (∏ j, s j) * (Finset.univ.val.map fun j => (s j)⁻¹).esymm i := by
  rw [Finset.esymm_map_val, Finset.esymm_map_val, Finset.mul_sum]
  refine Finset.sum_nbij' (fun A => Aᶜ) (fun A => Aᶜ) ?_ ?_ (fun A _ => compl_compl A) (fun A _ => compl_compl A) ?_
  · intro A hA
    simp only [Finset.mem_powersetCard] at hA ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, hA.2, Fintype.card_fin]; omega
  · intro A hA
    simp only [Finset.mem_powersetCard] at hA ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, hA.2, Fintype.card_fin]
  · intro A _
    have h1 := Finset.prod_compl_mul_prod A s
    have h2 : ∏ j ∈ Aᶜ, s j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hs j
    rw [Finset.prod_inv_distrib, ← h1, mul_comm (∏ j ∈ Aᶜ, s j), mul_assoc, mul_inv_cancel₀ h2, mul_one]

end ginv
end ArtinGaloisProofs.HeckeSpectralMeasurePair
