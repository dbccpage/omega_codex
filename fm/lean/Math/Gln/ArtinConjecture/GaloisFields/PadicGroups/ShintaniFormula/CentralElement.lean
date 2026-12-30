import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.HeckeSums
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CasselmanShalikaHeckeSums
open SymplecticTransfer LocalHarmonicAnalysis.Sph UnitarySimilitudeShimura.HeckePolynomialTransfer ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm

variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem right_invariant_integralGL {W : x.G N → ℂ}
    (hK : ∀ (a u : x.G N), (∀ i j, ‖u.val i j‖ ≤ 1) → (∀ i j, ‖(u⁻¹ : x.G N).val i j‖ ≤ 1) → W (a * u) = W a) :
    ∀ k ∈ IntegralGLSubgroup x.v (Fin N), ∀ g, W (g * k) = W g := fun k hk g =>
  hK g k (SymplecticTransfer.mem_integralGLSubgroup.1 hk).1 (SymplecticTransfer.mem_integralGLSubgroup.1 hk).2

theorem hsum {W : x.G N → ℂ} {α : Fin N → ℂ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ)
    (hK : ∀ k ∈ IntegralGLSubgroup x.v (Fin N), ∀ g, W (g * k) = W g) (hH : HeckeEig x α W) {j : ℕ} (hj : j ≤ N) :
    ∃ J : Finset (GL (Fin N) (AdelicSymplecticBasics.Fv x.F x.v)), DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup x.v (Fin N)) (tμ N x.v (ind (Lj N j))) J ∧
      ∀ g, ∑ y ∈ J, W (g * y) = (δnh x.v (ind (Lj N j)) : ℂ) * es j α * W g := by
  obtain ⟨k1, k2, J, h1, h2, e, hJ⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (K := x.F) (v := x.v) (n := N) ϖ hϖ j hj
  have ko : RamanujanSelberg.KO x.v N = IntegralGLSubgroup x.v (Fin N) := RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL
  refine ⟨J, ko ▸ hJ, fun g => ?_⟩
  have hf : ∀ y, ∀ k ∈ RamanujanSelberg.KO x.v N, W (g * y * k) = W (g * y) := fun y k hk =>
    hK k (ko ▸ hk) _
  have o := orbit_fn hJ h1 h2 e (fun y => W (g * y)) (fun y k hk => by rw [← mul_assoc, hf y k hk])
  have := hH ϖ hϖ j hj g
  rw [show localHeckeOperator x W (RamanujanSelberg.blockScalarDiagonal j ϖ) g = ∑ y ∈ J, W (g * y) from o] at this
  rw [this, RamanujanSelberg.HeckeCosetSatake.delta j hj, Finset.esymm_map_val]
  simp only [es]
  push_cast
  rfl

theorem uniformizerScalar_mul_comm (k : GL (Fin N) (AdelicSymplecticBasics.Fv x.F x.v)) : tμ N x.v (ind (Lj N N)) * k = k * tμ N x.v (ind (Lj N N)) := by
  have e : ∀ i : Fin N, ind (Lj N N) i = 1 := fun i => by
    simp only [ind, Lj, Finset.mem_filter, Finset.mem_univ, true_and]; rw [if_pos (by omega)]
  refine Units.ext ?_
  simp only [Units.val_mul, tμ, diagonalGL_val, e, zpow_one]
  ext a b
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem Lj_self_eq_univ : Lj N N = Finset.univ := by
  ext i; simp [Lj]

theorem powersetCard_univ_eq_singleton : Finset.powersetCard N (Finset.univ : Finset (Fin N)) = {Finset.univ} := by
  simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin N))

theorem CT_Lj_self_eq_one : HeckeFormulaConstant x.v (Lj N N) = 1 := by
  have := compactSpace_integralGL₃ (v := x.v) (n := N)
  have b := integral_eq_CT_mul_sum_powersetCard (v := x.v) (Lj N N) (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rw [card_Lj le_rfl, powersetCard_univ_eq_singleton, Finset.sum_singleton] at b
  have d : (δnh x.v (ind (Finset.univ : Finset (Fin N))) : ℝ) = 1 := by
    have := RamanujanSelberg.HeckeCosetSatake.delta (v := x.v) (n := N) N le_rfl
    rw [Lj_self_eq_univ] at this
    simpa using this
  rw [d] at b
  simp [integral_const] at b
  exact_mod_cast b.symm

theorem central {W : x.G N → ℂ} {α : Fin N → ℂ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ)
    (hK : ∀ k ∈ IntegralGLSubgroup x.v (Fin N), ∀ g, W (g * k) = W g) (hH : HeckeEig x α W) (g : x.G N) :
    W (g * tμ N x.v (ind (Lj N N))) = (∏ i, α i) * W g := by
  have := compactSpace_integralGL₃ (v := x.v) (n := N)
  obtain ⟨J, hJ, hs⟩ := hsum hϖ hK hH (j := N) le_rfl
  have h := integral_hecke_eq_eigenvalue_mul le_rfl hJ hK (es N α) hs (Lj N N) (card_Lj le_rfl) g
  rw [CT_Lj_self_eq_one] at h
  have i1 : ∀ k : IntegralGLSubgroup x.v (Fin N), W (g * (k * tμ N x.v (ind (Lj N N)))) = W (g * tμ N x.v (ind (Lj N N))) :=
    fun k => by rw [← uniformizerScalar_mul_comm, ← mul_assoc, hK _ k.2]
  simp only [i1, integral_const] at h
  rw [probReal_univ, one_smul] at h
  rw [h]
  simp [es, powersetCard_univ_eq_singleton]
end ArtinGaloisProofs.CasselmanShalikaHeckeSums
