import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.HeckeAdjointness
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.Statements.Volumes.PeterssonSeparation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PeterssonFiniteVolume₂
open ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGaloisProofs.MeanTestSpectralIdentity

section sep
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem adelicScalar_inv_mul_cancel_left (z : (RamanujanSelberg.Ad k)ˣ) (x : RamanujanSelberg.G k N) : RamanujanSelberg.blockScalarDiagonal N z⁻¹ * (RamanujanSelberg.blockScalarDiagonal N z * x) = x := by
  have e : ∀ w : (RamanujanSelberg.Ad k)ˣ, (RamanujanSelberg.blockScalarDiagonal N w : RamanujanSelberg.G k N).val = Matrix.scalar (Fin N) (w : RamanujanSelberg.Ad k) := fun w => by
    ext i j
    simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, Matrix.scalar_apply]
  have : (RamanujanSelberg.blockScalarDiagonal N z⁻¹ : RamanujanSelberg.G k N) * RamanujanSelberg.blockScalarDiagonal N z = 1 := by
    refine Units.ext ?_
    rw [Units.val_mul, e, e, Units.val_one, ← map_mul, Units.inv_mul, map_one]
  rw [← mul_assoc, this, one_mul]

theorem norm_le_one_of {ψ : RamanujanSelberg.G k N → ℂ} (cψ : RamanujanSelberg.IsCuspForm ψ) {z : (RamanujanSelberg.Ad k)ˣ} {c : ℂ}
    (h : ∀ x, ψ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * ψ x) : ‖c‖ ≤ 1 := by
  obtain ⟨x0, hx0⟩ := Function.ne_iff.1 cψ.ne
  obtain ⟨C, hC⟩ := cψ.bdd
  have it : ∀ m : ℕ, ψ ((RamanujanSelberg.blockScalarDiagonal N z) ^ m * x0) = c ^ m * ψ x0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, h, ih, pow_succ']; ring
  by_contra hc
  rw [not_le] at hc
  have hp : 0 < ‖ψ x0‖ := norm_pos_iff.2 hx0
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖ψ x0‖) hc
  have := hC ((RamanujanSelberg.blockScalarDiagonal N z) ^ m * x0)
  rw [it, norm_mul, norm_pow] at this
  rw [div_lt_iff₀ hp] at hm
  linarith

theorem norm_one_of {ψ : RamanujanSelberg.G k N → ℂ} (cψ : RamanujanSelberg.IsCuspForm ψ) {z : (RamanujanSelberg.Ad k)ˣ} {c c' : ℂ}
    (h1 : ∀ x, ψ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * ψ x) (h2 : ∀ x, ψ (RamanujanSelberg.blockScalarDiagonal N z⁻¹ * x) = c' * ψ x) : ‖c‖ = 1 := by
  obtain ⟨x0, hx0⟩ := Function.ne_iff.1 cψ.ne
  have e : c' * c = 1 := by
    have := adelicScalar_inv_mul_cancel_left (N := N) z x0
    have h := congrArg ψ this
    rw [h2, h1, ← mul_assoc] at h
    exact mul_right_cancel₀ hx0 (h.trans (one_mul _).symm)
  have a1 := norm_le_one_of cψ h1
  have a2 := norm_le_one_of cψ h2
  have a3 : ‖c'‖ * ‖c‖ = 1 := by rw [← norm_mul, e, norm_one]
  nlinarith [norm_nonneg c, norm_nonneg c']

theorem esymm_zero_eq_one₄ {N : ℕ} (t : Fin N → ℂ) : es t 0 = 1 := by simp [es]

theorem heckeEigenvalue_eq_modulus_mul_esymm (v : RamanujanSelberg.Pl k) (t : Fin N → ℂ) (r : ℕ) :
    ArtinGaloisProofs.a12_satake.cc v t r = (SymplecticTransfer.δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N r)) : ℂ) * es t r := rfl

end sep

set_option maxHeartbeats 800000 in
theorem petSep : ArtinGalois.AutomorphicHeckeAnalysis.PeterssonSatakeSeparation.PeterssonOrthogonalOfUnitarySatakeNe := by
  intro hU k _ _ gl N ψ φ u a a' cψ cφ hc sψ sφ ua ua' hne
  have hR : (gl.Z N).μ.IsMulRightInvariant := (hU k N (gl.Z N)).1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact absurd (by rw [Multiset.card_eq_zero.1 sφ.1, Multiset.card_eq_zero.1 sψ.1]) hne
  have : NeZero N := ⟨hN.ne'⟩
  have hv : (gl.Z N).μ ((gl.Z N).D ∩ determinantSlab₂) < ⊤ :=
    vol_gen (gl.Z N) _ fun e he x hx => by rw [← ab_eq e he x]; exact hx
  obtain ⟨t, rfl⟩ := exists_univ_map_eq_multiset a sφ.1
  obtain ⟨t', rfl⟩ := exists_univ_map_eq_multiset a' sψ.1
  have ut : ∀ j, ‖t j‖ = 1 := fun j => ua _ (Multiset.mem_map_of_mem _ (Finset.mem_univ j))
  have ut' : ∀ j, ‖t' j‖ = 1 := fun j => ua' _ (Multiset.mem_map_of_mem _ (Finset.mem_univ j))
  have nz : ∀ j, t j ≠ 0 := fun j h => by have := ut j; rw [h, norm_zero] at this; exact zero_ne_one this
  have nz' : ∀ j, t' j ≠ 0 := fun j h => by have := ut' j; rw [h, norm_zero] at this; exact zero_ne_one this
  have hc' : ∀ z : (RamanujanSelberg.Ad k)ˣ, ∃ c : ℂ, ‖c‖ = 1 ∧ (∀ x, ψ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * ψ x) ∧
      ∀ x, φ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * φ x := fun z => by
    obtain ⟨c, h1, h2⟩ := hc z
    obtain ⟨c', h1', -⟩ := hc z⁻¹
    exact ⟨c, norm_one_of cψ h1 h1', h1, h2⟩
  by_contra hP
  have key : ∀ gg : GL (Fin N) (u.adicCompletion k),
      ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ u t' gg = conj (ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ u t gg⁻¹) := by
    intro gg
    have adj := hecke_adjoint_setIntegral_slab gl hN hv gg cψ cφ sψ.2.1 sφ.2.1 hc'
    obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := N) (v := u) gg
    obtain ⟨J', hJ'⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := N) (v := u) gg⁻¹
    have h1 : ∀ x, RamanujanSelberg.hecke u gg ψ x = ψ x * ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ u t' gg := fun x => by
      rw [ArtinGaloisProofs.a12_satake.hecke_eq sψ nz' gg hJ x, ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction u t' gg hJ]
    have h2 : ∀ x, RamanujanSelberg.hecke u gg⁻¹ φ x = φ x * ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ u t gg⁻¹ := fun x => by
      rw [ArtinGaloisProofs.a12_satake.hecke_eq sφ nz gg⁻¹ hJ' x, ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction u t gg⁻¹ hJ']
    simp_rw [h1, h2] at adj
    have eL : ∫ x in (gl.Z N).D ∩ determinantSlab₂, ψ x * ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ u t' gg * conj (φ x) ∂(gl.Z N).μ =
        ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ u t' gg * peterssonProduct gl ψ φ := by
      unfold peterssonProduct; rw [← integral_const_mul]; congr 1; funext x; ring
    have eR : ∫ x in (gl.Z N).D ∩ determinantSlab₂, ψ x * conj (φ x * ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ u t gg⁻¹) ∂(gl.Z N).μ =
        conj (ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ u t gg⁻¹) * peterssonProduct gl ψ φ := by
      unfold peterssonProduct; rw [← integral_const_mul]; congr 1; funext x; rw [map_mul]; ring
    rw [eL, eR] at adj
    exact mul_right_cancel₀ hP adj
  have hε : (∏ j, t j) * conj (∏ j, t j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [norm_prod, ut]
  have hcε : conj (∏ j, t j)⁻¹ = ∏ j, t j := by
    rw [map_inv₀, eq_inv_of_mul_eq_one_right hε, inv_inv]
  have K : ∀ i ≤ N, ArtinGaloisProofs.a12_satake.cc u t' i = conj ((∏ j, t j)⁻¹ * ArtinGaloisProofs.a12_satake.cc u t (N - i)) :=
    fun i hi => by
      have := key (ArtinGaloisProofs.HeckeSpectralMeasurePair.gi u N i)
      rwa [ArtinGaloisProofs.HeckeSpectralMeasurePair.heckeEigenvalue_generator_inv u nz hi, ArtinGaloisProofs.HeckeSpectralMeasurePair.heckeEigenvalue_minuscule₂ u nz' hi] at this
  have hδp : ∀ r, 0 < SymplecticTransfer.δnh u (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N r)) := fun r => LocalHarmonicAnalysis.Sph.δnh_pos _
  have K0 := K 0 (Nat.zero_le _)
  rw [Nat.sub_zero, ArtinGaloisProofs.HeckeSpectralMeasurePair.cc_r, heckeEigenvalue_eq_modulus_mul_esymm, esymm_zero_eq_one₄, map_mul, hcε, mul_one] at K0
  have hδ0 : (SymplecticTransfer.δnh u (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N 0)) : ℂ) = 1 := K0.trans hε
  have KN := K N le_rfl
  rw [Nat.sub_self, ArtinGaloisProofs.HeckeSpectralMeasurePair.cc_r, heckeEigenvalue_eq_modulus_mul_esymm, esymm_zero_eq_one₄, mul_one, map_mul, hcε, Complex.conj_ofReal, hδ0,
    mul_one] at KN
  have hes : ∀ i ≤ N, es t' i = es t i := by
    intro i hi
    have Ki := K i hi
    have Kj := K (N - i) (Nat.sub_le N i)
    rw [Nat.sub_sub_self hi] at Kj
    rw [heckeEigenvalue_eq_modulus_mul_esymm, heckeEigenvalue_eq_modulus_mul_esymm, esymm_compl_eq_prod_mul_conj t ut hi, map_mul, map_mul, map_mul, hcε, Complex.conj_ofReal, Complex.conj_conj] at Ki
    rw [heckeEigenvalue_eq_modulus_mul_esymm, heckeEigenvalue_eq_modulus_mul_esymm, esymm_compl_eq_prod_mul_conj t' ut' hi, KN, map_mul, map_mul, hcε, Complex.conj_ofReal] at Kj
    have Kj' := congrArg conj Kj
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at Kj'
    set A : ℂ := (SymplecticTransfer.δnh u (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N i)) : ℂ)
    set B : ℂ := (SymplecticTransfer.δnh u (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N (N - i))) : ℂ)
    set ε : ℂ := ∏ j, t j
    have A1 : A * es t' i = B * es t i := by linear_combination Ki + B * es t i * hε
    have A2 : B * es t' i = A * es t i := by
      linear_combination ε * Kj' - (B * es t' i - A * es t i) * hε
    have hs : A + B ≠ 0 := by
      simp only [A, B]
      exact_mod_cast (add_pos (hδp i) (hδp (N - i))).ne'
    exact mul_left_cancel₀ hs (by linear_combination A1 + A2)
  apply hne
  refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_esymm (n := N) (by simp) (by simp) fun i hi => ?_
  rw [Finset.esymm_map_val, Finset.esymm_map_val]
  exact (hes i hi).symm

end ArtinGaloisProofs.PeterssonFiniteVolume₂
