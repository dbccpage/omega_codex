import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.ProductBound
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section alg
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def u0 (v : RamanujanSelberg.Pl k) (r : ℕ) : Fin r → ℝ := fun i => qv v ^ (((r : ℝ) - 1) / 2 - (i : ℕ))

theorem u0_pos (v : RamanujanSelberg.Pl k) (i : Fin r) : 0 < u0 v r i := Real.rpow_pos_of_pos (residueCard_pos₃ v) _

theorem cc_eq (v : RamanujanSelberg.Pl k) (s : Fin r → ℂ) (i : ℕ) : ArtinGaloisProofs.a12_satake.cc v s i =
    (δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i)) : ℂ) * (Finset.univ.val.map s).esymm i := by
  unfold ArtinGaloisProofs.a12_satake.cc; rw [Finset.esymm_map_val]

theorem norm_cc (v : RamanujanSelberg.Pl k) (s : Fin r → ℂ) (i : ℕ) : ‖ArtinGaloisProofs.a12_satake.cc v s i‖ =
    δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i)) * ‖(Finset.univ.val.map s).esymm i‖ := by
  rw [cc_eq, norm_mul, Complex.norm_of_nonneg (δnh_pos _).le]

theorem δ_symm (v : RamanujanSelberg.Pl k) {i : ℕ} (hi : i ≤ r) :
    δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r (r - i))) = δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i)) := by
  have h1 := RamanujanSelberg.HeckeCosetSatake.delta (v := v) (n := r) (r - i) (Nat.sub_le r i)
  have h2 := RamanujanSelberg.HeckeCosetSatake.delta (v := v) (n := r) i hi
  rw [Nat.sub_sub_self hi, mul_comm] at h1
  exact_mod_cast h1.trans h2.symm

theorem esymm_t0 (v : RamanujanSelberg.Pl k) (i : ℕ) : ‖(Finset.univ.val.map (t0 v r)).esymm i‖ =
    (Finset.univ.val.map (u0 v r)).esymm i := by
  have e : (Finset.univ.val.map (t0 v r)).esymm i = (((Finset.univ.val.map (u0 v r)).esymm i : ℝ) : ℂ) := by
    rw [Finset.esymm_map_val, Finset.esymm_map_val]; push_cast; rfl
  rw [e, Complex.norm_of_nonneg]
  rw [Finset.esymm_map_val]
  exact Finset.sum_nonneg fun A _ => Finset.prod_nonneg fun j _ => (u0_pos v j).le

theorem t0_rev (v : RamanujanSelberg.Pl k) (i : Fin r) : (t0 v r i)⁻¹ = t0 v r (Fin.rev i) := by
  unfold t0
  rw [← Complex.ofReal_inv, ← Real.rpow_neg (residueCard_pos₃ v).le]
  congr 2
  rw [Fin.val_rev]
  have : i.val + 1 ≤ r := i.isLt
  rw [Nat.cast_sub this]; push_cast; ring

theorem esymm_t0_inv (v : RamanujanSelberg.Pl k) (i : ℕ) :
    (Finset.univ.val.map fun j => (t0 v r j)⁻¹).esymm i = (Finset.univ.val.map (t0 v r)).esymm i := by
  have : (fun j => (t0 v r j)⁻¹) = t0 v r ∘ Fin.revPerm := funext fun j => t0_rev v j
  rw [this, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem esymm_big {s : Fin r → ℂ} {i : ℕ} (hi : r < i) : (Finset.univ.val.map s).esymm i = 0 := by
  rw [Finset.esymm_map_val, Finset.powersetCard_eq_empty.2 (by simpa using hi), Finset.sum_empty]

theorem esymm_big' {s : Fin r → ℝ} {i : ℕ} (hi : r < i) : (Finset.univ.val.map s).esymm i = 0 := by
  rw [Finset.esymm_map_val, Finset.powersetCard_eq_empty.2 (by simpa using hi), Finset.sum_empty]

theorem ann_of_bounds (v : RamanujanSelberg.Pl k) (hr : 1 ≤ r) {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0)
    (h1 : ∀ i ≤ r, ‖ArtinGaloisProofs.a12_satake.cc v t i‖ ≤ ‖ArtinGaloisProofs.a12_satake.cc v (t0 v r) (r - i)‖)
    (h2 : ∀ i ≤ r, ‖(∏ j, t j)⁻¹ * ArtinGaloisProofs.a12_satake.cc v t (r - i)‖ ≤ ‖ArtinGaloisProofs.a12_satake.cc v (t0 v r) i‖) (j : Fin r) :
    RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t j‖ ∧ ‖t j‖ ≤ RamanujanSelberg.q v ^ (r : ℝ) := by
  have hM : 0 < qv v ^ (r : ℝ) := Real.rpow_pos_of_pos (residueCard_pos₃ v) _
  have hp := prod_t0_le v hr
  have hp' : ∏ k, (1 + u0 v r k / qv v ^ (r : ℝ)) ≤ 2 := hp
  have hPt : (∏ j, t j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ht j
  have hP0 : ∏ j, t0 v r j = 1 := prod_t0 v
  have t0n : ∀ j, t0 v r j ≠ 0 := t0_ne v
  have he1 : ∀ i, 1 ≤ i → ‖(Finset.univ.val.map t).esymm i‖ ≤ (Finset.univ.val.map (u0 v r)).esymm i := by
    intro i _
    rcases Nat.lt_or_ge r i with hi | hi
    · rw [esymm_big hi, esymm_big' hi, norm_zero]
    have := h1 i hi
    rw [norm_cc, norm_cc, δ_symm v hi] at this
    rw [esymm_compl t0n hi, hP0, one_mul, esymm_t0_inv, esymm_t0] at this
    exact le_of_mul_le_mul_left this (δnh_pos _)
  have he2 : ∀ i, 1 ≤ i → ‖(Finset.univ.val.map fun j => (t j)⁻¹).esymm i‖ ≤ (Finset.univ.val.map (u0 v r)).esymm i := by
    intro i _
    rcases Nat.lt_or_ge r i with hi | hi
    · rw [esymm_big hi, esymm_big' hi, norm_zero]
    have := h2 i hi
    rw [norm_mul, norm_cc, norm_cc, δ_symm v hi, esymm_compl ht hi, norm_mul, esymm_t0] at this
    rw [show ‖(∏ j, t j)⁻¹‖ * (δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i)) * (‖∏ j, t j‖ *
      ‖(Finset.univ.val.map fun j => (t j)⁻¹).esymm i‖)) = δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i)) *
      ‖(Finset.univ.val.map fun j => (t j)⁻¹).esymm i‖ by
        rw [norm_inv]; field_simp [norm_ne_zero_iff.2 hPt]] at this
    exact le_of_mul_le_mul_left this (δnh_pos _)
  have ub := root_bd t (u0 v r) (u0_pos v) hM he1 hp' j
  have lb := root_bd (fun j => (t j)⁻¹) (u0 v r) (u0_pos v) hM he2 hp' j
  refine ⟨?_, ub⟩
  rw [norm_inv] at lb
  have htj : 0 < ‖t j‖ := norm_pos_iff.2 (ht j)
  show qv v ^ (-(r : ℝ)) ≤ ‖t j‖
  rw [Real.rpow_neg (residueCard_pos₃ v).le]
  rw [inv_le_comm₀ hM htj]; exact lb

end alg
end ArtinGaloisProofs.HeckeSpectralMeasurePair
