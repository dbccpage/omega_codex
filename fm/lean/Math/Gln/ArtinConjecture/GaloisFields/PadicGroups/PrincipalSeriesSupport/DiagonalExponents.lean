import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.FiniteLength
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.CuspidalDatumEigenvector
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.BlockWeight
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.CommutingOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Filter Topology Matrix MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BlockSatakeValues
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet
variable {x : LocalCorrespondence.LF} {n i : ℕ}

def kap (s : Equiv.Perm (Fin n)) (i : ℕ) (a : Fin n) : ℤ :=
  if a.val < i then ((Finset.univ.filter fun b : Fin n => ¬ b.val < i ∧ s b < s a).card : ℤ)
  else -((Finset.univ.filter fun b : Fin n => b.val < i ∧ s a < s b).card : ℤ)

theorem exponent_sub_eq_sum_mul (s : Equiv.Perm (Fin n)) (i : ℕ) (z : Fin n → ℤ) :
    SS' 0 (ArtinGaloisProofs.JacquetAdmissibility.wt n i) 0 z - SS' 0 (ArtinGaloisProofs.JacquetAdmissibility.wt n i) (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n ∘ s) z = ∑ a, z a * kap s i a := by
  have e : ∀ a b : Fin n, ((if ArtinGaloisProofs.JacquetAdmissibility.wt n i b < ArtinGaloisProofs.JacquetAdmissibility.wt n i a ∧ (0 : Fin n → ℤ) b ≤ (0 : Fin n → ℤ) a ∧
      (0 : Fin n → ℤ) a = (0 : Fin n → ℤ) b then z a - z b else 0) -
      if ArtinGaloisProofs.JacquetAdmissibility.wt n i b < ArtinGaloisProofs.JacquetAdmissibility.wt n i a ∧ (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n ∘ s) b ≤ (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n ∘ s) a ∧
        (0 : Fin n → ℤ) a = (0 : Fin n → ℤ) b then z a - z b else 0) =
      (if a.val < i ∧ ¬ b.val < i ∧ s b < s a then z a else 0) -
        (if a.val < i ∧ ¬ b.val < i ∧ s b < s a then z b else 0) := fun a b => by
    have hne : a.val < i → ¬ b.val < i → s a ≠ s b := fun h1 h2 h => h2 (s.injective h ▸ h1)
    simp only [ArtinGaloisProofs.JacquetAdmissibility.wt, ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu, Function.comp_apply, Pi.zero_apply, neg_le_neg_iff, Nat.cast_le, le_refl,
      and_true, Fin.val_fin_le]
    by_cases ha : a.val < i <;> by_cases hb : b.val < i <;> simp [ha, hb]
    rcases lt_or_gt_of_ne (hne ha hb) with h | h <;> simp [h.le, h.not_gt, h, h.not_ge]
  simp only [SS', ← Finset.sum_sub_distrib, e]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_sub_distrib (s := Finset.univ) _ _, Finset.sum_sub_distrib,
    Finset.sum_comm (f := fun a b : Fin n => if a.val < i ∧ ¬ b.val < i ∧ s b < s a then z b else 0),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [kap]
  by_cases ha : a.val < i
  · simp [ha, Finset.sum_ite, mul_comm]
  · simp [ha, Finset.sum_ite, mul_comm]

def diagonalModulusWeight (C : Fin n → (x.Kˣ →* ℂˣ)) (s : Equiv.Perm (Fin n)) (a : Fin n) (t : x.Kˣ) : ℂ :=
  (C (s a) t : ℂ) * (‖(t : x.K)‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * ((s a).val : ℂ)) / 2)

theorem diag_law (σ : LocalCorrespondence.Irr x n) {χ : x.K →*₀ ℂ} {C : Fin n → (x.Kˣ →* ℂˣ)} (s : Equiv.Perm (Fin n))
    {S : Submodule ℂ σ.V} {Λ : σ.V →ₗ[ℂ] ℂ} {a0 : σ.V} (n0 : Λ a0 ≠ 0)
    (st : ∀ g ∈ ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i, ∀ a ∈ S, σ.π g a ∈ S)
    (kc : JacquetKernel σ i ≤ S ⊓ LinearMap.ker Λ)
    (eig : ∀ m ∈ (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.PrincipalLeviDatum x.v n).K,
      ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.psi C m * Λ a0 = χ (secondBlockDet i (((glD x.v (Fin n)).w s)⁻¹ * m.1 * (glD x.v (Fin n)).w s)) * Λ a0)
    (tor : ∀ z, ∀ a ∈ S, Λ (σ.π ((glD x.v (Fin n)).t z) a) =
      cst x.v (ArtinGaloisProofs.JacquetAdmissibility.wt n i) (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n ∘ s) z *
        (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.psi C ((ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.PrincipalLeviDatum x.v n).t (z ∘ s.symm)) * Λ a)) :
    (∀ u : Fin n → x.Kˣ, (∀ a, ‖(u a : x.K)‖ = 1) → χ (secondBlockDet i (diagonalGL₂ u)) = ∏ a, (C (s a) (u a) : ℂ)) ∧
    ∀ a ∈ S, (∀ l ∈ IntegralLeviSubgroup (x := x) (n := n) i,
        (Submodule.Quotient.mk (σ.π l a) : Jac σ i) = χ (secondBlockDet i l) • Submodule.Quotient.mk a) →
      ∀ (d : Fin n → x.Kˣ) (z : Fin n → ℤ), (∀ k, ‖(d k : x.K)‖ = qv x.v ^ (-z k)) →
        Λ (σ.π (diagonalGL₂ d) a) = ((qv x.v ^ (-(∑ k, z k * kap s i k)) : ℝ) : ℂ) * (∏ k, diagonalModulusWeight C s k (d k)) * Λ a := by
  set D := glD x.v (Fin n)
  have hw : ∀ a, (0 : Fin n → ℤ) (s a) = (0 : Fin n → ℤ) a := fun _ => rfl
  let dT : (Fin n → x.Kˣ) → ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.TT x n := fun d =>
    ⟨diagonalGL₂ fun k => d (s.symm k), mem_weightLeviGL.2 fun a b e => diagonal_apply_ne _ fun h => e (congrArg _ h)⟩
  have pd : ∀ d, ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.psi C (dT d) = ∏ k, diagonalModulusWeight C s k (d k) := fun d => by
    refine (Fintype.prod_equiv s _ _ fun k => ?_).symm
    simp [dT, diagonalGL₂, diagonalModulusWeight, cK, (d k).ne_zero]
  have conj : ∀ d, (D.w s)⁻¹ * (dT d).1 * D.w s = diagonalGL₂ d := fun d => Units.ext (Matrix.ext fun a b => by
    refine (gt_gl.w_conj hw (dT d).1 a b).trans ?_
    show (diagonal fun k => (d (s.symm k) : x.K)) (s a) (s b) = diagonal (fun k => (d k : x.K)) a b
    simp [diagonal_apply])
  have inK : ∀ u : Fin n → x.Kˣ, (∀ a, ‖(u a : x.K)‖ = 1) → dT u ∈ (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.PrincipalLeviDatum x.v n).K := fun u hu => by
    refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩
    · show ‖(diagonal fun k => (u (s.symm k) : x.K)) a b‖ ≤ 1
      rw [diagonal_apply]; split_ifs <;> simp [hu]
    · show ‖(diagonal fun k => (((u (s.symm k))⁻¹ : x.Kˣ) : x.K)) a b‖ ≤ 1
      rw [diagonal_apply]; split_ifs <;> simp [hu]
  have un : ∀ u : Fin n → x.Kˣ, (∀ a, ‖(u a : x.K)‖ = 1) →
      χ (secondBlockDet i (diagonalGL₂ u)) = ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.psi C (dT u) := fun u hu => by
    have h := mul_right_cancel₀ n0 (eig _ (inK u hu))
    rw [conj] at h; exact h.symm
  refine ⟨fun u hu => ?_, fun a ha hje d z hz => ?_⟩
  · rw [un u hu, pd]
    exact Finset.prod_congr rfl fun k _ => by simp [diagonalModulusWeight, hu k]
  let w : x.Kˣ := unif x.v
  let u : Fin n → x.Kˣ := fun k => (w ^ z k)⁻¹ * d k
  have hu : ∀ k, ‖(u k : x.K)‖ = 1 := fun k => by
    have hn : ‖((w ^ z k : x.Kˣ) : x.K)‖ = qv x.v ^ (-z k) := @norm_unif_zpow _ _ _ x.v (z k)
    simp only [u, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, hn, hz]
    exact inv_mul_cancel₀ (zpow_ne_zero _ (residueCard_pos₃ x.v).ne')
  have et : D.t z = diagonalGL₂ fun k => w ^ z k := Units.ext (by
    exact (congrArg Units.val (D.φ_t (μ := z) trivial)).trans uniformizerTorus_val)
  have hl : diagonalGL₂ u ∈ IntegralLeviSubgroup (x := x) (n := n) i := by
    rw [ArtinGaloisProofs.JacquetOperatorsCommute.lo_eq]
    refine ⟨?_, ArtinGaloisProofs.JacquetOperatorsCommute.diag_lev i u⟩
    show diagonalGL₂ u ∈ RamanujanSelberg.KO x.v n
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, ← conj]
    exact (IntegralGLSubgroup x.v (Fin n)).mul_mem ((IntegralGLSubgroup x.v (Fin n)).mul_mem ((IntegralGLSubgroup x.v (Fin n)).inv_mem (gt_gl.w_K hw)) (inK u hu))
      (gt_gl.w_K hw)
  have ed : diagonalGL₂ d = D.t z * diagonalGL₂ u := by
    rw [et]; exact Units.ext (by simp [diagonalGL₂, diagonal_mul_diagonal, u, ← mul_assoc, mul_inv_cancel₀, zpow_ne_zero])
  have st' : D.t z ∈ ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i := et ▸ ArtinGaloisProofs.JacquetOperatorsCommute.diag_lev i _
  have r0 : σ.π (D.t z) (σ.π (diagonalGL₂ u) a - χ (secondBlockDet i (diagonalGL₂ u)) • a) ∈ JacquetKernel σ i := by
    refine ArtinGaloisProofs.JacquetOperatorsCommute.stable σ ⟨_, st'⟩ ((Submodule.Quotient.eq _).1 ?_)
    rw [Submodule.Quotient.mk_smul]; exact hje _ hl
  have r1 : Λ (σ.π (D.t z) (σ.π (diagonalGL₂ u) a - χ (secondBlockDet i (diagonalGL₂ u)) • a)) = 0 := LinearMap.mem_ker.1 (kc r0).2
  rw [map_sub, map_sub, map_smul, map_smul, sub_eq_zero, smul_eq_mul, tor z a ha, un u hu] at r1
  have e3 : (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.PrincipalLeviDatum x.v n).t (z ∘ s.symm) * dT u = dT d := Subtype.ext (Units.ext (by
    have h1 : ((ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.PrincipalLeviDatum x.v n).t (z ∘ s.symm)).1 = D.t (z ∘ s.symm) := ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.lv0.t _
    have h2 := congrArg Units.val (D.φ_t (μ := z ∘ s.symm) trivial)
    rw [Subgroup.coe_mul, h1, Units.val_mul, show (D.t (z ∘ s.symm)).val = _ from h2, uniformizerTorus_val]
    simp [dT, diagonalGL₂, diagonal_mul_diagonal, u, w, ← mul_assoc, mul_inv_cancel₀, zpow_ne_zero]))
  have e4 : cst x.v (ArtinGaloisProofs.JacquetAdmissibility.wt n i) (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n ∘ s) z =
      ((qv x.v ^ (-(∑ k, z k * kap s i k)) : ℝ) : ℂ) := by
    rw [cst, ← exponent_sub_eq_sum_mul, ← Complex.ofReal_div, ← Real.rpow_sub (residueCard_pos₃ x.v), ← Real.rpow_intCast]
    push_cast; ring_nf
  rw [ed, map_mul, Module.End.mul_apply, r1, ← pd, ← e3, map_mul, e4]
  ring

end ArtinGaloisProofs.BlockSatakeValues
