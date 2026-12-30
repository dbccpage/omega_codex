import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenNewtonPolygon.TopologicalNilpotence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
open PadicHodge Matrix Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem psi_eq_zero_of_norm_lt {E : PadicCoeffField p} (ψ : SpecialFibreComponents E) (x : OE E) (hx : ‖(x : Qp p)‖ < 1) : ψ x = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ‖(x : Qp p)‖ ^ m ≤ ‖((p : ℕ) : Qp p)‖ := by
    have hp : 0 < ‖((p : ℕ) : Qp p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨m, hm⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx).eventually
      (gt_mem_nhds hp) |>.exists
    exact ⟨m, hm.le⟩
  have hp0 : ((p : ℕ) : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set y : Qp p := (x : Qp p) ^ m / (p : Qp p) with hy
  have hyE : y ∈ E := E.div_mem (pow_mem x.2.1 m) (E.natCast_mem p)
  have hy1 : ‖y‖ ≤ 1 := by
    rw [hy, norm_div, norm_pow]
    exact div_le_one_of_le₀ hm (norm_nonneg _)
  let y' : OE E := ⟨y, hyE, hy1⟩
  have hxy : x ^ m = (p : OE E) * y' := by
    apply Subtype.ext
    show (x : Qp p) ^ m = ((p : OE E) : Qp p) * y
    rw [show ((p : OE E) : Qp p) = ((p : ℕ) : Qp p) from by simp, hy, mul_div_cancel₀ _ hp0]
  have h1 : ψ x ^ m = 0 := by
    rw [← map_pow, hxy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  exact pow_eq_zero_iff'.1 h1 |>.1

theorem mem_roots_smul {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι K) (c : K)
    {y : K} (hy : y ∈ B.charpoly.roots) : c * y ∈ (c • B).charpoly.roots := by
  rw [Polynomial.mem_roots (B.charpoly_monic.ne_zero)] at hy
  rw [Polynomial.mem_roots ((c • B).charpoly_monic.ne_zero), Polynomial.IsRoot, Matrix.eval_charpoly]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hy
  have : Matrix.scalar ι (c * y) - c • B = c • (Matrix.scalar ι y - B) := by
    rw [smul_sub]; congr 1; ext a b; simp [Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [this, Matrix.det_smul, hy, mul_zero]

theorem minorsM_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (i : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : (ArtinAllFieldsProofs.PotentialDiagonalisability.minorsM i A).map f = ArtinAllFieldsProofs.PotentialDiagonalisability.minorsM i (A.map f) := by
  ext s t
  simp only [Matrix.map_apply, ArtinAllFieldsProofs.PotentialDiagonalisability.minorsM, RingHom.map_det]
  rfl

end ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
