import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.TwistedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Frames

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

section G
variable {S : Type} [CommRing S] {R : ℕ}

theorem sum_divNat_modNat_eq_sum_sum (f : Fin R → Fin R → S) :
    ∑ q : Fin (R * R), f q.divNat q.modNat = ∑ a, ∑ b, f a b := by
  rw [← Fintype.sum_prod_type']
  exact finProdFinEquiv.symm.sum_comp (fun x : Fin R × Fin R => f x.1 x.2)

def matrixTensorSquare (M : Matrix (Fin R) (Fin R) S) : Matrix (Fin (R * R)) (Fin (R * R)) S :=
  Matrix.of fun q q' => M q.divNat q'.divNat * M q.modNat q'.modNat

theorem matrixTensorSquare_mul (M N : Matrix (Fin R) (Fin R) S) : matrixTensorSquare (M * N) = matrixTensorSquare M * matrixTensorSquare N := by
  ext q q'
  have := sum_divNat_modNat_eq_sum_sum (fun a b => (M q.divNat a * M q.modNat b) * (N a q'.divNat * N b q'.modNat))
  rw [mul_apply]
  refine Eq.trans ?_ this.symm
  simp only [matrixTensorSquare, of_apply, mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem matrixTensorSquare_one : matrixTensorSquare (1 : Matrix (Fin R) (Fin R) S) = 1 := by
  ext q q'
  have e : q = q' ↔ q.divNat = q'.divNat ∧ q.modNat = q'.modNat := by
    rw [← Prod.mk.injEq, ← finProdFinEquiv.symm.injective.eq_iff]
    rfl
  simp only [matrixTensorSquare, of_apply, one_apply, e]
  by_cases h1 : q.divNat = q'.divNat <;> by_cases h2 : q.modNat = q'.modNat <;> simp [h1, h2]

theorem matrixTensorSquare_map {S' : Type} [CommRing S'] (φ : S →+* S') (M : Matrix (Fin R) (Fin R) S) :
    (matrixTensorSquare M).map φ = matrixTensorSquare (M.map φ) := by
  ext q q'
  simp [matrixTensorSquare]

theorem wedge_mulVec_mulVec (M : Matrix (Fin R) (Fin R) S) (c v : Fin R → S) :
    wg (M *ᵥ c) (M *ᵥ v) = matrixTensorSquare M *ᵥ wg c v := by
  ext q
  have := sum_divNat_modNat_eq_sum_sum (fun a b => (M q.divNat a * M q.modNat b) * (v a * c b - v b * c a))
  refine Eq.trans ?_ this.symm
  simp only [wg, mulVec, dotProduct, Finset.sum_mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem wedge_sum_smul_apply {m : ℕ} (c : Fin R → S) (μ : Fin m → S) (e : Fin m → Fin R → S) (q : Fin (R * R)) :
    wg c (∑ k, μ k • e k) q = ∑ k, μ k * wg c (e k) q := by
  simp only [wg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem wedge_apply_pair (c v : Fin R → S) (r s : Fin R) :
    wg c v (finProdFinEquiv (r, s)) = v r * c s - v s * c r := by
  have h := finProdFinEquiv.symm_apply_apply (r, s)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  simp only [wg, h.1, h.2]
end G

theorem InF_of_InF_mul {K : Type} [NontriviallyNormedField K] [CharZero K] {F : Subfield K} {c f : IteratedPowerSeries K}
    (hc : InF F c) (c0 : c ≠ 0) (h : InF F (c * f)) : InF F f := by
  intro i j
  by_contra hn
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem (p := LinearMap.range (Algebra.linearMap F K))
    (v := co f i j) (by
      rintro ⟨y, hy⟩
      exact hn (hy ▸ y.2))
  let Φ : IteratedPowerSeries K := PowerSeries.mk fun i => PowerSeries.mk fun j => (φ (co f i j) : K)
  have hΦ : ∀ i j, co Φ i j = (φ (co f i j) : K) := fun i j => by simp [Φ, co]
  have h3 : c * Φ = 0 := by
    refine co_ext fun a b => ?_
    have h4 : φ (co (c * f) a b) = 0 := h2 ⟨⟨_, h a b⟩, rfl⟩
    rw [co_mul, map_sum] at h4
    have h5 := congrArg F.subtype h4
    rw [map_sum, map_zero] at h5
    rw [co_mul, show co (0 : IteratedPowerSeries K) a b = 0 by simp [co], ← h5]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := φ.map_smul (⟨_, hc x.1 y.1⟩ : F) (co f x.2 y.2)
    rw [hΦ, show co c x.1 y.1 * co f x.2 y.2 = (⟨_, hc x.1 y.1⟩ : F) • co f x.2 y.2 from rfl, this]
    rfl
  have h6 := hΦ i j
  rw [(mul_eq_zero.1 h3).resolve_left c0, show co (0 : IteratedPowerSeries K) i j = 0 by simp [co]] at h6
  exact h1 (Subtype.ext h6.symm)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
