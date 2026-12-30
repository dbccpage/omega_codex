import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.TwistedRestriction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.FormalDifferentialSystem

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem twistedRestriction_eq_zero_of_mem_uIdealMulModule (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) {k : ℕ} {M : Set (Fin k → S.Ainf)}
    {w : Fin k → S.Ainf} (hw : w ∈ uIdealMulModule S M) (i : Fin k) : twistedRestriction S ψ hψ (w i) = 0 := by
  obtain ⟨m, -, rfl⟩ := hw
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, twistedRestriction_u, zero_mul,
    Finset.sum_const_zero]

theorem map_idempotent_mulVec_eq_self (N : leafBundle S L Y) (n : ℕ) (hn : L.n0 ≤ n)
    (E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (heE : N.B.e (Y.rho n) * E = E)
    {v : Fin N.B.n → S.Ainf} (hv : (E.map (Y.jt n)).mulVec v = v) :
    ((N.B.e (Y.rho n)).map (Y.jt n)).mulVec v = v := by
  have he : ∀ i j, N.B.e (Y.rho n) i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
    fun i j => N.B.e_mem _ (Y.rho_mem n) i j
  conv_lhs => rw [← hv]
  rw [Matrix.mulVec_mulVec, map_jt_mul_map_jt N n hn _ _ he hE, heE, hv]

theorem twistedRestriction_eq_zero_of_constantCoeff_eq_zero (N : leafBundle S L Y) (n : ℕ) (hn : L.n0 ≤ n)
    (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ) (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1)
    (E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (heE : N.B.e (Y.rho n) * E = E) (y : Cp)
    {v : Fin N.B.n → S.Ainf} (hv : v ∈ subbundleTowerSections N n E)
    (hna : levelConnection N n v - S.mono 0 (MvPowerSeries.C y) • v ∈ uIdealMulModule S (subbundleTowerSections N n E))
    (h0 : ∀ i, PowerSeries.constantCoeff (twistedRestriction S ψ hψ (v i)) = 0) :
    ∀ i, twistedRestriction S ψ hψ (v i) = 0 := by
  set Φ := twistedRestriction S ψ hψ with hΦ
  set V : Fin N.B.n → PowerSeries Cp := fun i => Φ (v i) with hVdef
  set P : Matrix (Fin N.B.n) (Fin N.B.n) (PowerSeries Cp) := Matrix.of fun i j => Φ (idempotentColumn N n j i)
  set Q : Matrix (Fin N.B.n) (Fin N.B.n) (PowerSeries Cp) := Matrix.of fun i j => Φ (connectionOfColumn N n j i)
  set D := CompatibilityTheory.PowerSeries.derivative Cp
  set c : PowerSeries Cp := PowerSeries.C (((p : Cp) ^ n)⁻¹)
  have hpn : ((p : Cp) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hc : c * PowerSeries.C ((p : Cp) ^ n) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hpn, map_one]
  have hev := map_idempotent_mulVec_eq_self N n hn E hE heE hv.2
  have hV : ∀ i, V i = ∑ j, P i j * V j := by
    intro i
    have h := congrFun hev i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h
    change Φ (v i) = _
    conv_lhs => rw [← h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    rfl
  have hD : ∀ i, PowerSeries.C ((p : Cp) ^ n) * ∑ j, P i j * D (V j) + ∑ j, Q i j * V j =
      PowerSeries.C y * V i := by
    intro i
    have h := twistedRestriction_eq_zero_of_mem_uIdealMulModule ψ hψ hna i
    rw [Pi.sub_apply, map_sub, sub_eq_zero, levelConnection_apply] at h
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_add, map_mul,
      twistedRestriction_dA, twistedRestriction_C] at h
    rw [← h, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [P, Q, Matrix.of_apply, V, D]
    ring
  set A : Matrix (Fin N.B.n) (Fin N.B.n) (PowerSeries Cp) :=
    Matrix.of (fun i j => D (P i j) - c * Q i j) + (c * PowerSeries.C y) • (1 : Matrix _ _ _)
  have hode : ∀ i, D (V i) = A.mulVec V i := by
    intro i
    have e1 : D (V i) = ∑ j, D (P i j) * V j + ∑ j, P i j * D (V j) := by
      conv_lhs => rw [hV i]
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    have e2 : A.mulVec V i = ∑ j, D (P i j) * V j - c * ∑ j, Q i j * V j + c * PowerSeries.C y * V i := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    rw [e1, e2]
    linear_combination c * hD i - (∑ j, P i j * D (V j)) * hc
  have hzero := eq_zero_of_derivative_eq_mulVec_of_constantCoeff A V hode h0
  intro i
  exact congrFun hzero i

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
