import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.AdelicLevelFunctions

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicHeckeTransfer
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke

theorem cst_map (K : Type) [CommRing K] {n : ℕ} (C : Fin n → Fin n → ℕ) : cst K C = (Int.castRingHom K).mapMatrix (cst ℤ C) := by
  ext a b; simp [cst]

theorem inv_bd (K : Type) [NormedField K] {n : ℕ} (C : Fin n → Fin n → ℕ) (X : GL (Fin n) K) (hX : X.val = cst K C)
    (hint : ∀ t : ℤ, ‖(t : K)‖ ≤ 1) (hdet : ‖(cst K C).det‖ = 1) (a b : Fin n) : ‖X.val a b‖ ≤ 1 ∧ ‖X.inv a b‖ ≤ 1 := by
  constructor
  · rw [hX]; simpa [cst] using hint (C a b)
  · have h1 : X.inv = (X.val)⁻¹ := Matrix.coe_units_inv X
    rw [h1, hX, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, norm_mul, norm_inv, hdet, inv_one, one_mul,
      cst_map, ← RingHom.map_adjugate]
    exact hint _

theorem cop (p k N c : ℕ) (hp : p.Prime) (hN : ¬ p ∣ N) (hc : c ∣ p ^ k) : IsCoprime (c : ℤ) (N : ℤ) := by
  rw [Nat.isCoprime_iff_coprime]
  exact Nat.Coprime.coprime_dvd_left hc (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hN))

theorem localComponent_rat_val_of_natCast (hb : AdelicAnalysis.St_bas) {n : ℕ} (w : Pl ℚ) (γ : GL (Fin n) ℚ) (C : Fin n → Fin n → ℕ) (h : γ.val = cst ℚ C) :
    (gv w (rat γ)).val = cst (w.adicCompletion ℚ) C := by
  ext a b
  have := ((hb ℚ).alg (C a b : ℚ)).2.1 w
  simp only [gv, rat, GeneralLinearGroup.map_apply, h, cst, of_apply]
  rw [this]; simp

end GeneralLinearForms.Proofs₂.AdelicHeckeTransfer
