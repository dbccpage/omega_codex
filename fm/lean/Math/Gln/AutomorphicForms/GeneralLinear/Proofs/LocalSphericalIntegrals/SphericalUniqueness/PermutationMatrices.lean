import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.TorusUnits
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.SphericalUniqueness.Induction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSphericalUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def pm (σ : Equiv.Perm (Fin n)) : GL (Fin n) (kv v) :=
  ⟨(1 : Matrix (Fin n) (Fin n) (kv v)).submatrix σ (Equiv.refl _), (1 : Matrix (Fin n) (Fin n) (kv v)).submatrix (Equiv.refl _) σ,
    by rw [Matrix.submatrix_mul_equiv]; simp, by rw [Matrix.submatrix_mul_equiv]; simp⟩

theorem permMatrix_mem_integralGL₄ (hc : AdelicGLComponentProperties k n) (σ : Equiv.Perm (Fin n)) : pm (v := v) σ ∈ KO v n := by
  refine (hc.ko v _).2 fun a b => ⟨?_, ?_⟩
  · change ‖((1 : Matrix (Fin n) (Fin n) (kv v)).submatrix σ (Equiv.refl _)) a b‖ ≤ 1
    simp only [Matrix.submatrix_apply, Matrix.one_apply]; split_ifs <;> simp
  · change ‖((1 : Matrix (Fin n) (Fin n) (kv v)).submatrix (Equiv.refl _) σ) a b‖ ≤ 1
    simp only [Matrix.submatrix_apply, Matrix.one_apply]; split_ifs <;> simp

theorem permMatrix_conj_diagonal₂ (σ : Equiv.Perm (Fin n)) (d : Fin n → (kv v)ˣ) : pm σ * dg d * (pm σ)⁻¹ = dg (d ∘ σ) := by
  apply Units.ext
  change (1 : Matrix (Fin n) (Fin n) (kv v)).submatrix σ (Equiv.refl _) * Matrix.diagonal (fun i => (d i : kv v)) *
    (1 : Matrix (Fin n) (Fin n) (kv v)).submatrix (Equiv.refl _) σ = Matrix.diagonal fun i => (d (σ i) : kv v)
  ext i j
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.submatrix_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem sym (hc : AdelicGLComponentProperties k n) {ω : GL (Fin n) (kv v) → ℂ} (hL : ∀ x ∈ KO v n, ∀ g, ω (x * g) = ω g)
    (hR : ∀ x ∈ KO v n, ∀ g, ω (g * x) = ω g) (ϖ : (kv v)ˣ) (σ : Equiv.Perm (Fin n)) (l : Fin n → ℤ) :
    ω (dg fun j => ϖ ^ (l ∘ σ) j) = ω (dg fun j => ϖ ^ l j) := by
  rw [show (fun j => ϖ ^ (l ∘ σ) j) = (fun j => ϖ ^ l j) ∘ σ from rfl, ← permMatrix_conj_diagonal₂, hR _ ((KO v n).inv_mem (permMatrix_mem_integralGL₄ hc σ)),
    hL _ (permMatrix_mem_integralGL₄ hc σ)]

theorem conj_ent {ϖ : (kv v)ˣ} (h0 : 0 < ‖ϖ.val‖) (h1 : ‖ϖ.val‖ ≤ 1) (hc : AdelicGLComponentProperties k n) (l : Fin n → ℤ) (hl : Antitone l)
    (w : GL (Fin n) (kv v)) (hw : w ∈ KO v n) (hwu : Uni w) (a b : Fin n) :
    ‖(dg (fun j => ϖ ^ l j) * w * (dg fun j => ϖ ^ l j)⁻¹).val a b‖ ≤ 1 := by
  rw [GeneralLinearForms.Proofs₂.MirabolicFactorization.conj_val]
  by_cases hab : a ≤ b
  · rw [norm_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      norm_zpow, norm_zpow]
    have hp : ‖ϖ.val‖ ^ l a ≤ ‖ϖ.val‖ ^ l b := zpow_le_zpow_right_of_le_one₀ h0 h1 (hl hab)
    have hpb : 0 < ‖ϖ.val‖ ^ l b := zpow_pos h0 _
    have hwab : ‖w.val a b‖ ≤ 1 := ((hc.ko v w).1 hw a b).1
    calc ‖ϖ.val‖ ^ l a * ‖w.val a b‖ * (‖ϖ.val‖ ^ l b)⁻¹ ≤ ‖ϖ.val‖ ^ l b * 1 * (‖ϖ.val‖ ^ l b)⁻¹ := by
          gcongr
      _ = 1 := by rw [mul_one, mul_inv_cancel₀ hpb.ne']
  · have hz : w.val a b = 0 := by
      rw [hwu a b (le_of_lt (not_le.1 hab)), if_neg (fun h : a = b => hab (h ▸ le_refl a))]
    rw [hz]; simp

theorem conj_unipotent_mem_integralGL_of_antitone {ϖ : (kv v)ˣ} (h0 : 0 < ‖ϖ.val‖) (h1 : ‖ϖ.val‖ ≤ 1) (hc : AdelicGLComponentProperties k n) (hm : ReductionTheory.MatApi (kv v) n)
    (l : Fin n → ℤ) (hl : Antitone l) (u : GL (Fin n) (kv v)) (hu : u ∈ KO v n) (huu : Uni u) :
    dg (fun j => ϖ ^ l j) * u * (dg fun j => ϖ ^ l j)⁻¹ ∈ KO v n := by
  have hui : Uni u⁻¹ := ((hm.z0 u⁻¹).1).2 ((hm.qs 0).2.2 u (((hm.z0 u).1).1 huu))
  refine (hc.ko v _).2 fun a b => ⟨conj_ent h0 h1 hc l hl u hu huu a b, ?_⟩
  have e : (dg (fun j => ϖ ^ l j) * u * (dg fun j => ϖ ^ l j)⁻¹).inv =
      (dg (fun j => ϖ ^ l j) * u⁻¹ * (dg fun j => ϖ ^ l j)⁻¹).val := by
    change ((dg (fun j => ϖ ^ l j) * u * (dg fun j => ϖ ^ l j)⁻¹)⁻¹ : GL (Fin n) (kv v)).val = _
    congr 1; group
  rw [e]
  exact conj_ent h0 h1 hc l hl u⁻¹ ((KO v n).inv_mem hu) hui a b

theorem diagonal_zpow_add_indicator (ϖ : (kv v)ˣ) (l : Fin n → ℤ) (I : Finset (Fin n)) :
    dg (fun j => ϖ ^ (l + ind I) j) = dg (fun j => ϖ ^ l j) * dg (fun j => if j ∈ I then ϖ else 1) := by
  rw [← GeneralLinearForms.Proofs₂.MirabolicFactorization.diagonalUnits_mul₇]
  congr 1
  funext j
  simp only [Pi.mul_apply, Pi.add_apply, ind]
  split_ifs
  · rw [_root_.zpow_add, zpow_one]
  · rw [add_zero, mul_one]

end GeneralLinearForms.Proofs₂.LocalSphericalUniqueness
