import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.CompactModuloUnipotent
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.CompactOpen
import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.DeterminantNorm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelWhittakerSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
open GeneralLinearForms.Proofs₂.SmoothVectorGaugeEstimate (el elementary_val_inv)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem hmul (B : AdeleComponentProperties k) (u : Pl k) (a : Ad k) (x : u.adicCompletion k) : a * ev u x = ev u (pv u a * x) := by
  apply B.ext
  · rw [map_mul, (B.ev u x).1, (B.ev u _).1, mul_zero]
  · intro w
    by_cases hw : w = u
    · subst hw; rw [map_mul, (B.ev w x).2.1, (B.ev w _).2.1]
    · rw [map_mul, (B.ev u x).2.2 w hw, (B.ev u _).2.2 w hw, mul_zero]

theorem mul_mul_conj_eq {H : Type} [Group H] (d κ e : H) : d * κ * (κ⁻¹ * e * κ) = d * e * κ := by group

theorem norm_root_mul_level_le_of_whittaker_ne_zero (B : St_base) (hf : ConverseTheoremPreliminaries.St_f1) (u : Pl k) (τ : u.adicCompletion k) (h0 : 0 < ‖τ‖) (h1 : ‖τ‖ < 1) (D : (Ad k)ˣ) (hD : IsDif D)
    (W : GL (Fin n) (u.adicCompletion k) → ℂ) (hW : ∀ y g, Uni y → W (y * g) = psi (algebraMap k _ 1 * ev u (sup 0 y)) * W g)
    (hL : ∀ x ∈ KO u n, (∀ a c, ‖(x.val - 1) a c‖ ≤ ‖τ‖) → ∀ g, W (g * x) = W g) (t : Fin n → (u.adicCompletion k)ˣ) (κ) (hκ : κ ∈ KO u n)
    (ne : W (dg t * κ) ≠ 0) (i : Fin n) (bi : i.val + 1 < n) : ‖(rt t i).val‖ * ‖τ‖ ≤ ‖pv u D.val‖ := by
  have hDv : pv u D.val ≠ 0 := (D.isUnit.map (pv u)).ne_zero
  obtain ⟨J, i1, -, i3, -⟩ := (hf k u n).2.2 ‖τ‖ h0 h1
  have key : ∀ z : u.adicCompletion k, ‖z‖ ≤ 1 → psi (ev u ((rt t i).val * (τ * z))) = 1 := by
    intro z hz
    have ns : ‖τ * z‖ ≤ ‖τ‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hz
    have k3 := congruence_conj_maximalCompact hf u ‖τ‖ h0 h1 κ _ hκ (kc_el_of_norm_le u i bi (τ * z) ‖τ‖ h0.le ns)
    have k4 := hL _ (i3 ((i1 _).2 k3)) k3 (dg t * κ)
    rw [mul_mul_conj_eq, whittaker_diagonal_mul_elementary B u W hW t _ i bi] at k4
    exact mul_right_cancel₀ ne (by rw [one_mul]; exact k4)
  have h2 : ‖(rt t i).val * τ / pv u D.val‖ ≤ 1 := by
    apply (hD.2.2 u _).mp
    intro z hz
    rw [hmul (B.bas k), ← key z hz]; congr 2; field_simp
  rwa [norm_div, norm_mul, div_le_one (norm_pos_iff.mpr hDv)] at h2

theorem longWeylElement_mem_maximalCompact (C : AdelicGLComponentProperties k n) (v : Pl k) : (wl n : GL (Fin n) (v.adicCompletion k)) ∈ KO v n := by
  rw [C.ko]
  intro a b
  constructor
  · show ‖(1 : Matrix _ _ (v.adicCompletion k)).submatrix Fin.revPerm (Equiv.refl _) a b‖ ≤ 1
    rw [submatrix_apply, one_apply]; split_ifs <;> simp
  · show ‖(1 : Matrix _ _ (v.adicCompletion k)).submatrix (Equiv.refl _) Fin.revPerm a b‖ ≤ 1
    rw [submatrix_apply, one_apply]; split_ifs <;> simp

theorem localQ (B : St_base) (hf : ConverseTheoremPreliminaries.St_f1) {S : Finset (Pl k)} {u : Pl k} (hu : u ∈ S) {M : (Ad k)ˣ} (h1 : ‖pv u M.val‖ < 1) (D : (Ad k)ˣ) (hD : IsDif D)
    {Λ : G k (m + 1) → ℂ} (hT : IsPartialWhittakerType 1 S 0 Λ) (hL : Lev S M Λ) (h : G k m) (y t κ) (hy : Uni y) (hκ : κ ∈ KO u m) (hh : gv u h = y * dg t * κ) (ne : Λ (TT h) ≠ 0)
    (i : Fin (m + 1)) (hi : i.val + 1 < m + 1) : ‖(rt (tp t) i).val‖ * ‖pv u M.val‖ ≤ ‖pv u D.val‖ := by
  have hb := B.bas k
  have hc := B.cmp k (m + 1)
  have h0 : 0 < ‖pv u M.val‖ := norm_pos_iff.2 (M.isUnit.map (pv u)).ne_zero
  obtain ⟨h', g1, g2⟩ := dec B u h
  obtain ⟨q', q1, q2⟩ := split B u h' g1 1
  rw [← mul_one (TT h), g2, TT_j B.mat (B.cmp k m) hc, q2, hh, rho_mul_diagonal_mul B.mat, mul_assoc, mul_assoc, W1 hb hc B.mat hu hT q' _ _ (rho_uni B.mat y hy).1] at ne
  exact norm_root_mul_level_le_of_whittaker_ne_zero B hf u _ h0 h1 D hD (fun b => Λ (finitePlaceEmbedding u b * q')) (fun y g h => W1 hb hc B.mat hu hT q' y g h) (fun x x1 x2 g => W2 hc hu hL q' q1 g x x1 x2)
    (tp t) (rho κ * (wl (m + 1) * gv u 1)) (mul_mem (rho_mem_maximalCompact B u κ hκ) (by rw [map_one, mul_one]; exact longWeylElement_mem_maximalCompact hc u)) (right_ne_zero_of_mul ne) i hi

end GeneralLinearForms.Proofs₂.LevelWhittakerSupport
