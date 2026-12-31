import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.MatrixCoefficientIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Decay.Nonnegativity
import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.FourierTransform.Modulation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.IwasawaEntryBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.MatrixZetaSizeBound GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem psi_eq (hp : St_psi) {x y : Ad k} (h0 : pinf x = pinf y) (h : ∀ w, ‖pv w x - pv w y‖ ≤ 1) : psi x = psi y := by
  have hI : IsIntegralAdele₂ (x - y) := fun w => by rw [map_sub]; exact h w
  have h1 : psi (x - y) = 1 := by
    rw [(hp k).2.2.2.2 _ hI, map_sub, h0, sub_self]
    have := (hp k).2.2.2.2 (0 : Ad k) (fun w => by simp)
    rw [map_zero] at this
    rw [← this]; exact psi_zero (hp k)
  calc psi x = psi ((x - y) + y) := by rw [sub_add_cancel]
    _ = psi y := by rw [(hp k).1, h1, one_mul]

def LocalMatrixAdeleVector (v : Pl k) (w : Mx n (v.adicCompletion k)) : Fin (n * n) → Ad k := fun i => ev v (w i.divNat i.modNat)

theorem sum_ab {R : Type} [AddCommMonoid R] (f : Fin n → Fin n → R) : ∑ a, ∑ b, f a b = ∑ i : Fin (n * n), f i.divNat i.modNat := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun i => rfl)).symm

theorem mv_i (v : Pl k) (x : Fin (n * n) → Ad k) (i : Fin (n * n)) : mv v x i.divNat i.modNat = pv v (x i) := by
  show pv v (x (finProdFinEquiv (i.divNat, i.modNat))) = _
  congr 2; exact finProdFinEquiv.apply_symm_apply i

theorem all_ab (p : Fin n → Fin n → Prop) : (∀ a b, p a b) ↔ ∀ i : Fin (n * n), p i.divNat i.modNat := by
  refine ⟨fun h i => h _ _, fun h a b => ?_⟩
  have := h (finProdFinEquiv (a, b))
  have e : finProdFinEquiv.symm (finProdFinEquiv (a, b)) = (a, b) := Equiv.symm_apply_apply _ _
  have h1 : (finProdFinEquiv (a, b)).divNat = a := congrArg Prod.fst e
  have h2 : (finProdFinEquiv (a, b)).modNat = b := congrArg Prod.snd e
  rwa [h1, h2] at this

theorem integral_inv_mul_iff_norm_le₂ (N : (Ad k)ˣ) (z : Ad k) : IsIntegralAdele₂ ((N⁻¹).val * z) ↔ ∀ u, ‖pv u z‖ ≤ ‖pv u N.val‖ := by
  unfold IsIntegralAdele₂
  refine forall_congr' fun u => ?_
  rw [map_mul, norm_mul, (norm_component_idele_pos_and_inv u N).2, inv_mul_le_iff₀ (norm_component_idele_pos_and_inv u N).1, mul_one]

def bl {K : Type} [NormedField K] (x₀ : Mx n K) (r : ℝ) (x : Mx n K) : ℂ := if ∀ a b, ‖x a b - x₀ a b‖ ≤ r then 1 else 0

def m1 {K : Type} [NormedField K] (x₀ : Mx n K) : Mx n K := fun a b => x₀ a b - (1 : Matrix (Fin n) (Fin n) K) a b

theorem component_sub_embed_self (B : AdeleComponentProperties k) (v : Pl k) (x₀ : Mx n (v.adicCompletion k)) (x : Fin (n * n) → Ad k) (i : Fin (n * n)) :
    pv v ((x - LocalMatrixAdeleVector v (m1 x₀)) i - MatrixZetaIntegrals.vec 1 i) = mv v x i.divNat i.modNat - x₀ i.divNat i.modNat := by
  rw [mv_i]
  simp only [Pi.sub_apply, map_sub, LocalMatrixAdeleVector, (B.ev v _).2.1, m1, MatrixZetaIntegrals.vec, component_one_entry]
  ring

theorem component_sub_embed_of_ne (B : AdeleComponentProperties k) (v : Pl k) (w : Mx n (v.adicCompletion k)) (x : Fin (n * n) → Ad k) (i : Fin (n * n)) {u : Pl k} (hu : u ≠ v) :
    pv u ((x - LocalMatrixAdeleVector v w) i) = pv u (x i) := by
  simp only [Pi.sub_apply, map_sub, LocalMatrixAdeleVector, (B.ev v _).2.2 u hu, sub_zero]

theorem nrm_u {v : Pl k} (L : (Ad k)ˣ) {Ms : (Ad k)ˣ} (hMs : IsModulus₂ {v} Ms) {u : Pl k} (hu : u ≠ v) : ‖pv u (L * Ms).val‖ = ‖pv u L.val‖ := by
  rw [Units.val_mul, map_mul, norm_mul, hMs.2.2 u (by simpa using hu), mul_one]

theorem cond_iff (B : AdeleComponentProperties k) (v : Pl k) (L Ms : (Ad k)ˣ) (hMs : IsModulus₂ {v} Ms) (x₀ : Mx n (v.adicCompletion k)) (x : Fin (n * n) → Ad k) :
    (∀ i, IsIntegralAdele₂ (((L * Ms)⁻¹).val * ((x - LocalMatrixAdeleVector v (m1 x₀)) i - MatrixZetaIntegrals.vec 1 i))) ↔
      (∀ a b, ‖mv v x a b - x₀ a b‖ ≤ ‖pv v (L * Ms).val‖) ∧ ∀ u ≠ v, ∀ i, ‖pv u (x i - MatrixZetaIntegrals.vec 1 i)‖ ≤ ‖pv u L.val‖ := by
  simp only [integral_inv_mul_iff_norm_le₂]
  rw [all_ab]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun u hu i => ?_⟩
    · rw [← component_sub_embed_self B]; exact h i v
    · have := h i u
      rwa [map_sub, component_sub_embed_of_ne B v _ x i hu, ← map_sub, nrm_u L hMs hu] at this
  · rintro ⟨h1, h2⟩ i u
    by_cases hu : u = v
    · subst hu; rw [component_sub_embed_self B]; exact h1 i
    · rw [map_sub, component_sub_embed_of_ne B v _ x i hu, ← map_sub, nrm_u L hMs hu]; exact h2 u hu i

theorem pv_sum_ev_eq_ite₂ (B : AdeleComponentProperties k) (T : Finset (Pl k)) (c : ∀ u : Pl k, u.adicCompletion k) (w : Pl k) :
    pv w (∑ u ∈ T, ev u (c u)) = if w ∈ T then c w else 0 := by
  rw [map_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single w (fun u _ hu => (B.ev u _).2.2 w (Ne.symm hu)) (fun h' => absurd h h'), (B.ev w _).2.1]
  · exact Finset.sum_eq_zero fun u hu => (B.ev u _).2.2 w (fun e => h (e ▸ hu))

theorem phase (B : AdeleComponentProperties k) (hp : St_psi) (v : Pl k) (T : Finset (Pl k)) (N a : (Ad k)ˣ) (hv : v ∉ T) (ha : ∀ u ∉ T, ‖pv u a.val‖ ≤ 1)
    (hN : IsIntegralAdele₂ N.val) (x z : Fin (n * n) → Ad k) (hz : ∀ u ≠ v, ∀ i, pv u (z i) = pv u (x i))
    (hc : ∀ i u, ‖pv u (z i - MatrixZetaIntegrals.vec 1 i)‖ ≤ ‖pv u N.val‖) :
    psi (fn a.val * ((z - MatrixZetaIntegrals.vec 1) ⬝ᵥ MatrixZetaIntegrals.vec 1)) = psi (∑ u ∈ T, ev u (pv u (a.val * ((x - MatrixZetaIntegrals.vec 1) ⬝ᵥ MatrixZetaIntegrals.vec 1)))) := by
  apply psi_eq hp
  · rw [map_mul, pinf_fn_eq_zero B, zero_mul, map_sum]
    exact (Finset.sum_eq_zero fun u _ => (B.ev u _).1).symm
  · intro w
    rw [pv_sum_ev_eq_ite₂ B T (fun u => pv u (a.val * ((x - MatrixZetaIntegrals.vec 1) ⬝ᵥ MatrixZetaIntegrals.vec 1))), map_mul, component_finitePart B]
    split_ifs with h
    · have hw : w ≠ v := fun e => hv (e ▸ h)
      have : pv w ((z - MatrixZetaIntegrals.vec 1) ⬝ᵥ MatrixZetaIntegrals.vec 1) = pv w ((x - MatrixZetaIntegrals.vec 1) ⬝ᵥ MatrixZetaIntegrals.vec 1) := by
        simp only [dotProduct, map_sum, map_mul, Pi.sub_apply, map_sub, hz w hw]
      rw [this, map_mul, sub_self, norm_zero]; exact zero_le_one
    · rw [sub_zero, norm_mul]
      refine mul_le_one₀ (ha w h) (norm_nonneg _) ?_
      rw [dotProduct, map_sum]
      refine GeneralLinearForms.Proofs₂.TorusLaurentExpansion.norm_sum_le_adicCompletion₂ B w _ _ zero_le_one fun i _ => ?_
      rw [map_mul, norm_mul]
      refine mul_le_one₀ ((hc i w).trans (hN w)) (norm_nonneg _) ?_
      exact integralAdele_one_entry (k := k) i.divNat i.modNat w

end GeneralLinearForms.Proofs₂.LocalTestFunctionFourierTransform
