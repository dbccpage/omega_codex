import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.AveragingLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.ReductionUnipotentMatrices (mirabolicChain_of_unipotent sup_one)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

variable [AdeleTopologyProperties k]

theorem lin' (ha : St_avg) {p : ℕ} (F : (Fin p → Ad k) → ℂ) (hc : Continuous F) (hp : Per F) :
    ∀ (d : DecidableEq (Fin p)) (γ : @GeneralLinearGroup (Fin p) k d _ _),
      avg (fun x => F (γ.val.map (algebraMap k (Ad k)) *ᵥ x)) = avg F := by
  intro d
  have : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst this
  exact fun γ => (ha k (Fin p)).lin F γ hc hp

theorem coef (hψ : AdditiveCharacterProperties₂ k) (ha : St_avg) (hm : St_mat) (c : k) {p : ℕ} (h : p ≤ n) {F : G k n → ℂ} (hc : Continuous F)
    (hF : IsInvariantRationalUnipotentFromRow p F) (a : GL (Fin p) k) (g : G k n) : avg (H c p F (lastRow₄ a) g) = step c p F (rat (up h a) * g) := by
  rw [← lin' ha _ (H_cont hψ c p hc _ g) (H_per hψ hm c p hF _ g) _ a⁻¹]
  unfold step
  congr 1; funext x
  set A : G k p := rat a with hA
  have e0 : (a⁻¹).val.map (algebraMap k (Ad k)) = (A⁻¹).val := by rw [hA, ← map_inv]; rfl
  rw [e0]
  set x' := (A⁻¹).val *ᵥ x with hx'
  have e1 : A.val *ᵥ x' = x := by
    rw [hx', mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have e2 := (hm (Ad k) n).cj p h A x'
  rw [e1] at e2
  have e3 : (rat (up h a) : G k n) = up h A := ((hm k n).map (Ad k) (algebraMap k (Ad k))).2.1 p h a
  have hq : IsUnipotentFromRow p (up h a) := ((hm k n).up p h a).2.1 p le_rfl |>.2 ((hm k p).z0 a).2.2.2.2.1
  unfold H
  rw [← lastRow_rational hm, ← hA, ← e2.2, ← mul_assoc, e3, ← e2.1, ← e3, mul_assoc, hF _ _ hq]

theorem equi' (hψ : AdditiveCharacterProperties₂ k) (ha : St_avg) (hm : St_mat) (c : k) {p : ℕ} (hp : 0 < p) (h : p < n) {F : G k n → ℂ} (hc : Continuous F)
    (hF : IsInvariantRationalUnipotentFromRow p F) (hE : ∀ y g, IsUnipotentTrivialColumns₂ (p + 1) y → F (y * g) = psi (algebraMap k _ c * sup p y) * F g) (y g : G k n) (hy : IsUnipotentTrivialColumns₂ p y) :
    step c p F (y * g) = psi (algebraMap k _ c * sup (p - 1) y) * step c p F g := by
  have M := hm (Ad k) n
  obtain ⟨x0, y', hy', rfl⟩ := M.zc p y hy
  have hs : sup (p - 1) (y' * col p x0) = sup p y' + lastEntry x0 := by
    rw [M.sup _ _ _ hy'.1 (M.col p x0 x0).1.1, sup_pred hy' hp, (M.col p x0 x0).2.2, if_pos ⟨by omega, h⟩]
  rw [hs, step_eq hm, step_eq hm, ← (ha k (Fin p)).shift _ x0 (H_cont hψ c p hc _ g) (H_per hψ hm c p hF _ g), ← avg_smul]
  congr 1; funext x
  have e1 : col p x * (y' * col p x0 * g) = (((col p x)⁻¹)⁻¹ * y' * (col p x)⁻¹) * (col p (x + x0) * g) := by
    rw [(M.col p x x0).2.1]; group
  have hq : IsUnipotentFromRow p ((col p x : G k n)⁻¹) := (M.qs p).2.2 _ (mirabolicChain_of_unipotent p (M.col p x x).1.1)
  have hn := M.nor p (p + 1) _ y' (Nat.le_succ p) hq hy'
  unfold H
  rw [e1, hE _ _ hn.1, hn.2 (Nat.lt_succ_self p), dotProduct_add, ← last_eq_lastRow_one_dotProduct hm x0, mul_add, mul_add, hψ.add, hψ.add, map_mul]
  have := hψ.conj (algebraMap k (Ad k) c * lastEntry x0)
  linear_combination (-(psi (algebraMap k (Ad k) c * sup p y') * F (col p (x + x0) * g) *
    conj (psi (algebraMap k (Ad k) c * (ra (lastRow₄ (1 : GL (Fin p) k)) ⬝ᵥ x))))) * this

theorem invQ_pred_step (hψ : AdditiveCharacterProperties₂ k) (ha : St_avg) (hm : St_mat) (c : k) {p : ℕ} (hp : 0 < p) (h : p < n) {F : G k n → ℂ} (hc : Continuous F)
    (hF : IsInvariantRationalUnipotentFromRow p F) (hE : ∀ y g, IsUnipotentTrivialColumns₂ (p + 1) y → F (y * g) = psi (algebraMap k _ c * sup p y) * F g) :
    IsInvariantRationalUnipotentFromRow (p - 1) (step c p F) := by
  intro γ g hγ
  have M := hm k n
  have hγp : IsUnipotentFromRow p γ := fun a b ha hab => hγ a b (by omega) hab
  obtain ⟨y, a, hy, rfl⟩ := (M.qz p h.le γ).1 hγp
  have h1 : IsUnipotentFromRow (p - 1) (up h.le a) := by
    have := (M.qs (p - 1)).2.1 _ _ ((M.qs (p - 1)).2.2 y (mirabolicChain_of_unipotent _ hy.1)) hγ
    rwa [inv_mul_cancel_left] at this
  have h2 : lastRow₄ a = lastRow₄ 1 :=
    (((hm k p).z0 a).2.2.2.2.2.1 hp).1 (((M.up p h.le a).2.1 (p - 1) (by omega)).1 h1)
  have h3 := (M.map (Ad k) (algebraMap k (Ad k))).2.2.2 y
  have hz : IsUnipotentTrivialColumns₂ p (rat y : G k n) := h3.2.2.2 p hy
  rw [map_mul, mul_assoc, equi' hψ ha hm c hp h hc hF hE _ _ hz]
  have h4 : sup (p - 1) (rat y : G k n) = algebraMap k (Ad k) (sup (p - 1) y) := h3.2.1 (p - 1)
  rw [h4, hψ.psi_algebraMap_mul_algebraMap, one_mul, ← coef hψ ha hm c h.le hc hF, h2, ← step_eq hm]

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → St_co1 → St_co2 := by
  intro hψ' ha hm h1 k _ _ _ n c φ hφ
  have hψ := ps_of hψ' k
  have C := h1 k n c
  have hcont : ∀ p, Continuous (co c p φ) := fun p => by
    obtain ⟨L, -, hL⟩ := C.clm p
    rw [← hL φ]; exact (L φ).continuous
  have key : ∀ d p, n ≤ p + 1 + d → IsInvariantRationalUnipotentFromRow p (co c p φ) ∧
      ∀ y g, IsUnipotentTrivialColumns₂ (p + 1) y → co c p φ (y * g) = psi (algebraMap k _ c * sup p y) * co c p φ g := by
    intro d
    induction d with
    | zero =>
      intro p hp
      rw [C.top p φ hp]
      refine ⟨fun γ g _ => hφ γ g ((hm k n).z0 γ).2.2.2.2.1, fun y g hy => ?_⟩
      have : y = 1 := (((hm (Ad k) n).z0 y).2.2.2.1).1 ⟨hy.1, fun a b _ hne => hy.2 a b (by have := b.2; omega) hne⟩
      rw [this, sup_one, mul_zero, hψ.zero, one_mul, one_mul]
    | succ d ih =>
      intro p hp
      by_cases hpn : n ≤ p + 1
      · exact ih p (by omega)
      · obtain ⟨i1, i2⟩ := ih (p + 1) (by omega)
        have e : co c p φ = step c (p + 1) (co c (p + 1) φ) := C.step (p + 1) φ (Nat.succ_pos p) (by omega)
        rw [e]
        exact ⟨invQ_pred_step hψ ha hm c (Nat.succ_pos p) (by omega) (hcont _) i1 i2,
          fun y g hy => equi' hψ ha hm c (Nat.succ_pos p) (by omega) (hcont _) i1 i2 y g hy⟩
  intro p
  obtain ⟨i1, i2⟩ := key n p (by omega)
  refine ⟨i1, i2, fun h a g hp => ?_⟩
  rw [C.step p φ hp h]
  exact coef hψ ha hm c h.le (hcont p) i1 a g

end GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂
