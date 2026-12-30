import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open Module
noncomputable section
variable {F : Type} [Group F] {n k : ℕ} {K : Type} [Field K]

def edgeLegFlagValue : GraphFlag k n → ((Fin k ⊕ Fin n → K) →ₗ[K] K)
  | Sum.inl (e, false) => LinearMap.proj (Sum.inl e)
  | Sum.inl (e, true) => -LinearMap.proj (Sum.inl e)
  | Sum.inr j => LinearMap.proj (Sum.inr j)

def ps_FR (G : CuspidalGraphOfGroups F k n) (Λ : GraphFlag k n → K) : (Fin k ⊕ Fin n → K) →ₗ[K] (Fin (G.r + 1) → K) :=
  LinearMap.pi fun v => ∑ b : {b : GraphFlag k n // G.vx b = v}, Λ b.1 • edgeLegFlagValue b.1

theorem ps_FR_apply (G : CuspidalGraphOfGroups F k n) (Λ : GraphFlag k n → K) (w : Fin k ⊕ Fin n → K) (v : Fin (G.r + 1)) :
    ps_FR G Λ w v = ∑ b : {b : GraphFlag k n // G.vx b = v}, Λ b.1 * edgeLegFlagValue b.1 w := by
  simp [ps_FR]

theorem ps_FR_dual (G : CuspidalGraphOfGroups F k n) (Λ : GraphFlag k n → K) (m : Fin (G.r + 1) → K) (w : Fin k ⊕ Fin n → K) :
    ∑ v, ps_FR G Λ w v * m v = ∑ b : GraphFlag k n, Λ b * edgeLegFlagValue b w * m (G.vx b) := by
  simp only [ps_FR_apply, Finset.sum_mul]
  rw [← Fintype.sum_fiberwise G.vx]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => ?_
  rw [b.2]

theorem edgeLegFlagValue_single_leg (j : Fin n) (b : GraphFlag k n) :
    edgeLegFlagValue b (Pi.single (Sum.inr j) (1 : K)) = if b = Sum.inr j then 1 else 0 := by
  rcases b with ⟨e, _ | _⟩ | j' <;> simp [edgeLegFlagValue, Pi.single_apply]

theorem edgeLegFlagValue_single_edge (e : Fin k) (b : GraphFlag k n) :
    edgeLegFlagValue b (Pi.single (Sum.inl e) (1 : K)) =
      (if b = Sum.inl (e, false) then 1 else 0) - (if b = Sum.inl (e, true) then 1 else 0) := by
  rcases b with ⟨e', _ | _⟩ | j' <;> simp [edgeLegFlagValue, Pi.single_apply, eq_comm]

theorem ps_coef_leg (G : CuspidalGraphOfGroups F k n) (Λ : GraphFlag k n → K) (m : Fin (G.r + 1) → K) (j : Fin n) :
    ∑ b : GraphFlag k n, Λ b * edgeLegFlagValue b (Pi.single (Sum.inr j) (1 : K)) * m (G.vx b) =
      Λ (Sum.inr j) * m (G.vx (Sum.inr j)) := by
  simp only [edgeLegFlagValue_single_leg, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem ps_coef_edge (G : CuspidalGraphOfGroups F k n) (Λ : GraphFlag k n → K) (m : Fin (G.r + 1) → K) (e : Fin k) :
    ∑ b : GraphFlag k n, Λ b * edgeLegFlagValue b (Pi.single (Sum.inl e) (1 : K)) * m (G.vx b) =
      Λ (Sum.inl (e, false)) * m (G.vo e) - Λ (Sum.inl (e, true)) * m (G.vt e) := by
  simp only [edgeLegFlagValue_single_edge, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

theorem ps_mk_lin (G : CuspidalGraphOfGroups F k n) (Λ : GraphFlag k n → K) (M : Fin n → K)
    (h : ∀ w, ps_FR G Λ w = 0 → ∑ j, M j * w (Sum.inr j) = 0) :
    ∃ m : Fin (G.r + 1) → K, (∀ j, M j = Λ (Sum.inr j) * m (G.vx (Sum.inr j))) ∧
      ∀ e, Λ (Sum.inl (e, false)) * m (G.vo e) = Λ (Sum.inl (e, true)) * m (G.vt e) := by
  classical
  let Mf : (Fin k ⊕ Fin n → K) →ₗ[K] K := ∑ j, M j • LinearMap.proj (Sum.inr j)
  have hMf0 : ∀ w, Mf w = ∑ j, M j * w (Sum.inr j) := fun w => by simp [Mf]
  have hMf : Mf ∈ (LinearMap.ker (ps_FR G Λ)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    rw [hMf0]
    exact h w (LinearMap.mem_ker.1 hw)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hMf
  obtain ⟨f, hf⟩ := hMf
  let m : Fin (G.r + 1) → K := fun v => f (fun j => if v = j then 1 else 0)
  have key : ∀ w, Mf w = ∑ b : GraphFlag k n, Λ b * edgeLegFlagValue b w * m (G.vx b) := by
    intro w
    rw [← hf, LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ f, ← ps_FR_dual]
    simp [m, smul_eq_mul]
  refine ⟨m, fun j => ?_, fun e => ?_⟩
  · have := key (Pi.single (Sum.inr j) 1)
    rw [ps_coef_leg, hMf0] at this
    simpa [Pi.single_apply] using this
  · have := key (Pi.single (Sum.inl e) 1)
    rw [ps_coef_edge, hMf0] at this
    simp [Pi.single_apply] at this
    exact sub_eq_zero.1 this.symm

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
