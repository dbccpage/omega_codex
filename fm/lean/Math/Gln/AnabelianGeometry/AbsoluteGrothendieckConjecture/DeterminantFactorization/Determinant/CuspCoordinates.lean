import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.DualBasisCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.Heis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.HomomorphismLift
namespace AbsoluteGrothendieck.DeterminantFactorization.De
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem sum_x {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x) {l : F → ℤ_[p]}
    (hl : IsHom p ⊤ l) : ∑ c, l (x c) = 0 := by
  have h := congrArg (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_L p hl) hM.2.2.1
  rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.map_rel₂, map_one] at h
  have hc : ∀ a b : Multiplicative ℤ_[p], a * b * a⁻¹ * b⁻¹ = 1 := fun a b => by
    rw [mul_comm a b, mul_inv_cancel_right, mul_inv_cancel]
  simp only [rel, List.prod_ofFn, hc, Finset.prod_const_one, one_mul] at h
  have h2 := congrArg Multiplicative.toAdd h
  rw [toAdd_prod, toAdd_one] at h2
  exact h2

theorem isHom_apply_ofAdd_eq_mul {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (e : Multiplicative ℤ_[p] →* F) (he : Continuous e)
    (a : ℤ_[p]) : l (e (Multiplicative.ofAdd a)) = a * l (e (Multiplicative.ofAdd 1)) := by
  obtain ⟨hc, ha⟩ := continuous_and_map_mul_of_isHom_top hl
  have h1 : l 1 = 0 := by
    have h := ha 1 1
    rw [mul_one] at h
    linear_combination -h
  have c1 : Continuous fun a : ℤ_[p] => l (e (Multiplicative.ofAdd a)) := hc.comp (he.comp continuous_ofAdd)
  have c2 : Continuous fun a : ℤ_[p] => a * l (e (Multiplicative.ofAdd 1)) :=
    continuous_id.mul continuous_const
  refine PadicInt.denseRange_natCast.induction_on a (isClosed_eq c1 c2) fun k => ?_
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    push_cast
    rw [ofAdd_add, map_mul, ha, ih]
    ring

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_isHom_cusp_values_of_sum_eq_zero {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x) (v : Fin n → ℤ_[p])
    (hv : ∑ c, v c = 0) : ∃ l : F → ℤ_[p], IsHom p ⊤ l ∧ ∀ c, l (x c) = v c := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
  obtain ⟨l, hl, hx⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isHom_of_isAbelianPPowerBasis p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.iso0_mmgen p hM)
    (Sum.elim (fun _ => 0) (fun c => v c.succ))
  have hs : ∀ c : Fin m, l (x c.succ) = v c.succ := fun c => hx (Sum.inr c)
  refine ⟨l, hl, fun c => ?_⟩
  refine Fin.cases ?_ (fun c => hs c) c
  have s1 := sum_x hM hl
  rw [Fin.sum_univ_succ] at s1 hv
  simp only [hs] at s1
  linear_combination s1 - hv

theorem cusps_of_isFoxMatrixOfAction {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F) {g n : ℕ} {α β : Fin g → F}
    {x : Fin n → F} (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) {d : ℕ} {b : Fin d → (⊤ : Subgroup F)}
    (hb : IsFreeProPBasis p ⊤ d b) {a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d)} (hFox : IsFoxMatrixOfAction p ρ b a U)
    {xv : Fin n → Fin d → ℤ_[p]} (hC : Coord p b x xv) : Cusps p H0 a xv := by
  classical
  obtain ⟨δ, hδ, hδb, -⟩ := exists_dual_basis_isHom_top hb
  have hxv : ∀ c i, δ i (x c) = xv c i := fun c i => coord_dual hδ hδb hC c i
  refine ⟨⟨?_, fun t ht => ?_⟩, fun σ hσ c => ?_⟩
  · funext i
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [← hxv]
    exact sum_x hyp.2.1 (hδ i)
  · obtain ⟨l, hl, hlx⟩ := exists_isHom_cusp_values_of_sum_eq_zero hyp.2.1 t ht
    refine ⟨fun i => l (b i), fun c => ?_⟩
    rw [← hlx c, hC l hl c, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · set σ' : H0 := ⟨σ, hσ⟩
    have hAct : Continuous fun z : F => ρ σ' z :=
      hyp.1.2.2.2.2.1.comp (Continuous.prodMk continuous_const continuous_id)
    funext j
    have hlj : IsHom p ⊤ (fun z => δ j (ρ σ' z)) := by
      obtain ⟨hc, ha⟩ := continuous_and_map_mul_of_isHom_top (hδ j)
      refine ⟨(hc.comp hAct).continuousOn, fun y _ y' _ => ?_⟩
      simp only [map_mul, ha]
    have e1 := hC _ hlj c
    have e2 : ∀ i, δ j (ρ σ' (b i)) = a σ i j := by
      intro i
      rw [hFox.2.1 σ' (δ j) (hδ j) i]
      simp [hδb, σ']
    simp only [e2] at e1
    have e3 : (xv c ᵥ* a σ) j = ∑ i, xv c i * a σ i j := rfl
    rw [e3, ← e1, Pi.smul_apply, smul_eq_mul, ← hxv c j]
    obtain ⟨e, he, he1, hρ⟩ := hyp.2.2 c
    obtain ⟨s, hs⟩ := hρ σ'
    rw [hs, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_conj p (hδ j), ← he1]
    exact isHom_apply_ofAdd_eq_mul (hδ j) e he _
end

end
end AbsoluteGrothendieck.DeterminantFactorization.De
