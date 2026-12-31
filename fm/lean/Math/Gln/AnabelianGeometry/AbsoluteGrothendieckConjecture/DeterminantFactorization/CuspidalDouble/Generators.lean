import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.Heis
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem generators_of_generators_top {U : Subgroup F} {ι : Type} {e : ι → (⊤ : Subgroup U)} (hG : isAbelianPPowerBasis p ⊤ e) :
    isAbelianPPowerBasis p U (fun i => (e i : U)) := by
  intro m α
  obtain ⟨t, ⟨ht, hte⟩, hu⟩ := hG m α
  let E : U →* (⊤ : Subgroup U) := (Subgroup.topEquiv (G := U)).symm.toMonoidHom
  have hE : Continuous E := continuous_id.subtype_mk _
  refine ⟨t.comp E, ⟨ht.comp_continuous hE, fun i => ?_⟩, fun t' ht' => ?_⟩
  · have e1 : E (e i : U) = e i := Subtype.ext rfl
    show t (E (e i : U)) = _
    rw [e1, hte]
  · have h1 := hu (t'.comp (⊤ : Subgroup U).subtype)
      ⟨ht'.1.comp_continuous continuous_subtype_val, fun i => ht'.2 i⟩
    ext u
    show Multiplicative.toAdd (t' u) = Multiplicative.toAdd (t (E u))
    rw [← h1]
    rfl

def markedSystemGenerators {U : Subgroup F} {g m : ℕ} (α β : Fin g → U) (y : Fin (m + 1) → U) :
    (Fin g ⊕ Fin g) ⊕ Fin m → U :=
  Sum.elim (Sum.elim α β) (fun c => y c.succ)

theorem markedSystemGenerators_generate {U : Subgroup F} {g m : ℕ} {α β : Fin g → U} {y : Fin (m + 1) → U}
    (hM : MarkSys p α β y) : isAbelianPPowerBasis p U (markedSystemGenerators α β y) := by
  have h := generators_of_generators_top p (iso0_mmgen p hM)
  have e1 : (fun j => (iso0_gen α β y j : U)) = markedSystemGenerators α β y := by
    funext j
    rcases j with (j | j) | c <;> rfl
  rwa [e1] at h

def multiplicativeHomOfIsHom {U : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p U l) : U →* Multiplicative ℤ_[p] where
  toFun u := Multiplicative.ofAdd (l u)
  map_one' := by simp [isHom_map_one₂ p hl]
  map_mul' u v := by simp only [Subgroup.coe_mul, hl.2 _ u.2 _ v.2, ofAdd_add]

theorem sum_cusp_values_eq_zero {U : Subgroup F} {g n : ℕ} {α β : Fin g → U} {y : Fin n → U}
    (hM : MarkSys p α β y) {l : F → ℤ_[p]} (hl : IsHom p U l) : ∑ e, l (y e) = 0 := by
  let L := multiplicativeHomOfIsHom p hl
  have h := congrArg L hM.2.2.1
  rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.map_rel₂, map_one] at h
  simp only [rel, List.prod_ofFn] at h
  have hc : ∀ i, L (α i) * L (β i) * (L (α i))⁻¹ * (L (β i))⁻¹ = 1 := fun i => by
    rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]
  simp only [hc, Finset.prod_const_one, one_mul] at h
  have h2 := congrArg Multiplicative.toAdd h
  rwa [toAdd_prod, toAdd_one] at h2

theorem isHom_eq_sum_dual_generators {U : Subgroup F} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → U}
    (hG : isAbelianPPowerBasis p U e) {π : ι → F → ℤ_[p]} (hπ : ∀ j, IsHom p U (π j))
    (hπe : ∀ j k, π j (e k) = if k = j then 1 else 0) {l : F → ℤ_[p]} (hl : IsHom p U l) :
    ∀ z ∈ U, l z = ∑ j, l (e j) * π j z := by
  have hlam : IsHom p U (fun z => ∑ j, l (e j) * π j z) :=
    ⟨continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul (hπ j).1), fun z hz w hw => by
      simp only [(hπ _).2 z hz w hw, mul_add, Finset.sum_add_distrib]⟩
  refine isHom_ext_of_isAbelianPPowerBasis p hG hl hlam (fun k => ?_)
  simp only [hπe, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem exists_dual_hom_vanishing_on_cusps {U : Subgroup F} {g m : ℕ} {α β : Fin g → U} {y : Fin (m + 1) → U}
    (hM : MarkSys p α β y) {d : F} (hd : d ∈ U) :
    ∃ lam : F → ℤ_[p], IsHom p U lam ∧ (∀ e, lam (y e) = 0) ∧
      ∀ l, IsHom p U l → (∀ e, l (y e) = 0) → om p α β lam l = l d := by
  classical
  have hG := markedSystemGenerators_generate p hM
  choose π hπ hπe using fun j => exists_isHom_of_isAbelianPPowerBasis p hG (fun k => if k = j then (1 : ℤ_[p]) else 0)
  obtain ⟨lam, hlam, hle⟩ := exists_isHom_of_isAbelianPPowerBasis p hG
    (Sum.elim (Sum.elim (fun j => π (.inl (.inr j)) d) (fun j => -π (.inl (.inl j)) d)) (fun _ => 0))
  have hy : ∀ c : Fin m, lam (y c.succ) = 0 := fun c => hle (.inr c)
  have hy0 : lam (y 0) = 0 := by
    have h := sum_cusp_values_eq_zero p hM hlam
    rw [Fin.sum_univ_succ] at h
    simp only [hy, Finset.sum_const_zero, add_zero] at h
    exact h
  refine ⟨lam, hlam, fun e => ?_, fun l hl hl0 => ?_⟩
  · refine Fin.cases hy0 (fun c => hy c) e
  · rw [isHom_eq_sum_dual_generators p hG hπ hπe hl d hd]
    simp only [Fintype.sum_sum_type, markedSystemGenerators, Sum.elim_inl, Sum.elim_inr, hl0, zero_mul,
      Finset.sum_const_zero, add_zero, om]
    have ha : ∀ j, lam (α j) = π (.inl (.inr j)) d := fun j => hle (.inl (.inl j))
    have hb : ∀ j, lam (β j) = -π (.inl (.inl j)) d := fun j => hle (.inl (.inr j))
    simp only [ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem exists_heisenberg_hom_of_form_eq_zero {U : Subgroup F} {g m : ℕ} {α β : Fin g → U} {y : Fin (m + 1) → U}
    (hM : MarkSys p α β y) {lam l : F → ℤ_[p]} (hlam : IsHom p U lam) (hl : IsHom p U l)
    (hlamy : ∀ e, lam (y e) = 0) (hly : ∀ e, l (y e) = 0) (h0 : om p α β lam l = 0) (k : ℕ) :
    ∃ Θ : U →* heisenbergZModPow₂ p k, IsLocallyConstant Θ ∧
      (∀ u : U, (Θ u).a = PadicInt.toZModPow k (lam u)) ∧
      (∀ u : U, (Θ u).b = PadicInt.toZModPow k (l u)) ∧ ∀ e, Θ (y e) = 1 := by
  have hG := markedSystemGenerators_generate p hM
  let aa : Fin g → heisenbergZModPow₂ p k := fun j =>
    ⟨PadicInt.toZModPow k (lam (α j)), PadicInt.toZModPow k (l (α j)), 0⟩
  let bb : Fin g → heisenbergZModPow₂ p k := fun j =>
    ⟨PadicInt.toZModPow k (lam (β j)), PadicInt.toZModPow k (l (β j)), 0⟩
  have hz : ∑ j, ((aa j).a * (bb j).b - (bb j).a * (aa j).b) = 0 := by
    have := congrArg (PadicInt.toZModPow k) h0
    simpa [om, aa, bb, map_sum] using this
  obtain ⟨Θ, ⟨hΘl, hΘa, hΘb, hΘy⟩, -⟩ := hM.2.2.2 (heisenbergZModPow₂ p k) (Hs_pgroup p k) aa bb
    (fun _ => 1) (by
      simp only [rel, heisenbergZModPow_commutator]
      rw [heisenbergZModPow_prod_central, hz]
      simp
      rfl)
  have key : ∀ (L : F → ℤ_[p]) (hL : IsHom p U L) (π : heisenbergZModPow₂ p k →* Multiplicative (ZMod (p ^ k))),
      (∀ j, π (aa j) = Multiplicative.ofAdd (PadicInt.toZModPow k (L (α j)))) →
      (∀ j, π (bb j) = Multiplicative.ofAdd (PadicInt.toZModPow k (L (β j)))) →
      (∀ e, L (y e) = 0) → π.comp Θ = homReductionModPow p hL k := by
    intro L hL π ha hb hy
    refine zmodHom_ext_of_isAbelianPPowerBasis p hG (hΘl.comp π) (red_lc p hL k) (fun j => ?_)
    rcases j with (j | j) | c
    · show π (Θ (α j)) = _; rw [hΘa, ha, homReductionModPow_apply]; rfl
    · show π (Θ (β j)) = _; rw [hΘb, hb, homReductionModPow_apply]; rfl
    · show π (Θ (y c.succ)) = _
      rw [hΘy, map_one, homReductionModPow_apply]
      show (1 : Multiplicative (ZMod (p ^ k))) =
        Multiplicative.ofAdd (PadicInt.toZModPow k (L (y c.succ)))
      rw [hy, map_zero]; rfl
  have hA := key lam hlam (heisenbergZModPowFst p k) (fun j => rfl) (fun j => rfl) hlamy
  have hB := key l hl (heisenbergZModPowSnd p k) (fun j => rfl) (fun j => rfl) hly
  refine ⟨Θ, hΘl, fun u => ?_, fun u => ?_, hΘy⟩
  · have := DFunLike.congr_fun hA u
    rw [homReductionModPow_apply] at this
    exact Multiplicative.ofAdd.injective this
  · have := DFunLike.congr_fun hB u
    rw [homReductionModPow_apply] at this
    exact Multiplicative.ofAdd.injective this

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
