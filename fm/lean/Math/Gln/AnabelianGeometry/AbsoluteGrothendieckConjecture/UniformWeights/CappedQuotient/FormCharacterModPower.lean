import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedQuotient.FormCharacter

namespace AbsoluteGrothendieck.UniformWeights.CapQ
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {E : Type} [Group E] [TopologicalSpace E] {H0 : Subgroup (padicInertiaSubgroup p)}

theorem h2_mod {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} {ρ : H0 →* MulAut F}
    (hM : MarkSys p α β x) (hMk : Marked p ρ x) (ρ' : H0 →* MulAut E) (π : F →* E)
    (hπ : Continuous π) (hkill : ∀ c, π (x c) = 1) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z))
    (σ : H0) {l l' : E → ℤ_[p]} (hl : IsHom p ⊤ l) (hl' : IsHom p ⊤ l') (k : ℕ) :
    PadicInt.toZModPow k (∑ i, (l (ρ' σ (π (α i))) * l' (ρ' σ (π (β i))) -
      l (ρ' σ (π (β i))) * l' (ρ' σ (π (α i))))) =
    PadicInt.toZModPow k (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) *
      ∑ i, (l (π (α i)) * l' (π (β i)) - l (π (β i)) * l' (π (α i)))) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
  have hlc : Continuous l := by simpa using hl.1
  have hlc' : Continuous l' := by simpa using hl'.1
  have hl1 : l 1 = 0 := isHom_map_one₂ p hl
  have hl1' : l' 1 = 0 := isHom_map_one₂ p hl'
  let L : F → ℤ_[p] := fun z => l (π z)
  let L' : F → ℤ_[p] := fun z => l' (π z)
  have hLm : ∀ y z, L y * 0 + L (y * z) = L y + L z := fun y z => by
    simp only [L, map_mul, mul_zero, zero_add]
    exact hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)
  have hLm' : ∀ y z, L' (y * z) = L' y + L' z := fun y z => by
    simp only [L', map_mul]
    exact hl'.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)
  have hLm0 : ∀ y z, L (y * z) = L y + L z := fun y z => by
    have := hLm y z; rwa [mul_zero, zero_add] at this
  set ω : ℤ_[p] := ∑ i, (L (α i) * L' (β i) - L (β i) * L' (α i)) with hω
  let d : Fin (m + 1) → ZMod (p ^ k) := fun c =>
    if c = Fin.last m then -PadicInt.toZModPow k ω else 0
  let A : Fin g → heisenbergZModPow₂ p k := fun i =>
    ⟨PadicInt.toZModPow k (L (α i)), PadicInt.toZModPow k (L' (α i)), 0⟩
  let B : Fin g → heisenbergZModPow₂ p k := fun i =>
    ⟨PadicInt.toZModPow k (L (β i)), PadicInt.toZModPow k (L' (β i)), 0⟩
  let ξ : Fin (m + 1) → heisenbergZModPow₂ p k := fun c => ⟨0, 0, d c⟩
  have hsumd : ∀ u : ZMod (p ^ k), ∑ c, u * d c = -(u * PadicInt.toZModPow k ω) := by
    intro u
    simp only [d, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_neg]
  have hr : rel A B ξ = 1 := by
    simp only [rel, heisenbergZModPow_commutator, ξ, heisenbergZModPow_prod_central]
    have h1 := hsumd 1
    simp only [one_mul] at h1
    ext
    · simp
    · simp
    · simp only [Hs_mul_c, Hs_one_c, h1, A, B, hω, map_sum, map_sub, map_mul]
      ring
  obtain ⟨T, ⟨hTlc, hTa, hTb, hTx⟩, -⟩ := hM.2.2.2 (heisenbergZModPow₂ p k) (Hs_pgroup p k) A B ξ hr
  have hTA : ∀ z, (T z).a = PadicInt.toZModPow k (L z) := by
    have h := eq_toZModPow_of_locallyConstant_of_eq_on_system hM ((heisenbergZModPowFst p k).comp T) (by exact hTlc.comp (heisenbergZModPowFst p k)) L (hlc.comp hπ) hLm0
      (fun i => by show Multiplicative.ofAdd (T (α i)).a = _; rw [hTa])
      (fun i => by show Multiplicative.ofAdd (T (β i)).a = _; rw [hTb])
      (fun c => by
        show Multiplicative.ofAdd (T (x c)).a = _
        rw [hTx]; show Multiplicative.ofAdd 0 = Multiplicative.ofAdd (PadicInt.toZModPow k (l (π (x c))))
        rw [hkill, hl1, RingHom.map_zero])
    intro z
    exact Multiplicative.ofAdd.injective (h z)
  have hTB : ∀ z, (T z).b = PadicInt.toZModPow k (L' z) := by
    have h := eq_toZModPow_of_locallyConstant_of_eq_on_system hM ((heisenbergZModPowSnd p k).comp T) (by exact hTlc.comp (heisenbergZModPowSnd p k)) L' (hlc'.comp hπ) hLm'
      (fun i => by show Multiplicative.ofAdd (T (α i)).b = _; rw [hTa])
      (fun i => by show Multiplicative.ofAdd (T (β i)).b = _; rw [hTb])
      (fun c => by
        show Multiplicative.ofAdd (T (x c)).b = _
        rw [hTx]; show Multiplicative.ofAdd 0 = Multiplicative.ofAdd (PadicInt.toZModPow k (l' (π (x c))))
        rw [hkill, hl1', RingHom.map_zero])
    intro z
    exact Multiplicative.ofAdd.injective (h z)
  have hTx' : ∀ c, T (ρ σ (x c)) =
      ⟨0, 0, PadicInt.toZModPow k (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) * d c⟩ := by
    intro c
    obtain ⟨e, hec, he1, heσ⟩ := hMk c
    obtain ⟨t, ht⟩ := heσ σ
    have hE := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.heisenberg_map_padic_power p T hTlc e hec (d c) (by rw [he1, hTx]) (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))
    rw [ht, map_mul, map_mul, map_inv, hE, heisenberg_conj_central]
  have hrel1 : rel (fun i => ρ σ (α i)) (fun i => ρ σ (β i)) (fun c => ρ σ (x c)) = 1 := by
    have h := quo_rel_map (ρ σ).toMonoidHom α β x
    rw [hM.2.2.1, map_one] at h
    exact h.symm
  have hTrel := congrArg (fun w => (T w).c) hrel1
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv, heisenbergZModPow_commutator,
    hTA, hTB, hTx', heisenbergZModPow_prod_central, map_one, Hs_mul_c, Hs_one_c, hsumd] at hTrel
  simp only [L, L', he] at hTrel
  simp only [hω, L, L', map_sum, map_sub, map_mul] at hTrel ⊢
  linear_combination hTrel

end
end
end AbsoluteGrothendieck.UniformWeights.CapQ
