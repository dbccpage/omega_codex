import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.EigenhomomorphismsKillCusps

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F]

def iso0_t (z : F) : (⊤ : Subgroup F) := ⟨z, Subgroup.mem_top z⟩

def iso0_gen {g m : ℕ} (α β : Fin g → F) (x : Fin (m + 1) → F) :
    (Fin g ⊕ Fin g) ⊕ Fin m → (⊤ : Subgroup F) :=
  Sum.elim (Sum.elim (fun j => iso0_t (α j)) (fun j => iso0_t (β j))) (fun c => iso0_t (x c.succ))

def iso0_eq (g m : ℕ) : Fin (g + g + m) ≃ (Fin g ⊕ Fin g) ⊕ Fin m :=
  ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).symm
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g m : ℕ}
  {α β : Fin g → F} {x : Fin (m + 1) → F}

theorem iso0_free (hM : MarkSys p α β x) :
    FreeSys p ⊤ (g + g + m) (fun i => iso0_gen α β x (iso0_eq g m i)) := by
  classical
  obtain ⟨_, _, hrel, huniv⟩ := hM
  intro P _ _ hP v
  set e := iso0_eq g m with he
  set a : Fin g → P := fun j => v (e.symm (.inl (.inl j))) with ha
  set b : Fin g → P := fun j => v (e.symm (.inl (.inr j))) with hb
  set ξ' : Fin m → P := fun c => v (e.symm (.inr c)) with hξ'
  set C : P := (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod with hC
  set z : P := C⁻¹ * ((List.ofFn ξ').prod)⁻¹ with hz
  set ξ : Fin (m + 1) → P := Fin.cons (α := fun _ => P) z ξ' with hξ
  have hξc : ∀ c : Fin m, ξ c.succ = ξ' c := fun c => by rw [hξ, Fin.cons_succ]
  have hξ0 : ξ 0 = z := by rw [hξ, Fin.cons_zero]
  have hr : rel a b ξ = 1 := by
    rw [rel, List.ofFn_succ, List.prod_cons, hξ0, ← hC]
    simp only [hξc]
    rw [hz]
    group
  obtain ⟨t, ⟨ht0, hta, htb, htx⟩, htu⟩ := huniv P hP a b ξ hr
  refine ⟨t.comp (Subgroup.subtype ⊤), ⟨ht0.comp_continuous continuous_subtype_val, ?_⟩, ?_⟩
  · intro i
    show t (iso0_gen α β x (e i) : F) = v i
    rcases hi : e i with (j | j) | c
    · show t (α j) = v i
      rw [hta, ha]
      simp only [← hi, Equiv.symm_apply_apply]
    · show t (β j) = v i
      rw [htb, hb]
      simp only [← hi, Equiv.symm_apply_apply]
    · show t (x c.succ) = v i
      rw [htx, hξc, hξ']
      simp only [← hi, Equiv.symm_apply_apply]
  · rintro t1 ⟨h10, h1v⟩
    let t2 : F →* P := t1.comp (Subgroup.topEquiv (G := F)).symm.toMonoidHom
    have ht2 : ∀ y : F, t2 y = t1 ⟨y, Subgroup.mem_top _⟩ := fun y => rfl
    have h2a : ∀ j, t2 (α j) = a j := by
      intro j
      have := h1v (e.symm (.inl (.inl j)))
      simp only [Equiv.apply_symm_apply] at this
      exact this
    have h2b : ∀ j, t2 (β j) = b j := by
      intro j
      have := h1v (e.symm (.inl (.inr j)))
      simp only [Equiv.apply_symm_apply] at this
      exact this
    have h2c : ∀ c : Fin m, t2 (x c.succ) = ξ' c := by
      intro c
      have := h1v (e.symm (.inr c))
      simp only [Equiv.apply_symm_apply] at this
      exact this
    have h20 : t2 (x 0) = z := by
      have h3 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.map_rel₂ t2 α β x
      rw [hrel, map_one, rel, List.ofFn_succ, List.prod_cons] at h3
      simp only [h2a, h2b, h2c] at h3
      rw [← hC] at h3
      rw [hz]
      have h4 : t2 (x 0) * (List.ofFn ξ').prod = C⁻¹ := eq_inv_of_mul_eq_one_right h3.symm
      rw [← h4]
      group
    have h2lc : IsLocallyConstant t2 :=
      h10.comp_continuous (continuous_id.subtype_mk _)
    have e2 := htu t2 ⟨h2lc, h2a, h2b, fun c => by
      refine Fin.cases ?_ (fun c => ?_) c
      · rw [h20, hξ0]
      · rw [h2c, hξc]⟩
    ext y
    exact DFunLike.congr_fun e2 (y : F)

theorem iso0_mmgen (hM : MarkSys p α β x) : isAbelianPPowerBasis p ⊤ (iso0_gen α β x) := by
  intro k v
  obtain ⟨t, ⟨h1, h2⟩, hu⟩ := gen_of_free p (iso0_free p hM) k (fun i => v (iso0_eq g m i))
  refine ⟨t, ⟨h1, fun j => ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 _⟩⟩
  have := h2 ((iso0_eq g m).symm j)
  simpa only [Equiv.apply_symm_apply] using this

theorem iso0_heisRel (hM : MarkSys p α β x) {k : ℕ} (Θ : F →* heisenbergZModPow₂ p k) (M M' : F → ℤ_[p])
    (hA : ∀ u, (Θ u).a = PadicInt.toZModPow k (M u))
    (hB : ∀ u, (Θ u).b = PadicInt.toZModPow k (M' u)) (z : Fin (m + 1) → ZMod (p ^ k))
    (hz : ∀ c, Θ (x c) = ⟨0, 0, z c⟩) :
    PadicInt.toZModPow k (∑ j, (M (α j) * M' (β j) - M (β j) * M' (α j))) + ∑ c, z c = 0 := by
  have h1 : Θ (rel α β x) = 1 := by rw [hM.2.2.1, map_one]
  have h2 : rel α β x = surfaceCommutatorProd α β * (List.ofFn x).prod := rfl
  have e2 : (⇑Θ ∘ x) = fun c => (⟨0, 0, z c⟩ : heisenbergZModPow₂ p k) := funext hz
  rw [h2, map_mul, heisenberg_map_surfaceCommutatorProd p α β Θ M M' hA hB, map_list_prod, List.map_ofFn, e2,
    heisenbergZModPow_prod_central] at h1
  have hc := congrArg heisenbergZModPow₂.c h1
  simpa using hc

theorem iso0_heis (hM : MarkSys p α β x) {l l' : F → ℤ_[p]} (hl : IsHom p ⊤ l)
    (hl' : IsHom p ⊤ l') (h0 : ∀ c : Fin m, l (x c.succ) = 0) (h0' : ∀ c : Fin m, l' (x c.succ) = 0)
    (e : Fin (m + 1) → Multiplicative ℤ_[p] →* F) (he : ∀ c, Continuous (e c))
    (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c)
    (T : F →* F) (χ : ℤ_[p]) (hTx : ∀ c, ∃ s, T (x c) = s * e c (Multiplicative.ofAdd χ) * s⁻¹) :
    ∑ j, (l (T (α j)) * l' (T (β j)) - l (T (β j)) * l' (T (α j))) =
      χ * ∑ j, (l (α j) * l' (β j) - l (β j) * l' (α j)) := by
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  have hG := iso0_mmgen p hM
  let aa : Fin g → heisenbergZModPow₂ p k := fun j =>
    ⟨PadicInt.toZModPow k (l (α j)), PadicInt.toZModPow k (l' (α j)), 0⟩
  let bb : Fin g → heisenbergZModPow₂ p k := fun j =>
    ⟨PadicInt.toZModPow k (l (β j)), PadicInt.toZModPow k (l' (β j)), 0⟩
  let C' : ZMod (p ^ k) := ∑ j, ((aa j).a * (bb j).b - (bb j).a * (aa j).b)
  let z : Fin (m + 1) → ZMod (p ^ k) := Fin.cons (α := fun _ => ZMod (p ^ k)) (-C') (fun _ => 0)
  have hzs : ∑ c, z c = -C' := by
    rw [Fin.sum_univ_succ]
    simp [z]
  obtain ⟨Θ, ⟨hΘl, hΘa, hΘb, hΘx⟩, -⟩ := hM.2.2.2 (heisenbergZModPow₂ p k) (Hs_pgroup p k) aa bb
    (fun c => ⟨0, 0, z c⟩) (by
      simp only [rel, heisenbergZModPow_commutator]
      rw [heisenbergZModPow_prod_central, heisenbergZModPow_prod_central, hzs]
      ext <;> simp [C'])
  have hA : ∀ u, (Θ u).a = PadicInt.toZModPow k (l u) := by
    have := zmodHom_ext_of_isAbelianPPowerBasis p hG (t := ((heisenbergZModPowFst p k).comp Θ).comp (⊤ : Subgroup F).subtype)
      (by exact (hΘl.comp (heisenbergZModPowFst p k)).comp_continuous continuous_subtype_val)
      (red_lc p hl k) (fun j => by
        rcases j with (j | j) | c
        · show Multiplicative.ofAdd (Θ (α j)).a = Multiplicative.ofAdd (PadicInt.toZModPow k (l (α j)))
          rw [hΘa j]
        · show Multiplicative.ofAdd (Θ (β j)).a = Multiplicative.ofAdd (PadicInt.toZModPow k (l (β j)))
          rw [hΘb j]
        · show Multiplicative.ofAdd (Θ (x c.succ)).a =
            Multiplicative.ofAdd (PadicInt.toZModPow k (l (x c.succ)))
          rw [hΘx, h0, RingHom.map_zero])
    intro u
    have h1 := DFunLike.congr_fun this ⟨u, Subgroup.mem_top u⟩
    exact Multiplicative.ofAdd.injective h1
  have hB : ∀ u, (Θ u).b = PadicInt.toZModPow k (l' u) := by
    have := zmodHom_ext_of_isAbelianPPowerBasis p hG (t := ((heisenbergZModPowSnd p k).comp Θ).comp (⊤ : Subgroup F).subtype)
      (by exact (hΘl.comp (heisenbergZModPowSnd p k)).comp_continuous continuous_subtype_val)
      (red_lc p hl' k) (fun j => by
        rcases j with (j | j) | c
        · show Multiplicative.ofAdd (Θ (α j)).b = Multiplicative.ofAdd (PadicInt.toZModPow k (l' (α j)))
          rw [hΘa j]
        · show Multiplicative.ofAdd (Θ (β j)).b = Multiplicative.ofAdd (PadicInt.toZModPow k (l' (β j)))
          rw [hΘb j]
        · show Multiplicative.ofAdd (Θ (x c.succ)).b =
            Multiplicative.ofAdd (PadicInt.toZModPow k (l' (x c.succ)))
          rw [hΘx, h0', RingHom.map_zero])
    intro u
    have h1 := DFunLike.congr_fun this ⟨u, Subgroup.mem_top u⟩
    exact Multiplicative.ofAdd.injective h1
  have hTc : ∀ c, (Θ.comp T) (x c) = ⟨0, 0, PadicInt.toZModPow k χ * z c⟩ := by
    intro c
    obtain ⟨s, hs⟩ := hTx c
    have hE := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.heisenberg_map_padic_power p Θ hΘl (e c) (he c) (z c) (by rw [he1, hΘx]) χ
    rw [MonoidHom.comp_apply, hs, map_mul, map_mul, hE, map_inv]
    ext <;> simp <;> ring
  have R1 := iso0_heisRel p hM Θ l l' hA hB z hΘx
  have R2 := iso0_heisRel p hM (Θ.comp T) (fun u => l (T u)) (fun u => l' (T u))
    (fun u => hA (T u)) (fun u => hB (T u)) _ hTc
  rw [← Finset.mul_sum] at R2
  rw [map_mul]
  linear_combination R2 - PadicInt.toZModPow k χ * R1
end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
