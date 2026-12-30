import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Tripod
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.IR.J2
open Multiplicative
theorem exists_character_killing_cusp_identity_on_cusp {p : ℕ} [Fact p.Prime] (Y : ProPGrothendieck.IR.J2.InertiaTripod p) (i j : Fin 3) : ∃ l : Y.T →ₜ* Multiplicative ℤ_[p], i ≠ j → (∀ s, l (Y.S.c i s) = 1) ∧ ∀ s, l (Y.S.c j s) = s := by
  by_cases n : i = j
  · exact ⟨1, fun o => (o n).elim⟩
  have z := CuspidalExtension.surfaceGroupBasicProperties_holds.2.2.1 p
  have := z.1
  obtain ⟨l, ⟨-, -, c⟩, -⟩ := CuspidalExtension.surfaceGroupBasicProperties_holds.2.1 p _ _ _ Y.S (Multiplicative ℤ_[p]) z.2.1 ![] ![] (fun m => if m = i then 1 else if m = j then ofAdd 1 else (ofAdd 1)⁻¹) (by
    fin_cases i <;> fin_cases j <;> simp [CuspidalExtension.rel, List.ofFn_succ] at n ⊢)
  exact ⟨l, fun _ => ⟨DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (l.comp (Y.S.c i)).toMonoidHom 1 (l.comp (Y.S.c i)).continuous continuous_const ((c i).trans (if_pos rfl))),
    DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (l.comp (Y.S.c j)).toMonoidHom (.id _) (l.comp (Y.S.c j)).continuous continuous_id ((c j).trans (by simp [Ne.symm n])))⟩⟩
theorem character_eq_of_forall_padic_character_eq {p : ℕ} [Fact p.Prime] (Y : ProPGrothendieck.IR.J2.InertiaTripod p) (ψ : Y.T →* ℂ_[p]) (c : Continuous ψ) {d e : Y.T} (h : ∀ l : Y.T →* Multiplicative ℤ_[p], Continuous l → l d = l e) : ψ d = ψ e := by
  obtain ⟨α, a⟩ := exists_character_killing_cusp_identity_on_cusp Y 1 0
  obtain ⟨β, b⟩ := exists_character_killing_cusp_identity_on_cusp Y 0 1
  replace a := a (by decide)
  replace b := b (by decide)
  let g : Y.T →* ℂ_[p] := ψ.comp ((Y.S.c 0).comp α).toMonoidHom * ψ.comp ((Y.S.c 1).comp β).toMonoidHom
  have r : ∀ y, g y = ψ (Y.S.c 0 (α y)) * ψ (Y.S.c 1 (β y)) := fun _ => rfl
  have o : Y.x 0 * (Y.x 1 * Y.x 2) = 1 := by simpa [CuspidalExtension.rel, List.ofFn_succ] using Y.S.one
  have g0 : Y.x 0 ∈ ψ.eqLocus g := show ψ _ = g _ by rw [r, a.2, b.1]; simp
  have g1 : Y.x 1 ∈ ψ.eqLocus g := show ψ _ = g _ by rw [r, a.1, b.2]; simp
  have g2 : Y.x 2 ∈ ψ.eqLocus g := (mul_mem_cancel_left g1).1 ((mul_mem_cancel_left g0).1 (o ▸ one_mem _))
  have k : (ψ : Y.T → ℂ_[p]) = g := Continuous.ext_on Y.S.dense c ((c.comp ((Y.S.c 0).comp α).continuous).mul (c.comp ((Y.S.c 1).comp β).continuous))
    (MonoidHom.eqOn_closure (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact i.elim0
      · exact i.elim0
      · fin_cases i
        exacts [g0, g1, g2]))
  rw [congrFun k d, congrFun k e, r, r, show α d = α e from h α.toMonoidHom α.continuous, show β d = β e from h β.toMonoidHom β.continuous]
theorem tripodThreeFunctions_holds : ProPGrothendieck.IR.J2.TripodThreeFunctions := by
  classical
  intro p _ Y Q hQ
  let L : Y.T → Fin 3 → Multiplicative ℤ_[p] → Prop := fun d i s => ∀ l : Y.T →* Multiplicative ℤ_[p], Continuous l → l d = l (Y.S.c i s)
  have ex : ∀ (i : Fin 3) (a : ℂ_[p]), ∃ g : LocallyConstant Y.T ℂ_[p], ∀ ψ : Y.T →* ℂ_[p], IsLocallyConstant ψ → ψ (Y.x i) = a → ∀ d j s, L d j s → g d = if j = i then ψ d - 1 else 0 := fun i a => by
    by_cases n : ∃ χ : Y.T →* ℂ_[p], IsLocallyConstant χ ∧ χ (Y.x i) = a
    swap
    · exact ⟨0, fun ψ c e => (n ⟨ψ, c, e⟩).elim⟩
    obtain ⟨χ, c, rfl⟩ := n
    obtain ⟨α, a⟩ := exists_character_killing_cusp_identity_on_cusp Y i (i + 1)
    obtain ⟨β, b⟩ := exists_character_killing_cusp_identity_on_cusp Y i (i + 2)
    replace a := a (by clear * -; revert i; decide)
    replace b := b (by clear * -; revert i; decide)
    refine ⟨⟨fun d => if χ (Y.S.c (i + 1) (α d)) = 1 ∧ χ (Y.S.c (i + 2) (β d)) = 1 then χ d - 1 else 0, (c.prodMk ((c.comp_continuous ((Y.S.c (i + 1)).comp α).continuous).prodMk
      (c.comp_continuous ((Y.S.c (i + 2)).comp β).continuous))).comp fun z => if z.2.1 = 1 ∧ z.2.2 = 1 then z.1 - 1 else 0⟩, fun ψ k e d j s h => ?_⟩
    change (if χ (Y.S.c (i + 1) (α d)) = 1 ∧ χ (Y.S.c (i + 2) (β d)) = 1 then χ d - 1 else 0) = _
    rw [character_eq_of_forall_padic_character_eq Y χ c.continuous h, character_eq_of_forall_padic_character_eq Y ψ k.continuous h, show α d = α _ from h α.toMonoidHom α.continuous, show β d = β _ from h β.toMonoidHom β.continuous]
    by_cases q : j = i
    · subst q
      rw [if_pos rfl, a.1, b.1, if_pos (by simp)]
      exact congrArg (· - 1) (DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (χ.comp (Y.S.c j).toMonoidHom) (ψ.comp (Y.S.c j).toMonoidHom) (c.continuous.comp (Y.S.c j).continuous)
        (k.continuous.comp (Y.S.c j).continuous) e.symm) s)
    rw [if_neg q, ite_eq_right_iff, sub_eq_zero]
    obtain rfl | rfl : j = i + 1 ∨ j = i + 2 := by clear * - q; revert i j; decide
    · rw [a.2]; exact And.left
    · rw [b.2]; exact And.right
  choose g hg using ex
  refine ⟨fun i a => Q (g i a), fun i => hQ _ fun d j s h => by simpa using hg i 1 1 (.const _) rfl d j s h, fun ψ c => ?_⟩
  rw [← map_sum, ← map_add, ← sub_eq_zero, ← map_sub]
  refine hQ _ fun d j s h => ?_
  have := fun i => hg i _ ⟨⟨ψ, c.2.1⟩, fun x y => c.2.2 x trivial y trivial⟩ ψ.isLocallyConstant rfl d j s h
  change ∀ i, g i (ψ (Y.x i)) d = if j = i then ψ d - 1 else 0 at this
  rw [Fin.sum_univ_three]
  change ψ d - (1 + (g 0 _ d + g 1 _ d + g 2 _ d)) = 0
  rw [this, this, this]
  fin_cases j <;> simp
end ProPGrothendieck.IR.J2
