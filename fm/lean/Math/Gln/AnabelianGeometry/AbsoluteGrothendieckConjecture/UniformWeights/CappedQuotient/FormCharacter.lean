import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Statement02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.MarkedSystems

namespace AbsoluteGrothendieck.UniformWeights.CapQ
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isPGroup_multiplicative_zmod_pow₅ (k : ℕ) : IsPGroup p (Multiplicative (ZMod (p ^ k))) := by
  apply IsPGroup.of_card (n := k)
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem heisenberg_conj_central {k : ℕ} (u : heisenbergZModPow₂ p k) (w : ZMod (p ^ k)) :
    u * (⟨0, 0, w⟩ : heisenbergZModPow₂ p k) * u⁻¹ = ⟨0, 0, w⟩ := by
  ext <;> simp <;> ring

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem mark_ext {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x)
    {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (t1 t2 : F →* P)
    (h1 : IsLocallyConstant t1) (h2 : IsLocallyConstant t2) (ha : ∀ i, t1 (α i) = t2 (α i))
    (hb : ∀ i, t1 (β i) = t2 (β i)) (hx : ∀ c, t1 (x c) = t2 (x c)) : t1 = t2 := by
  have hr : rel (fun i => t2 (α i)) (fun i => t2 (β i)) (fun c => t2 (x c)) = 1 := by
    rw [← quo_rel_map, hM.2.2.1, map_one]
  exact (hM.2.2.2 P hP _ _ _ hr).unique ⟨h1, ha, hb, hx⟩
    ⟨h2, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem eq_toZModPow_of_locallyConstant_of_eq_on_system {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x) {k : ℕ}
    (Θ : F →* Multiplicative (ZMod (p ^ k))) (hΘ : IsLocallyConstant Θ) (L : F → ℤ_[p])
    (hLc : Continuous L) (hLm : ∀ y z, L (y * z) = L y + L z)
    (ha : ∀ i, Θ (α i) = Multiplicative.ofAdd (PadicInt.toZModPow k (L (α i))))
    (hb : ∀ i, Θ (β i) = Multiplicative.ofAdd (PadicInt.toZModPow k (L (β i))))
    (hx : ∀ c, Θ (x c) = Multiplicative.ofAdd (PadicInt.toZModPow k (L (x c)))) :
    ∀ z, Θ z = Multiplicative.ofAdd (PadicInt.toZModPow k (L z)) := by
  have hL1 : L 1 = 0 := by
    have h := hLm 1 1
    rw [mul_one] at h
    simpa using h
  let f : F →* Multiplicative (ZMod (p ^ k)) :=
    { toFun := fun z => Multiplicative.ofAdd (PadicInt.toZModPow k (L z))
      map_one' := by rw [hL1, map_zero]; rfl
      map_mul' := fun y z => by rw [hLm, map_add]; rfl }
  have hf : IsLocallyConstant f :=
    ((isLocallyConstant_toZModPow₄ p k).comp_continuous hLc).comp Multiplicative.ofAdd
  have h := mark_ext hM (isPGroup_multiplicative_zmod_pow₅ k) Θ f hΘ hf ha hb hx
  intro z
  exact DFunLike.congr_fun h z

end
end
end AbsoluteGrothendieck.UniformWeights.CapQ
