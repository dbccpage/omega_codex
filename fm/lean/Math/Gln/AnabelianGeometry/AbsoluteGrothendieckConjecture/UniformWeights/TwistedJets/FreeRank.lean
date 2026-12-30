import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.MarkedSystems

namespace AbsoluteGrothendieck.UniformWeights.TwistedJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem j2_free {g m : ℕ} (α β : Fin g → F) (x : Fin (m + 1) → F) (h : MarkSys p α β x) :
    ∃ (R : ℕ) (b : Fin R → (⊤ : Subgroup F)), 2 ≤ R ∧ FreeSys p ⊤ R b := by
  classical
  obtain ⟨_, h3, hrel, huniv⟩ := h
  let T := Fin g ⊕ Fin g ⊕ Fin m
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let gen : T → F := Sum.elim α (Sum.elim β fun c => x c.castSucc)
  refine ⟨Fintype.card T, fun i => ⟨gen (e.symm i), Subgroup.mem_top _⟩,
    by simp only [T, Fintype.card_sum, Fintype.card_fin]; omega, ?_⟩
  intro P _ _ hP v
  set a : Fin g → P := fun j => v (e (Sum.inl j)) with ha
  set b : Fin g → P := fun j => v (e (Sum.inr (Sum.inl j))) with hb
  set ξ' : Fin m → P := fun c => v (e (Sum.inr (Sum.inr c))) with hξ'
  set C : P := (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod with hC
  set z : P := (C * (List.ofFn ξ').prod)⁻¹ with hz
  set ξ : Fin (m + 1) → P := Fin.snoc (α := fun _ => P) ξ' z with hξ
  have hξc : ∀ c : Fin m, ξ c.castSucc = ξ' c := fun c => by rw [hξ, Fin.snoc_castSucc]
  have hξl : ξ (Fin.last m) = z := by rw [hξ, Fin.snoc_last]
  have hr : rel a b ξ = 1 := by
    rw [rel, quo_prod_last, hξl, ← hC]
    simp only [hξc]
    rw [← mul_assoc, hz, mul_inv_cancel]
  obtain ⟨t, ⟨ht0, hta, htb, htx⟩, htu⟩ := huniv P hP a b ξ hr
  refine ⟨t.comp (Subgroup.subtype ⊤), ⟨ht0.comp_continuous continuous_subtype_val, ?_⟩, ?_⟩
  · intro i
    show t (gen (e.symm i)) = v i
    rcases hi : e.symm i with j | j | c
    · show t (α j) = v i
      rw [hta, ha]
      simp only [← hi, Equiv.apply_symm_apply]
    · show t (β j) = v i
      rw [htb, hb]
      simp only [← hi, Equiv.apply_symm_apply]
    · show t (x c.castSucc) = v i
      rw [htx, hξc, hξ']
      simp only [← hi, Equiv.apply_symm_apply]
  · rintro t1 ⟨h10, h1v⟩
    let t2 : F →* P := t1.comp (Subgroup.topEquiv (G := F)).symm.toMonoidHom
    have ht2 : ∀ y : F, t2 y = t1 ⟨y, Subgroup.mem_top _⟩ := fun y => rfl
    have h2a : ∀ j, t2 (α j) = a j := by
      intro j
      have := h1v (e (Sum.inl j))
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have h2b : ∀ j, t2 (β j) = b j := by
      intro j
      have := h1v (e (Sum.inr (Sum.inl j)))
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have h2c : ∀ c : Fin m, t2 (x c.castSucc) = ξ' c := by
      intro c
      have := h1v (e (Sum.inr (Sum.inr c)))
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have h2l : t2 (x (Fin.last m)) = z := by
      have h3 := quo_rel_map t2 α β x
      rw [hrel, map_one, rel, quo_prod_last] at h3
      simp only [h2a, h2b, h2c] at h3
      rw [← hC, ← mul_assoc] at h3
      rw [hz]
      exact eq_inv_of_mul_eq_one_right h3.symm
    have h2 : t2 = t := by
      apply htu
      refine ⟨h10.comp_continuous (continuous_id.subtype_mk _), h2a, h2b, fun c => ?_⟩
      refine Fin.lastCases ?_ (fun c => ?_) c
      · rw [h2l, hξl]
      · rw [h2c, hξc]
    ext y
    rw [← h2]
    rfl

end
end AbsoluteGrothendieck.UniformWeights.TwistedJets
