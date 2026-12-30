import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Examples.HaarMeasure

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.Inst
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def pcΨ (C₀ : ℕ) : Module.End ℤ_[p] (Lat p (Fin 2)) where
  toFun x := ![x 0, x 1 + (p : ℤ_[p]) ^ C₀ * x 0]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

theorem pcΨ_apply (C₀ : ℕ) (x : Lat p (Fin 2)) :
    pcΨ C₀ x = ![x 0, x 1 + (p : ℤ_[p]) ^ C₀ * x 0] := rfl

theorem pcΨ_pow (C₀ t : ℕ) (x : Lat p (Fin 2)) :
    (pcΨ C₀ ^ t) x = ![x 0, x 1 + (t : ℤ_[p]) * (p : ℤ_[p]) ^ C₀ * x 0] := by
  induction t with
  | zero => funext i; fin_cases i <;> simp
  | succ t ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pcΨ_apply]
    funext i; fin_cases i <;> simp <;> ring

theorem pcΨ_iso (C₀ : ℕ) : preservesCongruences (⇑(pcΨ (p := p) C₀)) := by
  have e : (⇑(pcΨ (p := p) C₀)) = fun x => triangularEigenformMap 1 1 ((p : ℤ_[p]) ^ C₀) x := by
    funext x i; fin_cases i <;> simp [pcΨ_apply] <;> ring
  rw [e]
  exact preservesCongruences_triangularEigenformMap _ _ _ norm_one norm_one

theorem inst_inPadicInt_H {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : LocallyConstant (Lat p ι) ℂ_[p]) (hm : ∀ x y, ψ (x + y) = ψ x * ψ y) :
    InPadicInt p (haarDistribution ψ) := by
  rcases inst_H_char ψ hm with h | h
  · exact ⟨1, by rw [h]; simp⟩
  · exact ⟨0, by rw [h]; simp⟩

theorem inst_PC : PC_Inst_Stmt p := by
  intro k C₀ hC hk
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpk : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.out.one_lt
  set s : Lat p (Fin 2) →ₗ[ℤ_[p]] ℤ_[p] := LinearMap.proj 0 with hs
  set s'' : Lat p (Fin 2) →ₗ[ℤ_[p]] ℤ_[p] := LinearMap.proj 1 with hs''
  have hsx : ∀ x, s x = x 0 := fun x => rfl
  have hs''x : ∀ x, s'' x = x 1 := fun x => rfl
  have hdg1 : padicDigits (p := p) k 1 = 1 := by
    have := padicDigits_natCast_of_lt (p := p) k 1 hpk; simpa using this
  have hiffk : ∀ z : ℤ_[p], padicDigits k z = 1 ↔ ‖z - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := fun z => by
    have := padicDigits_eq_iff (p := p) k z 1
    rw [hdg1] at this
    exact this
  have hiff0 : ∀ z : ℤ_[p], padicDigits 1 z = 0 ↔ ‖z‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := fun z => by
    have := padicDigits_eq_iff (p := p) 1 z 0
    rw [padicDigits_zero, sub_zero] at this
    exact this
  have hle : (p : ℝ) ^ (-(k : ℤ)) ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ hp1.le (by push_cast; omega)
  let x₀ : Lat p (Fin 2) := ![1, 0]
  let f : LocallyConstant (Lat p (Fin 2)) ℂ_[p] :=
    ⟨fun y => if padicDigits k (y 0) = 1 ∧ padicDigits 1 (y 1) = 0 then 1 else 0,
      (((isLocallyConstant_padicDigits k).comp_continuous (continuous_apply 0)).prodMk
        ((isLocallyConstant_padicDigits 1).comp_continuous (continuous_apply 1))).comp
        (fun c : ℕ × ℕ => if c.1 = 1 ∧ c.2 = 0 then (1 : ℂ_[p]) else 0)⟩
  have hfapp : ∀ y, f y = if padicDigits k (y 0) = 1 ∧ padicDigits 1 (y 1) = 0 then 1 else 0 := fun y => rfl
  have hmem : ∀ y : Lat p (Fin 2), y ∈ FormCongruentOneSet p s k ∩ cell p 1 x₀ ↔
      (padicDigits k (y 0) = 1 ∧ padicDigits 1 (y 1) = 0) := by
    intro y
    rw [hiffk, hiff0]
    constructor
    · rintro ⟨hU, hC⟩
      refine ⟨hU, ?_⟩
      have := hC 1
      simpa [x₀] using this
    · rintro ⟨h0, h1⟩
      refine ⟨h0, ?_⟩
      intro i
      fin_cases i
      · simpa [x₀] using h0.trans hle
      · simpa [x₀] using h1
  have hind : IsInd p f (FormCongruentOneSet p s k ∩ cell p 1 x₀) := by
    intro y
    rw [hmem, hfapp]
    exact ⟨fun h => if_pos h, fun h => if_neg h⟩
  have hlev : Lev p f k := by
    intro y z hyz
    rw [hfapp, hfapp]
    have e0 : padicDigits k (y 0) = padicDigits k (z 0) := (padicDigits_eq_iff k _ _).2 (hyz 0)
    have e1 : padicDigits 1 (y 1) = padicDigits 1 (z 1) :=
      (padicDigits_eq_iff 1 _ _).2 ((hyz 1).trans (zpow_le_zpow_right₀ hp1.le (by push_cast; omega)))
    rw [e0, e1]
  refine ⟨haarDistribution, pcΨ C₀, s, s'', ⟨fun ψ _ hm => inst_inPadicInt_H ψ hm, fun x i => ?_,
    haarDistribution_invariant _ (pcΨ_iso C₀), hC, hk, ⟨![1, 0], ![0, 1], by simp [hsx], by simp [hs''x],
      by simp [hsx], by simp [hs''x]⟩, fun x hx t => ?_⟩, ⟨1, 0, fun n _ a _ g hg => ?_⟩,
    hsx, hs''x, pcΨ_apply C₀, x₀, f, hind, ?_⟩
  · fin_cases i
    · simp [pcΨ_apply]
    · simp only [pcΨ_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        add_sub_cancel_left, norm_mul, PadicInt.norm_p_pow]
      calc (p : ℝ) ^ (-(C₀ : ℤ)) * ‖x 0‖ ≤ (p : ℝ) ^ (-(C₀ : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
        _ < 1 := by rw [mul_one]; exact zpow_lt_one_of_neg₀ hp1 (by omega)
  · have hx0 : ‖x 0‖ = 1 := by
      have h : ‖x 0 - 1‖ < ‖(1 : ℤ_[p])‖ := by
        rw [norm_one]
        exact lt_of_le_of_lt hx (zpow_lt_one_of_neg₀ hp1 (by omega))
      rw [norm_eq_of_norm_sub_lt_ultrametric h, norm_one]
    rw [hsx, hsx, hs''x, hs''x, pcΨ_pow]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero,
      add_sub_cancel_left, norm_mul, PadicInt.norm_p_pow, hx0, mul_one]
    constructor <;> first | positivity | trivial | rfl
  · have := norm_haarDistribution_le g n (cell_lev g n a hg) (forall_norm_indicator_le_one g _ hg)
    simpa [Fintype.card_fin, mul_comm] using this
  · rw [haarDistribution_eq_levelAverage f k hlev, levelAverage]
    refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))) ?_
    have hsum : ∑ a : Fin 2 → Fin (p ^ k), f (latticeResidueLift k a) =
        ((Finset.univ.filter (fun a : Fin 2 → Fin (p ^ k) =>
          padicDigits k (latticeResidueLift (p := p) k a 0) = 1 ∧ padicDigits 1 (latticeResidueLift (p := p) k a 1) = 0)).card :
          ℂ_[p]) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hfapp]
      split_ifs <;> simp
    rw [hsum, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    let a₀ : Fin 2 → Fin (p ^ k) := ![⟨1, hpk⟩, ⟨0, by omega⟩]
    refine ⟨a₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · show padicDigits k (((1 : ℕ) : ℤ_[p])) = 1
      exact padicDigits_natCast_of_lt k 1 hpk
    · show padicDigits 1 (((0 : ℕ) : ℤ_[p])) = 0
      rw [Nat.cast_zero]; exact padicDigits_zero 1

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.Inst
