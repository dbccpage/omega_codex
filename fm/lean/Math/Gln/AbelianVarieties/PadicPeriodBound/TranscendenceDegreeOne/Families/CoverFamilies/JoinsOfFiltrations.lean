import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FixedRepresentatives
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.FamilyClasses
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.Cones

open Filter Topology Matrix Fintype MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
open MeasureTheory
variable {L L' L'' : Type} [RkLat L] [RkLat L'] [RkLat L''] {u u' : Fil L} {z z' z'' : Fil L'} {y y' : Fil L''}
theorem fil_ex (m : AbcFoundations.mass L' = AbcFoundations.mass L) {s : ℝ → L'} (a : Antitone s) (h : ∀ t, val (s t) = val (u.step t)) : ∃ z : Fil L', z.step = s := by
  refine ⟨.of s (FilConstructors.isFil_of_tails a (fun t => Eq.ge (ValLat.eq_of_le_of_val_le (le_iInf₂ fun _ l => a (le_of_lt l)) (le_of_forall_pos_le_add fun ε e => ?_)))
    (FilConstructors.tail_hi u) (FilConstructors.tail_lo u) (.of_forall fun t => (h t).le) (.of_forall fun t => by rw [h, m])), rfl⟩
  obtain ⟨c, l, p⟩ := left_near u t e
  rw [ValLat.rel, inf_eq_right.2 (u.anti l.le), ← h, ← h] at p
  linarith [ValLat.val_mono (iInf₂_le (f := fun b (_ : b ∈ Set.Iio t) => s b) c l)]
theorem law_eq (h : ∀ t, val (z.step t) = val (u.step t)) : z.law = u.law := Fil.law_unique z fun a => by rw [Fil.law_Ici, h]
theorem norm_le_of_val_step_eq (m : AbcFoundations.mass L' = AbcFoundations.mass L) (h : ∀ t, val (z.step t) = val (u.step t)) : nrm z ≤ nrm u :=
  PeriodBoundGradedLattices.joinProperty_holds z 0 u 0 m h (fun a => by simp only [Fil.zero_step]; split_ifs; exacts [m, RkLat.val_bot.trans RkLat.val_bot.symm]) fun a c => by
    simp only [Fil.zero_step]; split_ifs
    · rw [sup_top_eq, sup_top_eq]; exact m.le
    · rw [sup_bot_eq, sup_bot_eq, h]
theorem box_eq (n : nrm z = nrm u) (n' : nrm z' = nrm u') (n'' : nrm z'' = nrm (u ⊞₂ u')) (d : dist z z' = dist u u')
    (l : dist z z'' ≤ dist u (u ⊞₂ u')) (l' : dist z' z'' ≤ dist u' (u ⊞₂ u')) : z'' = z ⊞₂ z' := by
  have i : ip z z' = ip u u' := by rw [ip, ip, n, n', d]
  have N : nrm (z ⊞₂ z') ^ 2 = nrm (u ⊞₂ u') ^ 2 := by rw [nrm_box_sq, nrm_box_sq, n, n', i]
  have a : ip u (u ⊞₂ u') ≤ ip z z'' := by rw [ip, ip, n, n'']; gcongr
  have a' : ip u' (u ⊞₂ u') ≤ ip z' z'' := by rw [ip, ip, n', n'']; gcongr
  refine eq_box (by rw [n'', (pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 N]) ?_
  rw [JetModuleSystems.inner_boxAdd_self] at a
  rw [box_comm, JetModuleSystems.inner_boxAdd_self, coneInner_comm u' u] at a'
  rw [N, nrm_box_sq, coneInner_comm z'', coneInner_comm z'']; linarith
theorem join3 {C : ℝ} (hz : ∀ t, val (z.step t) = val (u.step t)) (hz' : ∀ t, val (z'.step t) = val (u'.step t)) (hy : ∀ t, val (y.step t) = val (u.step t))
    (hy' : ∀ t, val (y'.step t) = val (u'.step t)) (h : ∀ a c, val (u.step a ⊔ u'.step c) + C * val (z.step a ⊔ z'.step c) ≤
      val (y.step a ⊔ y'.step c) + C * val (u.step a ⊔ u'.step c)) (d : dist z z' = dist u u') : dist u u' ≤ dist y y' := by
  have I : ∀ {L : Type} [RkLat L] (x x' : Fil L), Integrable (fun r => Fil.ell x x' r + Fil.ell x' x r) (volume.restrict (Set.Ioi 0)) := fun x x' =>
    (Fil.integrableOn_ell x x').add (Fil.integrableOn_ell x' x)
  have P : ∀ {L : Type} [RkLat L] (x x' : Fil L), 0 ≤ 2 * ∫ r in Set.Ioi (0 : ℝ), (Fil.ell x x' r + Fil.ell x' x r) := fun x x' => mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (integral_nonneg fun _ => ValLat.rel_nonneg _ _) (integral_nonneg fun _ => ValLat.rel_nonneg _ _))
  rw [Fil.dist_def, Fil.dist_def] at d ⊢
  rw [Real.sqrt_inj (P _ _) (P _ _)] at d
  have J := fun {L : Type} [RkLat L] (x x' : Fil L) r (l : 0 < r) => Fil.integrable_rel x x' r l.le
  have k : ∫ r in Set.Ioi (0 : ℝ), ((Fil.ell u u' r + Fil.ell u' u r) + C * (Fil.ell z z' r + Fil.ell z' z r)) ≤
      ∫ r in Set.Ioi (0 : ℝ), ((Fil.ell y y' r + Fil.ell y' y r) + C * (Fil.ell u u' r + Fil.ell u' u r)) :=
    setIntegral_mono_on ((I u u').add ((I z z').const_mul C)) ((I y y').add ((I u u').const_mul C)) measurableSet_Ioi fun r l => by
      have a := integral_mono ((J u u' r l).add ((J z z' r l).const_mul C)) ((J y y' r l).add ((J u u' r l).const_mul C)) fun a => by
        simp only [Pi.add_apply, ValLat.rel_eq_sup, hz', hy']; linarith [h a (a - r)]
      have a' := integral_mono ((J u' u r l).add ((J z' z r l).const_mul C)) ((J y' y r l).add ((J u' u r l).const_mul C)) fun a => by
        simp only [Pi.add_apply, ValLat.rel_eq_sup, hz, hy, sup_comm (u'.step a), sup_comm (z'.step a), sup_comm (y'.step a)]; linarith [h (a - r) a]
      rw [integral_add' (J _ _ r l) ((J _ _ r l).const_mul C), integral_add' (J _ _ r l) ((J _ _ r l).const_mul C), integral_const_mul, integral_const_mul] at a a'
      simp only [Fil.ell]; linarith
  rw [integral_add (I u u') ((I z z').const_mul C), integral_add (I y y') ((I u u').const_mul C), integral_const_mul, integral_const_mul] at k
  refine Real.sqrt_le_sqrt ?_
  rw [mul_left_cancel₀ two_ne_zero d] at k
  linarith
theorem join_rat (h : ∀ a c : ℚ, val (u.step a ⊔ u'.step c) ≤ val (z.step a ⊔ z'.step c)) (a c : ℝ) :
    val (u.step a ⊔ u'.step c) ≤ val (z.step a ⊔ z'.step c) := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨a₁, l, p⟩ := left_near z a (half_pos e)
  obtain ⟨c₁, l', p'⟩ := left_near z' c (half_pos e)
  obtain ⟨q, i, i₂⟩ := exists_rat_btwn l
  obtain ⟨q', i', i₂'⟩ := exists_rat_btwn l'
  have := ValLat.rel_sup_left_le (z.step a₁) (z'.step c₁) (z.step a ⊔ z'.step c)
  have := ValLat.rel_anti_right (z.step a₁) (le_sup_left (b := z'.step c) (a := z.step a))
  have := ValLat.rel_anti_right (z'.step c₁) (le_sup_right (b := z'.step c) (a := z.step a))
  have := ValLat.val_sub_val (z.step a₁ ⊔ z'.step c₁) (z.step a ⊔ z'.step c)
  linarith [h q q', ValLat.val_mono (sup_le_sup (u.anti i₂.le) (u'.anti i₂'.le)), ValLat.val_mono (sup_le_sup (z.anti i.le) (z'.anti i'.le)),
    ValLat.rel_nonneg (z.step a ⊔ z'.step c) (z.step a₁ ⊔ z'.step c₁)]
end

end TranscendenceDegreeOne.E
