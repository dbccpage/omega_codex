import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.OrthogonalWeightZero

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Module ProPGrothendieck.SO.C ProPGrothendieck.SO.F ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {V O : Subgroup Y.Q} {l : Y.Q → ℂ_[p]}
theorem saturatedLogarithmImage_le : SaturatedLogarithmImage G V ≤ V := (Subgroup.closure_le _).2 fun _ h => h.1
theorem form_eq_zero_on_saturatedLogarithmImage (h : IsZeroExtendedHom V l) (z : ∀ t ∈ G, lg t l = 0) : ∀ b ∈ SaturatedLogarithmImage G V, l b = 0 := fun b m =>
  (Subgroup.closure_induction (p := fun b _ => b ∈ V ∧ l b = 0) (fun y a => ⟨a.1, a.2 l h z⟩) ⟨V.one_mem, form_apply_one_eq_zero h⟩ (fun x y _ _ a b => ⟨V.mul_mem a.1 b.1, by rw [h.2.2 _ a.1 _ b.1, a.2, b.2, add_zero]⟩)
    (fun x _ a => ⟨V.inv_mem a.1, by rw [form_apply_inv h a.1, a.2, neg_zero]⟩) m).2
theorem rc_st : IsSaturatedLatticePreimage V (SaturatedLogarithmImage G V) := fun y => ⟨fun m => ⟨saturatedLogarithmImage_le m, fun _ _ z => z y m⟩, fun ⟨a, b⟩ => Subgroup.subset_closure ⟨a, fun l h z => b l h (form_eq_zero_on_saturatedLogarithmImage h z)⟩⟩
variable (hG : ∀ k ∈ G, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k ∧ HasMultiplier₂ k 1)
include hG
theorem saturatedLogarithmImage_mono₂ (o : IsOpen (O : Set Y.Q)) (le : O ≤ V) : SaturatedLogarithmImage G O ≤ SaturatedLogarithmImage G V := (Subgroup.closure_le _).2 fun y a => Subgroup.subset_closure ⟨le a.1, fun l h z => by
  have := a.2 _ (Ho_indicator_and_eq_zero_of_restrict h o le).1 fun t m => by rw [lg_indicator₂ (hG t m).1 o, z t m]; exact Set.indicator_zero' ..
  rwa [Set.indicator_of_mem (show y ∈ (O : Set Y.Q) from a.1)] at this⟩
theorem isForm_foldr_log (o : IsOpen (V : Set Y.Q)) (h : IsZeroExtendedHom V l) (w : List G) : IsZeroExtendedHom V (w.foldr (lg ·.1) l) := by
  induction w with
  | nil => exact h
  | cons a w i => exact log_form_isForm (hG a.1 a.2).1 o i
theorem foldr_log_indicator (o : IsOpen (O : Set Y.Q)) (l : Y.Q → ℂ_[p]) (w : List G) : w.foldr (lg ·.1) (Set.indicator O l) = Set.indicator O (w.foldr (lg ·.1) l) := by
  induction w with
  | nil => rfl
  | cons a w i => rw [List.foldr_cons, List.foldr_cons, i, lg_indicator₂ (hG a.1 a.2).1 o]
theorem rc_top {k : ℕ} (mx : Mx G k) (o : IsOpen (V : Set Y.Q)) (h : IsZeroExtendedHom V l) {w : List G} (e : w.length = k + 1) : w.foldr (lg ·.1) l = 0 := by
  obtain ⟨O, le, cr⟩ := exists_cr_le_of_isOpen o
  refine (Ho_indicator_and_eq_zero_of_restrict (isForm_foldr_log hG o h w) cr.1 le).2 fun y m => by_contra fun n => ?_
  have := (mx (k + 1)).2 ⟨O, cr, w, Set.indicator O l, e, (Ho_indicator_and_eq_zero_of_restrict h cr.1 le).1, fun z => n (by
    have := congrFun z y
    rwa [foldr_log_indicator hG cr.1, Set.indicator_of_mem (show y ∈ (O : Set Y.Q) from m)] at this)⟩
  omega
theorem exists_pow_unipotent_fixes_log_ker (ju : LongLogWordsVanish (Y := Y) G) (cr : IsOpenCharacteristicSubgroup O) {t : MulAut Y.Q} (m : t ∈ G) : ∃ j, (∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg t l = 0 → l ∘ ⇑(t ^ p ^ j) = l) ∧ ∃ N, IsUnipotentLogarithm O (t ^ p ^ j) N := by
  obtain ⟨j, hj⟩ := tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero (hG t m).1 cr 2
  have fx : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg t l = 0 → l ∘ ⇑(t ^ p ^ j) = l := fun l a => (hj l (logarithmCondition_mono (matrixLog_ho a) le_rfl le_rfl)).2.2
  refine ⟨j, fx, ?_⟩
  have ck : Continuous ⇑(t ^ p ^ j) := continuous_coe_pow (hG t m).1.1 _
  have ke := Ke_of_Cr cr ck
  obtain ⟨S, s1, -⟩ := exists_log_end_formSubmodule (hG t m).1 cr.1
  let K : End ℂ_[p] (formSubmodule (p := p) O) := (pb (t ^ p ^ j)).restrict fun l (h : IsZeroExtendedHom O l) => (isForm_comp_of_isOpenInvariant h ck ke : IsZeroExtendedHom O _)
  have k1 : ∀ x, (K x).1 = x.1 ∘ ⇑(t ^ p ^ j) := fun _ => rfl
  have cm : Commute S K := LinearMap.ext fun x => Subtype.ext (by
    rw [End.mul_apply, End.mul_apply, s1, k1, k1, s1]
    exact log_comp_eq_of_commute ((Commute.refl t).pow_right _) _)
  have kr : ∀ x, S x = 0 → K x = x := fun x z => Subtype.ext (fx _ x.2 (by rw [← s1, z]; rfl))
  obtain ⟨r, hr⟩ := ju O cr
  have sr : ∀ (i : ℕ) x, ((S ^ i) x).1 = (List.replicate i (⟨t, m⟩ : (G : Set (MulAut Y.Q)))).foldr (lg ·.1) x.1 := fun i x => by
    induction i with
    | zero => rfl
    | succ i q => rw [pow_succ', End.mul_apply, s1, q]; rfl
  have cl : ∀ (i : ℕ) x, (S ^ i) x = 0 → ((K - 1) ^ i) x = 0 := fun i => by
    induction i with
    | zero => exact fun x z => z
    | succ i q =>
      intro x z
      rw [pow_succ, End.mul_apply]
      refine q _ ?_
      have c := DFunLike.congr_fun ((cm.pow_left i).sub_right (Commute.one_right _)).eq x
      rw [End.mul_apply, End.mul_apply] at c
      rw [c, LinearMap.sub_apply, End.one_apply, kr _ (by rw [← End.mul_apply, ← pow_succ', z]), sub_self]
  have pw : ∀ (i : ℕ) (x : formSubmodule (p := p) O), ((pb (t ^ p ^ j) - 1) ^ i) x.1 = (((K - 1) ^ i) x).1 := fun i x => by
    induction i with
    | zero => rfl
    | succ i q => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, q]; rfl
  exact ⟨_, r, fun l h => (pw r ⟨l, h⟩).trans (by rw [cl r _ (Subtype.ext ((sr r _).trans (hr _ (by simp) l h)))]; rfl), rfl⟩
theorem unipotent_power_auxiliary (ju : LongLogWordsVanish (Y := Y) G) : IsVirtuallyUnipotentOnLayers G := fun _ m _ cr => let ⟨j, _, N⟩ := exists_pow_unipotent_fixes_log_ker hG ju cr m; ⟨p ^ j, pow_ne_zero _ hp.out.ne_zero, N⟩
end ProPGrothendieck.SO.A.U
