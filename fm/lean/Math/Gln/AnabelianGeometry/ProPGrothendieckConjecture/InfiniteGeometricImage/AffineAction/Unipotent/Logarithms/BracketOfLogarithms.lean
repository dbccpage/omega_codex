import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.GeneralizedEigenspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.Matrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.TwistedBracket
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LayerMatrices

noncomputable section
namespace ProPGrothendieck.SO.A.U
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Module ProPGrothendieck.VirtuallySolubleAction Polynomial ProPGrothendieck.SO.P ProPGrothendieck.SO.F Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂ bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {s : MulAut Y.Q} {U O : Subgroup Y.Q}
theorem continuous_mulAut_pow {k : MulAut Y.Q} (h : Continuous k) (n : ℕ) : Continuous (k ^ n : MulAut Y.Q) := n.rec continuous_id fun n i => by rw [pow_succ]; exact i.comp h
theorem bracketOfLogarithms_of_Ju (ju : LongLogWordsVanish (Y := Y) G) (sm : ∀ k ∈ G, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) : IsVirtuallyUnipotentOnLayers G := fun k m O c => by
  obtain ⟨h, x, l, -, b⟩ := C.exists_surface_generators_dual_basis Y c.1
  have e := C.Ke_of_Cr c (sm k m).1
  obtain ⟨A, a⟩ := fr_ex b (sm k m) e
  obtain ⟨r, z⟩ := ju O c
  have w : ∀ n f, IsZeroExtendedHom O f → (List.replicate n (⟨k, m⟩ : (G : Set (MulAut Y.Q)))).foldr (lg ·.1) f = frA l _ (A ^ n) f := fun n f o => n.rec (frame_action_one₂ b o).symm fun n i => by
    rw [List.replicate_succ, List.foldr_cons, i, lg_eq_frA b (sm k m).1 e a (hom_frame_action b ..), frame_action_frame_action b, pow_succ]
  obtain ⟨j, n, t⟩ := fr_uni a ⟨r, funext₂ fun i j => (algebraMap ℚ_[p] ℂ_[p]).injective (by
    have := (frame_action_apply_basis b ..).symm.trans (congrFun ((w r _ (C.isForm_padicComplex_comp (b.1 i).1)).symm.trans (z _ List.length_replicate _ (C.isForm_padicComplex_comp (b.1 i).1))) (x j))
    refine .trans ?_ (map_zero _).symm
    simpa [show ∀ j, l i (x j) = _ from (b.1 i).2.2, apply_ite, -Fintype.sum_sum_type] using this)⟩
  exact ⟨p ^ j, NeZero.ne _, _, n, fun f o => by rw [pb_sub_one_pow_eq_frA b (continuous_mulAut_pow (sm k m).1 _) (C.Ke_of_Cr c (continuous_mulAut_pow (sm k m).1 _)) n o, fr_pow b (sm k m).1 e, t, ← sub_self 1, frame_action_sub, sub_self]; rfl, rfl⟩
theorem exists_pow_unipotent_on_lgP {E : Type} [Group E] {ι : E →* MulAut Y.Q} (i0 : In Y ≤ ι.range) (sm : ∀ k ∈ ι.range, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (vu : IsVirtuallyUnipotentOnLayers ι.range) {W : Subgroup Y.Q} (c : IsOpenCharacteristicSubgroup W) (n : ℕ) (e) :
    ∃ r ≠ 0, ∃ m : ℕ, ∀ f : Y.Q → ℂ_[p], lgP W (n + 1) f → ((LinearMap.funLeft ℂ_[p] ℂ_[p] (ι e ^ (r : ℕ) :) - 1) ^ m) f = 0 := by
    have pp : ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
    have := W.quotient_finite_of_isOpen c.1
    have nW : W.Normal := ⟨fun y m q => c.2 _ (sm _ (i0 ⟨q, rfl⟩)).1 y m⟩
    obtain ⟨j, t⟩ := (eventually_all.2 fun q : Y.Q ⧸ W => ((tendsto_aut_pow_apply pp Y.sf (sm _ ⟨e, rfl⟩) q.out).mul_const q.out⁻¹).eventually_mem (c.1.mem_nhds (by simp))).exists
    have k1 := ι.range.pow_mem ⟨e, rfl⟩ (p ^ j)
    obtain ⟨r, r0, -, m, z, -⟩ := vu _ k1 W c
    have tr : ∀ r : ℕ, ∀ y, ((ι e ^ p ^ j) ^ r) y * y⁻¹ ∈ W := fun r y => by
      induction r with
      | zero => simp
      | succ r i =>
        rw [pow_succ', MulAut.mul_apply, show ∀ u v : Y.Q, u * v = u * (((ι e ^ p ^ j) ^ r) y)⁻¹ * (((ι e ^ p ^ j) ^ r) y * v) from fun u v => by group]
        refine mul_mem ?_ i
        generalize ((ι e ^ p ^ j) ^ r) y = y
        obtain ⟨u, o⟩ := QuotientGroup.mk_out_eq_mul W y
        have := mul_mem (t y) (nW.conj_mem _ (mul_mem (inv_mem (c.2 _ (sm _ k1).1 _ u.2)) u.2) (y : Y.Q ⧸ W).out)
        simpa [o, mul_assoc] using this
    rw [← pow_mul] at z
    exact ⟨_, mul_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero) r0, unipotent_on_polynomialFunctions_of_homology c.1 (sm _ (ι.range.pow_mem ⟨e, rfl⟩ _)).1 (pow_mul (ι e) _ r ▸ tr r) z n⟩
variable (cp : IsCompactOverInner G) (sm : ∀ k ∈ G, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (vu : IsVirtuallyUnipotentOnLayers G) (ss : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (nm : s ∈ Subgroup.normalizer (G : Set _))
include cp sm vu ss nm
theorem exists_weight_lift_supported (le : U ≤ O) (cu : IsOpenCharacteristicSubgroup U) {d₀ : MulAut Y.Q →₀ ℂ_[p]} (d1 : ∀ k ∈ d₀.support, k ∈ G) (κ : ℂ_[p]) (R : (Y.Q → ℂ_[p]) → Prop) (hR : ∀ l, R l → IsZeroExtendedHom O l ∧ R (lg s l) ∧ lg s (lw d₀ l) + κ • lw d₀ l = lw d₀ (lg s l)) :
    ∃ (d : _ →₀ ℂ_[p]) (m : ℕ), (∀ k ∈ d.support, k ∈ G) ∧ (∀ l, R l → lw d l = lw d₀ l) ∧ IsOneWeightModulo (K3 p G U) (.single s 1) d 0 κ (m + 1) ∧ AdjointWordsNilpotent (.single s 1) d 0 κ := by
  classical
  obtain ⟨i0, E, _, _, _, _, ι, ct, rfl⟩ := cp
  have pk := fun (W : Subgroup Y.Q) (c : IsOpenCharacteristicSubgroup W) (n : ℕ) => exists_logarithms_on_level_span_nilpotent (fun N o _ => Y.pro ⟨N, o⟩) Y.sf ct (fun e => sm _ ⟨e, rfl⟩) ss nm c (n + 1) (exists_pow_unipotent_on_lgP i0 sm vu c n)
  have sp : ∀ {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (L : MulAut Y.Q → End ℂ_[p] V) (S : Set (MulAut Y.Q)) B, B ∈ Submodule.span ℂ_[p] (L '' S) ↔ ∃ d : _ →₀ ℂ_[p], (∀ k ∈ d.support, k ∈ S) ∧ Finsupp.linearCombination _ L d = B :=
    fun L S B => Finsupp.mem_span_image_iff_linearCombination _
  obtain ⟨_, F, L, f1, f2, f3, f4, -⟩ := pk U cu 2
  obtain ⟨m, h, hh, h0⟩ : ∃ m h, (twistedBracket (L s) κ).charpoly = X ^ m * h ∧ h.coeff 0 ≠ 0 := by
    obtain ⟨h, a, b⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (twistedBracket (L s) κ).charpoly_monic.ne_zero 0
    exact ⟨_, h, by simpa using a, by simpa [X_dvd_iff] using b⟩
  obtain ⟨d, e1, e2⟩ := (sp L _ _).1 (Submodule.smul_mem _ (h.coeff 0)⁻¹ (aeval_apply_smul_mem_of_le_comap ((sp L _ _).2 ⟨d₀, d1, rfl⟩) h _ (le_comap_twistedBracket (fun B m => (f4 B m).1) κ)))
  have e3 : (twistedBracket (L s) κ ^ (m + 1)) (Finsupp.linearCombination _ L d) = 0 := by
    have := (twistedBracket (L s) κ).aeval_self_charpoly
    rw [hh, map_mul, aeval_X_pow] at this
    rw [e2, map_smul, pow_succ', ← End.mul_apply, mul_assoc, this, mul_zero, LinearMap.zero_apply, smul_zero]
  have s1 : ∀ k ∈ d.support, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k := fun k m => sm k (e1 k m)
  have hx : ∀ l, R l → ∃ x, F x = l := fun l o => (f2 l).1 (logarithmCondition_mono (matrixLog_ho (hR l o).1) le (by omega))
  refine ⟨d, m, e1, fun l o => ?_, fun S hS => ?_, fun φ ⟨u, W, c, cw, v⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := hx l o
    have st : ∀ x, R (F x) → R (F (L s x)) := fun x o => (funext fun y => (f3 s ss x y).limUnder_eq : lg s (F x) = _) ▸ (hR _ o).2.1
    let Z : Submodule ℂ_[p] (End ℂ_[p] _) := ⨅ (x) (_ : R (F x)), (LinearMap.applyₗ x).ker
    have z : ∀ B, B ∈ Z ↔ ∀ x, R (F x) → B x = 0 := fun B => by simp only [Z, Submodule.mem_iInf]; rfl
    have a0 := map_twistedBracket_pow_linearCombination f3 ss (fun k m => sm k (d1 k m)) κ 0
    have := (z _).1 (aeval_apply_smul_mem_of_le_comap (m := twistedBracket (L s) κ (Finsupp.linearCombination _ L d₀)) ((z _).2 fun x o => f1 (by
      have := map_twistedBracket_pow_linearCombination f3 ss (fun k m => sm k (d1 k m)) κ 1 x
      rw [pow_one] at this
      rw [this, map_zero]
      simpa [ad, br, twistedBracket_single_one, sub_add_eq_add_sub, sub_eq_zero] using (hR _ o).2.2)) h.divX (twistedBracket (L s) κ) fun B m => (z _).2 fun x o => by
        show L s (B x) - B (L s x) + κ • B x = 0
        simp [(z B).1 m x o, (z B).1 m _ (st x o)]) x o
    refine (map_twistedBracket_pow_linearCombination f3 ss s1 κ 0 x).symm.trans (.trans ?_ (a0 x))
    rw [pow_zero, End.one_apply, End.one_apply, e2, ← h.divX_mul_X_add, map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply, End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply, this]
    simp [h0]
  · obtain ⟨W, c, cw, l, hW⟩ : ∃ W c, IsOpenCharacteristicSubgroup W ∧ W ≤ U ∧ ∀ f ∈ S, lgP W c f := by
      induction S using Finset.induction_on with
      | empty => exact ⟨U, 0, cu, le_rfl, by simp⟩
      | insert f S _ ih =>
        obtain ⟨⟨u, M, m, k, v⟩, w⟩ := (Finset.forall_mem_insert _ _ _).1 hS
        obtain ⟨N, c, h, l, i⟩ := ih w
        exact ⟨N ⊓ M, c + m, ⟨h.1.inter k.1, fun f c u m => ⟨h.2 f c u m.1, k.2 f c u m.2⟩⟩, inf_le_left.trans l,
          (Finset.forall_mem_insert _ _ _).2 ⟨logarithmCondition_mono ⟨u, v⟩ inf_le_right (by omega), fun f o => logarithmCondition_mono (i f o) inf_le_left (by omega)⟩⟩
    obtain ⟨_, F', L', g1, g2, g3, g4, -⟩ := pk W cw (c + 2)
    obtain ⟨b, b1, b2⟩ := (sp L' _ _).1 ((g4 _ (End.pow_apply_mem_of_forall_mem (m + 1) (le_comap_twistedBracket (fun B m => (g4 B m).1) κ) _ ((sp L' _ _).2 ⟨d, e1, rfl⟩))).2 U 3 fun x o => g1 (by
      obtain ⟨y, e⟩ := (f2 _).1 o
      rw [map_twistedBracket_pow_linearCombination g3 ss s1, ← e, ← map_twistedBracket_pow_linearCombination f3 ss s1, e3, LinearMap.zero_apply, map_zero, map_zero]))
    refine ⟨b, fun k m => ?_, fun φ o => ?_⟩
    · obtain ⟨a, t⟩ := b1 k m
      replace t : ∀ f, lgP U 3 f → f ∘ k = f := fun f o => by
        obtain ⟨x, rfl⟩ := (g2 f).1 (logarithmCondition_mono o l (by omega))
        exact t x o
      exact ⟨⟨a, Subgroup.subset_closure ⟨fun y => ⟨fun o => by simpa using cu.2 _ (sm _ (inv_mem a)).1 _ o, cu.2 _ (sm _ a).1 y⟩, fun f o => t f (logarithmCondition_mono (matrixLog_ho o) le_rfl (by omega))⟩⟩,
        Subgroup.subset_closure fun φ u v y _ => congrFun (t φ ⟨u, v⟩) y⟩
    obtain ⟨x, rfl⟩ := (g2 φ).1 (logarithmCondition_mono (hW φ o) le_rfl (by omega))
    rw [← map_twistedBracket_pow_linearCombination g3 ss s1, ← b2]
    exact map_twistedBracket_pow_linearCombination g3 ss (fun k m => sm k (b1 k m).1) κ 0 x
  obtain ⟨_, F', L', g1, g2, g3, g4, n, g5⟩ := pk W cw c
  obtain ⟨x, rfl⟩ := (g2 φ).1 (logarithmCondition_mono ⟨u, v⟩ le_rfl (by omega))
  have : ∀ l : List ℕ, ∃ B ∈ Submodule.span ℂ_[p] (L' '' ι.range) ^ l.length, l.foldr (ad (.single s 1) d 0 κ) (F' x) = F' (B x) := fun l => by
    induction l with
    | nil => exact ⟨1, Submodule.one_le.1 (pow_zero _).ge, rfl⟩
    | cons j l i =>
      obtain ⟨B, a, b⟩ := i
      refine ⟨_ * B, ?_, by rw [List.foldr_cons, b, ← map_twistedBracket_pow_linearCombination g3 ss s1]; rfl⟩
      rw [List.length_cons, pow_succ']
      exact Submodule.mul_mem_mul (End.pow_apply_mem_of_forall_mem j (le_comap_twistedBracket (fun B m => (g4 B m).1) κ) _ ((sp L' _ _).2 ⟨d, e1, rfl⟩)) a
  refine ⟨n, fun l e => ?_⟩
  obtain ⟨B, a, b⟩ := this l
  rw [e, g5] at a
  rw [b, show B = 0 from a, LinearMap.zero_apply, map_zero]
theorem exists_bracket_log_eq_log_combination (c : IsOpenCharacteristicSubgroup U) {k} (m : k ∈ G) : ∃ d : _ →₀ ℂ_[p], (∀ k ∈ d.support, k ∈ G) ∧ ∀ l, IsZeroExtendedHom U l → br (lg s) (lg k) l = lw d l := by
  obtain ⟨i0, E, _, _, _, _, ι, ct, rfl⟩ := cp
  obtain ⟨_, F, L, -, f2, f3, f4, -⟩ := exists_logarithms_on_level_span_nilpotent (fun N o _ => Y.pro ⟨N, o⟩) Y.sf ct (fun e => sm _ ⟨e, rfl⟩) ss nm c 2 (exists_pow_unipotent_on_lgP i0 sm vu c 1)
  obtain ⟨d, a, b⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 (f4 _ (Submodule.subset_span ⟨k, m, rfl⟩)).1
  refine ⟨d, a, fun l o => ?_⟩
  obtain ⟨x, rfl⟩ := (f2 l).1 (matrixLog_ho o)
  have t : ∀ k, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → ∀ x, lg k (F x) = F (L k x) := fun k h x => funext fun y => (f3 k h x y).limUnder_eq
  refine .trans ?_ (map_twistedBracket_pow_linearCombination f3 ss (fun k m => sm k (a m)) 0 0 x)
  simp [br, b, t s ss, t k (sm k m)]
end ProPGrothendieck.SO.A.U
