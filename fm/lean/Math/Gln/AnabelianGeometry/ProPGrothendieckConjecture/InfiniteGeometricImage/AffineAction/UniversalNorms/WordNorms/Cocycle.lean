import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.WordNorms.LogarithmApproximation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.UniversalNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.FreeQuotient

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.SO.C AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SurfaceGroupFreeCover
open ProPGrothendieck.SO.U (isLevelTrivialFormCocycle isNormFromAllLevels)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
def l1W (L : List (MulAut Y.Q)) (l : Y.Q → ℂ_[p]) : Y.Q → ℂ_[p] := L.foldr (fun u g => (pb u - 1) g) l
def l1d (L : List (MulAut Y.Q)) (y : Y.Q) : Y.Q := L.foldr (fun u a => u a * a⁻¹) y
theorem differenceWord_mem_logWordSpan_length {D : Subgroup (MulAut Y.Q)} {V : Subgroup Y.Q} (sm : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (o : IsOpen (V : Set Y.Q)) {k : ℕ} (mx : Mx D k) {L : List (MulAut Y.Q)} (g : ∀ u ∈ L, ∃ t ∈ D, ∃ a, l1U V u t a)
    {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom V l) : l1W L l ∈ logWordSpan D V L.length := by
  induction L with
  | nil => exact Submodule.subset_span ⟨[], l, le_rfl, h, rfl⟩
  | cons u L i =>
    obtain ⟨t, ht, a, U⟩ := g u List.mem_cons_self
    exact pullback_sub_one_mem_logWordSpan_succ sm o mx ht U (i fun v m => g v (List.mem_cons_of_mem _ m))
section
variable {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} (hI : U.IsIntersectionPairingFamily I) {W : Subgroup Y.Q}
include hI
theorem pairing_mul_left (o : IsOpen (W : Set Y.Q)) {a b} (ha : a ∈ W) (hb : b ∈ W) (z) : I W (a * b) z = I W a z + I W b z := by
  by_cases w : z ∈ W
  · rw [(hI _ o).2.1, (U.u_ho hI o w).2.2 _ ha _ hb, (hI _ o).2.1 a, (hI _ o).2.1 b, neg_add]
  · rw [(U.u_ho hI o (mul_mem ha hb)).2.1 z w, (U.u_ho hI o ha).2.1 z w, (U.u_ho hI o hb).2.1 z w, add_zero]
theorem pairing_apply_mul_inv {u : MulAut Y.Q} (hm : HasMultiplier₂ u 1) (ke : IsOpenInvariant u W) {a} (ha : a ∈ W) (z) : I W (u a * a⁻¹) z = I W a (u⁻¹ z) - I W a z := by
  have e1 := pairing_mul_left hI ke.1 (mul_mem ((ke.2 a).2 ha) (inv_mem ha)) ha z
  have e2 := (hI _ ke.1).2.2.1 u 1 hm ke a (u⁻¹ z)
  rw [inv_mul_cancel_right] at e1
  rw [MulAut.apply_inv_self, Units.val_one, one_mul] at e2
  linear_combination e2 - e1
theorem pairing_iteratedDifference_eq_differenceWord {L : List (MulAut Y.Q)} (g : ∀ u ∈ L, HasMultiplier₂ u 1 ∧ IsOpenInvariant u W) {a} (ha : a ∈ W) : l1d L a ∈ W ∧ zC p ∘ I W (l1d L a) = l1W (L.map (·⁻¹)) (zC p ∘ I W a) := by
  induction L with
  | nil => exact ⟨ha, rfl⟩
  | cons u L i =>
    obtain ⟨i1, i2⟩ := i fun v m => g v (List.mem_cons_of_mem _ m)
    obtain ⟨hm, ke⟩ := g u List.mem_cons_self
    refine ⟨mul_mem ((ke.2 _).2 i1) (inv_mem i1), funext fun z => ?_⟩
    show zC p (I W (u (l1d L a) * (l1d L a)⁻¹) z) = (pb u⁻¹ - 1) (l1W (L.map (·⁻¹)) (zC p ∘ I W a)) z
    rw [← i2, pairing_apply_mul_inv hI hm ke i1, map_sub]
    rfl
theorem pairing_iteratedDifference_mul {O H : Subgroup Y.Q} (oW : IsOpen (W : Set Y.Q)) (lH : H ≤ W) (hO : H ≤ O) (nH : H.Normal) (cj : ∀ y, IsOpenInvariant (conj y) W) {L : List (MulAut Y.Q)}
    (g : ∀ u ∈ L, HasMultiplier₂ u 1 ∧ IsOpenInvariant u W ∧ (∀ y, u y ∈ O ↔ y ∈ O) ∧ ∀ y ∈ O, u y * y⁻¹ ∈ H) (ne : L ≠ []) :
    (∀ y ∈ O, l1d L y ∈ H) ∧ ∀ y ∈ O, ∀ y' ∈ O, ∀ z, I W (l1d L (y * y')) z = I W (l1d L y) z + I W (l1d L y') (y⁻¹ * z * y) := by
  induction L with
  | nil => exact (ne rfl).elim
  | cons u L ih =>
    obtain ⟨hm, ke, kO, cH⟩ := g u List.mem_cons_self
    by_cases e : L = []
    · subst e
      refine ⟨fun y m => cH y m, fun y m y' m' z => ?_⟩
      show I W (u (y * y') * (y * y')⁻¹) z = I W (u y * y⁻¹) z + I W (u y' * y'⁻¹) (y⁻¹ * z * y)
      have e1 : u (y * y') * (y * y')⁻¹ = (u y * y⁻¹) * conj y (u y' * y'⁻¹) := by simp [mul_assoc]
      have e2 := (hI _ oW).2.2.1 _ _ (hasMultiplier_conj_one y) (cj y) (u y' * y'⁻¹) (y⁻¹ * z * y)
      rw [show conj y (y⁻¹ * z * y) = z by simp [mul_assoc], Units.val_one, one_mul] at e2
      rw [e1, pairing_mul_left hI oW (lH (cH y m)) (((cj y).2 _).2 (lH (cH y' m'))), e2]
    · obtain ⟨i1, i2⟩ := ih (fun v hv => g v (List.mem_cons_of_mem _ hv)) e
      refine ⟨fun y m => cH _ (hO (i1 y m)), fun y m y' m' z => ?_⟩
      show I W (u (l1d L (y * y')) * (l1d L (y * y'))⁻¹) z = I W (u (l1d L y) * (l1d L y)⁻¹) z + I W (u (l1d L y') * (l1d L y')⁻¹) (y⁻¹ * z * y)
      have m1 : u⁻¹ y ∈ O := (kO _).1 (by simpa using m)
      have h1 : (u⁻¹ y)⁻¹ * y ∈ H := by
        have := nH.conj_mem _ (cH _ m1) y⁻¹
        simpa [mul_assoc] using this
      have key : I W (l1d L y') (u⁻¹ (y⁻¹ * z * y)) = I W (l1d L y') (y⁻¹ * u⁻¹ z * y) := by
        rw [← congrFun (form_comp_conj (U.u_ho hI oW (lH (i1 y' m'))) (lH h1)) (y⁻¹ * u⁻¹ z * y)]
        simp [mul_assoc]
      rw [pairing_apply_mul_inv hI hm ke (lH (i1 _ (mul_mem m m'))), pairing_apply_mul_inv hI hm ke (lH (i1 y m)), pairing_apply_mul_inv hI hm ke (lH (i1 y' m')), i2 y m y' m', i2 y m y' m', key]
      ring
end
theorem universalNorm_pairing_of_cocycle {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} (hI : U.IsIntersectionPairingFamily I) {O H : Subgroup Y.Q} {V : ℕ → Subgroup Y.Q} (cr : IsOpenCharacteristicSubgroup O) (V0 : V 0 = O) (hH : ∀ y, y ∈ H ↔ ∀ i, y ∈ V i) (oV : ∀ i, IsOpen (V i : Set Y.Q))
    (a1 : ∀ i, V (i + 1) ≤ V i) (cj : ∀ i y, IsOpenInvariant (conj y) (V i)) (st : H.subgroupOf O = ⊤ ∨ ∀ i, (V (i + 1)).subgroupOf O ≠ (V i).subgroupOf O)
    (dg : ∀ β : ℕ → O → ℤ_[p], Fam (H.subgroupOf O) (fun i => (V i).subgroupOf O) β → Fix (H.subgroupOf O) (fun i => (V i).subgroupOf O) β → ∀ i, Ext (H.subgroupOf O) ((V i).subgroupOf O) (β i))
    {δ : Y.Q → Y.Q} (d1 : ∀ y ∈ O, δ y ∈ H) (d2 : ∀ i, ∀ y ∈ O, ∀ y' ∈ O, ∀ z, I (V i) (δ (y * y')) z = I (V i) (δ y) z + I (V i) (δ y') (y⁻¹ * z * y))
    (d3 : ∀ i, ∀ v ∈ V i, ∀ r ∈ H, I (V i) (δ v) r = 0) {y : Y.Q} (m : y ∈ O) : C.IsUniversalNormForm H O (I O (δ y)) := by
  have an := antitone_nat_of_succ_le a1
  have lV i : V i ≤ O := (an i.zero_le).trans_eq V0
  have lH i : H ≤ V i := fun y m => (hH y).1 m i
  have nV i : (V i).Normal := ⟨fun z m y => ((cj i y).2 z).2 m⟩
  have nH : H.Normal := ⟨fun z m y => (hH _).2 fun i => (nV i).conj_mem z (lH i m) y⟩
  have T : IsCofinalOpenNormalTower (H.subgroupOf O) fun i => (V i).subgroupOf O := ⟨nH.subgroupOf O, IsClosed.preimage continuous_subtype_val (show IsClosed (H : Set Y.Q) from
    (Set.ext fun y => (hH y).trans Set.mem_iInter.symm : (H : Set Y.Q) = ⋂ i, V i) ▸ isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (oV i)), by simp [V0],
    fun i => ⟨(nV i).subgroupOf O, (oV i).preimage continuous_subtype_val, Subgroup.comap_mono (a1 i), Subgroup.comap_mono (lH i)⟩, fun B a b =>
      (CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => (V i : Set Y.Q)) an.directed_ge (fun i => Subgroup.isClosed_of_isOpen _ (oV i)) fun y w => (cr.1.isOpenMap_subtype_val _ a).mem_nhds
        ⟨⟨y, lV 0 (Set.mem_iInter.1 w 0)⟩, b ((hH y).2 (Set.mem_iInter.1 w)), rfl⟩).imp fun i c y w => by obtain ⟨z, m, e⟩ := c w; exact Subtype.ext e ▸ m⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen cr.1).isCompact
  have ho i (y : O) := U.u_ho hI (oV i) (lH i (d1 y y.2))
  have cf : isLevelTrivialFormCocycle (H.subgroupOf O) (fun i => (V i).subgroupOf O) fun i (y z : O) => I (V i) (δ y) z := by
    refine ⟨fun i y => ⟨((ho i y).1.comp continuous_subtype_val).continuousOn, fun a u b v => (ho i y).2.2 _ u _ v⟩, fun i y z r _ => ?_, fun i y v r m => d3 i y v r m, fun i j o y z v => ?_⟩
    · simpa using d2 i y y.2 z z.2 r
    · exact (((hI _ (oV i)).2.2.2.1 _ (an o) (oV j) _ (lH j (d1 y y.2))).2.2 _ fun w _ => inv_mul_mul_mem_of_normal (nV j) v w).trans (U.corestriction_comap O.subtype (fun a m => ⟨⟨a, lV i m⟩, rfl⟩) fun a _ c w => by
        simpa using congrFun (form_comp_conj (ho j y) (inv_mem w)) _).symm
  have hP : ProP p O := fun N o _ => by
    obtain ⟨j, w⟩ := Y.pro ⟨N.map O.subtype, cr.1.isOpenMap_subtype_val _ o⟩
    exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right
  have N : isNormFromAllLevels (H.subgroupOf O) (fun i => (V i).subgroupOf O) fun z : O => I (V 0) (δ y) z := by
    rcases st with e | st
    · exact fun k => ⟨0, ⟨continuousOn_const, by simp⟩, by simp, fun z _ => (cf.2.2.1 0 ⟨y, m⟩ (T.2.2.1 ▸ trivial) z (e ▸ trivial)).trans finsum_zero.symm⟩
    · obtain ⟨β, b1, b2⟩ := U.u2_lam T hP st cf
      exact U.isNormFromAllLevels_of_extends T cf b2 (dg β b1 fun i y => ⟨_, cf.1 i y⁻¹, fun r m => by have := b2 i y⁻¹ r m; rw [inv_inv] at this; exact this.symm⟩) ⟨y, m⟩
  have hl := U.u_ho hI cr.1 ((lH 0).trans (lV 0) (d1 y m))
  obtain ⟨f, e⟩ := exists_monoidHom_eq_form hl
  exact U.nm_of_universalNorm_subgroupOf cr.1 hl e (U.universalNorm_of_isNormFromAllLevels T N (c := 1) fun z => by rw [one_mul, ← e z, V0])
end ProPGrothendieck.SO.A
