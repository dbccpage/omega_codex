import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.WordNorms.Cocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.SO.C AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SurfaceGroupFreeCover
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem eqOnHomology_inv_sub_one_pow_zero {V : Subgroup Y.Q} {w : MulAut Y.Q} (c : Continuous w) (ke : IsOpenInvariant w V) {m : ℕ} (z : EqOnHomology V ((pb w - 1) ^ m) 0) : EqOnHomology V ((pb w⁻¹ - 1) ^ m) 0 := fun l h => by
  have a : pb w * pb w⁻¹ = (1 : Module.End ℂ_[p] (Y.Q → ℂ_[p])) := LinearMap.ext fun g => funext fun y => by simp [LinearMap.funLeft_apply]
  have b : pb w⁻¹ * pb w = (1 : Module.End ℂ_[p] (Y.Q → ℂ_[p])) := LinearMap.ext fun g => funext fun y => by simp [LinearMap.funLeft_apply]
  have e : pb w⁻¹ - 1 = -((pb w - 1) * pb w⁻¹) := by rw [sub_mul, a, one_mul, neg_sub]
  have cm : Commute (pb w - 1) (pb w⁻¹) := by rw [Commute, SemiconjBy, sub_mul, mul_sub, a, b, one_mul, mul_one]
  rw [e, neg_pow, cm.mul_pow, Module.End.mul_apply, Module.End.mul_apply, pb_pow₂]
  exact (congrArg ((-1 : Module.End ℂ_[p] (Y.Q → ℂ_[p])) ^ m) (z _ (isForm_comp_of_isOpenInvariant h (continuous_coe_pow (continuous_inv_mulAut_of_t2 c) m) (ke.inv.pow m)))).trans (by simp)
theorem exists_end_eq_differenceWord (L : List (MulAut Y.Q)) : ∃ A : Module.End ℂ_[p] (Y.Q → ℂ_[p]), ∀ l, l1W L l = A l := by
  induction L with
  | nil => exact ⟨1, fun _ => rfl⟩
  | cons u L i => exact i.elim fun A h => ⟨(pb u - 1) * A, fun l => show (pb u - 1) (l1W L l) = (pb u - 1) (A l) by rw [h l]⟩
theorem logWords_universalNorm_of_placeModelReduction (t1 : U.T1) : L1' := by
  intro p hp Y D hD vu k k0 mx X O td cr dg K
  have sm : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t := fun t h => (hD t h).1
  obtain ⟨I, hI⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist Y
  obtain ⟨a1, a2, a3⟩ := U.t0_of p Y X O td.1 cr.1
  choose! n n0 q mq t using fun s (ms : s ∈ D) => t1 p Y X O s td.1 cr.1 (hD s ms).2.1 (fun k' hk' => vu k' (Subgroup.zpowers_le.2 ms hk')) (td.2 s ms).1 (td.2 s ms).2
  unfold FixedFamiliesExtend at dg
  unfold UniversalNormSpan
  generalize hV : FrattiniTowerStep X O = V at a1 t dg
  have V0 : V 0 = O := hV ▸ rfl
  have hH : ∀ y, y ∈ FrattiniTowerIntersection X O ↔ ∀ i, y ∈ V i := fun y => hV ▸ Subgroup.mem_iInf
  have stb : ∀ i, V (i + 1) = V i → ∀ j, V (j + i) = V i := fun i e j => j.rec (congrArg V (zero_add i)) fun j w => by rw [Nat.succ_add, ← hV, U.t0_s, hV, w, ← hV, ← U.t0_s, hV, e]
  generalize FrattiniTowerIntersection X O = H at *
  have oV i := (a1 i).1
  have an := antitone_nat_of_succ_le fun i => (a1 i).2.2.1
  have lV i : V i ≤ O := (an i.zero_le).trans_eq V0
  have lH i : H ≤ V i := fun y m => (hH y).1 m i
  have nO := normal_of_Cr cr
  have cj i y : IsOpenInvariant (conj y) (V i) := ⟨oV i, fun z => by
    have := (a1 i).2.2.2 (conj y) (hasMultiplier_conj_one y).1 (td.1.2 _ ⟨y, rfl⟩) (Subgroup.Normal.map_conj_eq O y)
    exact (this ▸ Subgroup.mem_map_iff_mem (f := (conj y).toMonoidHom) (conj y).injective :)⟩
  have nV i : (V i).Normal := ⟨fun z m y => ((cj i y).2 z).2 m⟩
  have nH : H.Normal := ⟨fun z m y => (hH _).2 fun i => (nV i).conj_mem z (lH i m) y⟩
  obtain ⟨u, hu⟩ : ∃ u : MulAut Y.Q → MulAut Y.Q, ∀ s, u s = s ^ n s * conj (q s) := ⟨_, fun _ => rfl⟩
  replace t s ms := t s ms _ (hu s)
  have cH s ms y (m : y ∈ O) : u s y * y⁻¹ ∈ H := ((t s ms).1.2 y).2 m
  have ke s ms i : IsOpenInvariant (u s) (V i) := ⟨oV i, fun y => (em (y ∈ O)).elim (fun m => by rw [← inv_mul_cancel_right (u s y) y, (V i).mul_mem_cancel_left (lH i (cH s ms y m))])
    fun m => iff_of_false (fun w => m (((t s ms).1.2 y).1.1 (lV i w))) fun w => m (lV i w)⟩
  have hm s (ms : s ∈ D) : HasMultiplier₂ (u s) 1 := by simpa [← hu] using multiplier_Hm_mul (hasMultiplier_pow (hD s ms).2 (n s)) (hasMultiplier_conj_one (q s))
  have lf τ (mτ : τ ∈ D) i : l1U (V i) (u τ⁻¹)⁻¹ τ (n τ⁻¹) := by
    have ms := D.inv_mem mτ
    obtain ⟨_, m, z, -⟩ := (t _ ms).2 i
    refine twistedUnipotentPower_of_eq_pow_mul_conj (q := (τ ^ n τ⁻¹)⁻¹ (q τ⁻¹)⁻¹) (sm τ mτ) ?_ (ke _ ms i).inv (eqOnHomology_inv_sub_one_pow_zero (hm _ ms).1 (ke _ ms i) z)
    rw [hu]
    exact MulEquiv.ext fun y => by simp [mul_assoc]
  have gd : ∀ {L : List (MulAut Y.Q)}, (∀ x ∈ L, ∃ τ ∈ D, x = u τ⁻¹) → ∀ i, (∀ x ∈ L, HasMultiplier₂ x 1 ∧ IsOpenInvariant x (V i) ∧ (∀ y, x y ∈ O ↔ y ∈ O) ∧ ∀ y ∈ O, x y * y⁻¹ ∈ H) ∧ ∀ v ∈ L.map (·⁻¹), ∃ τ ∈ D, ∃ a, l1U (V i) v τ a := fun {L} g i =>
    ⟨fun x mx => by
      obtain ⟨τ, mτ, rfl⟩ := g x mx
      have ms := D.inv_mem mτ
      exact ⟨hm _ ms, ke _ ms i, fun y => ((t _ ms).1.2 y).1, cH _ ms⟩, fun v mv => by
      obtain ⟨x, mx, rfl⟩ := List.mem_map.1 mv
      obtain ⟨τ, mτ, rfl⟩ := g x mx
      exact ⟨τ, mτ, _, lf τ mτ i⟩⟩
  have cmp : ∀ w : List D, ∃ (L : List (MulAut Y.Q)) (c : ℂ_[p]), L.length = w.length ∧ (∀ x ∈ L, ∃ τ ∈ D, x = u τ⁻¹) ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → w.foldr (lg ·.1) l - c • l1W (L.map (·⁻¹)) l ∈ logWordSpan D O (w.length + 1) := by
    intro w
    induction w with
    | nil => exact ⟨[], 1, rfl, by simp, fun l _ => by simp [l1W]⟩
    | cons τ w ih =>
      obtain ⟨L, c, e, g, h⟩ := ih
      have a0 : (n τ.1⁻¹ : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (n0 _ (D.inv_mem τ.2))
      refine ⟨u τ.1⁻¹ :: L, c / n τ.1⁻¹, by simp [e], fun x mx => (List.mem_cons.1 mx).elim (fun o => ⟨τ.1, τ.2, o⟩) (g x), fun l hl => ?_⟩
      have gl : l1W (L.map (·⁻¹)) l ∈ logWordSpan D O w.length := by
        have := differenceWord_mem_logWordSpan_length sm cr.1 mx (V0 ▸ (gd g 0).2) hl
        rwa [List.length_map, e] at this
      have q1 := log_mem_logWordSpan_succ sm cr.1 τ.2 (h l hl)
      have q2 := smul_log_sub_mem_logWordSpan_add_two sm cr.1 mx τ.2 (V0 ▸ lf τ.1 τ.2 0) gl
      rw [log_sub_smul sm cr.1 τ.2 (form_logWord sm cr.1 w hl) (form_of_mem_logWordSpan sm cr.1 gl)] at q1
      have := add_mem q1 (Submodule.smul_mem _ (c / n τ.1⁻¹) q2)
      have key : (τ :: w).foldr (lg ·.1) l - (c / n τ.1⁻¹) • l1W ((u τ.1⁻¹ :: L).map (·⁻¹)) l = (lg τ.1 (w.foldr (lg ·.1) l) - c • lg τ.1 (l1W (L.map (·⁻¹)) l)) +
          (c / n τ.1⁻¹) • ((n τ.1⁻¹ : ℂ_[p]) • lg τ.1 (l1W (L.map (·⁻¹)) l) - (pb (u τ.1⁻¹)⁻¹ - 1) (l1W (L.map (·⁻¹)) l)) := by
        show lg τ.1 (w.foldr (lg ·.1) l) - (c / n τ.1⁻¹) • (pb (u τ.1⁻¹)⁻¹ - 1) (l1W (L.map (·⁻¹)) l) = _
        rw [smul_sub, smul_smul, div_mul_cancel₀ _ a0]
        abel
      rw [key]
      exact this
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, l, wl, hl, rfl⟩
  obtain ⟨L, c, e, g, h⟩ := cmp w
  have h' := h l hl
  rw [wl, logWordSpan_eq_bot_of_lt sm cr.1 mx k.lt_succ_self, Submodule.mem_bot, sub_eq_zero] at h'
  rw [SetLike.mem_coe, h']
  refine Submodule.smul_mem _ c ?_
  have ne : L ≠ [] := fun o => k0 (by rw [← wl, ← e, o]; rfl)
  have st : H.subgroupOf O = ⊤ ∨ ∀ i, (V (i + 1)).subgroupOf O ≠ (V i).subgroupOf O := or_iff_not_imp_right.2 fun o => by
    obtain ⟨i, e⟩ := not_forall.1 o
    replace e : V (i + 1) = V i := (a1 i).2.2.1.antisymm fun y m => (not_not.1 e).ge (show (⟨y, lV i m⟩ : O) ∈ (V i).subgroupOf O from m)
    have := (V i).quotient_finite_of_isOpen (oV i)
    have := nV i
    exact eq_top_iff.2 fun y _ => a3 y y.2 _ (V i).index_ne_zero_of_finite ((hH _).2 fun j => an (Nat.le_add_right j i) ((stb i e j).ge ((V i).pow_index_mem _)))
  have c2 i := pairing_iteratedDifference_mul hI (oV i) (lH i) ((lH 0).trans (lV 0)) nH (cj i) (gd g i).1 ne
  have d3 : ∀ i, ∀ v ∈ V i, ∀ r ∈ H, I (V i) (l1d L v) r = 0 := fun i v mv r mr => zC_injective (by
    have f2 := (pairing_iteratedDifference_eq_differenceWord hI (fun x mx => ⟨((gd g i).1 x mx).1, ((gd g i).1 x mx).2.1⟩) mv).2
    have xw := differenceWord_mem_logWordSpan_length sm (oV i) mx (gd g i).2 (isForm_padicComplex_comp (U.u_ho hI (oV i) mv))
    rw [List.length_map, e, wl, ← f2] at xw
    simpa using K (V i) (oV i) _ (logWordSpan_le_longestWordImages sm (oV i) mx xw) r (a2 _ (oV i) (lH i) mr))
  have nm : ∀ y ∈ O, C.IsUniversalNormForm H O (I O (l1d L y)) := fun y m => universalNorm_pairing_of_cocycle hI cr V0 hH oV (fun i => (a1 i).2.2.1) cj st dg (c2 0).1 (fun i => (c2 i).2) d3 m
  obtain ⟨A, hA⟩ := exists_end_eq_differenceWord (L.map (·⁻¹))
  obtain ⟨g', x, Lb, sf, B⟩ := exists_surface_generators_dual_basis Y cr.1
  have dl : l = ∑ i, l (x i) • (zC p ∘ Lb i) := funext fun y => by
    rw [B.2 l hl y, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [hA, dl, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul, ← hA]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨y, my, ey⟩ := ((hI O cr.1).1 _).1 (B.1 i).1
  have f2 := pairing_iteratedDifference_eq_differenceWord hI (W := O) (fun x mx => ⟨((gd g 0).1 x mx).1, V0 ▸ ((gd g 0).1 x mx).2.1⟩) my
  rw [← ey, ← f2.2]
  exact Submodule.subset_span ⟨_, U.u_ho hI cr.1 f2.1, nm y my, rfl⟩
end ProPGrothendieck.SO.A
