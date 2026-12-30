import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.NormalisedPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.TowerClasses.ClassesAtPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.ConjugatePoints


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A)

def tt_n_atEveryPrime (a : Φ.J 0) (l : ℕ) (x : Φ.I l) (t : ℕ) (j : Φ.J l) : Φ.C l := Φ.Y l x t j a / Φ.Y l x t (Φ.ι0 l a) a

abbrev tt_g_atEveryPrime (a : Φ.J 0) (l : ℕ) (x : Φ.I l) : Prop := Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a a ≠ 0

theorem tt_ne_atEveryPrime {a : Φ.J 0} {l : ℕ} {x : Φ.I l} (h : tt_g_atEveryPrime Φ a l x) : ∀ᶠ t in NonprincipalUltrafilter, Φ.Y l x t (Φ.ι0 l a) a ≠ 0 :=
  (cl_lim_atEveryPrime Φ l x a a).eventually_ne ((map_ne_zero _).2 h)

theorem tt_rank_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) (x : Φ.I l) : ∀ᶠ t in NonprincipalUltrafilter, ∃ (r : Φ.C l) (F G : Φ.J l → Φ.C l),
    (∀ j b, Φ.Y l x t j b = r * F j * G (Φ.ι0 l b)) ∧
    (∀ j k, (Φ.zt t l).E (Φ.rep l x t) j k = r * G j * G k) ∧ (Φ.zt t l).eta (Φ.rep l x t) ≠ 0 := by
  filter_upwards [cl_repCl_atEveryPrime Φ l] with t ht
  obtain ⟨r, yv, -, he⟩ := (hI.r1 X _ (Φ.zt t l) (Φ.full l) (Φ.lev t l) _ (ht x)).1
  refine ⟨r, fun j => (Φ.z l).G.frm ((Φ.z l).c j) yv, fun k => (Φ.zt t l).G.frm ((Φ.zt t l).c k) yv,
    fun j b => ?_, fun j k => ?_, Φ.lev t l _ (ht x)⟩
  · simp only [FamAtEveryPrime.Y, FamAtEveryPrime.et, he]
    exact cl_frm_smul _ _ _ _ _
  · simp only [PtAtEveryPrime.E, he]
    exact cl_frm_smul _ _ _ _ _

theorem tt_Y_atEveryPrime (hI : InAtEveryPrime p) {a : Φ.J 0} {l : ℕ} {x : Φ.I l} (h : tt_g_atEveryPrime Φ a l x) :
    ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, Φ.Y l x t j b = Φ.Y l x t (Φ.ι0 l a) b * tt_n_atEveryPrime Φ a l x t j := by
  filter_upwards [tt_ne_atEveryPrime Φ h, tt_rank_atEveryPrime Φ hI l x] with t h1 ⟨r, F, G, h2, _⟩ j b
  rw [tt_n_atEveryPrime, mul_div_assoc', eq_div_iff h1]
  simp only [h2]
  ring

theorem tt_of_Y_atEveryPrime {a : Φ.J 0} {l : ℕ} {x : Φ.I l} (h : tt_g_atEveryPrime Φ a l x) {j : Φ.J l} {c : Φ.C 0} :
    Tendsto (fun t => Φ.Y l x t j a) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a a * c))) ↔
      Tendsto (fun t => tt_n_atEveryPrime Φ a l x t j) NonprincipalUltrafilter (𝓝 (Φ.φ0 l c)) := by
  have hne : Φ.φ0 l (Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a a) ≠ 0 := (map_ne_zero _).2 h
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have := h1.div (cl_lim_atEveryPrime Φ l x a a) hne
    rwa [map_mul, mul_div_cancel_left₀ _ hne] at this
  · rw [map_mul]
    refine ((cl_lim_atEveryPrime Φ l x a a).mul h1).congr' ((tt_ne_atEveryPrime Φ h).mono fun t ht => ?_)
    simp only [tt_n_atEveryPrime]
    rw [mul_div_cancel₀ _ ht]

theorem tt_at_atEveryPrime (hI : InAtEveryPrime p) {a : Φ.J 0} {l : ℕ} {x : Φ.I l} (h : tt_g_atEveryPrime Φ a l x) {y : Φ.J l → Φ.C 0}
    (hy : y (Φ.ι0 l a) = 1) : Φ.CrossedPointTendsTo l x y ↔ ∀ j, Tendsto (fun t => tt_n_atEveryPrime Φ a l x t j) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (y j))) := by
  refine ⟨fun h1 j => (tt_of_Y_atEveryPrime Φ h).1 (cl_atlim_atEveryPrime Φ l x a y h1 hy j a), fun h1 b j j' => ?_⟩
  have := (cl_lim_atEveryPrime Φ l x a b).mul (((h1 j).mul_const (Φ.φ0 l (y j'))).sub ((h1 j').mul_const (Φ.φ0 l (y j))))
  rw [mul_comm (Φ.φ0 l (y j)), sub_self, mul_zero] at this
  refine this.congr' ((tt_Y_atEveryPrime Φ hI h).mono fun t ht => ?_)
  simp only [ht j b, ht j' b]
  ring

theorem tt_par_atEveryPrime (hI : InAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {a : Φ.J 0} {l : ℕ} {x : Φ.I (l + 1)} (h : tt_g_atEveryPrime Φ a (l + 1) x)
    {y : Φ.J l → Φ.C 0} (hy : y (Φ.ι0 l a) = 1) : Φ.CrossedPointTendsTo l (Φ.par l x) y ↔
      ∀ j, Tendsto (fun t => tt_n_atEveryPrime Φ a (l + 1) x t ((Φ.s l).ι j)) NonprincipalUltrafilter (𝓝 (Φ.φ0 (l + 1) (y j))) := by
  have hg : tt_g_atEveryPrime Φ a l (Φ.par l x) := h
  rw [tt_at_atEveryPrime Φ hI hg hy]
  refine forall_congr' fun j => ?_
  rw [← tt_of_Y_atEveryPrime Φ hg, ← tt_of_Y_atEveryPrime Φ h]
  have h1 := ((hB0 X A Φ).2.2.1 l x).1 j a
  have iso : Isometry (Φ.s l).φ := AddMonoidHomClass.isometry_of_norm _ (Φ.s l).φ_norm
  rw [iso.tendsto_nhds_iff]
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have := h1.add h2
    simp only [Function.comp_apply, sub_add_cancel, zero_add] at this
    exact this
  · have := h2.sub h1
    simp only [sub_sub_cancel, sub_zero] at this
    exact this

open Classical in
theorem tt_inv_atEveryPrime (hI : InAtEveryPrime p) (a : Φ.J 0) (l : ℕ) (P : Φ.I l → Prop) (h1 : ∀ x, P x → tt_g_atEveryPrime Φ a l x ∧ ¬ Φ.IsCrossedEventuallyVisible l x a)
    (h2 : ∀ x x', P x → tt_g_atEveryPrime Φ a l x' → (∀ᶠ t in NonprincipalUltrafilter, tt_n_atEveryPrime Φ a l x' t = tt_n_atEveryPrime Φ a l x t) → P x') (b : Φ.J 0) :
    ∑ x ∈ Finset.univ.filter P, (Φ.m l x : Φ.C 0) * Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a b = 0 := by
  have hp : ∀ t j, (p : Φ.C l) ^ Φ.e t l j ≠ 0 := fun t j =>
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hla : ∀ t x x', (Φ.zt t l).BlockHasPointAt (Φ.rep l x' t) (fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)) →
      ∀ b, ∃ la : Φ.C l, ∀ j, Φ.Y l x' t j b = la * Φ.Y l x t j a := fun t x x' h b => by
    obtain ⟨la, h⟩ : ∃ la : Φ.C l, ∀ j, (p : Φ.C l) ^ Φ.e t l j * Φ.Y l x' t j b =
        la * ((p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j a) :=
      let ⟨la, h⟩ := h.2 (Φ.ι0 l b)
      ⟨la, fun j => (classMatrix_rep_eq_pow_mul_atEveryPrime Φ l x' t j b).symm.trans ((h j).trans (congrArg (la * ·) (classMatrix_rep_eq_pow_mul_atEveryPrime Φ l x t j a)))⟩
    exact ⟨la, fun j => mul_left_cancel₀ (hp t j) ((h j).trans (mul_left_comm _ _ _))⟩
  have hnn : ∀ t x x', (Φ.zt t l).BlockHasPointAt (Φ.rep l x' t) (fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)) →
      Φ.Y l x' t (Φ.ι0 l a) a ≠ 0 → tt_n_atEveryPrime Φ a l x' t = tt_n_atEveryPrime Φ a l x t := fun t x x' h h0 => by
    obtain ⟨la, h⟩ := hla t x x' h a
    funext j
    rw [h] at h0
    simp only [tt_n_atEveryPrime, h]
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul h0)
  have key : ∀ x x', ∀ᶠ t in NonprincipalUltrafilter, P x →
      ((Φ.zt t l).BlockHasPointAt (Φ.rep l x' t) (fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)) ↔
        P x' ∧ tt_n_atEveryPrime Φ a l x' t = tt_n_atEveryPrime Φ a l x t) := fun x x' => by
    by_cases hx : P x
    swap
    · exact Eventually.of_forall fun _ h => absurd h hx
    have back : ∀ᶠ t in NonprincipalUltrafilter, P x' ∧ tt_n_atEveryPrime Φ a l x' t = tt_n_atEveryPrime Φ a l x t →
        (Φ.zt t l).BlockHasPointAt (Φ.rep l x' t) (fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)) := by
      by_cases hx' : P x'
      swap
      · exact Eventually.of_forall fun _ h => absurd h.1 hx'
      filter_upwards [tt_ne_atEveryPrime Φ (h1 x hx).1, tt_ne_atEveryPrime Φ (h1 x' hx').1, tt_rank_atEveryPrime Φ hI l x'] with t a1 a2
        ⟨r, F, G, a3, a4, a5⟩ a6
      have g0 : G (Φ.ι0 l a) ≠ 0 := right_ne_zero_of_mul (a3 _ a ▸ a2)
      refine ⟨a5, fun k => ⟨G k / G (Φ.ι0 l a) * (Φ.Y l x' t (Φ.ι0 l a) a / Φ.Y l x t (Φ.ι0 l a) a), fun j => ?_⟩⟩
      have e1 := congrFun a6.2 j
      simp only [tt_n_atEveryPrime] at e1
      rw [div_eq_div_iff a2 a1] at e1
      have e2 : r * G j * G (Φ.ι0 l a) = (p : Φ.C l) ^ Φ.e t l j * Φ.Y l x' t j a :=
        (a4 j (Φ.ι0 l a)).symm.trans (classMatrix_rep_eq_pow_mul_atEveryPrime Φ l x' t j a)
      refine (a4 j k).trans (Eq.trans (?_ : r * G j * G k = G k / G (Φ.ι0 l a) *
        (Φ.Y l x' t (Φ.ι0 l a) a / Φ.Y l x t (Φ.ι0 l a) a) * ((p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j a))
        (congrArg (fun w : Φ.C l => G k / G (Φ.ι0 l a) *
          (Φ.Y l x' t (Φ.ι0 l a) a / Φ.Y l x t (Φ.ι0 l a) a) * w) (classMatrix_rep_eq_pow_mul_atEveryPrime Φ l x t j a).symm))
      field_simp
      linear_combination G k * Φ.Y l x t (Φ.ι0 l a) a * e2 + G k * (p : Φ.C l) ^ Φ.e t l j * e1
    rcases (hyperfilter ℕ).em fun t => (Φ.zt t l).BlockHasPointAt (Φ.rep l x' t)
      (fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)) with h | h
    · have hg : tt_g_atEveryPrime Φ a l x' := fun h0 => by
        obtain ⟨r, F, hr, hF, hE⟩ := cl_E_R1_atEveryPrime Φ hI (Φ.ancestorZero l x')
        obtain ⟨c, hc⟩ := Function.ne_iff.1 hF
        have fa : F a = 0 := by simpa [hE, hr] using h0
        have l1 := (cl_lim_atEveryPrime Φ l x' c c).mul (cl_lim_atEveryPrime Φ l x a a)
        have l2 := (cl_lim_atEveryPrime Φ l x' a c).mul (cl_lim_atEveryPrime Φ l x c a)
        have := tendsto_nhds_unique l1 (l2.congr' (h.mono fun t ht => by
          obtain ⟨la, e⟩ := hla t x x' ht c
          simp only [e]
          ring))
        rw [hE a c, fa, mul_zero, zero_mul, map_zero, zero_mul, ← map_mul, map_eq_zero, hE] at this
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr hc) hc) (h1 x hx).1 this
      have hn := (h.and (tt_ne_atEveryPrime Φ hg)).mono fun t ht => hnn t x x' ht.1 ht.2
      filter_upwards [h, hn] with t a1 a2 _ using iff_of_true a1 ⟨h2 x x' hx hg hn, a2⟩
    · filter_upwards [h, back] with t a1 a2 _ using iff_of_false a1 fun h => a1 (a2 h)
  have hz : ∀ x, ∀ᶠ t in NonprincipalUltrafilter, P x → (fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)) ≠ 0 ∧
      ¬ (Φ.zt t l).IsVisiblePoint₂ fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a) := fun x => by
    by_cases hx : P x
    · filter_upwards [tt_ne_atEveryPrime Φ (h1 x hx).1, Ultrafilter.eventually_not.2 (h1 x hx).2] with t a1 a2 _
      exact ⟨fun h => mul_ne_zero (hp t _) a1 ((classMatrix_rep_eq_pow_mul_atEveryPrime Φ l x t _ a).symm.trans (congrFun h _)), a2⟩
    · exact Eventually.of_forall fun _ h => absurd h hx
  have hs : ∀ᶠ t in NonprincipalUltrafilter, ∑ x ∈ Finset.univ.filter P, (Φ.m l x : Φ.C l) * Φ.Y l x t (Φ.ι0 l a) b = 0 := by
    filter_upwards [eventually_all.2 fun x => eventually_all.2 (key x), eventually_all.2 hz, Φ.reps l, eventually_multiplicity_rep_eq₃_atEveryPrime Φ l]
      with t a1 a2 a3 a4
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => tt_n_atEveryPrime Φ a l x t) fun x hx => Finset.mem_image_of_mem _ hx]
    refine Finset.sum_eq_zero fun v hv => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    have hx : P x := (Finset.mem_filter.1 hx).2
    have e0 : (Φ.zt t l).etaAt (Finset.univ.image fun x => Φ.rep l x t) _ = 0 :=
      not_not.1 fun h => (a2 x hx).2 ⟨(a2 x hx).1, _, a3.2, h⟩
    have e1 : ∀ i, ∑ x' ∈ (Finset.univ.filter P).filter (fun x' => tt_n_atEveryPrime Φ a l x' t = tt_n_atEveryPrime Φ a l x t),
        (Φ.m l x' : Φ.C l) * Φ.et l x' t i b = 0 := fun i => by
      refine Eq.trans ?_ (congrFun (congrFun e0 i) (Φ.ι0 l b))
      rw [PtAtEveryPrime.etaAt, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
      refine Eq.trans ?_ (Finset.sum_image fun _ _ _ _ h => a3.1 h).symm
      exact Finset.sum_congr rfl fun x' _ => if_congr (a1 x x' hx).symm (by rw [← a4]; rfl) rfl
    simp only [FamAtEveryPrime.Y, GF.frm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_left_comm _ ((Φ.z l).G.io _), ← Finset.mul_sum, e1, mul_zero]
  have lim := tendsto_finsetSum (Finset.univ.filter P) fun x _ => (cl_lim_atEveryPrime Φ l x a b).const_mul (Φ.m l x : Φ.C l)
  have := tendsto_nhds_unique lim (tendsto_const_nhds.congr' (hs.mono fun t ht => ht.symm))
  apply (Φ.φ0 l).injective
  simpa only [map_sum, map_mul, map_natCast, map_zero] using this

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tt

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A)

open Classical in
theorem tt_sum_par_atEveryPrime (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (l : ℕ) : ∃ Q : ℕ, Q ≠ 0 ∧ ∀ x : Φ.I l,
    ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x), Φ.m (l + 1) x' = Q * Φ.m l x := by
  haveI : NeZero (p ^ Φ.k l) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨Fintype.card (Fin (Φ.M l).h → ZMod (p ^ Φ.k l)), Fintype.card_ne_zero, fun x => ?_⟩
  rw [← Finset.sum_fiberwise (g := fun x' i => PadicInt.toZModPow (Φ.k l) (Φ.clu l x' i)), ← smul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← ((hB0 X A Φ).1 l x).2.2.2.2.2 fun i => ((r i).val : ℤ_[p]), Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun x' _ => and_congr_right fun _ => ?_) fun _ _ => rfl
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
    ZMod.natCast_zmod_val, sub_eq_zero]

def tt_T_atEveryPrime (a : Φ.J 0) (y0 : Φ.J 0 → Φ.C 0) : ∀ l, Set (Φ.J l → Φ.C 0)
  | 0 => {y0}
  | l + 1 => {y | y ∈ Φ.CrossedVisiblePointLimits a (l + 1) ∧ (fun j => y ((Φ.s l).ι j)) ∈ tt_T_atEveryPrime a y0 l}

theorem pointsOver_subset_limitPoints_atEveryPrime {a : Φ.J 0} {y0 : Φ.J 0 → Φ.C 0} (h0 : y0 ∈ Φ.CrossedVisiblePointLimits a 0) : ∀ l, tt_T_atEveryPrime Φ a y0 l ⊆ Φ.CrossedVisiblePointLimits a l
  | 0 => fun _ h => h ▸ h0
  | _ + 1 => fun _ h => h.1

theorem tt_T_zero_atEveryPrime {a : Φ.J 0} {y0 : Φ.J 0 → Φ.C 0} : ∀ l, ∀ y ∈ tt_T_atEveryPrime Φ a y0 l, (fun j => y (Φ.ι0 l j)) = y0
  | 0 => fun _ h => h
  | l + 1 => fun _ h => tt_T_zero_atEveryPrime l _ h.2

open Classical in
theorem tt_sum_atEveryPrime (hI : InAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hG : G0AtEveryPrime X) {a : Φ.J 0} {y0 : Φ.J 0 → Φ.C 0}
    (h0 : y0 ∈ Φ.CrossedVisiblePointLimits a 0) (l : ℕ) : ∃ N : ℕ, N ≠ 0 ∧ ∀ b,
      ∑ x ∈ Finset.univ.filter (fun x => ∃ y ∈ tt_T_atEveryPrime Φ a y0 l, Φ.CrossedPointTendsTo l x y), (Φ.m l x : Φ.C 0) * Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a b =
      N * ∑ x ∈ Finset.univ.filter (fun x => Φ.CrossedPointTendsTo 0 x y0), (Φ.m 0 x : Φ.C 0) * Φ.CrossedLevelZeroEtaCoordinate x a b := by
  induction l with
  | zero => exact ⟨1, one_ne_zero, fun b => by simp [tt_T_atEveryPrime, FamAtEveryPrime.ancestorZero]⟩
  | succ l ih =>
    obtain ⟨N, hN, ih⟩ := ih
    obtain ⟨Q, hQ, hq⟩ := tt_sum_par_atEveryPrime Φ hB0 l
    refine ⟨Q * N, mul_ne_zero hQ hN, fun b => ?_⟩
    have hT := pointsOver_subset_limitPoints_atEveryPrime Φ h0
    have hg : ∀ x', (∃ y ∈ tt_T_atEveryPrime Φ a y0 l, Φ.CrossedPointTendsTo l (Φ.par l x') y) → tt_g_atEveryPrime Φ a (l + 1) x' := fun x' ⟨y, h1, h2⟩ =>
      cl_Eaa_atEveryPrime Φ hI l _ a y h2 (hT l h1).1
    have z := tt_inv_atEveryPrime Φ hI a (l + 1) (fun x' => (∃ y ∈ tt_T_atEveryPrime Φ a y0 l, Φ.CrossedPointTendsTo l (Φ.par l x') y) ∧
      ¬ ∃ y' ∈ Φ.CrossedVisiblePointLimits a (l + 1), Φ.CrossedPointTendsTo (l + 1) x' y')
      (fun x' h => ⟨hg x' h.1, fun hv => h.2 ((hyy X A hG Φ a (l + 1)).1 x' hv (hg x' h.1))⟩)
      (fun x x' ⟨⟨y, h1, h2⟩, h3⟩ g hn => ⟨⟨y, h1, (tt_par_atEveryPrime Φ hI hB0 g (hT l h1).1).2 fun j =>
        ((tt_par_atEveryPrime Φ hI hB0 (hg x ⟨y, h1, h2⟩) (hT l h1).1).1 h2 j).congr' (hn.mono fun t ht => (congrFun ht _).symm)⟩,
        fun ⟨y', h4, h5⟩ => h3 ⟨y', h4, (tt_at_atEveryPrime Φ hI (hg x ⟨y, h1, h2⟩) h4.1).2 fun j =>
          ((tt_at_atEveryPrime Φ hI g h4.1).1 h5 j).congr' (hn.mono fun t ht => congrFun ht _)⟩⟩) b
    have e1 : Finset.univ.filter (fun x' => ∃ y ∈ tt_T_atEveryPrime Φ a y0 (l + 1), Φ.CrossedPointTendsTo (l + 1) x' y) =
        (Finset.univ.filter fun x' => ∃ y ∈ tt_T_atEveryPrime Φ a y0 l, Φ.CrossedPointTendsTo l (Φ.par l x') y).filter
          fun x' => ∃ y' ∈ Φ.CrossedVisiblePointLimits a (l + 1), Φ.CrossedPointTendsTo (l + 1) x' y' := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun x' _ => ⟨fun ⟨y, h1, h2⟩ => ⟨⟨_, h1.2, cl_atpar_atEveryPrime Φ l x' y h2⟩, y, h1.1, h2⟩,
        fun ⟨⟨y, h1, h2⟩, y', h3, h4⟩ => ⟨y', ⟨h3, ?_⟩, h4⟩⟩
      rwa [cl_atuniq_atEveryPrime Φ hI l _ a y h2 (hT l h1).1 _ (cl_atpar_atEveryPrime Φ l x' y' h4) h3.1]
    have e2 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun x' => ∃ y ∈ tt_T_atEveryPrime Φ a y0 l, Φ.CrossedPointTendsTo l (Φ.par l x') y)
      (fun x' => ∃ y' ∈ Φ.CrossedVisiblePointLimits a (l + 1), Φ.CrossedPointTendsTo (l + 1) x' y')
      fun x' => (Φ.m (l + 1) x' : Φ.C 0) * Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero (l + 1) x') a b
    have z' : ∑ x ∈ (Finset.univ.filter fun x' => ∃ y ∈ tt_T_atEveryPrime Φ a y0 l, Φ.CrossedPointTendsTo l (Φ.par l x') y).filter
        (fun x' => ¬ ∃ y' ∈ Φ.CrossedVisiblePointLimits a (l + 1), Φ.CrossedPointTendsTo (l + 1) x' y'),
        (Φ.m (l + 1) x : Φ.C 0) * Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero (l + 1) x) a b = 0 :=
      (Finset.sum_congr (Finset.ext fun x => by simp only [Finset.mem_filter, and_assoc]) fun _ _ => rfl).trans z
    rw [z', add_zero] at e2
    rw [e1, e2, Nat.cast_mul, mul_assoc, ← ih, Finset.mul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := Φ.par l)
        (t := Finset.univ.filter fun x => ∃ y ∈ tt_T_atEveryPrime Φ a y0 l, Φ.CrossedPointTendsTo l x y) fun x hx => by simpa using hx]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← mul_assoc, ← Nat.cast_mul, ← hq, Nat.cast_sum, Finset.sum_mul, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun x' _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩) fun x' hx' => ?_
    · rw [h]
      exact (Finset.mem_filter.1 hx).2
    · rw [← (Finset.mem_filter.1 hx').2]
      rfl

open Classical in
theorem tt_TT_atEveryPrime (hI : InAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) : VisibleClassSumOnChainsAtEveryPrime p := by
  intro X A hG Φ a y0 h0 Good hgood
  have hT := pointsOver_subset_limitPoints_atEveryPrime Φ h0
  obtain ⟨m, hm⟩ : ∃ m, ∀ y ∈ tt_T_atEveryPrime Φ a y0 m, ∀ x, Φ.CrossedPointTendsTo m x y → Good (Φ.ancestorZero m x) := by
    by_contra hc
    push Not at hc
    let α : ℕ → Type := fun m => {y // y ∈ tt_T_atEveryPrime Φ a y0 m ∧ ∃ x, Φ.CrossedPointTendsTo m x y ∧ ¬ Good (Φ.ancestorZero m x)}
    haveI : ∀ m, Nonempty (α m) := fun m => let ⟨y, h1, h2⟩ := hc m; ⟨⟨y, h1, h2⟩⟩
    haveI : ∀ m, Finite (α m) := fun m => Finite.of_injective (fun y : α m => y.2.2.choose) fun y y' h =>
      Subtype.ext (cl_atuniq_atEveryPrime Φ hI m _ a _ y'.2.2.choose_spec.1 (hT m y'.2.1).1 _
        ((show y.2.2.choose = y'.2.2.choose from h) ▸ y.2.2.choose_spec.1) (hT m y.2.1).1)
    obtain ⟨f, hf⟩ := tt_konig α fun m y => ⟨fun j => y.1 ((Φ.s m).ι j), y.2.1.2,
      let ⟨x, h1, h2⟩ := y.2.2; ⟨_, cl_atpar_atEveryPrime Φ m x _ h1, h2⟩⟩
    obtain ⟨m, hm⟩ := hgood (fun l => (f l).1)
      (fun l => ⟨hT l (f l).2.1, fun j => congrFun (congrArg Subtype.val (hf l)) j⟩) (f 0).2.1
    obtain ⟨x, h1, h2⟩ := (f m).2.2
    exact h2 (hm m le_rfl x h1)
  obtain ⟨N, hN, hs⟩ := tt_sum_atEveryPrime Φ hI hB0 hyy hG h0 m
  have hat : ∀ x, (∃ y ∈ tt_T_atEveryPrime Φ a y0 m, Φ.CrossedPointTendsTo m x y) → Φ.CrossedPointTendsTo 0 (Φ.ancestorZero m x) y0 := fun x ⟨y, h1, h2⟩ =>
    tt_T_zero_atEveryPrime Φ m y h1 ▸ at_ancestorZero_of_at₂_atEveryPrime Φ m x a y h2 (hT m h1).1
  refine ⟨N, fun u => ∑ x ∈ (Finset.univ.filter fun x => ∃ y ∈ tt_T_atEveryPrime Φ a y0 m, Φ.CrossedPointTendsTo m x y).filter
    fun x => Φ.ancestorZero m x = u, Φ.m m x, hN, fun u hu => ?_, fun j b => ?_⟩
  · obtain ⟨x, hx, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hx
    have h2 := (Finset.mem_filter.1 h1).2
    exact ⟨hat x h2, let ⟨y, h3, h4⟩ := h2; hm y h3 x h4⟩
  · have e : ∀ u, Φ.CrossedPointTendsTo 0 u y0 → Φ.CrossedLevelZeroEtaCoordinate u j b = Φ.CrossedLevelZeroEtaCoordinate u a b * y0 j := fun u hu => eta_ancestorZero_eq_mul_coordinate_atEveryPrime Φ 0 u a y0 hu h0.1 j b
    rw [Finset.sum_congr rfl fun u hu => by rw [e u (Finset.mem_filter.1 hu).2, ← mul_assoc], ← Finset.sum_mul,
      ← mul_assoc, ← hs, Finset.sum_mul, ← Finset.sum_fiberwise (g := Φ.ancestorZero m)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hx
    rw [e _ (hat x (Finset.mem_filter.1 h1).2), mul_assoc]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Tt

end
