import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.CompatiblePoints.InvisibleClassSum
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.ClassesAtPoint02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.ConjugatePoints


namespace AbsoluteGrothendieck.LevelTower.Tt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Cl AbsoluteGrothendieck.LevelTower.Vt
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def tt_n_atEveryPrime (a : Φ.J 0) (l : ℕ) (x : Φ.I l) (t : ℕ) (j : Φ.J l) : Φ.C l := Φ.Y l x t j a / Φ.Y l x t (Φ.ι0 l a) a

abbrev tt_g_atEveryPrime (a : Φ.J 0) (l : ℕ) (x : Φ.I l) : Prop := Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a a ≠ 0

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
    Tendsto (fun t => Φ.Y l x t j a) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a a * c))) ↔
      Tendsto (fun t => tt_n_atEveryPrime Φ a l x t j) NonprincipalUltrafilter (𝓝 (Φ.φ0 l c)) := by
  have hne : Φ.φ0 l (Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a a) ≠ 0 := (map_ne_zero _).2 h
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have := h1.div (cl_lim_atEveryPrime Φ l x a a) hne
    rwa [map_mul, mul_div_cancel_left₀ _ hne] at this
  · rw [map_mul]
    refine ((cl_lim_atEveryPrime Φ l x a a).mul h1).congr' ((tt_ne_atEveryPrime Φ h).mono fun t ht => ?_)
    simp only [tt_n_atEveryPrime]
    rw [mul_div_cancel₀ _ ht]

theorem tt_at_atEveryPrime (hI : InAtEveryPrime p) {a : Φ.J 0} {l : ℕ} {x : Φ.I l} (h : tt_g_atEveryPrime Φ a l x) {y : Φ.J l → Φ.C 0}
    (hy : y (Φ.ι0 l a) = 1) : Φ.PointTendsToClass l x y ↔ ∀ j, Tendsto (fun t => tt_n_atEveryPrime Φ a l x t j) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (y j))) := by
  refine ⟨fun h1 j => (tt_of_Y_atEveryPrime Φ h).1 (cl_atlim_atEveryPrime Φ l x a y h1 hy j a), fun h1 b j j' => ?_⟩
  have := (cl_lim_atEveryPrime Φ l x a b).mul (((h1 j).mul_const (Φ.φ0 l (y j'))).sub ((h1 j').mul_const (Φ.φ0 l (y j))))
  rw [mul_comm (Φ.φ0 l (y j)), sub_self, mul_zero] at this
  refine this.congr' ((tt_Y_atEveryPrime Φ hI h).mono fun t ht => ?_)
  simp only [ht j b, ht j' b]
  ring

theorem tt_par_atEveryPrime (hI : InAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {a : Φ.J 0} {l : ℕ} {x : Φ.I (l + 1)} (h : tt_g_atEveryPrime Φ a (l + 1) x)
    {y : Φ.J l → Φ.C 0} (hy : y (Φ.ι0 l a) = 1) : Φ.PointTendsToClass l (Φ.par l x) y ↔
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
theorem tt_inv_atEveryPrime (hI : InAtEveryPrime p) (a : Φ.J 0) (l : ℕ) (P : Φ.I l → Prop) (h1 : ∀ x, P x → tt_g_atEveryPrime Φ a l x ∧ ¬ Φ.IsEventuallyVisiblePoint l x a)
    (h2 : ∀ x x', P x → tt_g_atEveryPrime Φ a l x' → (∀ᶠ t in NonprincipalUltrafilter, tt_n_atEveryPrime Φ a l x' t = tt_n_atEveryPrime Φ a l x t) → P x') (b : Φ.J 0) :
    ∑ x ∈ Finset.univ.filter P, (Φ.m l x : Φ.C 0) * Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a b = 0 := by
  have hp : ∀ t j, (p : Φ.C l) ^ Φ.e t l j ≠ 0 := fun t j =>
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hla : ∀ t x x', (Φ.zt t l).HasBlockPointAt (Φ.rep l x' t) (fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)) →
      ∀ b, ∃ la : Φ.C l, ∀ j, Φ.Y l x' t j b = la * Φ.Y l x t j a := fun t x x' h b => by
    obtain ⟨la, h⟩ : ∃ la : Φ.C l, ∀ j, (p : Φ.C l) ^ Φ.e t l j * Φ.Y l x' t j b =
        la * ((p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j a) :=
      let ⟨la, h⟩ := h.2 (Φ.ι0 l b)
      ⟨la, fun j => (approximant_E_eq_pow_mul_Y_atEveryPrime Φ l x' t j b).symm.trans ((h j).trans (congrArg (la * ·) (approximant_E_eq_pow_mul_Y_atEveryPrime Φ l x t j a)))⟩
    exact ⟨la, fun j => mul_left_cancel₀ (hp t j) ((h j).trans (mul_left_comm _ _ _))⟩
  have hnn : ∀ t x x', (Φ.zt t l).HasBlockPointAt (Φ.rep l x' t) (fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)) →
      Φ.Y l x' t (Φ.ι0 l a) a ≠ 0 → tt_n_atEveryPrime Φ a l x' t = tt_n_atEveryPrime Φ a l x t := fun t x x' h h0 => by
    obtain ⟨la, h⟩ := hla t x x' h a
    funext j
    rw [h] at h0
    simp only [tt_n_atEveryPrime, h]
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul h0)
  have key : ∀ x x', ∀ᶠ t in NonprincipalUltrafilter, P x →
      ((Φ.zt t l).HasBlockPointAt (Φ.rep l x' t) (fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)) ↔
        P x' ∧ tt_n_atEveryPrime Φ a l x' t = tt_n_atEveryPrime Φ a l x t) := fun x x' => by
    by_cases hx : P x
    swap
    · exact Eventually.of_forall fun _ h => absurd h hx
    have back : ∀ᶠ t in NonprincipalUltrafilter, P x' ∧ tt_n_atEveryPrime Φ a l x' t = tt_n_atEveryPrime Φ a l x t →
        (Φ.zt t l).HasBlockPointAt (Φ.rep l x' t) (fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)) := by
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
        (a4 j (Φ.ι0 l a)).symm.trans (approximant_E_eq_pow_mul_Y_atEveryPrime Φ l x' t j a)
      refine (a4 j k).trans (Eq.trans (?_ : r * G j * G k = G k / G (Φ.ι0 l a) *
        (Φ.Y l x' t (Φ.ι0 l a) a / Φ.Y l x t (Φ.ι0 l a) a) * ((p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j a))
        (congrArg (fun w : Φ.C l => G k / G (Φ.ι0 l a) *
          (Φ.Y l x' t (Φ.ι0 l a) a / Φ.Y l x t (Φ.ι0 l a) a) * w) (approximant_E_eq_pow_mul_Y_atEveryPrime Φ l x t j a).symm))
      field_simp
      linear_combination G k * Φ.Y l x t (Φ.ι0 l a) a * e2 + G k * (p : Φ.C l) ^ Φ.e t l j * e1
    rcases (hyperfilter ℕ).em fun t => (Φ.zt t l).HasBlockPointAt (Φ.rep l x' t)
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
      ¬ (Φ.zt t l).IsVisible₂ fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a) := fun x => by
    by_cases hx : P x
    · filter_upwards [tt_ne_atEveryPrime Φ (h1 x hx).1, Ultrafilter.eventually_not.2 (h1 x hx).2] with t a1 a2 _
      exact ⟨fun h => mul_ne_zero (hp t _) a1 ((approximant_E_eq_pow_mul_Y_atEveryPrime Φ l x t _ a).symm.trans (congrFun h _)), a2⟩
    · exact Eventually.of_forall fun _ h => absurd h hx
  have hs : ∀ᶠ t in NonprincipalUltrafilter, ∑ x ∈ Finset.univ.filter P, (Φ.m l x : Φ.C l) * Φ.Y l x t (Φ.ι0 l a) b = 0 := by
    filter_upwards [eventually_all.2 fun x => eventually_all.2 (key x), eventually_all.2 hz, Φ.reps l, eventually_multiplicity_rep_eq₇_atEveryPrime Φ l]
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
    simp only [FamAtEveryPrime.Y, GaussField₂.frm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_left_comm _ ((Φ.z l).G.io _), ← Finset.mul_sum, e1, mul_zero]
  have lim := tendsto_finsetSum (Finset.univ.filter P) fun x _ => (cl_lim_atEveryPrime Φ l x a b).const_mul (Φ.m l x : Φ.C l)
  have := tendsto_nhds_unique lim (tendsto_const_nhds.congr' (hs.mono fun t ht => ht.symm))
  apply (Φ.φ0 l).injective
  simpa only [map_sum, map_mul, map_natCast, map_zero] using this

end

end AbsoluteGrothendieck.LevelTower.Tt
