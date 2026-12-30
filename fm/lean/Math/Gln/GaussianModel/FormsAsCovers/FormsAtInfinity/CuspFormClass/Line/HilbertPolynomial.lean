import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.Tower
import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.StructureSheafComplete
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Volumes

namespace FormsAsCovers.Infinity.True

open GaussianFoundations.Laurent Filter Topology Grand.Limit FormsAsCovers.Graph Tests Tests.Cox Near
open Near.Copy (whole)
open Near.Line (stages eventually_stages)
open Grand (PolyFun)
open Grand.GradedComplexes (hilbert)
open Grand.Variety (late)
open RamanujanBound (BigLength)
open QuaternionForms (Rk)
open Tests.Space (under)

noncomputable section

variable {K P : Type} [OpField K] {d : ℕ}

variable (d) in
theorem exists_under [Divisors P] {s : Set (P → ℝ)} (count : s.Countable) (div : ∀ u ∈ s, IsDivisor u) : ∃ H₀ : P → ℝ, IsConvex H₀ ∧
    ∀ (K : Type) [OpField K], ∀ᶠ T in towers K P d, ∀ H : T.space.Convex, H.1 - H₀ ∈ T.space.Convex → s ⊆ under H := by
  choose! G dom using fun u m => Tests.Space.exists_dominates (Copy.isWhole.div.2 (div u m))
  obtain ⟨H₀, c₀, k⟩ := Tests.exists_dominates (count.image G) (Set.forall_mem_image.2 fun u m => (dom u m).convex)
  choose! c pos k using Set.forall_mem_image.1 k
  refine ⟨H₀, c₀, fun K _ => ?_⟩
  filter_upwards [(eventually_countable_ball count).2 fun u m => (eventually_tower (k m)).and ((eventually_tower (dom u m).1).and (eventually_tower (dom u m).2))] with T h H l u m
  have x := add_mem (T.space.Convex.smul_mem (pos m).le l) (h u m).1
  exact ⟨@c u, by convert add_mem x (h u m).2.1 using 1; module, by convert add_mem x (h u m).2.2 using 1; module⟩

theorem eventually_ray {Y : Tests.Space P} {H : Y.Convex} {U} (m : U ∈ under H) : ∀ᶠ j : ℕ in atTop, U + j • H.1 ∈ Y.Convex := let ⟨c, k, _⟩ := m
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop c).mono fun j l => by convert add_mem k (Y.Convex.smul_mem (sub_nonneg.2 l) H.2) using 1; module

variable [Meets d P] {u U V : P → ℝ}

variable (P) in
def volumes : PolyFun (P → ℝ) := .mk Tests.volume fun b => ⟨d + 2, funext fun x => by
  have := congrArg (deg (P := P) · / (d + 1).factorial) (congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (n := d + 2)
    (P := (.C (cl b) * .X + .C (cl x)) ^ (d + 1)) ((Polynomial.natDegree_pow_le_of_le _ Polynomial.natDegree_linear_le).trans_lt (by omega))) 0)
  simp only [fwdDiff_iter_eq_sum_shift, map_sum, map_zsmul, Finset.sum_div, smul_div_assoc] at this ⊢
  simp only [Tests.volume, map_add, map_nsmul]
  simpa [add_comm (cl x), mul_comm (cl b)] using this⟩

variable (m : u ∈ units P)
include m

theorem volume_shift (div : IsDivisor (U - V)) (eq : ∀ p, 0 ≤ u p → U p = V p) (k : ℕ) :
    Tests.volume (U + k • (u ⊔ 0)) - Tests.volume (V + k • (u ⊔ 0)) = Tests.volume U - Tests.volume V := by
  have z : cl (k • (u ⊔ 0)) * (cl U - cl V) = 0 := by
    rw [map_nsmul, smul_mul_assoc, Stage.cl_poles m, ← map_sub, Stage.cl_poles_mul (neg_mem m) div fun p l => sub_eq_zero.2 (eq p (neg_nonpos.1 l)), smul_zero]
  simp only [Tests.volume, ← sub_div, ← map_sub, map_add cl]; congr 2
  generalize cl (k • (u ⊔ 0)) = a, cl U = x, cl V = y at z
  suffices ∀ n : ℕ, (x + a) ^ n - (y + a) ^ n = x ^ n - y ^ n from this _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨b, p⟩, c, q⟩ := And.intro (sub_dvd_pow_sub_pow (y + a) y n) (sub_dvd_pow_sub_pow x y n)
    linear_combination (x + a) * ih + (x - y) * p + a * q + (b + c) * z

variable {S : ℕ → Stage K P} (big : ∃ D Q, Stage.Near S D Q ∧ 0 < Tests.volume (D ⊔ 0)) {A : Set P} (h : ∀ p, p ∈ A ↔ u p ≤ 0)
include h

theorem Rk_le {Q L} (a : (Stage.tower S big).Near U Q) (b : (Stage.tower S big).Near V L) (le : V ≤ U) (eq : ∀ p, 0 ≤ u p → U p = V p)
    {Z} (poles : (Stage.tower S big).Near (u ⊔ 0) Z) :
    ∃ r ≥ 0, Rk ((Stage.tower S big).Γ (↑) fun p : A => U p) ((Stage.tower S big).Γ (↑) fun p : A => V p) = .ofReal r ∧ r ≤ Tests.volume U - Tests.volume V := by
  have rank {U V Q L} (a : (Stage.tower S big).Near U Q) (b : (Stage.tower S big).Near V L) (le : V ≤ U) :
      Tests.volume V ≤ Tests.volume U ∧ Rk ((Stage.tower S big).limΓ Q) ((Stage.tower S big).limΓ L) = .ofReal (Tests.volume U - Tests.volume V) := by
    have := Rk.add_of_le (Tower.limΓ_le b a le) bot_le
    rw [Tower.Rk_limΓ a, Tower.Rk_limΓ b] at this
    exact ⟨(ENNReal.ofReal_le_ofReal_iff (Tower.vol_nonneg a)).1 (le_add_self.trans this.le),
      (ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top this).trans (ENNReal.ofReal_sub _ (Tower.vol_nonneg b)).symm⟩
  suffices k : Rk ((Stage.tower S big).Γ (↑) fun p : A => U p) ((Stage.tower S big).Γ (↑) fun p : A => V p) ≤ .ofReal (Tests.volume U - Tests.volume V) from
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top k)).symm, ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (rank a b le).1) k⟩
  refine Rk.le_of_fg fun B sub fg => ?_
  obtain rfl | ⟨W, R, w, low, sub⟩ := Tower.exists_of_fg fg sub
  · simp
  have lim := (tendsto_volume_sup m a.1 w.1 fun p l => low ⟨p, (h p).2 l⟩).add_const (Tests.volume U - Tests.volume V)
  rw [zero_add] at lim
  refine ge_of_tendsto' (ENNReal.tendsto_ofReal lim) fun k => ?_
  have x := Tower.sup _ w (Tower.add _ a (Tower.near_nsmul poles k)); have y := Tower.add _ b (Tower.near_nsmul poles k)
  rw [← volume_shift m (a.1.isDivisor.sub b.1.isDivisor) eq k, sub_add_sub_cancel, ← (rank x y (le_sup_of_le_right (add_le_add le le_rfl))).2]
  exact Rk.mono (sub.trans (Tower.limΓ_le w x le_sup_left)) (Tower.le_Γ y fun p => by simp [(h p).1 p.2])

variable [Algebra ℚ K]

set_option maxHeartbeats 1600000 in
theorem exists_layers (ex : Stage.Exist K P) (cU : IsConvex U) (pos : 0 < Tests.volume (U ⊔ 0)) {Q : Sheaves A → Prop} (rich : ∀ᶠ T in (Global.space A).rich, Q T)
    {s : Set (P → ℝ)} (count : s.Countable) (div : ∀ u ∈ s, IsDivisor u) {z : A → ℝ} (ez : z = fun p : A => -u p) :
    ∃ (T : Sheaves A) (χ : _) (O : T.Formal z), Q T ∧ T.C = const (d + 1) 0 ∧ T.IsTest (fun _ => True) 1 χ ∧ O.IsComplete ∧
      (∀ U : Fin d → P → ℝ, (∀ i, IsDivisor (U i) ∧ U i ∘ (↑) ∈ T.Div) → O.res z (T.op (∏ i, .X (U i ∘ (↑))) χ) = deg (cl (-u ⊔ 0) * ∏ i, cl (U i))) ∧
      ∀ G ∈ s, 0 ≤ G → G ≤ -u ⊔ 0 → ∀ U ∈ Submodule.span ℝ s, χ (T.twist (U ∘ (↑)) (O.cone (G ∘ (↑)))) = Tests.volume U - Tests.volume (U - G) := by
  subst ez
  have cu : IsConvex u := .of_unit m
  have cv : IsConvex (-u) := .of_unit (neg_mem m)
  have c0 : IsConvex (0 : P → ℝ) := .of_unit (zero_mem _)
  obtain ⟨H₁, t, ct, lt, k⟩ := Stage.exists_algebra_convex_divisors_act (K := K) (Y := Global.space A) (fun _ x => x) rich cU pos
  obtain ⟨H₀, c₀, acts⟩ := exists_under (d + 1) (count.insert (-u ⊔ 0)) (Set.forall_mem_insert.2 ⟨IsConvex.isDivisor (Divisors.sup_mem cv c0), div⟩)
  have := Near.Line.stages_neBot ex
  obtain ⟨S, ⟨big, m₁, k⟩, has, all⟩ := ((eventually_stages.2 ⟨t, lt, ct, k⟩).and ((eventually_stages.2 ⟨{u}, by simpa, by simp, fun S k => k u rfl⟩).and
    (eventually_stage ((acts K).and ((eventually_tower c₀).and ((eventually_tower cu).and ((eventually_tower cv).and (eventually_tower Divisors.majorant_mem)))))))).exists
  obtain ⟨acts, m₀, n₁, n₂, n₃⟩ := all big
  obtain ⟨φ, e⟩ := skolem.1 has
  obtain ⟨H, eH⟩ : ∃ H : (Stage.tower S big).space.Convex, H.1 = H₁ + H₀ := ⟨⟨_, add_mem m₁ m₀⟩, rfl⟩
  replace acts := acts H (by rwa [eH, add_sub_cancel_right])
  let H' : ((Stage.tower S big).space.onSet A).Convex := ⟨_, H, H.2, rfl⟩
  have res {U} : U ∈ under H → U ∘ Subtype.val ∈ under H' := fun ⟨c, a, b⟩ => ⟨c, ⟨_, a, rfl⟩, _, b, rfl⟩
  have mem : (fun p : A => -u p) ∈ under H' := ⟨0, ⟨_, n₂, by ext; simp⟩, _, n₁, by ext; simp⟩
  have f := Stage.isFibre big m e h
  have v := Stage.vanishes m big e h
  obtain ⟨R, _, _, _, O, complete, layer⟩ := f.fibreMod.exists_complete v H' mem Rk (fun g => by
    obtain ⟨c, ⟨V, ⟨_, a⟩, e⟩, -⟩ := g.2
    obtain ⟨M, le⟩ := Divisors.exists_le a.1
    obtain ⟨M', le'⟩ := Divisors.exists_le H.2.choose_spec.1
    refine ⟨_, PointedCone.smul_mem _ (abs_nonneg (M + |c| * M')) ⟨_, n₃, rfl⟩, fun p => ?_⟩
    have e : V p = c * H.1 p + g.1 p := congrFun e p
    have x := mul_le_mul_of_nonneg_left (le' p) (abs_nonneg c)
    have y := mul_le_mul_of_nonneg_right (le_abs_self (M + |c| * M')) (majorant_pos p.1).le
    rw [← abs_mul] at x
    change g.1 p ≤ |M + |c| * M'| * majorant p.1
    linarith [abs_le.1 x, abs_le.1 (le p)]) (by rintro D _ ⟨U, ⟨Q, u⟩, rfl⟩; exact f.Rk_ne_top u)
  refine ⟨v.hat.sheaves H' R, fun M => (IsomorphismClass.out M).obj.chi 0, O, k H' ⟨_, m₀, by ext; simp [H', eH]⟩ v.hat R, rfl,
    (v.hat.cox H').isTest_chi (R := R) (v.hat.regular H') fun _ => True, complete, fun U k => ?_, fun G mG pG lG U mU => ?_⟩
  · obtain ⟨N, eq, chi⟩ := layer ⟨⟨_, mem⟩, v.nonneg, 1, by simp⟩
    have all := Stage.isPower_all (N := N) (Λ := (d.factorial : ℝ)⁻¹ • deg ∘ₗ .mulLeft ℝ (cl (u ⊔ 0))) H.2.choose_spec.1.isDivisor rfl ⟨_, mem⟩ fun g a b U div w =>
      (chi g a b).trans (by rw [w] at a ⊢; exact (Stage.Rk_sub m big e h div a).trans (div_eq_inv_mul ..))
    refine (congrArg (Sheaves.act _ _ _) eq).trans ((Stage.res_top all (Z := -u) ⟨cv.isDivisor, mem⟩ fun i =>
      ⟨(k i).1, let ⟨g, e⟩ := ((v.hat.cox H').mem_div (R := R)).1 (k i).2; e ▸ g.2⟩).trans ?_)
    simp [Stage.cl_poles m, Nat.factorial_ne_zero]
  replace mU : U ∈ under H := Submodule.span_le.2 ((Set.subset_insert ..).trans acts) mU
  replace mG : G ∈ under H := acts (.inr mG)
  have ez (p : A) : (-u ⊔ 0) p = -u p := max_eq_left (neg_nonneg.2 ((h p).1 p.2))
  obtain ⟨N, eq, chi⟩ := layer ⟨⟨_, res mG⟩, (pG ·), 1, fun p => by simpa using (lG p).trans (ez p).le⟩
  rw [show O.cone _ = _ from eq]
  refine (chi_twist_isoClass N _).trans ((congrArg N.obj.chi ((v.hat.cox H').deg_ord ⟨_, res mU⟩)).trans ?_)
  obtain ⟨j, large⟩ := eventually_atTop.1 ((eventually_ray mU).and ((eventually_ray (sub_mem mU mG)).and (eventually_ray (sub_mem mU (acts (.inl rfl))))))
  have value (U : P → ℝ) : (volumes P - PolyFun.shift (-G) (volumes P)) U = Tests.volume U - Tests.volume (U - G) := by simp [volumes, sub_eq_add_neg, add_comm]
  rw [← value]
  have := FormsAsCovers.Tests.Limit.fineAxes (v.hat.cox H').toAmple (v.hat.regular H')
  refine Near.Line.eq_of_ray (hilbert N) _ (h := Tests.Space.polar H') (h' := H.1) (k := j) fun i l => ?_
  obtain ⟨⟨_, a⟩, ⟨_, b⟩, _, c⟩ := large i l
  rw [sub_add_eq_add_sub] at b c
  refine (chi _ ⟨_, ⟨_, a⟩, rfl⟩ ⟨_, ⟨_, b⟩, rfl⟩).trans ?_
  rw [value]
  change (Rk ((Stage.tower S big).Γ (↑) fun p : A => (U + i • H.1) p) ((Stage.tower S big).Γ (↑) fun p : A => (U + i • H.1 - G) p)).toReal = _
  generalize U + i • H.1 = V at a b c
  have off p (l : 0 ≤ u p) : (-u ⊔ 0) p = 0 ∧ G p = 0 := have z := max_eq_right (neg_nonpos.2 l); ⟨z, ((lG p).trans z.le).antisymm (pG p)⟩
  obtain ⟨x, px, ex, lx⟩ := Rk_le m big h a b (sub_le_self _ pG) (fun p l => by simp [(off p l).2]) f.near
  obtain ⟨y, py, ey, ly⟩ := Rk_le m big h b c (sub_le_sub_left lG _) (fun p l => by simp only [Pi.sub_apply, off p l]) f.near
  have whole : (Rk ((Stage.tower S big).Γ (↑) fun p : A => V p) ((Stage.tower S big).Γ (↑) fun p : A => (V - -u ⊔ 0) p)).toReal = Tests.volume V - Tests.volume (V - -u ⊔ 0) := by
    simp only [Pi.sub_apply, ez]
    refine (Stage.Rk_sub m big e h a.1.isDivisor ⟨_, ⟨_, a⟩, rfl⟩).trans ?_
    rw [← Stage.volume_poles m, ← volume_shift m (a.1.isDivisor.sub c.1.isDivisor) (fun p l => by rw [Pi.sub_apply, (off p l).1, sub_zero]) 1]
    simp [Tests.volume, Stage.cl_poles m, add_comm (cl V)]
  have := ENNReal.toReal_le_of_le_ofReal (add_nonneg px py) ((Rk.triangle _ _ _).trans_eq (by rw [ex, ey, ENNReal.ofReal_add px py]))
  rw [ex, ENNReal.toReal_ofReal px]; linarith

omit m h

open Near.Lift in
theorem exists_structure {X : Type} {d : ℕ} [NeZero d] (T : Tower K d X) (H : T.space.Convex) (p : 0 ≤ H.1) (big : 0 < T.vol H) (γ : under H) (pos : 0 ≤ γ.1) :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (O : (T.whole.axes H).Mod R), ThickOn (T.whole.cox H) γ O ∧
      ∃ c > 0, ∀ g : under H, g.1 ∈ T.space.Convex → hilbert O g = c * T.vol g := by
  obtain ⟨E⟩ := nonempty_embedded H.2.choose_spec big
  let := ratAlgebra (E.σ.comp (algebraMap ℚ _))
  obtain ⟨W, φ, -⟩ := Grand.Lift.exists_values E.L
  let O := ((E.source p).mono E.ambient.subset).sheaf E.ambient ⟨W.V, φ, W.fin⟩
  refine ⟨_, _, inferInstance, _, O.complex, thickOn_complex (T.whole.cox H) (T.whole.regular H) (frame_nef T H) (frame_unit T H) pos O, ?_⟩
  rw [O.hilbert_complex]
  exact ⟨_, W.pos, fun g m => congrArg (_ * ·) ((exists_vol p).choose_spec ⟨g, m⟩)⟩

end

end FormsAsCovers.Infinity.True
