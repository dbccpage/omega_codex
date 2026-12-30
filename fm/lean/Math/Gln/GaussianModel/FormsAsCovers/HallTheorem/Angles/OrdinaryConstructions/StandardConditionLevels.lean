import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.AbstractRankLimit
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.StandardCondition
import Gln.GaussianModel.AllRanks.Complexes.NullityRules

noncomputable section

namespace FormsAsCovers.Hall.Angles.Ordinary

open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology Grand FormsAsCovers.Hall.Angles.Regular

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 𝔸' : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]

variable (𝔸) in
structure Levels where
  deg : ℚ →+ G
  one : deg 1 = 𝔸.h
  g : ℕ
  regular : ∀ n ≥ g, 𝔸.Good (selfMod 𝒜) (n • 𝔸.h)
  axes : ∀ a > 0, ∃ 𝔸' : Axes 𝒜 r, 𝔸'.h = deg a ∧ 𝔸.NoZero (.range 𝔸'.x) ∧ 𝔸'.NoZero (.range 𝔸.x) ∧ ∀ n ≥ g, 𝔸'.Good (selfMod 𝒜) (n • 𝔸'.h)

def Levels.divisible (l : Levels 𝔸) : Divisible 𝔸 := ⟨l.deg, l.one, fun a p => let ⟨𝔸', e, no, _⟩ := l.axes a p
  ⟨fun i => ⟨𝔸'.x i, Subring.mem_center_iff.2 fun y => (𝔸'.central i y).symm⟩, e ▸ 𝔸'.mem, no⟩⟩

theorem pow_mem_of_noZero {x : B} (central : ∀ y, Commute x y) (h : ∃ n : ℕ, x ^ n ∈ Ideal.span (.range 𝔸.x)) {s : Set B} (k : 𝔸.NoZero s) :
    ∃ n : ℕ, x ^ n ∈ Ideal.span s := by
  obtain ⟨n, m⟩ := h
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  choose p k using k
  suffices ∀ N (q : Fin (r + 1) → ℕ) (y : B), ∑ j, q j ≤ N → (∀ j, 𝔸.x j ^ q j * y ∈ Ideal.span s) → (x ^ n) ^ N * y ∈ Ideal.span s from
    ⟨_, by simpa [← pow_mul] using this _ p 1 le_rfl (by simpa)⟩
  intro N; induction N with intro q y l h
  | zero => simpa [show q 0 = 0 by simp_all] using h 0
  | succ N ih =>
    by_cases! z : ∃ j, q j = 0; exact let ⟨j, z⟩ := z; Ideal.mul_mem_left _ _ (by simpa [z] using h j)
    rw [pow_succ, mul_assoc]; nth_rw 2 [← e]; rw [Finset.sum_mul, Finset.mul_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [mul_assoc, (((central (c j)).pow_left n).pow_left N).left_comm]
    refine Ideal.mul_mem_left _ _ (ih (fun a => if a = j then q a - 1 else q a) _
      (Nat.le_of_lt_succ ((Finset.sum_lt_sum (by grind) ⟨j, by grind⟩).trans_le l)) fun a => ?_)
    split
    · subst a; rw [← mul_assoc, pow_sub_one_mul (z j)]; exact h j
    · rw [((𝔸.central a _).pow_left _).left_comm]; exact Ideal.mul_mem_left _ _ (h a)

section

variable (h : 𝔸.NoZero (.range 𝔸'.x)) (h' : 𝔸'.NoZero (.range 𝔸.x))

include h h'

theorem cohomologyLength_Q_obj_eq (K : GradedComplex 𝒜 R) (a j) : ((𝔸'.Q R).obj K).hl a j = ((𝔸.Q R).obj K).hl a j := by
  let f : AxesMap 𝔸' 𝔸 := ⟨.id G, .id B, fun _ _ => id, 𝔸'.central, h⟩
  obtain ⟨L, u, i, s, s'⟩ := f.exists_local K
  have tor {M} (t : 𝔸.torsion R M) : 𝔸'.negligible R M := negligible_of_torsion fun i =>
    nilp_of_mem (Set.forall_mem_range.2 𝔸.central) (Set.forall_mem_range.2 t) (h' i).choose_spec
  have : IsIso ((𝔸.Q R).map u) := (isIso_Q_iff _).2 fun j => (i j).imp negligible_of_torsion negligible_of_torsion
  have : IsIso ((𝔸'.Q R).map u) := (isIso_Q_iff _).2 fun j => (i j).imp tor tor
  have e : f.res R ≅ 𝟭 _ := NatIso.ofComponents (fun M => Hom.isoMk' (fun a => .refl (M.obj a)) fun a b _ m => M.restrict_act _ _ f.mem m) fun _ => rfl
  rw [cohomologyLength_congr₂ (asIso ((𝔸.Q R).map u)), cohomologyLength_congr₂ (asIso ((𝔸'.Q R).map u)), cohomologyLength_of_saturated₂ (s a),
    cohomologyLength_of_saturated₂ (K := L) ((s' a).of_iso ((NatIso.mapHomologicalComplex e _).app L))]

variable (R) in
theorem exists_equivalence : ∃ (F : 𝔸.Mod R ⥤ 𝔸'.Mod R) (_ : F.CommShift ℤ) (_ : F.IsTriangulated) (_ : F.IsEquivalence),
    (∀ X a j, (F.obj X).obj.hl a j = X.obj.hl a j) ∧ ∀ g X, Nonempty ((FinPart.map (𝔸'.twist R g)).obj (F.obj X) ≅ F.obj ((FinPart.map (𝔸.twist R g)).obj X)) := by
  let I := 𝟭 (GrMod 𝒜 (ModuleCat.{0} R))
  have der {𝔸 𝔸' : Axes 𝒜 r} (h h') : Derives 𝔸 𝔸' I := (derives_iff ..).2 fun K z => Large.isZero_iff.2 fun a j => (cohomologyLength_Q_obj_eq h h' K a j).trans (Large.isZero_iff.1 z a j)
  have := der h h'; have := der h' h
  have hl {𝔸 𝔸' : Axes 𝒜 r} (h h') [Derives 𝔸 𝔸' I] (E a j) : ((derive 𝔸 𝔸' I).obj E).hl a j = E.hl a j :=
    (cohomologyLength_congr₂ ((model 𝔸 𝔸' I).on E.complexIso) a j).trans ((cohomologyLength_Q_obj_eq h h' E.cx a j).trans (cohomologyLength_congr₂ E.complexIso a j).symm)
  have fin {𝔸 𝔸' : Axes 𝒜 r} (h : 𝔸.NoZero (.range 𝔸'.x)) (h' : 𝔸'.NoZero (.range 𝔸.x)) [Derives 𝔸 𝔸' I] : KeepsFin (derive 𝔸 𝔸' I) :=
    ⟨fun {E} f => GradedComplexes.isFin_of_homologyLength_lt_top fun _ _ => funext (hl h h' E _) ▸ esum_cohomologyLength_lt_top f _⟩
  have := fin h h'; have := fin h' h
  have e := deriveComp 𝔸' 𝔸 𝔸' (T := I) (U := I) (V := I) (.refl _) ≪≫ deriveId ..
  have : (derive 𝔸 𝔸' I).IsEquivalence := .mk' _ (deriveComp 𝔸 𝔸' 𝔸 (T := I) (U := I) (V := I) (.refl _) ≪≫ deriveId ..).symm e
  exact ⟨FinPart.map (derive 𝔸 𝔸' I), inferInstance, inferInstance,
    { essSurj := ⟨fun X => ⟨(FinPart.map (derive 𝔸' 𝔸 I)).obj X, ⟨ObjectProperty.isoMk _ (e.app X.obj)⟩⟩⟩ }, fun X => hl h h' X.obj, fun g X =>
    ⟨ObjectProperty.isoMk _ ((Axes.Model.twist g).on ((model 𝔸 𝔸' I).on X.obj.complexIso) ≪≫ ((model 𝔸 𝔸' I).on ((Axes.Model.twist g).on X.obj.complexIso)).symm)⟩⟩

end

variable (𝔸 𝔸') in
theorem exists_norm_le : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (X : 𝔸.Mod R) (Y : 𝔸'.Mod R), (∀ a j, Y.obj.hl a j = X.obj.hl a j) → ‖Y‖ ≤ C * ‖X‖ := by
  choose C h using 𝔸.exists_tsum_cohomologyLength_le
  refine ⟨∑ n ∈ .range (r + 1), C (n • 𝔸'.h), fun R _ _ X Y e => ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (by simp)) ?_⟩
  choose N z using fun n : ℕ => exists_degrees Y.2 (n • 𝔸'.h)
  rw [ENNReal.ofReal_mul (by positivity), FinPart.ofReal_norm, ENNReal.ofReal_natCast, Nat.cast_sum, Finset.sum_mul, 
    Y.obj.esize_eq (N := (Finset.Iic r).sup N) fun j l n k => z n j (lt_of_le_of_lt (Nat.cast_le.2 (Finset.le_sup (Finset.mem_Iic.2 k))) l)]
  exact Finset.sum_le_sum fun n _ => (tsum_congr (e _)).trans_le (h _ R X.obj)

private theorem isComplete_comap {s s' : Setting r} {σ : Stability s'.D} (F : s.D ⥤ s'.D) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence]
    (h : σ.Complete σ.mass) : (σ.comap F).Complete (σ.comap F).mass := by
  have c {A B : s.D} (f : A ⟶ B) δ : ConeLE (σ.comap F).mass f δ ↔ ConeLE σ.mass (F.map f) δ := by
    obtain ⟨_, _, t⟩ := IsTri.cone f
    rw [(σ.comap F).isNorm.coneLE_iff t, σ.isNorm.coneLE_iff (t.map F), σ.mass_comap]
  refine ⟨(σ.comap F).isNorm, fun A f δ b s u => ?_, fun A f δ b s u => ?_⟩
  · obtain ⟨L, i, w, l, d⟩ := h.colimit (fun n => F.obj (A n)) (fun n => F.map (f n)) b s fun n => (c ..).1 (u n)
    have e := F.objObjPreimageIso L
    refine ⟨_, fun n => F.preimage (i n ≫ e.inv), fun n => F.map_injective (by simp [← w n]), fun ε p => (l ε p).mono fun n l => ?_, fun E u k => ?_⟩
    · simpa [c] using σ.isNorm.coneLE_comp l (σ.isNorm.coneLE_of_isIso e.inv)
    obtain ⟨v, k⟩ := d _ (fun n => F.map (u n)) fun n => by simp [← k n]
    exact ⟨F.preimage (e.hom ≫ v), fun n => F.map_injective (by simp [k])⟩
  · obtain ⟨L, i, w, l, d⟩ := h.limit (fun n => F.obj (A n)) (fun n => F.map (f n)) b s fun n => (c ..).1 (u n)
    have e := F.objObjPreimageIso L
    refine ⟨_, fun n => F.preimage (e.hom ≫ i n), fun n => F.map_injective (by simp [w]), fun ε p => (l ε p).mono fun n l => ?_, fun E u k => ?_⟩
    · simpa [c] using σ.isNorm.coneLE_comp (σ.isNorm.coneLE_of_isIso e.hom) l
    obtain ⟨v, k⟩ := d _ (fun n => F.map (u n)) fun n => by simp [← k n]
    exact ⟨F.preimage (v ≫ e.inv), fun n => F.map_injective (by simp [k])⟩

theorem good_comap {s s' : Setting r} {σ : Stability s'.D} {z K} (h : Regular.Good σ z K) (F : s.D ⥤ s'.D) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence]
    (tw : ∀ a X, Nonempty ((s'.T a).obj (F.obj X) ≅ F.obj ((s.T a).obj X))) (χ : ∀ X, s'.χ (F.obj X) = s.χ X) : Regular.Good (σ.comap F) z K where
  Z X := χ X ▸ h.Z _
  complete := isComplete_comap F h.complete
  norm := h.norm
  bound X := by simpa [χ] using h.bound (F.obj X)
  rough := let ⟨β, l, ε, p, t⟩ := h.rough; ⟨β, l, ε, p, fun a k =>
    ⟨fun _ X b => ((t a k).below (E := F.obj X) b).of_iso (tw a X).some, fun _ X b => ((t a k).above (E := F.obj X) b).of_iso (tw a X).some⟩⟩

def h₀ (X : 𝔸.Mod R) : ℝ := (X.obj.hl 0 0).toReal

theorem h₀_shift (X : 𝔸.Mod R) (j : ℤ) : h₀ (X⟦j⟧) = (X.obj.hl 0 j).toReal := by simp [h₀, cohomologyLength_congr₂ (FinPart.shiftIso X j)]

theorem isLength_h₀ (d : Divisible 𝔸) : IsLength (s := d.setting R one_pos) h₀ := by
  have fin {X Y : 𝔸.Mod R} (f : X ⟶ Y) := ne_top_of_le_ne_top (cohomologyLength_ne_top₂ Y.2 0 0) (hrank_le_tgt f.hom 0 0)
  have eq {X Y Z : 𝔸.Mod R} {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) : h₀ Y = _ :=
    (congrArg _ (cohomologyLength_eq_hrank_add (FinPart.isTri_iff.1 t) 0 0)).trans (ENNReal.toReal_add (fin f) (fin g))
  have key {X Y Z : 𝔸.Mod R} (t : IsExt X Y Z) : h₀ Y ≤ h₀ X + h₀ Z ∧ h₀ X + h₀ Z ≤ h₀ Y + h₀ (X⟦(1 : ℤ)⟧) + h₀ (Z⟦(-1 : ℤ)⟧) := by
    obtain ⟨_, _, t⟩ := t
    obtain ⟨f, a⟩ := t.rot; obtain ⟨g, b⟩ := a.rot; obtain ⟨u, c⟩ := t.inv; obtain ⟨v, d⟩ := c.inv
    have p {X Y : 𝔸.Mod R} (f : X ⟶ Y) := (hrank f.hom 0 0).toReal_nonneg
    constructor <;> linarith [eq t, eq a, eq b, eq c, eq d, p f, p g, p u, p v]
  exact ⟨fun _ => ENNReal.toReal_nonneg, fun z => congrArg ENNReal.toReal (Large.isZero_iff.1 (FinPart.isZero_iff.1 z) 0 0), (key · |>.1), (key · |>.2)⟩

theorem total_stray (X : 𝔸.Mod R) : Total (fun j => |(X.obj.hl 0 j).toReal - if j = 0 then X.obj.chi 0 else 0|) (2 * stray 0 X) := by
  have h : Total (fun j => if j = 0 then 0 else (X.obj.hl 0 j).toReal) (stray 0 X) := fun J => by
    have fin : ∑' j, (if j = 0 then 0 else X.obj.hl 0 j) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.tsum_le_tsum fun j => by split <;> simp).trans (tsum_le X 0))
    simpa [stray, ENNReal.toReal_sum fun j _ => ENNReal.ne_top_of_tsum_ne_top fin j, apply_ite ENNReal.toReal] using ENNReal.toReal_mono fin (ENNReal.sum_le_tsum J)
  refine (h.add (.single (e := stray 0 X) (by simpa using h ∅))).mono fun j => ?_
  obtain rfl | n := eq_or_ne j 0; swap; simp [n]
  obtain ⟨N, z⟩ := exists_degrees X.2 0
  rw [chi, finsum_eq_sum_of_support_subset (s := .Icc (-N : ℤ) N) _ fun j m => Finset.mem_Icc.2 (abs_le.1 (not_lt.1 fun l => m (by simp [z j l]))),
    ← Finset.add_sum_erase _ _ (a := 0) (by simp)]
  simp only [ite_true, Int.negOnePow_zero, Units.val_one, Int.cast_one, zpow_zero, one_mul, one_smul, sub_add_cancel_left, abs_neg, zero_add]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j m => by simp [Finset.ne_of_mem_erase m]).trans (h _))

def Levels.Centred (l : Levels 𝔸) (z : CentralCharge r) (σ : Stability (l.divisible.setting R one_pos).D) : Prop := (∀ v, der v = 0 → z v = v 0) ∧
  ∀ X : 𝔸.Mod R, (∀ᶠ a in atTop, ∀ j ≠ 0, X.obj.hl (l.deg a) j = 0) → ∀ᶠ a in atTop, σ.Between (-1) 1 (((l.divisible.setting R one_pos).T a).obj X)

theorem Levels.exists_base [NeZero r] (l : Levels 𝔸) (s : Scale r) (v : 1 ≤ s.v) (moment : 0 < ∑ n, (s.coef n).im * n.1)
    (std : ∀ 𝔸' : Axes 𝒜 r, (∀ n ≥ l.g, 𝔸'.Good (selfMod 𝒜) (n • 𝔸'.h)) → ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ σ : Stability (𝔸'.Mod R), Standard s σ)
    {δ : ℝ} (pos : 0 < δ) (E : Finset ℚ) (E0 : ∀ e ∈ E, 0 < e) : ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0,
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ σ : Stability (l.divisible.setting R one_pos).D, Regular.Good σ z K ∧ (∀ e ∈ E, Sees σ e W h₀) ∧
      l.Centred z σ ∧ ∀ X : 𝔸.Mod R, σ.mass X ≤ K * ‖X‖ ∧ ‖X‖ ≤ K * σ.mass X := by
  have N0 := Shear.sum_re_coef_pos s; have C1 := s.one_le_C
  obtain ⟨m₀, far⟩ := eventually_atTop.1 ((Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ)).eventually_all.2 fun n _ =>
    ((tendsto_arg (r := r) (s.point - n)).eventually_lt_const one_half_pos).and ((tendsto_arg (r := r) (starRingEnd ℂ (1 + n - s.point))).eventually_lt_const one_half_pos))
  obtain ⟨L, L0, near, hm⟩ : ∃ L > (0 : ℚ), dist (scaled s (L : ℝ)⁻¹) (charge r 1) < δ ∧ ∀ e ∈ E, ∃ m ≥ m₀, L * e = m := by
    obtain ⟨n, a, b⟩ := ((factorial_tendsto_atTop.eventually (Metric.tendsto_nhds.1 ((tendsto_scaled s).comp tendsto_inv_atTop_nhds_zero_nat) δ pos)).and
      (E.eventually_all.2 fun e _ => eventually_ge_atTop (e.den * (m₀ + 1)))).exists
    refine ⟨n.factorial, by positivity, by simpa using a, fun e m => ?_⟩
    obtain ⟨k, h⟩ := Nat.dvd_factorial (by positivity) (b e m)
    have p := Rat.num_pos.2 (E0 e m); have q := e.mul_den_eq_num
    lift e.num to ℕ using p.le with a
    exact ⟨(m₀ + 1) * (k * a), m₀.le_succ.trans (Nat.le_mul_of_pos_right _ (mul_pos (Nat.pos_of_mul_pos_left (h ▸ n.factorial_pos)) (by omega))),
      by rw [h]; push_cast at q ⊢; rw [← q]; ring⟩
  choose! m big hm using hm
  obtain ⟨𝔸', deg, no, no', reg⟩ := l.axes L⁻¹ (inv_pos.2 L0)
  let d : Divisible 𝔸' := ⟨l.deg.comp (.mulLeft L⁻¹), by simp [deg], fun a p =>
    (l.divisible.sections _ (mul_pos (inv_pos.2 L0) p)).imp fun _ k => ⟨k.1, fun i => pow_mem_of_noZero (𝔸'.central i) (no' i) k.2⟩⟩
  have same (a) : d.deg (L * a) = l.divisible.deg (1 * a) := congrArg l.deg (by simp [L0.ne'])
  obtain ⟨K₀, K0, good⟩ := good_standard s v L0
  obtain ⟨C, up⟩ := exists_norm_le 𝔸 𝔸'
  obtain ⟨C', down⟩ := exists_norm_le 𝔸' 𝔸
  obtain ⟨K, k₀, k₁, k₂⟩ := ((eventually_ge_atTop K₀).and ((eventually_ge_atTop ((∑ n, (s.coef n).re)⁻¹ * s.C * C)).and
    (eventually_ge_atTop (C' * s.C * ∑ n, (s.coef n).re)))).exists
  obtain ⟨W, W0, hW⟩ := ((eventually_ge_atTop (0 : ℝ)).and (E.eventually_all.2 fun e _ =>
    (eventually_ge_atTop (rowBound r (-m e) : ℝ)).and (eventually_ge_atTop (rowBound r (m e) : ℝ)))).exists
  refine ⟨_, near, admissible_scaled moment L0, K, K0.trans_le k₀, 2 * W * s.C * ∑ n, (s.coef n).re, by positivity, fun R _ _ _ => ?_⟩
  obtain ⟨σ, st⟩ := std 𝔸' reg R
  obtain ⟨F, _, _, _, hl, tw⟩ := exists_equivalence R no no'
  refine ⟨(σ.scale _ (inv_pos.2 N0)).comap F, good_mono (good_comap (s := l.divisible.setting R one_pos) (good d st) F (fun a X => ?_) fun X => ?_) k₀, fun e mem Y => ?_,
    ⟨fun v z => ?_, fun X z => ?_⟩, fun X => ?_⟩
  · exact ⟨(tw _ X).some ≪≫ F.mapIso (ObjectProperty.isoMk _ (eqToIso (congrArg (fun g => (𝔸.twist R g).obj X.obj) (same a))))⟩
  · refine congrArg (jet r) (eq_of_eval_intCast_eq fun n => ?_)
    rw [← Rat.cast_intCast]
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← Rat.cast_mul, ← (d.exists_poly _).choose_spec.2,
      ← (l.divisible.exists_poly _).choose_spec.2]
    simp only [chi, hl, same]
  · have c (a θ g) (k : l.divisible.deg (1 * a) = g) := have c := cuts_twist (l.divisible.setting R one_pos) ((σ.scale _ (inv_pos.2 N0)).comap F) a θ Y
      show σ.Cuts θ _ ((FinPart.map (𝔸'.twist R g)).obj (F.obj Y)) _ from ⟨k ▸ (c.1.map F).iso₂ (tw _ Y).some.symm, c.2, c.3⟩
    have k : l.divisible.deg (1 * e) = m e • 𝔸'.h := by rw [← same, hm e mem, ← d.one, ← map_nsmul, nsmul_one]
    have le := stray_le st (far _ (big e mem)) (c e _ _ k) (c (-e) _ _ (by rw [mul_neg, map_neg, k]))
    have chi : (l.divisible.setting R one_pos).χ Y 0 = (F.obj Y).obj.chi 0 := by simpa [Regular.move, chi, hl] using l.divisible.move_χ one_pos Y 0
    refine (total_stray (F.obj Y)).mono (fun j => by rw [chi, hl]; exact (congrArg (|· - _|) (h₀_shift Y j)).le) ?_
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zero_sub, zero_add] at le
    simp only [Stability.mass_comap, σ.mass_scale, ← mul_add, mul_assoc, mul_inv_cancel_left₀ N0.ne']
    rw [mul_add, mul_add]
    exact mul_le_mul_of_nonneg_left (le.trans (add_le_add (mul_le_mul (hW e mem).1 (st.norm_le _) (by simp) W0) (mul_le_mul (hW e mem).2 (st.norm_le _) (by simp) W0)))
      zero_le_two
  · simp only [scaled_apply, Regular.move, quot_eq (v := v) _ (by simp [z]), z, smul_zero, add_zero, ← Finset.sum_mul, sum_eq, ← Complex.ofReal_mul,
      inv_mul_cancel_left₀ N0.ne']
  · filter_upwards [(Finset.Icc s.b₀ s.b₁).eventually_all.2 fun n _ => (tendsto_atTop_add_const_left _ (n • L⁻¹) tendsto_id).eventually z] with a z
    have zero {J : Set ℤ} (n : 0 ∉ J) : (F.obj (((l.divisible.setting R one_pos).T a).obj X)).obj.hsum s J = 0 :=
      Finset.sum_eq_zero fun k m => ENNReal.tsum_eq_zero.2 fun j => by
        have := z k m j (ne_of_mem_of_not_mem j.2 n); rw [map_add, map_zsmul] at this; simpa [hl, deg, Levels.divisible] using this
    exact ⟨show σ.above _ _ from (σ.mass_lo_eq_zero.1 (le_antisymm ((st.mass_lo_le _).trans (by rw [zero (by simp)]; simp)) (σ.mass_nonneg _))).mono (by linarith only [s.le]),
      show σ.below _ _ from (σ.mass_hi_eq_zero.1 (le_antisymm ((st.mass_hi_le _).trans (by rw [zero (by simp)]; simp)) (σ.mass_nonneg _))).mono (by linarith only [s.le])⟩
  · have := FinPart.norm_nonneg X; have := σ.mass_nonneg (F.obj X)
    simp only [Stability.mass_comap, σ.mass_scale]
    exact ⟨by grw [st.mass_le, up R X _ (hl X), ← k₁]; linarith only,
      by grw [down R (F.obj X) X fun _ _ => (hl ..).symm, st.norm_le, ← k₂]; exact le_of_eq (by field_simp)⟩

end FormsAsCovers.Hall.Angles.Ordinary
