import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Chart
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Length
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Filter Topology Set
open FormsAsCovers.Infinity.Unit (FlatJet flatJets jet jet_eq jet_add jet_comp jet_const_mul hasFDerivAt_two slideMap periodMap spin)
open Norm (Fn derivLinearMap Size lower by₁)
open scoped ContDiff ComplexConjugate Matrix

variable {n : ℕ} {x y : Point n} {h : Point n → ℝ} {w : ℝ}

theorem master_flat [NeZero n] {R ρ K c M₀} (m : Unit.Master n R ρ K c M₀) (hp : x.2.1 ≠ 0) (hα : x.2.2 ≠ 0) (hw : HasWeight w h) (s : ContDiffAt ℝ 2 h x)
    (flat : FlatJet x (jet h x)) {ε} (z : 0 < ε) : ∃ N ∈ 𝓝 x, ∃ M₁, ∀ M ≥ M₁, LeafDominates M (leafPatch n R ρ ∩ saturate N) (fun x => ε * polar K x) h := by
  obtain ⟨χ⟩ := Unit.exists_chart hp hα
  have key (k : ℝ) := χ.touch_flat m hp hα (h := fun y => k * h y) (κ := k * w) (fun c d e y ne => by simp only [hw c d e y ne]; ring) (contDiffAt_const.mul s)
    (by rw [jet_const_mul s]; exact (flatJets x).smul_mem k flat) z
  obtain ⟨V, hV, ev⟩ := (eventually_curry_iff.1 ((key 1).and (key (-1)))).exists_mem_of_smallSets
  refine ⟨_, Unit.continuousAt_coords hp hV, eventually_atTop.1 (ev.mono fun M t => Unit.dominates_of_touch fun k hk =>
    Unit.Touch.subset ?_ (inter_subset_inter_right _ (Unit.saturate_subset V)))⟩
  obtain rfl | rfl := eq_or_eq_neg_of_abs_eq hk
  exacts [t.1, t.2]

theorem flatJet_move {g γ} (s : ContDiffAt ℝ 2 h (move g γ x)) (f : FlatJet (move g γ x) (jet h (move g γ x))) : FlatJet x (jet (fun y => h (move g γ y)) x) := by
  let A := (moveContinuousLinearMap₂ g γ).restrictScalars ℝ
  obtain ⟨d₁, d₂⟩ := hasFDerivAt_two s
  have e := jet_eq (f := fun y => h (move g γ y)) (x := x) (((A.continuous.tendsto x).eventually d₁).mono fun y d => d.comp y A.hasFDerivAt)
    ((HasFDerivAt.comp (f := A) x d₂ A.hasFDerivAt).clm_comp (hasFDerivAt_const A x))
  have e₁ (u) : (jet (fun y => h (move g γ y)) x).1 u = (jet h (move g γ x)).1 (moveContinuousLinearMap₂ g γ u) := by rw [e]; rfl
  have e₂ (u v) : (jet (fun y => h (move g γ y)) x).2 u v = (jet h (move g γ x)).2 (moveContinuousLinearMap₂ g γ u) (moveContinuousLinearMap₂ g γ v) := by rw [e]; simp [jet, A]
  have per (v) : moveContinuousLinearMap₂ g γ (periodMap n v) = periodMap n (g *ᵥ v.1, v.2 ᵥ* γ) := by simp [moveContinuousLinearMap₂, move, Unit.periodMap_apply]
  have sl (v) : moveContinuousLinearMap₂ g γ (slideMap x v) = slideMap (move g γ x) (g *ᵥ v.1, v.2 ᵥ* γ) := Prod.ext
    (show g * (Matrix.vecMulVec v.1 x.2.2 + .vecMulVec x.2.1 v.2) * γ = .vecMulVec (g *ᵥ v.1) (x.2.2 ᵥ* γ) + .vecMulVec (g *ᵥ x.2.1) (v.2 ᵥ* γ) by
      simp only [mul_add, add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]) (by simp [moveContinuousLinearMap₂, move, Unit.slideMap_apply])
  have sp (c d u) : moveContinuousLinearMap₂ g γ (spin c d u) = spin c d (moveContinuousLinearMap₂ g γ u) := by simp [moveContinuousLinearMap₂, move, Unit.spin_apply, Matrix.mulVec_smul, Matrix.smul_vecMul]
  constructor <;> simp only [e₁, e₂, (moveContinuousLinearMap₂ g γ).map_smul, per, sl, sp] <;> intros
  exacts [f.1 .., f.2 .., f.3 .., f.4 _ _ ‹_› ‹_›, f.5 _ _ ‹_› _]

theorem ext_jet {J K : Unit.Jets (Point n)} (a : ∀ u, J.1 u = K.1 u) (b : ∀ u v, J.2 u v = K.2 u v) : J = K :=
  Prod.ext (ContinuousLinearMap.ext a) (ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext (b u))

theorem jet_square (s : ContDiffAt ℝ 2 h x) : jet (fun y => (h y - h x) ^ 2) x = (2 : ℝ) • Unit.square (fderiv ℝ h x) := by
  rw [jet_comp s (u := fun s => (s - h x) ^ 2) (u' := fun s => 2 * (s - h x)) (c := 2)
    (.of_forall fun s => by simpa using ((hasDerivAt_id s).sub_const (h x)).fun_pow 2) (by simpa using ((hasDerivAt_id (h x)).sub_const (h x)).const_mul 2)]
  exact ext_jet (by simp [jet]) (by simp [jet])

theorem exists_coefficients {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι] (A : V →ₗ[ℂ] ι → ℂ) (f : V →ₗ[ℂ] ℂ) {B : ℝ} (B0 : 0 ≤ B)
    (h : ∀ v, ‖f v‖ ≤ B * ‖A v‖) : ∃ c : ι → ℂ, (∀ j, ‖c j‖ ≤ B) ∧ ∀ v, f v = ∑ j, c j * A v j := by
  classical
  obtain ⟨g, e⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have e (w) : A (g w) = w := congrArg Subtype.val (LinearMap.congr_fun e w)
  obtain ⟨F, ext, norm⟩ := exists_extension_norm_eq A.range ((f ∘ₗ g).mkContinuous B fun w => (h _).trans_eq (by rw [e]; rfl))
  refine ⟨fun j => F (Pi.single j 1), fun j => ?_, fun v => ?_⟩
  · simpa [Pi.norm_single] using F.le_of_opNorm_le (norm.trans_le (LinearMap.mkContinuous_norm_le _ B0 _)) (Pi.single j 1)
  have : f v = f (g ⟨A v, v, rfl⟩) := by simpa [e, sub_eq_zero] using h (v - g ⟨A v, v, rfl⟩)
  refine this.trans ((ext ⟨A v, v, rfl⟩).symm.trans ?_)
  show F (A v) = _
  conv_lhs => rw [pi_eq_sum_univ' (A v)]
  simp [mul_comm]

def Bounds {ι : Type} (X : ι → Point n → ℝ) (x : Point n) (a b : Vec n × Vec n) (M : ℝ) : Prop := ∀ j, ∀ c : ℂ, ‖c‖ = 1 →
  |fderiv ℝ (X j) x (periodMap n (conj c • a) + slideMap x (c • b))| ≤ M ∧ |fderiv ℝ (X j) x (periodMap n (conj c • b) + slideMap x (c • -a))| ≤ M

def IsCovector (x : Point n) (i : Fin n) (k : Period n → ℂ) (e : Bool) (v : Idx n → ℂ) : Prop :=
  v ∈ Norm.horizontal x ∧ ∀ s j, j ≠ .inl i → v (Newton.idx s j) = if s = e then Newton.tw e (k j) else 0

open Newton in
theorem isCovector_lower {i} (ne : x.2.1 i ≠ 0) (e k) : IsCovector x i (Pi.single k 1) e (Norm.lower x i (idx e k)) :=
  ⟨Norm.mem_horizontal.2 fun s => by
    cases e <;> cases s <;> simp [Norm.lower, idx, tw, Pi.single_apply, mul_sub, -Fintype.sum_sum_type, euler, mul_div_cancel₀, ne],
    fun s j z => by cases e <;> cases s <;> simp [Norm.lower, idx, tw, Pi.single_apply, z]⟩

open Newton in
theorem size_of_bounds {ι : Type} [Fintype ι] {S} (X : ι → Fn n) (mem : ∀ j s, derivLinearMap x s (X j) ∈ S) {i} (ne : x.2.1 i ≠ 0) {k : Period n → ℂ} {B : ℝ} (B0 : 0 ≤ B)
    (h : ∀ a b M, a.1 i = 0 → b.1 i = 0 → 0 ≤ M → Bounds (X · |>.1) x a b M → ‖k ⬝ᵥ Sum.elim a.1 a.2‖ ≤ B * M) {e v} (hv : IsCovector x i k e v) :
    Size S 1 (by₁ v exteriorUnit) (4 * Fintype.card ι * B) := by
  classical
  let W : Submodule ℂ (Idx n → ℂ) := ⨅ e, LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (idx e (.inl i)))
  have mW {t} : t ∈ W ↔ ∀ e, t (idx e (.inl i)) = 0 := Submodule.mem_iInf _
  obtain ⟨c, le, eq⟩ := exists_coefficients (V := W) (.pi fun j : ι × Bool => (dotProductBilin ℂ ℂ).flip (derivLinearMap x j.2 (X j.1)) ∘ₗ W.subtype)
    ((dotProductBilin ℂ ℂ).flip v ∘ₗ W.subtype) (B := B * 2) (by positivity) fun ⟨t, m⟩ => by
      have val : ‖t ⬝ᵥ v‖ = ‖k ⬝ᵥ fun j => tw e (t (idx e j))‖ := by
        have each (s j) : t (idx s j) * v (idx s j) = if s = e then tw e (k j) * t (idx s j) else 0 := by
          obtain rfl | z := eq_or_ne j (.inl i)
          exacts [by simp [mW.1 m s], by simp [hv.2 s j z, mul_comm]]
        rw [show t ⬝ᵥ v = ∑ j, t (idx false j) * v (idx false j) + ∑ j, t (idx true j) * v (idx true j) from Fintype.sum_sum_type _]
        simp only [each]
        cases e; exacts [by simp [tw, dotProduct], (Complex.norm_conj _).symm.trans (congrArg norm (by simp [tw, dotProduct]))]
      let a : Vec n × Vec n := (fun j => t (.inl (.inl j)), fun j => t (.inl (.inr j)))
      let b : Vec n × Vec n := (fun j => conj (t (.inr (.inl j))), fun j => conj (t (.inr (.inr j))))
      have re (f : Fn n) (c : ℂ) (u v) : fderiv ℝ f.1 x (c • u + conj c • v) = 2 * (c * (wirtingerDeriv false (Norm.cx f) x u + wirtingerDeriv true (Norm.cx f) x v)).re := by
        have d : fderiv ℝ (Norm.cx f) x = _ := (Complex.ofRealCLM.hasFDerivAt.comp x (Norm.diff f.2.1).hasFDerivAt).fderiv
        have s (c : ℂ) (u : Point n) : c • u = c.re • u + c.im • Complex.I • u := by simp [← Complex.coe_smul, smul_smul, ← add_smul]
        rw [s c, s (conj c)]; simp [wirtingerDeriv, d, tw]; ring
      have dot (s f) : t ⬝ᵥ derivLinearMap x s f = ∑ e, wirtingerDeriv e (Norm.cx f) x _ := .trans (by
        simp only [dotProduct, Fintype.sum_bool, Fintype.sum_sum_type (α₁ := Period n), tw, Complex.conj_conj]; exact add_comm ..)
        (Finset.sum_congr rfl fun e _ => Norm.sum_tw_mul_der_eq_wirtinger s e (fun a => tw e (t (idx e a))) _ x)
      have dot₁ (f) : t ⬝ᵥ derivLinearMap x false f = wirtingerDeriv false (Norm.cx f) x (periodMap n a) + wirtingerDeriv true (Norm.cx f) x (slideMap x b) := by
        rw [dot, Fintype.sum_bool, add_comm]; congr 2; exact Prod.ext (one_smul ℂ _) rfl
      have dot₂ (f) : t ⬝ᵥ derivLinearMap x true f = wirtingerDeriv false (Norm.cx f) x (slideMap x (-a)) + wirtingerDeriv true (Norm.cx f) x (periodMap n b) := by
        rw [dot, Fintype.sum_bool, add_comm, map_neg]; congr 2; exact Prod.ext (neg_one_smul ℂ _) neg_zero.symm
      have key : Bounds (X · |>.1) x a b (2 * ‖fun j : ι × Bool => t ⬝ᵥ derivLinearMap x j.2 (X j.1)‖) := fun j c c1 => by
        have le (s) (c : ℂ) (c1 : ‖c‖ = 1) : |2 * (c * t ⬝ᵥ derivLinearMap x s (X j)).re| ≤ 2 * ‖fun j : ι × Bool => t ⬝ᵥ derivLinearMap x j.2 (X j.1)‖ := by
          grw [abs_mul, abs_two, Complex.abs_re_le_norm, norm_mul, c1, one_mul, ← norm_le_pi_norm (fun j : ι × Bool => t ⬝ᵥ derivLinearMap x j.2 (X j.1)) (j, s)]
        constructor
        · simpa only [dot₁, ← re, map_smul, Complex.conj_conj] using le false (conj c) (by simpa)
        · rw [add_comm]; simpa only [dot₂, ← re, map_smul] using le true c c1
      have a0 : a.1 i = 0 := mW.1 m false
      have b0 : b.1 i = 0 := (map_eq_zero conj).2 (mW.1 m true)
      rw [mul_assoc]
      cases e
      · exact le_of_eq_of_le (val.trans (by congr 2; ext (_ | _) <;> rfl)) (h a b _ a0 b0 (by positivity) key)
      exact le_of_eq_of_le (val.trans (by congr 2; ext (_ | _) <;> rfl)) (h b (-a) _ b0 (by simp [a0]) (by positivity) fun j c c1 =>
        ⟨(key j c c1).2, by simpa only [map_neg conj, neg_smul, smul_neg] using! (key j (-c) (by simpa)).1⟩)
  have : v = ∑ j, c j • derivLinearMap x j.2 (X j.1) := by
    rw [← sub_eq_zero]
    have hor : v - ∑ j, c j • derivLinearMap x j.2 (X j.1) ∈ Norm.horizontal x := sub_mem hv.1
      (sum_mem fun j _ => Submodule.smul_mem _ _ (Norm.der_mem (Norm.smooth _) (Norm.phase_invariant _) _))
    have off (a) (no : ∀ e, a ≠ idx e (.inl i)) : (v - ∑ j, c j • derivLinearMap x j.2 (X j.1)) a = 0 := by
      simpa [sub_eq_zero] using eq ⟨Pi.single a 1, mW.2 fun e => Pi.single_eq_of_ne' (no e) _⟩
    generalize v - _ = v at hor off
    refine funext fun a => by_contra fun z => z (off a fun e q => z ?_)
    have := Norm.mem_horizontal.1 hor e
    rw [Finset.sum_eq_single (.inl i) (fun b _ ne => mul_eq_zero_of_right _ (off _ fun e' => by cases e <;> cases e' <;> simp [idx, ne])) (by simp)] at this
    simpa [q, euler, ne] using this
  have sum (s : Finset (ι × Bool)) : Size S 1 (by₁ (∑ j ∈ s, c j • derivLinearMap x j.2 (X j.1)) exteriorUnit) (s.card * (B * 2)) := by
    induction s using Finset.cons_induction with
    | empty => simpa using Size.zero
    | cons j s m ih =>
      rw [Finset.sum_cons, map_add, map_smul]
      exact .add (.prod (c j) [_] rfl (by simpa using mem ..)) ih (by simp only [Finset.card_cons]; push_cast; linarith [le j])
  convert this ▸ sum .univ using 1; simp; ring

namespace Labels

variable {P : Type} [Divisors P] (L : Labels n P) {H H' : P → ℝ} {u v : P → Point n → ℝ}

def Loc (x : Point n) (u : P → Point n → ℝ) : Prop :=
  ∃ M ≠ 0, ∃ O ∈ 𝓝 (invar x), ∀ κ, ∃ v, IsConvex v ∧ ∀ p y, L.HasLabelModulo M κ p y → invar y ∈ O → v p = u p y

def Flat (H : P → ℝ) (x : Point n) : Prop :=
  ∀ w h, HasWeight w h → ContDiffAt ℝ 2 h x → FlatJet x (jet h x) → ∀ ε > 0, L.Loc x fun p y => ε * H p + L.z p * h y

def Short (H : P → ℝ) (x : Point n) (X : Point n → ℝ) : Prop :=
  ∃ f : Fn n, fderiv ℝ f.1 x = fderiv ℝ X x ∧ L.Loc x fun p y => H p - L.z p * (f.1 y - f.1 x) ^ 2

variable {L}

theorem Loc.of_convex (c : IsConvex H) : L.Loc x fun p _ => H p := ⟨1, one_ne_zero, _, univ_mem, fun _ => ⟨H, c, fun _ _ _ _ => rfl⟩⟩

theorem Loc.add : L.Loc x u → L.Loc x v → L.Loc x fun p y => u p y + v p y
  | ⟨M, z, _, o, a⟩, ⟨N, z', _, o', b⟩ => ⟨M * N, mul_ne_zero z z', _, inter_mem o o', fun κ =>
    let ⟨_, c, e⟩ := a κ; let ⟨_, c', e'⟩ := b κ
    ⟨_, c.add c', fun p y on m => by
      rw [e p y (on.mono (dvd_mul_right ..) (mul_ne_zero z z')) m.1, e' p y (on.mono (dvd_mul_left ..) (mul_ne_zero z z')) m.2]⟩⟩

theorem Loc.mul {c : ℝ} (p : 0 ≤ c) : L.Loc x u → L.Loc x fun p y => c * u p y
  | ⟨M, z, O, o, a⟩ => ⟨M, z, O, o, fun κ => let ⟨_, k, e⟩ := a κ; ⟨_, k.const_mul p, fun p y on m => by rw [e p y on m]⟩⟩

theorem Loc.congr (h : L.Loc x u) (e : ∀ p y, u p y = v p y) : L.Loc x v := funext₂ e ▸ h

theorem Flat.short (flat : L.Flat H x) {a} (ne : outerProductEntry x a ≠ 0) {X : Point n → ℝ} (ph : IsUnitScalingInvariant X) (s : ContDiffAt ℝ 2 X x) (hw : HasWeight w h)
    (sh : ContDiffAt ℝ 2 h x) (fh : FlatJet x (jet h x)) (loc : L.Loc x fun p y => 2⁻¹ * H p - L.z p * ((X y - X x) ^ 2 + h y)) : L.Short H x X := by
  have eq {y} (ne : outerProductEntry y a ≠ 0) : X (sect a (invar y)) = X y := let ⟨c, d, one, e⟩ := exists_sect ne; e ▸ ph c d one y
  obtain ⟨c, d, one, e⟩ := exists_sect ne
  obtain ⟨c0, d0⟩ := mul_ne_zero_iff.1 (norm_ne_zero_iff.1 (one ▸ one_ne_zero : ‖c * d‖ ≠ 0))
  have diff : DifferentiableAt ℝ (X ∘ rescale c⁻¹ d⁻¹ ∘ sect a) (invar x) :=
    .comp _ (by simpa [e, rescale, c0, d0] using s.differentiableAt two_ne_zero)
      (.comp _ (by unfold rescale; fun_prop) ((contDiffAt_sect (k := 1) (invar_pos.2 ne)).differentiableAt one_ne_zero))
  obtain ⟨ℓ, diff⟩ := diff
  let f : Fn n := ⟨ℓ ∘ invar, ℓ.contDiff.comp contDiff_invar, fun c d e y => congrArg ℓ (phase_invariant_invar c d e y)⟩
  have di := (Norm.diff (x := x) contDiff_invar).hasFDerivAt
  have same : fderiv ℝ f.1 x = fderiv ℝ X x := (ℓ.hasFDerivAt.comp x di).fderiv.trans ((diff.comp x di).congr_of_eventuallyEq
    ((di.continuousAt.eventually (eventually_pos ne)).mono fun y p =>
      ((ph _ _ (by rw [← mul_inv, norm_inv, one, inv_one]) _).trans (eq (invar_pos.1 p))).symm)).fderiv.symm
  have sf : ContDiffAt ℝ 2 f.1 x := f.2.1.contDiffAt.of_le (by norm_cast)
  have s₁ := (s.sub (contDiffAt_const (c := X x))).pow 2; have s₂ := (sf.sub (contDiffAt_const (c := f.1 x))).pow 2
  refine ⟨f, same, (loc.add (flat w (fun y => (X y - X x) ^ 2 + -1 * (f.1 y - f.1 x) ^ 2 + h y)
    (fun c d e y p => by simp only [ph c d e, f.2.2 c d e, hw c d e y p, add_assoc]) ((s₁.add (contDiffAt_const.mul s₂)).add sh) ?_ 2⁻¹ (by norm_num))).congr
    fun _ _ => by ring⟩
  rw [jet_add (s₁.add (contDiffAt_const.mul s₂)) sh, jet_add s₁ (contDiffAt_const.mul s₂), jet_const_mul s₂, jet_square s, jet_square sf, same]
  convert fh using 1; exact ext_jet (by simp) (by simp)

variable (L) [NeZero n]

theorem eventually_flat : ∃ y₀ > 0, ∀ᶠ H in large P, ∀ x : Point n, x.2.1 ≠ 0 → x.2.2 ≠ 0 → detAt x ≠ 0 → ‖yAt x‖ ≤ y₀ → L.Flat H x := by
  obtain ⟨ρ, K, c, M₀, m⟩ := Unit.exists_master n 2
  have conv : LeafConvex (M₀ + 1) (leafPatch n 2 ρ) (polar K) := (m.touch _ M₀.le_succ le_rfl one_pos (k := 0) (by simp)
    (m.mild_of_jet (f := fun _ _ => 0) le_rfl fun _ _ => (Unit.Jet.const _ 0).mono (by simpa using m.gap_pos.le))).congr (g := fun _ => polar K) (by simp)
  obtain ⟨C, global⟩ := L.convex M₀.succ_ne_zero conv (weight_polar K)
  obtain ⟨δ, δ0, close⟩ := exists_close n m.pos
  obtain ⟨y₀, y0, C', frame⟩ := exists_frame n (half_pos δ0)
  obtain ⟨T, count, cover⟩ := TopologicalSpace.isOpen_iUnion_countable (fun F : {F : Frame n // ∃ R ≥ 2, F.EntriesBoundedBy₄ R} =>
    (fun x => invar (F.1.map x)) ⁻¹' Metric.ball (invar (((1 : Matrix (Fin n) (Fin n) ℂ), 0, 0) : Point n)) δ)
    fun F => Metric.isOpen_ball.preimage ((contDiff_invar (k := 0)).continuous.comp (moveContinuousLinearMap₂ _ _).continuous)
  have := count.to_subtype
  choose V cV _ eV using fun i : T × ℕ => global _ i.1.1.2.choose_spec.1 _ i.2 i.1.1.2.choose_spec.2
  refine ⟨y₀, y0, (eventually_absorbs cV).mono fun H all x hp hα det small w h hw s flat ε ε0 => ?_⟩
  obtain ⟨R, R2, within⟩ := ((eventually_ge_atTop 2).and (eventually_within det hp)).exists
  obtain ⟨F, le, cl⟩ := frame R R2 x within small
  obtain ⟨⟨F, R, R2, le⟩, mem, near⟩ := mem_iUnion₂.1 ((Set.ext_iff.1 cover x).2 (mem_iUnion.2 ⟨⟨F, max 2 (R ^ C'), le_max_left _ _, le.mono (le_max_right ..)⟩,
    mem_ball_iff_norm.2 (lt_of_le_of_lt cl (half_lt_self δ0))⟩))
  obtain ⟨D, lt⟩ := L.key_lt
  obtain ⟨B, B0, above⟩ := ((eventually_gt_atTop 0).and ((Finset.range (((M₀ + 1) * F.d) ^ D)).eventually_all.2 fun j _ =>
    let ⟨c, c0, k⟩ := all (⟨_, mem⟩, j)
    (eventually_ge_atTop c).mono fun B l => show IsConvex fun p => B * H p - V (⟨_, mem⟩, j) p from
      (k.add ((k.add (cV (⟨_, mem⟩, j))).const_mul (div_nonneg (sub_nonneg.2 l) c0.le))).congr fun _ => by field_simp; ring)).exists
  have hp' : (F.map x).2.1 ≠ 0 := fun z => hp (by rw [← F.back_map x]; simp [Frame.back, move, z])
  have hα' : (F.map x).2.2 ≠ 0 := fun z => hα (by rw [← F.back_map x]; simp [Frame.back, move, z])
  rw [← F.back_map x] at s flat
  have hw' : HasWeight w fun y => h (F.back y) := fun c d e y p => by
    simp only [Frame.back, move_rescale]
    exact hw c d e _ fun (z : (F.back y).2.1 = 0) => p (by rw [← F.map_back y]; simp [Frame.map, move, z])
  obtain ⟨N, o, M, dom⟩ := master_flat m hp' hα' hw' (s.comp _ ((moveContinuousLinearMap₂ _ _).restrictScalars ℝ).contDiff.contDiffAt) (flatJet_move s flat) (div_pos ε0 B0)
  obtain ⟨_, loc⟩ := L.convex M.succ_ne_zero (dom _ M.le_succ).1 (by simpa using weight_comb (weight_polar K) hw' (ε / B) 1)
  obtain ⟨A, -, eA⟩ := exists_linear le.h le.γ
  obtain ⟨a, ne⟩ := exists_uAt hp' hα'
  have z₁ := mul_ne_zero M₀.succ_ne_zero F.ne; have z := mul_ne_zero z₁ (mul_ne_zero M.succ_ne_zero F.ne)
  refine ⟨_, z, _, A.continuous.tendsto' _ _ (eA x) (inter_mem (Metric.isOpen_ball.mem_nhds near) (eventually_saturate ne o)), fun κ => ?_⟩
  obtain ⟨v, cv, -, ev⟩ := loc R R2 F (L.key ((M + 1) * F.d) κ) le
  refine ⟨_, cv.add ((above _ (Finset.mem_range.2 (lt _ z₁ κ))).const_mul (div_pos ε0 B0).le), fun p y on ⟨m₁, m₂⟩ => ?_⟩
  have i := close (F.map y) (mem_ball_iff_norm.1 (eA y ▸ m₁)).le
  obtain ⟨_, a₁, e₁⟩ := on.mono (dvd_mul_right ..) z
  obtain ⟨_, a₂, e₂⟩ := on.mono (dvd_mul_left ..) z
  rw [eV (⟨_, mem⟩, _) _ _ _ a₁ e₁ i, ev _ _ _ a₂ e₂ fun c d e t => ⟨i c d e t, m₂ _ ((phase_invariant_invar c d e _).trans (eA y).symm)⟩]
  simp only [F.back_map]; field_simp; ring

end Labels

end FormsAsCovers.Infinity.Polar
