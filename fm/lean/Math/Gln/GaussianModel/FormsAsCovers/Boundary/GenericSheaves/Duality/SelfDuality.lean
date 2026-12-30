import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.DualLattice
import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.ExchangedCoordinates
import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.LocalAgreement

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open Grand Grand.𝔸 Grand.Limit NumberField Filter Topology FormsAsCovers.Tests FormsAsCovers.Tests.Global Space
open FormsAsCovers.Tube hiding fibre
open FinitePlaceVanishing (sight density density_pos)
open scoped Matrix Matrix.Norms.Operator
open MvPolynomial (X)

variable {n N : ℕ} {P : Type} [Divisors P] {S : Set P} {c c' : P → Chain n} {τ τ' : P → ℝ → ℝ} {D u B B' : S → ℝ} {σ s : ℝ}

def trapezoidBump (s : ℝ) : ℝ := max 0 (min 1 (4 - 12 * |s|))

theorem trapezoidBump_mem_Icc (s) : trapezoidBump s ∈ Set.Icc 0 1 := by simp [trapezoidBump]

theorem trapezoidBump_eq_one (l : |s| ≤ 1 / 4) : trapezoidBump s = 1 := by rw [trapezoidBump, min_eq_left (by linarith)]; simp

theorem exp_spot [NeZero N] (x : Global.Frame n) : (spot (span N x)).exp = density x.1 := by
  rw [spot_span, Real.exp_neg, Real.exp_log (abs_pos.2 x.1.det_ne_zero), density]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] (K : Charts S c τ N) (K' : Charts S c' τ' N) {i j : frames n} {p : S}

theorem spot_flip (x : Global.Frame n) : spot (span N (flip x)) = -spot (span N x) := Real.exp_injective (by rw [Real.exp_neg, exp_spot, exp_spot, density_flip])

abbrev frame (i : frames n) (p : S) : Global.Frame n := move i.1 ((K.patch i).label p)

theorem frame_mem (q : 0 < (K.patch i).e p) : frame K i p ∈ frames n := mul_mem i.2 ((K.isChart i).linear q)

theorem val_frame (q : 0 < (K.patch i).e p) : (frame K i p).1.1 = i.1.1.1 * (Matrix.of ((K.patch i).label p))ᵀ := by rw [← (K.isChart i).frame q]; rfl

theorem le_duration (q : 0 < (K.patch i).e p) : (K.patch i).e p ≤ duration (sight (c p) (frame K i p)) - (c p).zp N := by simpa using (K.isChart i).le q

theorem exists_spot (i) : ∃ w : Weight (Tests.Flat.Label n), ∀ p, 0 < (K.patch i).e p → w ((K.patch i).label p) = spot (K.point i p) := by
  obtain ⟨Q, k, mem⟩ := (K.patch i).isLabel.compact
  have mat : Continuous fun y : Tests.Flat.Label n => (Matrix.of y)ᵀ := Continuous.matrix_transpose continuous_id
  obtain ⟨L, l⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := fun y => spot (span N i.1) + -Real.log (Matrix.of y)ᵀ.det)
    (k.inter_right (isClosed_le (mat.sub (continuous_const (y := 1))).norm (continuous_const (y := 20⁻¹)))) fun y m => by
      have : IsUnit (Matrix.of y)ᵀ := by
        simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one (x := 1 - (Matrix.of y)ᵀ) (by rw [norm_sub_rev]; exact m.2.trans_lt (by norm_num))
      have d : ContDiff ℝ 1 fun y : Tests.Flat.Label n => (Matrix.of y)ᵀ.det := by simp only [Matrix.det_apply', Matrix.transpose_apply, Matrix.of_apply]; fun_prop
      obtain ⟨L, t, a, b⟩ := ((contDiffAt_const (c := spot (span N i.1))).add (d.contDiffAt.log (this.map Matrix.detMonoidHom).ne_zero).neg).exists_lipschitzOnWith
      exact ⟨L, t, nhdsWithin_le_nhds a, b⟩
  obtain ⟨w, l, e⟩ := l.extend_real
  refine ⟨.mk w l.locallyLipschitz, fun p q => (e ⟨mem p q, show ‖(Matrix.of ((K.patch i).label p))ᵀ - 1‖ ≤ 20⁻¹ from (K.isChart i).frame q ▸ ((K.isChart i).near q).trans K.small⟩).symm.trans ?_⟩
  rw [Charts.point, move, spot_mul, spot_span (x := (_, 1)), (K.isChart i).frame q, Real.log_abs]

def near (σ : ℝ) (i : frames n) (p : S) : ℝ := trapezoidBump (spot (K.point i p) - σ) * (K.patch i).e p

theorem within_near (σ i) : Within (K.patch i) (near K σ i) := by
  have h := (K.patch i).isLabel
  refine ⟨?_, fun p => mul_nonneg (trapezoidBump_mem_Icc _).1 (h.nonneg p), fun p => mul_le_of_le_one_left (h.nonneg p) (trapezoidBump_mem_Icc _).2⟩
  obtain ⟨w, e⟩ := exists_spot K i
  let v : Weight (Tests.Flat.Label n) := .const 4 - .const 12 * .mk _ (lipschitzWith_one_norm.locallyLipschitz.comp (w - .const σ).lipschitz)
  convert h.weigh_div (.mk _ ((v.lipschitz.const_min 1).const_max 0)) h.div (.of_le h.nonneg le_rfl) using 1
  ext p
  obtain z | q := (h.nonneg p).eq_or_lt
  · simp [near, weigh, ← z]
  · simp [near, weigh, trapezoidBump, v, e p q]

theorem near_pos (q : 0 < near K σ i p) : 0 < (K.patch i).e p ∧ |spot (K.point i p) - σ| < 1 / 3 :=
  ⟨q.trans_le ((within_near K σ i).le p), by have := pos_of_mul_pos_left q ((K.patch i).isLabel.nonneg p); simp [trapezoidBump] at this; linarith⟩

theorem side_null {side t t'} (h : IsSide (n := n) P side) (z : t ≠ 0) (z' : t' ≠ 0) (d : u ∈ (space S).Div) (on : ∀ p, 0 < D p → D p ≤ (K.patch i).e p ∧
    |u p| ≤ duration (sight (c p) (frame K i p)) ∧ side (sight (c p) (frame K i p)) t - side (sight (c p) (frame K i p)) t' = u p) : X u ∈ (space S).null D := by
  refine (K.patch i).isLabel.null .const (on · · |>.1) fun x => ?_
  have mat : Continuous fun y : Tests.Flat.Label n => (Matrix.of y)ᵀ := Continuous.matrix_transpose continuous_id
  obtain far | l := lt_or_ge 20⁻¹ ‖(Matrix.of x)ᵀ - 1‖
  · refine ⟨_, (mat.sub continuous_const).norm.continuousAt.eventually_const_lt far, null_empty fun p q => ?_⟩
    obtain ⟨m, q⟩ := indicator_pos.1 q
    have e := q.trans_le (on p q).1
    exact ((K.isChart i).frame e ▸ ((K.isChart i).near e).trans K.small).not_gt m
  obtain ⟨A, hA⟩ : IsUnit (Matrix.of x)ᵀ := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one (x := 1 - (Matrix.of x)ᵀ) (by rw [norm_sub_rev]; linarith)
  obtain ⟨ε, pos, flat⟩ := h.flatOn (S := S) (c := fun p => look (view (c p) 1) (i.1 * (A, 1))) (isUnits_look (isUnits_view K.units 1) _) z z'
  have e : ∀ᶠ y in 𝓝 x, dist (columns (A⁻¹.1 * (Matrix.of y)ᵀ)) Tests.Flat.std ≤ ε :=
    (Continuous.dist (f := fun y : Tests.Flat.Label n => columns (A⁻¹.1 * (Matrix.of y)ᵀ)) (continuous_const.matrix_mul mat).matrix_transpose
      continuous_const).continuousAt.eventually_le_const (by simpa only [← hA, A.inv_mul, columns_one, dist_self])
  refine ⟨_, e, cls_eq_zero.1 (cls_flat (flat _ (fun p => A⁻¹ * Tests.Flat.frame ((K.patch i).label p)) _ fun p q => ?_) d)⟩
  obtain ⟨e, q⟩ := indicator_pos.1 q
  have a := q.trans_le (on p q).1
  rw [look_look, show i.1 * (A, 1) * (A⁻¹ * Tests.Flat.frame ((K.patch i).label p), 1) = frame K i p by simp [frame, move, mul_assoc], Units.val_mul, (K.isChart i).frame a]
  exact ⟨e, (K.isChart i).stays a, (on p q).2⟩

theorem sides_null {side t t'} {v : S → ℝ} (h : IsSide (n := n) P side) (z : t ≠ 0) (z' : t' ≠ 0) (du : u ∈ (space S).Div) (dv : v ∈ (space S).Div)
    (le : ∀ p, 0 < D p → D p ≤ (K.patch i).e p ∧ D p ≤ (K'.patch j).e p) (same : ∀ p, 0 < D p → span N (flip (frame K i p)) = K'.point j p)
    (eu : ∀ p, 0 < D p → u p ∈ Set.Icc 0 ((K'.patch j).e p) ∧ u p = side (sight (c' p) (frame K' j p)) t)
    (ev : ∀ p, 0 < D p → v p ∈ Set.Icc 0 (duration (sight (c' p) (flip (frame K i p)))) ∧ v p = side (sight (c' p) (flip (frame K i p))) t') :
    X u - X v ∈ (space S).null D := by
  choose! γ e _ using fun p q => span_eq.1 (same p q)
  refine null_of_int (κ := Fin n × Fin n) (K.patch i).isLabel (K'.patch j).isLabel le (γ := fun p x => (γ p).1 x.1 x.2)
    (F := fun x y y' => ((gramFrame n).1⁻¹.1 * (i.1.1.1 * (Matrix.of y)ᵀ)ᵀ * (gramFrame n).1.1 * (j.1.1.1 * (Matrix.of y')ᵀ)) x.1 x.2)
    (fun x => (((continuous_const.matrix_mul (continuous_const.matrix_mul (Continuous.matrix_transpose continuous_fst)).matrix_transpose).matrix_mul continuous_const).matrix_mul
      (continuous_const.matrix_mul (Continuous.matrix_transpose continuous_snd))).matrix_elem x.1 x.2) (fun p q x => ?_) fun m G on => ?_
  · rw [← val_frame K (q.trans_le (le p q).1), ← val_frame K' (q.trans_le (le p q).2), ← val_flip, ← Units.val_mul, e p q, inv_mul_cancel_left]; rfl
  obtain no | ⟨o, pos⟩ := forall_or_exists_not fun p => ¬0 < G p
  · exact null_empty no
  obtain ⟨s, zs, change⟩ := h.change (γ o)⁻¹ z'
  rw [Space.mem_null, map_sub, mk_X, mk_X, ← cls_sub du dv, cls_eq_zero]
  refine side_null K' (i := j) h z zs (sub_mem du dv) fun p g => ?_
  have q := g.trans_eq (on p g).1
  have a := q.trans_le (le p q).2
  have st := (K'.isChart j).stays a
  have eq : γ o = γ p := Matrix.GeneralLinearGroup.ext fun x y => congrFun ((on o (not_not.1 pos)).2.trans (on p g).2.symm) (x, y)
  refine ⟨(on p g).1.trans_le (le p q).2, ?_, by rw [Pi.sub_apply, (eu p q).2, (ev p q).2, change _ _ (flip _) st (by rw [e p q, eq, map_inv, mul_inv_cancel_right])]⟩
  have := (same_tube (x := frame K' j p) (same p q).symm st ((K'.isChart j).accurate a)).2.2
  exact abs_sub_le_of_nonneg_of_le (eu p q).1.1 (by linarith [(eu p q).1.2, le_duration K' a, (c' p).fibreWeight_nonneg N]) (ev p q).1.1 ((ev p q).1.2.trans_eq this)

variable (S c c') in
def Dual : Prop := ∀ p : S, (c p).IsFixed ∧ c' p = (c p).fieldMirror

theorem Dual.symm (h : Dual S c c') : Dual S c' c := fun p => by rw [(h p).2]; exact ⟨(h p).1.isFixed_fieldMirror, (Chain.fmirror_fmirror _).symm⟩

variable {f f' : Lattices n N → ℝ}

variable (σ f f') in
structure Match : Prop where
  near {z} : f z ≠ 0 → |spot z - σ| ≤ 1 / 4
  near' {z} : f' z ≠ 0 → |spot z - -σ| ≤ 1 / 4
  eq : ∀ x ∈ frames n, f' (span N (flip x)) = (-density x.1)⁻¹ ^ (frank n - 1) * f (span N x)

theorem Match.symm (h : Match σ f f') : Match (-σ) f' f := ⟨h.near', by simpa only [neg_neg] using @h.near, fun x m => by
  have := h.eq _ (flip_mem m)
  rw [flip_flip, density_flip] at this
  rw [this, ← mul_assoc, ← mul_pow]; simp [(density_pos x.1).ne']⟩

namespace Dual

variable (h : Dual S c c')
include h

theorem tube (q : 0 < (K.patch i).e p) : Stays (sight (c' p) (flip (frame K i p))) ∧ Accurate (sight (c' p) (flip (frame K i p))) N ∧
    density (frame K i p).1 * (K.patch i).e p ≤ duration (sight (c' p) (flip (frame K i p))) - (c' p).zp N := by
  have s := (K.isChart i).stays q
  obtain ⟨a, b, -⟩ := stays_flip (h p).1 s
  obtain ⟨x, y⟩ := accurate_flip (h p).1 s ((K.isChart i).accurate q) (by linarith [le_duration K q])
  rw [(h p).2]
  exact ⟨a, x, by rw [b, y, ← mul_sub]; exact mul_le_mul_of_nonneg_left (le_duration K q) (density_pos _).le⟩

theorem point_eq (q : 0 < near K σ i p) (q' : 0 < near K' (-σ) j p) : span N (flip (frame K i p)) = K'.point j p := by
  obtain ⟨q, l⟩ := near_pos K q
  obtain ⟨q', l'⟩ := near_pos K' q'
  obtain ⟨s, a, d⟩ := h.tube K q
  refine span_unique s ((K'.isChart j).stays q') a ((K'.isChart j).accurate q') (FinitePlaceVanishing.zp_auxiliary_chain_eq.trans_lt (by linarith [mul_pos (density_pos (frame K i p).1) q])) ?_
  rw [spot_flip]
  change |-spot (K.point i p) - spot (K'.point j p)| < _
  rw [abs_lt] at l l' ⊢
  constructor <;> linarith [Real.log_two_gt_d9]

theorem exists_cover (σ i) : ∃ L : ℕ, ∀ p, 0 < near K σ i p → ∃ l : Fin L, (σ - 1).exp * near K σ i p ≤ near K' (-σ) (K'.net.chart l) p := by
  obtain ⟨M, cover⟩ := K'.exists_bumps.choose_spec.2
  obtain ⟨R, bd⟩ := (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) (size i.1.1 * 2)).exists_bound_of_continuousOn
    (f := fun a => (gramFrame n).1⁻¹.1 * aᵀ * (gramFrame n).1.1) ((continuous_const.matrix_mul continuous_id.matrix_transpose).matrix_mul continuous_const).continuousOn
  refine ⟨⌈(2 * R) ^ M⌉₊, fun p q => ?_⟩
  obtain ⟨q, lt⟩ := near_pos K q
  have sz : size (frame K i p).1 ≤ size i.1.1 * 2 :=
    size_mul.trans (mul_le_mul_of_nonneg_left (size_le (((K.isChart i).near q).trans (K.small.trans (by norm_num)))) (size_pos _).le)
  have sz : size (flip (frame K i p)).1 ≤ R := max_le (bd _ (mem_closedBall_zero_iff.2 (max_le_iff.1 sz).2)) 
    (by rw [val_flip]; exact bd _ (mem_closedBall_zero_iff.2 (max_le_iff.1 sz).1))
  obtain ⟨l, le, one : K'.net.bump l _ = 1⟩ := cover _ (flip_mem (frame_mem K q))
  refine ⟨⟨l, Nat.lt_ceil.2 ((lt_add_one _).trans_le (le.trans (by have := size_pos (flip (frame K i p)).1; gcongr)))⟩, ?_⟩
  obtain ⟨s, a, d⟩ := h.tube K q
  obtain ⟨g, e, small⟩ := K'.net.core l (one.trans_ne one_ne_zero)
  obtain ⟨s, a, d'⟩ := same_tube e.symm s a
  obtain ⟨x, y⟩ := (K'.isChart _).core small s a (by rw [view_zParameter]; linarith [mul_pos (density_pos (frame K i p).1) q])
  have : spot (K'.point (K'.net.chart l) p) - -σ = -(spot (K.point i p) - σ) := by rw [Charts.point, move, x, e, spot_flip, Charts.point]; ring
  rw [near, near, this, mul_left_comm, trapezoidBump, trapezoidBump, abs_neg, y, d', view_zParameter]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ d) (le_max_left ..)
  rw [← exp_spot (N := N)]; gcongr
  exact le_trans (by linarith [(abs_lt.1 lt).1]) (le_refl (spot (K.point i p)))

theorem agree_inf (m : Match σ f f') (v : Valid B K.net f) (v' : Valid B' K'.net f') (i j) :
    Agree (space S) (B ⊓ B') (fun T => K.net.test T f B) (fun T => K'.net.test T f' B') (near K σ i ⊓ near K' (-σ) j) := by
  have on {p} (q : 0 < (near K σ i ⊓ near K' (-σ) j) p) := lt_min_iff.1 q
  have w : Within (K.patch i) (near K σ i ⊓ near K' (-σ) j) :=
    ⟨inf_div (within_near ..).1 (within_near ..).1, le_inf (within_near ..).2 (within_near ..).2, inf_le_left.trans (within_near ..).3⟩
  have w' : Within (K'.patch j) _ := ⟨w.1, w.2, inf_le_right.trans (within_near ..).3⟩
  generalize near K σ i ⊓ near K' (-σ) j = D at *
  have close {σ a b : ℝ} (x : |a - σ| ≤ 1 / 4) (y : |b - σ| < 1 / 3) : |a - b| < Real.log 2 := by linarith [abs_sub_le a σ b, abs_sub_comm σ b, Real.log_two_gt_d9]
  obtain ⟨s, es⟩ := exists_spot K i
  let ex (s : Weight (Tests.Flat.Label n)) : Weight _ := .mk _ (Real.contDiff_exp.locallyLipschitz.comp s.lipschitz)
  have eρ {p} (q : 0 < D p) : ex s ((K.patch i).label p) = density (frame K i p).1 := (congrArg _ (es p (q.trans_le (w.le p)))).trans (exp_spot _)
  have null (a b a' b') : w.patch.form (K.atlas.weight i f) a b - w'.patch.form (K'.atlas.weight j f') a' b' ∈ (space S).null (w.patch.piece a b ⊓ w'.patch.piece a' b') := by
    have le : w.patch.piece a b ⊓ w'.patch.piece a' b' ≤ D := inf_le_left.trans (w.patch.piece_le a b)
    have lt {p} (q : 0 < (w.patch.piece a b ⊓ w'.patch.piece a' b') p) := (lt_min_iff.1 q).imp w.patch.piece_pos.1 w'.patch.piece_pos.1
    generalize w.patch.piece a b ⊓ w'.patch.piece a' b' = G at *
    have pos {p} (q : 0 < G p) := have d := q.trans_le (le p); And.intro d (And.intro (d.trans_le (w.le p)) (d.trans_le (w'.le p)))
    have cut {x e y d : ℝ} (h : x = min e y) (k : d ≤ e) (l : min x d < d) : min x d = y := by clear * - h k l; grind
    have side {side t t' u v} (k : IsSide (n := n) P side) (z : t ≠ 0) (z' : t' ≠ 0) (du : u ∈ _) (dv : v ∈ _) := sides_null K K' (D := G) k z z' du dv
      (fun p _ => ⟨(le p).trans (w.le p), (le p).trans (w'.le p)⟩) fun p q => h.point_eq K K' (on (pos q).1).1 (on (pos q).1).2
    have mem {p} (q : 0 < G p) {x} (o : 0 ≤ x) (l : x ≤ D p) : ex s ((K.patch i).label p) * x ∈ Set.Icc 0 (duration (sight (c' p) (flip (frame K i p)))) := by
      have := density_pos (frame K i p).1
      rw [eρ (pos q).1]
      exact ⟨by positivity, by grw [l, w.le p, (h.tube K (pos q).2.1).2.2]; exact sub_le_self _ (Chain.fibreWeight_nonneg ..)⟩
    refine form_swap (ρ := ex s) (v := (-ex (-s)) ^ (frank n - 1) * K.atlas.weight i f) rfl le (fun p q => ?_) (fun x => ?_)
      (side (t := (coords n).vec (Pi.single a' 1)) (t' := (coords n).vec (Pi.single b 1)) isSide_left (by simp) (by simp) (w'.patch.left.div _) (w.patch.weigh_b _ _)
        (fun p q => ⟨⟨w'.patch.left.nonneg .., (w'.patch.left.le ..).trans (w'.le p)⟩, cut ((K'.isChart j).a (pos q).2.2 a') (w'.le p) (lt q).2.1⟩)
        fun p q => ⟨mem q (w.patch.right.nonneg ..) (w.patch.right.le ..), (congrArg₂ _ (eρ (pos q).1) (cut ((K.isChart i).b (pos q).2.1 b) (w.le p) (lt q).1.2)).trans <|
          (h p).2 ▸ ((stays_flip (h p).1 ((K.isChart i).stays (pos q).2.1)).2.2 b).symm⟩)
      (side (t := (coords n).covec (Pi.single b' 1)) (t' := (coords n).covec (Pi.single a 1)) isSide_right (by simp) (by simp) (w'.patch.right.div _) (w.patch.weigh_a _ _)
        (fun p q => ⟨⟨w'.patch.right.nonneg .., (w'.patch.right.le ..).trans (w'.le p)⟩, cut ((K'.isChart j).b (pos q).2.2 b') (w'.le p) (lt q).2.2⟩)
        fun p q => ⟨mem q (w.patch.left.nonneg ..) (w.patch.left.le ..), (congrArg₂ _ (eρ (pos q).1) (cut ((K.isChart i).a (pos q).2.1 a) (w.le p) (lt q).1.1)).trans <|
          (h p).2 ▸ (right_flip (h p).1 ((K.isChart i).stays (pos q).2.1) a).symm⟩)
    · change K'.atlas.weight j f' ((K'.atlas.patch j).label p) = (-(-s ((K.patch i).label p)).exp) ^ _ * K.atlas.weight i f ((K.atlas.patch i).label p)
      rw [Atlas.weight_eq v'.rapid.1 (q.trans_le (w'.le p)), Atlas.weight_eq v.rapid.1 (q.trans_le (w.le p)), Real.exp_neg, show Real.exp _ = _ from eρ q, neg_inv]
      exact (congrArg f' (h.point_eq K K' (on q).1 (on q).2).symm).trans (m.eq _ (frame_mem K (q.trans_le (w.le p))))
    · change _ = (-(-s x).exp) ^ _ * K.atlas.weight i f x * (-(s x).exp) ^ _
      rw [mul_right_comm, ← mul_pow]; simp [← Real.exp_add]
  have dB := inf_div (inf_div v.admits.div v'.admits.div) w.div
  have dF (x : (_ × _) × _ × _) := inf_div (w.patch.piece_div x.1.1 x.1.2) (w'.patch.piece_div x.2.1 x.2.2)
  refine ⟨w.div, ?_⟩
  filter_upwards [v.additive_sub v', Within.cycle (A := K.atlas) w K.net v.admits v.rapid.1 le_rfl fun _ p a q z => have n := near_pos K (on q).1; K.point_eq a n.1 (close (m.near z) n.2),
    Within.cycle (A := K'.atlas) w' K'.net v'.admits v'.rapid.1 le_rfl fun _ p a q z => have n := near_pos K' (on q).2; K'.point_eq a n.1 (close (m.near' z) n.2),
    eventually_all.2 fun x : (_ × _) × _ × _ => null x.1.1 x.1.2 x.2.1 x.2.2 _ (inf_div dB (dF x)) fun _ _ => min_le_right ..,
    eventually_cover _ dB dF 1 fun p _ => have ⟨a, b, x⟩ := w.patch.exists_piece p; have ⟨a', b', y⟩ := w'.patch.exists_piece p
      ⟨((a, b), a', b'), (min_le_right ..).trans ((le_min x.ge y.ge).trans (one_mul _).ge)⟩] with T add x y null cov a χ t M l
  refine sub_eq_zero.1 (cov _ ((add a χ t).mono fun _ m => m.mono fun _ _ => min_le_left ..) (fun o X l => ?_) M l)
  rw [Pi.sub_apply, x o.1.1 o.1.2 a χ (t.mono (by simp)) X (l.mono (by simp)) (l.mono fun _ _ => (min_le_right ..).trans (min_le_left ..)),
    y o.2.1 o.2.2 a χ (t.mono (by simp)) X (l.mono (by simp)) (l.mono fun _ _ => (min_le_right ..).trans (min_le_right ..))]
  simpa using! null o (t.mono (by simp)) l

theorem agree (m : Match σ f f') (v : Valid B K.net f) (v' : Valid B' K'.net f') (i) :
    Agree (space S) (B ⊓ B') (fun T => K.net.test T f B) (fun T => K'.net.test T f' B') (near K σ i) := by
  obtain ⟨L, le⟩ := h.exists_cover K K' σ i
  refine v.cover v' (fun l : Fin L => h.agree_inf K K' m v v' i (K'.net.chart l)) (within_near ..).1 (le_max_left 1 (σ - 1).exp⁻¹) fun p q => (le p q).imp fun l le => ?_
  rw [Pi.inf_apply, mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (le_mul_of_one_le_left q.le (le_max_left ..))
    (((le_inv_mul_iff₀ (Real.exp_pos _)).2 le).trans (mul_le_mul_of_nonneg_right (le_max_right ..) ((within_near ..).2 p)))

theorem test_eq (m : Match σ f f') (v : Valid B K.net f) (v' : Valid B' K'.net f') :
    ∀ᶠ T in (space S).rich, ∀ a χ, T.IsTest (fun _ => True) a χ → ∀ M, T.LiesOn B M → T.LiesOn B' M → K.net.test T f B χ M = K'.net.test T f' B' χ M :=
  v.test_eq v' (fun i => ⟨_, h.agree K K' m v v' i, fun p z => le_mul_of_one_le_left ((K.patch i).isLabel.nonneg p) (trapezoidBump_eq_one (m.near z)).ge⟩) fun i =>
    have k := h.symm.agree K' K m.symm v' v i
    ⟨_, ⟨k.1, k.2.mono fun _ e a χ t M l => (e a χ t M (inf_comm B B' ▸ l)).symm⟩, fun p z => le_mul_of_one_le_left ((K'.patch i).isLabel.nonneg p) (trapezoidBump_eq_one (m.near' z)).ge⟩

end Dual

end FormsAsCovers.Boundary.Long.Mirror
