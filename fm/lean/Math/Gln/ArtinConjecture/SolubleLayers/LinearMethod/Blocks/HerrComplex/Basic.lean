import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.FundamentalAnnulus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.TwistedAction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.FiniteResolution
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.HerrComplex
open Tate Ann FrobeniusEquationRadii
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {I J I' J' E : Ivl} {R S n : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]
  [NormedCommRing S] [Algebra (Unr p) S] [hS : Coef p S] [Fintype n] [DecidableEq n] {ρ : ContinuousWeilRep K R n} {Φ v w : weil K} {γ : inertia K}

theorem op_congr {x} (h : x ∈ D J ρ) (a : Fits v J I) (b : Fits w J I) (d : deg v.1 = deg w.1) (c : cyc v.1 = cyc w.1) : op ρ v J I a x = op ρ w J I b x := by
  obtain ⟨g, rfl⟩ : ∃ g, v * ofI g = w := ⟨⟨(v⁻¹ * w).1, mem_inertia.2 ⟨(v⁻¹ * w).2, by simp [d]⟩⟩, mul_inv_cancel_left v w⟩
  conv_lhs => rw [← h g (by simpa using c), inertiaTwist_eq_op, op_op]

theorem op_mem (a : Fits w J I) {x} (h : x ∈ D J ρ) : op ρ w J I a x ∈ D I ρ := fun g e => by
  rw [inertiaTwist_eq_op, op_op]; exact op_congr h _ _ (by simp) (by simp [e])

variable (ρ) in
def mv (w : weil K) (J I : Ivl) (h : Fits w J I := by constructor <;> simp -failIfUnchanged <;> linarith) : D J ρ →L[R] D I ρ :=
  (op ρ w J I h).restrict fun _ => op_mem h

theorem coe_mv (h x) : (mv ρ w J I h x).1 = op ρ w J I h x.1 := rfl
attribute [irreducible] mv
@[simp] theorem mv_mv (k h x) : mv ρ v J J' k (mv ρ w I J h x) = mv ρ (v * w) I J' (k.mul h) x := Subtype.ext (by simp only [coe_mv, op_op])
@[simp] theorem mv_self (h x) : mv ρ 1 J J h x = x := Subtype.ext (by rw [coe_mv, op_self])

theorem op_inj (h) : Function.Injective (op ρ 1 J I h) := fun x y e => by
  rw [op_one, op_one] at e; exact funext fun i => res_injective _ (congrFun e i)
theorem mv_inj (h) : Function.Injective (mv ρ 1 J I h) := fun x y e => Subtype.ext (op_inj (ρ := ρ) h (by rw [← coe_mv, e, coe_mv]))

variable (ρ γ J) in
def del : D J ρ →L[R] D J ρ := mv ρ (ofI γ) J J - ContinuousLinearMap.id R (D J ρ)

theorem coe_del (x) : (del J ρ γ x).1 = twI J ρ γ x.1 - x.1 := by simp [del, coe_mv, inertiaTwist_eq_op]
attribute [irreducible] del

theorem inertiaTwist_op_comm (g : inertia K) (h) {x} (m : x ∈ D J ρ) : twI I ρ g (op ρ w J I h x) = op ρ w J I h (twI J ρ g x) := by
  simp only [inertiaTwist_eq_op, op_op]; exact op_congr m _ _ (by simp) (by simp [mul_comm])

theorem del_mv (h x) : del I ρ γ (mv ρ w J I h x) = mv ρ w J I h (del J ρ γ x) := Subtype.ext (by simp only [coe_del, coe_mv, map_sub, inertiaTwist_op_comm _ _ x.2])

theorem fits (h : Fund Φ I J) : Fits Φ J I := ⟨(h.mem _ ⟨le_rfl, I.2⟩).1, h.snd.ge⟩

theorem diff_eq (h : Fund Φ I J) (y) : h.diff ρ y = op ρ Φ J I (fits h) y - op ρ 1 J I (fits_one h.le) y := by rw [op_one]; rfl

variable (ρ γ) in
@[simps] def sq (h : Fund Φ I J) : Sq R (D J ρ) (D I ρ) :=
  ⟨del J ρ γ, del I ρ γ, mv ρ Φ J I (fits h) - mv ρ 1 J I (fits_one h.le), ContinuousLinearMap.ext fun x => by simp [del_mv]⟩

theorem coe_φ (h : Fund Φ I J) (x) : ((sq ρ γ h).φ x).1 = h.diff ρ x.1 := by simp [diff_eq, coe_mv]

structure IsMap {f : R →+* S} (h : IsHom p f) (F : Ann p R J →+* Ann p S J') : Prop where
  cont : Continuous F
  res : ∀ x, F (Per.res J x) = Per.res J' (Per.map h x)

variable {f : R →+* S} {h : IsHom p f} {F : Ann p R J →+* Ann p S J'} {G : Ann p R I →+* Ann p S I'} {ρ' : ContinuousWeilRep K S n}

variable (h J) in
theorem exists_isMap {M : ℝ} (b : ∀ x, ‖f x‖ ≤ M * ‖x‖) : ∃ F : Ann p R J →+* Ann p S J, IsMap h F :=
  (Ann.exists_map h (M := M) (e := 0) (by simpa) (by simp)).imp fun _ h => ⟨h.1, h.2⟩

theorem boundS {V W : Type} [IsTate R] [NormedAddCommGroup V] [Module R V] [IsBoundedSMul R V] [NormedAddCommGroup W] [Module S W] [IsBoundedSMul S W]
    (b : ∀ x, ‖f x‖ ≤ ‖x‖) (T : V →SL[f] W) : ∃ C > 0, ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  let _ := Module.compHom W f
  have : IsBoundedSMul R W := .of_norm_smul_le fun a x => (norm_smul_le (f a) x).trans (by grw [b])
  exact Tate.bound (R := R) ⟨⟨⟨T, T.map_add⟩, T.map_smulₛₗ⟩, T.2⟩

namespace IsMap
variable (m : IsMap h F) (m' : IsMap h G)
include m

theorem smul (a : R) (x) : F (a • x) = f a • F x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← (Per.res J).commutes, m.res]; simp

theorem tch (y) : F (tch R J y) = tch S J' y := by rw [← Per.period_res_teichmuller, m.res]; simp

include m' in
theorem mor (w : Weil p) (a b x) : G (mor w a x) = mor w b (F x) :=
  dense_res.induction_on x (isClosed_eq (m'.1.comp (continuous_mor ..)) ((continuous_mor ..).comp m.1)) (by simp [m.res, m'.res])

theorem bdd (c : ℝ) : ∃ c', ∀ x, ‖x‖ ≤ c → ‖F x‖ ≤ c' := by
  obtain ⟨t, t1, -⟩ := hR.tate
  obtain ⟨e, e0, k⟩ := Metric.continuous_iff.1 m.1 0 1 one_pos
  obtain ⟨i, hi⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one t1).norm.mul_const c).eventually (gt_mem_nhds (a := e) (by simpa))).exists
  simp only [map_zero, dist_zero_right] at k
  refine ⟨‖f ↑(t ^ i)⁻¹‖ * 1, fun x b => ?_⟩
  grw [← one_smul R x, ← (t ^ i).inv_mul, mul_smul, m.smul, norm_smul_le, k _ (hi.trans_le' (by grw [norm_smul_le, b]; rfl))]

def sl : Ann p R J →SL[f] Ann p S J' := ⟨⟨⟨F, F.map_add⟩, m.smul⟩, m.1⟩
def vec : (n → Ann p R J) →SL[f] n → Ann p S J' := piS m.sl n
theorem vec_apply (x) (i : n) : m.vec x i = F (x i) := rfl
theorem vec_periodRestrict (x : n → Per p R) : m.vec (rs J x) = rs J' fun i => Per.map h (x i) := funext fun i => m.res (x i)

variable (o : Over f ρ ρ')
include o

theorem op (a b x) : m'.vec (op ρ w J I a x) = op ρ' w J' I' b (m.vec x) := by
  ext i; simp only [vec_apply, FrobeniusEquationRadii.op, annulusTwist_apply, map_sum, m'.smul, o.eq, m.mor m' _ _ (Fits.mem b)]

theorem twI (g x) : m.vec (twI J ρ g x) = twI J' ρ' g (m.vec x) := by rw [inertiaTwist_eq_op, inertiaTwist_eq_op, m.op m o]

def onD : D J ρ →SL[f] D J' ρ' := m.vec.restrict fun x k g e => by rw [← m.twI o, k g e]
theorem coe_invariantsMap (x) : (m.onD o x).1 = m.vec x.1 := rfl
attribute [irreducible] onD

theorem del (x) : del J' ρ' γ (m.onD o x) = m.onD o (del J ρ γ x) := Subtype.ext (by simp only [coe_invariantsMap, coe_del, map_sub, m.twI o])

theorem diff (a : Fund Φ I J) (b : Fund Φ I' J') (x) : m'.vec (a.diff ρ x) = b.diff ρ' (m.vec x) := by
  rw [diff_eq, diff_eq, map_sub, m.op m' o, m.op m' o]

theorem φ (a : Fund Φ I J) (b : Fund Φ I' J') (x) : (sq ρ' γ b).φ (m.onD o x) = m'.onD o ((sq ρ γ a).φ x) :=
  Subtype.ext (by simp only [coe_invariantsMap, coe_φ, m.diff m' o a b])

theorem d₁ (a : Fund Φ I J) (b : Fund Φ I' J') (x) : (sq ρ' γ b).d₁ (semilinearProdMap (m.onD o) (m'.onD o) x) = m'.onD o ((sq ρ γ a).d₁ x) := by
  simp only [Sq.d₁_apply, semilinearProdMap_apply, m.φ m' o a b, sq_β, m'.del, map_sub]

end IsMap

structure IsMean (P : (n → Ann p R J) →L[R] D J ρ) (c : ℝ) : Prop where
  eq : ∀ x : D J ρ, P x.1 = x
  le : ∀ x e, (∀ g, ‖twI J ρ g x‖ ≤ e) → ‖P x‖ ≤ c * e

omit hS in
variable (ρ J) in
theorem exists_mean : ∃ P : (n → Ann p R J) →L[R] D J ρ, IsMean P 2 ∧ ∀ {S : Type} [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] {f : R →+* S} {ρ'}
    (o : Over f ρ ρ') {J'} {F : Ann p R J →+* Ann p S J'} (m : IsMap o.hom F) {c : ℝ}, (∀ x, ‖x‖ ≤ 2 → ‖F x‖ ≤ c) →
    ∃ P', IsMean P' c ∧ ∀ x, P' (m.vec x) = m.onD o (P x) := by
  have : CompactSpace ↥(Tilt.cycKer p ⊓ inertia K) := isCompact_iff_compactSpace.1 (isCompact_cycKer.inter_right Tate.isClosed_inertia)
  have key {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (ρ : ContinuousWeilRep K R n) {J c}
      (μ : Haar (fun (g : ↥(Tilt.cycKer p ⊓ inertia K)) (x : Ann p R J) => ia g.1 x) c) : ∃ P : (n → Ann p R J) →L[R] D J ρ, IsMean P c ∧
      ∀ x, Tendsto (fun k => ∑ q, μ.y k q • twI J ρ ⟨q.out.1, q.out.2.2⟩ x) atTop (𝓝 (P x).1) := by
    obtain ⟨N, -, hN⟩ := exists_norm_inertiaTwist_le ρ
    have ct (x) : Continuous fun g : ↥(Tilt.cycKer p ⊓ inertia K) => twI J ρ ⟨g.1, g.2.2⟩ x := continuous_inertiaTwist ρ (by fun_prop) continuous_const
    obtain ⟨P, e⟩ := exists_proj μ (fun g => twI J ρ ⟨g.1, g.2.2⟩) ct fun _ => hN _ _
    have m (x) : P x ∈ D J ρ := fun g hg => by
      rw [e]; exact μ.mean_act (ct x) (twI J ρ g) (twI J ρ g).2 ⟨g.1, ⟨g.2.2, hg⟩, g.2⟩ (inertiaTwist_smul ρ g) fun v => inertiaTwist_mul ρ g ⟨v.1, v.2.2⟩ x
    exact ⟨P.codRestrict _ m, ⟨fun x => Subtype.ext ((e x.1).trans ((congrArg μ.mean (funext fun g => x.2 ⟨g.1, g.2.2⟩ g.2.1.2)).trans (μ.mean_const _))),
      fun x r h => (congrArg norm (e x)).trans_le (μ.norm_mean_le (ct x) fun _ => h _)⟩, fun x => (μ.tendsto_mean (ct x)).mono_right (congrArg 𝓝 (e x)).ge⟩
  obtain ⟨μ⟩ := haar R J (inf_le_left (a := Tilt.cycKer p) (b := inertia K)) one_lt_two
  obtain ⟨P, a, t⟩ := key ρ μ
  refine ⟨P, a, fun {S} _ _ _ f ρ' o J' F m c b => ?_⟩
  obtain ⟨P', a', t'⟩ := key ρ' (J := J') (c := c) ⟨μ.V, μ.le, μ.small, fun k q => F (μ.y k q), fun k q => b _ (μ.norm_le k q),
    fun k g q => by simp only [μ.act, annulusAction_eq_of_deg_zero (Tilt.mem_cycKer.1 g.2.1).1, Ann.act]; exact m.mor m ..,
    fun k q => by rw [← map_sum, μ.fibre], by rw [← map_sum, μ.sum_zero, map_one]⟩
  refine ⟨P', a', fun x => Subtype.ext ?_⟩
  rw [m.coe_invariantsMap]
  refine tendsto_nhds_unique (t' _) (((m.vec.continuous.tendsto _).comp (t x)).congr fun k => ?_)
  simp only [Function.comp, map_sum, ← m.twI o]
  exact Finset.sum_congr rfl fun q _ => funext fun i => F.map_mul _ _

omit hS in
variable (ρ J) in
theorem exists_means : ∃ P : (n → Ann p R J) →L[R] D J ρ, IsMean P 2 ∧ ∀ I (le : I ≤ J), ∃ P', IsMean P' 2 ∧ ∀ x, P' (rs I x) = mv ρ 1 J I (fits_one le) (P (rs J x)) := by
  obtain ⟨P, a, b⟩ := exists_mean J ρ
  refine ⟨P, a, fun I le => ?_⟩
  have m : IsMap (p := p) (R := R) .id (res le).toRingHom := ⟨continuous_res le, by simp⟩
  obtain ⟨P', a', e⟩ := b (.refl ρ) m fun x h => (norm_mor_le ..).trans h
  refine ⟨P', a', fun x => Eq.trans (by rw [m.vec_periodRestrict]; simp) ((e (rs J x)).trans (Subtype.ext ?_))⟩
  rw [m.coe_invariantsMap, coe_mv, op_one]; rfl

theorem denseRange_periodRestrict : DenseRange (rs (p := p) (R := R) (n := n) J) := DenseRange.piMap fun _ => dense_res

theorem IsMap.isBC {F : Ann p R J →+* Ann p S J} (m : IsMap h F) (b : ∀ x, ‖f x‖ ≤ ‖x‖) : IsBC m.sl where
  ex T := by
    have := isTate p R
    obtain ⟨C, C0, k⟩ := boundS b T
    obtain ⟨T', e, -⟩ := exists_clm (p := p) (R := S) (J := J) (M := C) (fun y => T (Ann.tch R J y.1)) fun y => by grw [k, norm_teichmuller_le_gw]
    exact ⟨T', ContinuousLinearMap.ext_iff.1 (ContinuousLinearMap.ext_on (f := T'.comp m.sl) dense_span
      (Set.forall_mem_range.2 fun y => (congrArg T' (m.tch y.1)).trans (e y)))⟩
  uniq T T' e := ContinuousLinearMap.ext_on dense_span (Set.forall_mem_range.2 fun y => by rw [← m.tch]; exact e _)

theorem IsMap.isBaseChange_invariantsMap {F : Ann p R J →+* Ann p S J} (m : IsMap h F) (o : Over f ρ ρ') (b : ∀ x, ‖f x‖ ≤ ‖x‖) : IsBC (m.onD o) := by
  obtain ⟨P, a, k⟩ := exists_mean J ρ
  obtain ⟨c, hc⟩ := m.bdd 2
  obtain ⟨P', a', e⟩ := k o m hc
  exact ((m.isBC b).pi n).retract P P' (fun x => ⟨_, a'.eq x⟩) e Subtype.val (D J ρ').subtypeL a.eq (m.coe_invariantsMap o)

end ArtinSoluble.L.Blk.HerrComplex
