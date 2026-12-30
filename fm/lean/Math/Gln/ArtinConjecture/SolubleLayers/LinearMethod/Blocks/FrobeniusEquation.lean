import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusSheaf
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.FrobeniusEquationRadii
variable {p : ℕ} [Fact p.Prime] {K : PField p} {R n : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
  [Fintype n] [DecidableEq n] {Φ v w : weil K} {I J J' : Ivl} {ρ : ContinuousWeilRep K R n}

abbrev Fits (w : weil K) (J J' : Ivl) : Prop := J.fst ≤ J'.fst + deg w.1 ∧ J'.snd + deg w.1 ≤ J.snd

theorem Fits.mul (k : Fits v J J') (h : Fits w I J) : Fits (v * w) I J' := by
  simp only [Fits, Subgroup.coe_mul, deg_mul, Int.cast_add] at *; constructor <;> linarith
theorem Fits.mem (h : Fits w J J') : ∀ s ∈ J', s + deg w.1 ∈ J := fun s hs => ⟨by linarith [hs.1, h.1], by linarith [hs.2, h.2]⟩
theorem fits_one (h : J' ≤ J) : Fits (1 : weil K) J J' := by simpa [Fits] using NonemptyInterval.le_def.1 h

variable (ρ) in
def op (w : weil K) (J J' : Ivl) (h : Fits w J J' := by constructor <;> simp -failIfUnchanged <;> linarith) :
    (n → Ann p R J) →L[R] n → Ann p R J' :=
  twA ρ w (Fits.mem h)

variable (J) in
def rs : (n → Per p R) →+ n → Ann p R J := (Per.res J).toAddMonoidHom.compLeft n
theorem periodRestrict_apply (x : n → Per p R) (i) : rs J x i = Per.res J (x i) := rfl
theorem periodRestrict_injective (J : Ivl) : Function.Injective (rs (p := p) (R := R) (n := n) J) := (Per.res_injective J).comp_left
@[fun_prop] theorem continuous_periodRestrict : Continuous (rs (p := p) (R := R) (n := n) J) := continuous_pi fun i => (Per.continuous_res J).comp (continuous_apply i)

@[simp] theorem op_periodRestrict (h x) : op ρ w J J' h (rs J x) = rs J' (tw ρ w x) := by ext; simp [op, annulusTwist_apply, periodRestrict_apply, tw_apply]

@[simp] theorem op_op (k h x) : op ρ v J J' k (op ρ w I J h x) = op ρ (v * w) I J' (k.mul h) x :=
  DenseRange.induction_on (e := rs I) (DenseRange.piMap fun _ => Ann.dense_res) x (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [tw_mul])

theorem op_one (h x) : op ρ 1 J J' h x = fun i => Ann.res (NonemptyInterval.le_def.2 (by simpa [Fits] using h)) (x i) := by
  ext; simp [op, annulusTwist_apply, Matrix.one_apply, Ann.res]

@[simp] theorem op_self (h x) : op ρ 1 J J h x = x := by simp [op_one, Ann.res]

def co (x : n → Ann p R J) (i : n) (b : Tilt.basis p) : R := Ann.coef b (x i)
theorem co_inj {x y : n → Ann p R J} (h : co x = co y) : x = y := funext fun i => Ann.coef_ext (congrFun₂ h i)
theorem co_op (h x) : co (op ρ 1 J J' h x) = co x := by ext; simp [co, op_one]

theorem exists_exhaust (I : Ivl) {f : ℝ} (f0 : 0 < f) : ∃ E : ℕ → Ivl, E 0 = I ∧ Monotone E ∧ Tendsto E atTop atTop ∧
    ∀ k, (E (k + 1)).fst = (E k).fst - f ∧ (E (k + 1)).snd = (E k).snd + f := by
  have t := (tendsto_natCast_atTop_atTop.atTop_mul_const f0).eventually_ge_atTop
  refine ⟨fun k => ⟨(I.fst - k * f, I.snd + k * f), by dsimp only; linarith [I.2, mul_nonneg k.cast_nonneg f0.le]⟩, by simp,
    fun a b h => by constructor <;> dsimp only <;> gcongr, tendsto_atTop.2 fun J => ?_, fun k => by constructor <;> push_cast <;> ring⟩
  filter_upwards [t (I.fst - J.fst), t (J.snd - I.snd)] with k a b
  constructor <;> dsimp only <;> linarith

section
variable (f0 : (0 : ℝ) < deg Φ.1) (e1 : J.fst = I.fst) (e2 : J.snd = I.snd + deg Φ.1)
include f0 e1 e2

theorem spread {T : Type} [TopologicalSpace T] (σ : T ≃ₜ T) {y : T → n → Ann p R J} {u : T → n → Per p R} (hy : Continuous y)
    (hu : Continuous u) (h₁ h₂) (h : ∀ t, op ρ Φ J I h₁ (y t) - op ρ 1 J I h₂ (y (σ t)) = rs I (u t)) :
    ∃ x : T → n → Per p R, Continuous x ∧ ∀ t, rs J (x t) = y t := by
  let P (E : Ivl) := ∃ z : T → n → Ann p R E, Continuous z ∧ ∀ t, co (z t) = co (y t)
  have mono {E E' : Ivl} (le : E' ≤ E) : P E → P E' := fun ⟨z, c, e⟩ => ⟨fun t => op ρ 1 E E' (fits_one le) (z t), by fun_prop, by simp [co_op, e]⟩
  have sup {E E' : Ivl} : P E → P E' → P (E ⊔ E') := fun ⟨a, ca, ea⟩ ⟨b, cb, eb⟩ => by
    choose z z1 z2 using fun t i => AnnulusFontaineMap.exists_sup (x := a t i) (y := b t i) (congrFun₂ ((ea t).trans (eb t).symm) i)
    refine ⟨z, continuous_pi fun i => (AddMonoidHomClass.isometry_of_norm ((Ann.res le_sup_left).prod (Ann.res le_sup_right))
      (AnnulusFontaineMap.norm_sup (p := p) (R := R) (J := E) (J' := E'))).isEmbedding.continuous_iff.2 ?_, fun t => by rw [← ea]; ext; simp [co, ← z1]⟩
    exact (by fun_prop : Continuous fun t => (a t i, b t i)).congr fun t => (Prod.ext (z1 t i) (z2 t i)).symm
  have step {E : Ivl} (le : J ≤ E) : P E → P ((E + .pure (-deg Φ.1 : ℝ)) ⊔ (E + .pure (deg Φ.1 : ℝ))) := fun ⟨z, c, e⟩ => by
    have ⟨l1, l2⟩ := le
    replace e (t : T) : y t = op ρ 1 E J (fits_one le) (z t) := co_inj (by rw [co_op, e])
    simp only [e, op_op, mul_one] at h
    refine sup ⟨fun t => (op ρ Φ E _) (z (σ.symm t)) - rs _ (u (σ.symm t)), by fun_prop, fun t => ?_⟩ ⟨fun t => (op ρ Φ⁻¹ E _) (z (σ t) + rs E (u t)), by fun_prop, fun t => ?_⟩
    · obtain ⟨t, rfl⟩ := σ.surjective t
      rw [← co_op (ρ := ρ) (J' := I) (by constructor <;> simp <;> linarith)]
      simp [← h, e, co_op]
    · have := congrArg (op ρ Φ⁻¹ I (I + .pure (deg Φ.1 : ℝ))) (h t)
      rw [op_periodRestrict] at this
      rw [← co_op (ρ := ρ) (J' := I + .pure (deg Φ.1 : ℝ)) (by constructor <;> simp <;> linarith)]
      simp [← this, e, co_op]
  obtain ⟨E, E0, mo, top, su⟩ := exists_exhaust J f0
  have all (k : ℕ) : P (E k) := by
    induction k with
    | zero => rw [E0]; exact ⟨y, hy, fun _ => rfl⟩
    | succ k ih => exact mono ⟨inf_le_left.trans (su k).1.ge, (su k).2.le.trans le_sup_right⟩ (step (E0 ▸ mo k.zero_le) ih)
  choose z c e using fun J' => (top.eventually_ge_atTop J').exists.elim fun k le => mono le (all k)
  choose x hx using fun t i => Per.exists_of_compatible (fun J => z J t i) fun A B le =>
    Ann.coef_ext fun b => (Ann.coef_res ..).trans (congrFun₂ ((e A t).trans (e B t).symm) i b)
  exact ⟨x, continuous_pi fun i => Per.isUniformEmbedding.isInducing.continuous_iff.2 (continuous_pi fun J =>
    ((continuous_apply i).comp (c J)).congr fun t => (hx t i J).symm), fun t => (funext fun i => hx t i J).trans (co_inj (e J t))⟩

theorem widen (h₁ h₂) {E E' : Ivl} (le : I ≤ E) (le' : I ≤ E') (s1 : E'.fst = E.fst - deg Φ.1) (s2 : E'.snd = E.snd + deg Φ.1) :
    ∃ (U : (n → Ann p R E) →L[R] n → Ann p R E') (Y : (n → Ann p R E) →L[R] n → Ann p R J),
      ∀ x, op ρ 1 E' I (fits_one le') (U x) = op ρ 1 E I (fits_one le) x + (op ρ Φ J I h₁ - op ρ 1 J I h₂) (Y x) := by
  have ⟨l1, l2⟩ := le
  have := E.2
  obtain ⟨A, A1, A2⟩ : ∃ A : Ivl, A.fst = E.fst - 2 * deg Φ.1 ∧ E.snd = A.snd := ⟨⟨(E.fst - 2 * deg Φ.1, E.snd), by dsimp only; linarith⟩, rfl, rfl⟩
  obtain ⟨B, B1, B2⟩ : ∃ B : Ivl, E.fst = B.fst ∧ B.snd = E.snd + 2 * deg Φ.1 := ⟨⟨(E.fst, E.snd + 2 * deg Φ.1), by dsimp only; linarith⟩, rfl, rfl⟩
  obtain ⟨a, b, h⟩ : ∃ (a : (n → Ann p R E) →L[R] n → Ann p R A) (b : (n → Ann p R E) →L[R] n → Ann p R B),
      ∀ x, (op ρ 1 A E) (a x) + (op ρ 1 B E) (b x) = x := by
    obtain ⟨a, b, h⟩ := Ann.exists_split (p := p) (R := R) (I := E) (J := A) (J' := B) ⟨by linarith, A2.le⟩ ⟨B1.ge, by linarith⟩ A2 B1
    exact ⟨.piMap fun _ => a, .piMap fun _ => b, fun x => by rw [op_one, op_one]; exact funext fun i => (h (x i)).1⟩
  refine ⟨(op ρ Φ⁻¹ A E').comp a + (op ρ Φ B E').comp b, (op ρ 1 B J).comp b - (op ρ Φ⁻¹ A J).comp a, fun x => ?_⟩
  rw [← congrArg (op ρ 1 E I) (h x)]; simp; abel

theorem mittag (h₁ h₂) (b : n → Ann p R I) : ∃ u y, rs I u = b + (op ρ Φ J I h₁ - op ρ 1 J I h₂) y := by
  obtain ⟨E, rfl, mo, top, su⟩ := exists_exhaust I f0
  choose U Y h using fun k => widen (ρ := ρ) f0 e1 e2 h₁ h₂ (mo (Nat.zero_le k)) (mo (Nat.zero_le _)) (su k).1 (su k).2
  generalize op ρ Φ J (E 0) h₁ - op ρ 1 J (E 0) h₂ = D at h
  have (k : ℕ) (b : n → Ann p R (E k)) : ∃ v, ‖b - rs _ v‖ < (1 / 2) ^ k ∧ ‖U k (b - rs _ v)‖ < (1 / 2) ^ (k + 1) ∧ ‖Y k (b - rs _ v)‖ < (1 / 2) ^ k :=
    DenseRange.exists_mem_open (f := rs (E k)) (s := {x | ‖b - x‖ < (1 / 2) ^ k ∧ ‖U k (b - x)‖ < (1 / 2) ^ (k + 1) ∧ ‖Y k (b - x)‖ < (1 / 2) ^ k})
      (DenseRange.piMap fun _ => Ann.dense_res) (by refine .and ?_ (.and ?_ ?_) <;> exact isOpen_lt (by fun_prop) continuous_const) ⟨b, by simp⟩
  choose v v1 v2 v3 using this
  obtain ⟨c, rfl, hc⟩ : ∃ c : ∀ k, n → Ann p R (E k), c 0 = b ∧ ∀ k, c (k + 1) = U k (c k - rs _ (v k (c k))) :=
    ⟨fun k => Nat.rec b (fun k b => U k (b - rs _ (v k b))) k, rfl, fun _ => rfl⟩
  have nm {A B : Ivl} (h x) : ‖op ρ 1 A B h x‖ ≤ ‖x‖ := by
    rw [op_one]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (Ann.norm_mor_le ..).trans (norm_le_pi_norm x i)
  have sm : ∀ᶠ k in atTop, ‖c k‖ ≤ (1 / 2) ^ k := (eventually_ne_atTop 0).mono fun | k + 1, _ => hc k ▸ (v2 k _).le
  choose s hs using fun A : Ivl => show Summable fun k => rs A (v k (c k)) from
    (summable_geometric_two.add summable_geometric_two).of_norm_bounded_eventually_nat <| (sm.and (top.eventually_ge_atTop A)).mono fun k h => by
      simpa only [sub_sub_cancel, op_periodRestrict, tw_one] using (nm (fits_one h.2) _).trans (norm_sub_le_of_le h.1 (v1 k (c k)).le)
  choose u hu using fun i => Per.exists_of_compatible (s · i) fun A B le => by
    have := (hs A).mapL (op ρ 1 A B (fits_one le))
    simp only [op_periodRestrict, tw_one] at this
    rw [← this.unique (hs B), op_one]
  obtain ⟨y, hy⟩ := summable_geometric_two.of_norm_bounded fun k => (v3 k (c k)).le
  refine ⟨u, y, (funext fun i => hu i _).trans (eq_add_of_sub_eq (tendsto_nhds_unique ((hs _).sub (hy.mapL D)).tendsto_sum_nat ?_))⟩
  have := (squeeze_zero_norm' (sm.mono fun k => (nm (fits_one (mo k.zero_le)) (c k)).trans) summable_geometric_two.tendsto_atTop_zero).const_sub (c 0)
  rw [sub_zero] at this
  refine this.congr fun k => ?_
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ← ih, hc, h]; simp; abel
end

def cj (w : weil K) (g : inertia K) : inertia K := ⟨w * g * w.1⁻¹, mem_inertia.2 ⟨(w * ofI g * w⁻¹).2, by simp⟩⟩
theorem ofInertia_conj (g : inertia K) : ofI (cj w g) = w * ofI g * w⁻¹ := rfl
@[simp] theorem inertiaConj_one₂ (g : inertia K) : cj 1 g = g := by simp [cj]
theorem inertiaConj_inertiaConj (g : inertia K) : cj v (cj w g) = cj (v * w) g := by simp [cj, mul_assoc]
theorem continuous_inertiaConj₂ : Continuous (cj w) := Continuous.subtype_mk (by fun_prop) _
def cjH (w : weil K) : inertia K ≃ₜ inertia K := ⟨⟨cj w, cj w⁻¹, fun _ => by simp [inertiaConj_inertiaConj], fun _ => by simp [inertiaConj_inertiaConj]⟩, continuous_inertiaConj₂, continuous_inertiaConj₂⟩

theorem exists_eq (h : IsFrob Φ) (w : weil K) : ∃ (g : inertia K) (k : ℤ), ofI g * Φ ^ k = w :=
  (h.2 w).elim fun k e => ⟨⟨_, mem_inertia.2 ⟨(w * (Φ ^ k)⁻¹).2, by simp [e, mul_comm]⟩⟩, k, inv_mul_cancel_right w _⟩

theorem weil_ind (h : IsFrob Φ) {P : weil K → Prop} (i : ∀ g, P (ofI g)) (f : P Φ) (mul : ∀ v w, P v → P w → P (v * w))
    (inv : ∀ w, P w → P w⁻¹) (w) : P w := by
  obtain ⟨g, k, rfl⟩ := exists_eq h w
  exact mul _ _ (i g) (Subgroup.zpow_mem ⟨⟨⟨{w | P w}, mul _ _⟩, i 1⟩, inv _⟩ f k)

theorem exists_hom (h : IsFrob Φ) {G : Type} [Group G] (α : inertia K →* G) (φ : G) (e : ∀ g, α (cj Φ g) * φ = φ * α g) :
    ∃ s : weil K →* G, (∀ g, s (ofI g) = α g) ∧ s Φ = φ := by
  let H : Subgroup (weil K × G) :=
    { carrier := {q | ∀ g, α (cj q.1 g) = q.2 * α g * q.2⁻¹}
      one_mem' := fun g => by simp
      mul_mem' := fun a b g => by simp [← inertiaConj_inertiaConj, a _, b _, mul_assoc]
      inv_mem' := fun {q} a g => by have := a (cj q.1⁻¹ g); rw [inertiaConj_inertiaConj, mul_inv_cancel, inertiaConj_one₂] at this; simp [this, mul_assoc] }
  have pw (k : ℤ) : ∀ g, α (cj (Φ ^ k) g) = φ ^ k * α g * (φ ^ k)⁻¹ := H.zpow_mem (x := (Φ, φ)) (fun g => eq_mul_inv_of_mul_eq (e g)) k
  obtain ⟨s, hs⟩ := Function.Injective.surjective_comp_right (f := fun q : inertia K × ℤ => ofI q.1 * Φ ^ q.2) (fun a b e => by
    have : a.2 = b.2 := by simpa [h.1.ne'] using congrArg (fun w : weil K => deg w.1) e
    exact Prod.ext (by simpa [this] using congrArg Subtype.val e) this) fun q => α q.1 * φ ^ q.2
  replace hs (g) (k : ℤ) : s (ofI g * Φ ^ k) = α g * φ ^ k := congrFun hs (g, k)
  refine ⟨.mk' s fun v w => ?_, fun g => by simpa using hs g 0, by simpa using hs 1 1⟩
  obtain ⟨g, k, rfl⟩ := exists_eq h v; obtain ⟨g', l, rfl⟩ := exists_eq h w
  rw [hs, hs]; simpa [pw, ofInertia_conj, zpow_add, mul_assoc] using hs (g * cj (Φ ^ k) g') (k + l)

theorem exists_z1 [FiniteDimensional ℚ_[p] K] (h : IsFrob Φ) {x : inertia K → n → Per p R} (cx : Continuous x)
    (mx : ∀ g g', x (g * g') = x g + tw ρ (ofI g) (x g')) (u : n → Per p R) (e : ∀ g, x (cj Φ g) + tw ρ (ofI (cj Φ g)) u = u + tw ρ Φ (x g)) :
    ∃ z ∈ Z1 ρ, (∀ g, z (ofI g) = x g) ∧ z Φ = u := by
  let af (w : weil K) (a : n → Per p R) : Equiv.Perm (n → Per p R) :=
    ⟨fun y => a + tw ρ w y, fun y => tw ρ w⁻¹ (y - a), fun _ => by simp [← tw_mul], fun _ => by simp [← tw_mul]⟩
  obtain ⟨s, s1, s2⟩ := exists_hom h (.mk' (fun g => af (ofI g) (x g)) fun g g' => Equiv.ext fun y => by simp [af, mx, tw_mul, add_assoc]) (af Φ u)
    fun g => Equiv.ext fun y => by simp [af, ← add_assoc, e, ← tw_mul]; simp [ofInertia_conj]
  have key := weil_ind h (P := fun w => ∀ a y, s w (a + y) = s w a + tw ρ w y) (fun g => by simp [s1, af, add_assoc]) (by simp [s2, af, add_assoc])
    (fun v w a b => by simp [a, b, tw_mul]) fun w k a y => (s w).injective (by simp [k, ← tw_mul])
  have mul (v w : weil K) : s (v * w) 0 = s v 0 + tw ρ v (s w 0) := by rw [← key]; simp
  replace s1 (g : inertia K) : s (ofI g) 0 = x g := by simp [s1, af]
  refine ⟨(s · 0), ⟨continuous_iff_continuousAt.2 fun w => ?_, mul⟩, s1, by simp [s2, af]⟩
  have o : IsOpenEmbedding (ofI (K := K)) := .inclusion (X := Weil p) (s := inertia K) (t := weil K) (fun _ h => h.1) (isOpen_inertia.preimage continuous_subtype_val)
  simpa using (((Homeomorph.mulLeft w).isOpenEmbedding.comp o).continuousAt_iff (g := (s · 0)) (x := 1)).1
    ((by fun_prop : Continuous fun g => s w 0 + tw ρ w (x g)).congr fun g => by rw [← s1, ← mul]; rfl).continuousAt

theorem z1_ext (h : IsFrob Φ) {z z'} (a : z ∈ Z1 ρ) (b : z' ∈ Z1 ρ) (i : ∀ g, z (ofI g) = z' (ofI g)) (f : z Φ = z' Φ) : z = z' :=
  funext <| weil_ind h i f (fun v w c d => by rw [a.2, b.2, c, d]) fun w e => by
    have := i 1
    rwa [map_one, ← inv_mul_cancel w, a.2, b.2, e, add_left_inj] at this

@[simp] theorem annulusTwist_periodRestrict (h : ∀ s ∈ J', s + deg w.1 ∈ J) (x) : twA ρ w h (rs J x) = rs J' (tw ρ w x) := by ext; simp [annulusTwist_apply, periodRestrict_apply, tw_apply]
theorem inertiaTwist_eq_op (g : inertia K) : twI J ρ g = op ρ (ofI g) J J := rfl
theorem inertiaRestrict_eq (z : weil K → n → Per p R) (g) : inertiaRestrict₂ J z g = rs J (z (ofI g)) := rfl

theorem continuous_act (x : Ann p R J) : Continuous fun g : inertia K => Ann.act (deg_inertia g) x := continuous_iff_continuousAt.2 fun g =>
  Ann.dense_res.induction_on x (AnnulusFontaineMap.isClosed_tendsto (𝓝 g) (fun g => Ann.act (deg_inertia g)) (fun _ _ => Ann.norm_mor_le ..)
    (Ann.continuous_act (deg_inertia g))) fun x => by simp only [Ann.act_res]; exact Continuous.continuousAt (by fun_prop)

theorem inertiaCoboundary_mem_inertiaCocycles (y) : inertiaCoboundary₃ J ρ y ∈ InertiaCocycles J ρ :=
  ⟨continuous_pi fun i => (continuous_finsetSum _ fun j _ => ((ρ.comp ofI).continuous.matrix_elem i j).smul (continuous_act (y j))).sub
    (continuous_const (y := y i)), fun v w => by simp [inertiaCoboundary_apply, inertiaTwist_eq_op]⟩

end ArtinSoluble.L.Blk.FrobeniusEquationRadii
