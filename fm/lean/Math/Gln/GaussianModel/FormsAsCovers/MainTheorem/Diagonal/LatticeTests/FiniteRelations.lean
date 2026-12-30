import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.ApproximateAgreement

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit RamanujanBound RamanujanBound.Axes Filter Topology Model.Over Tests.Filtration
open Tests.Limit (Lim)
open scoped ENNReal NNReal

local notation "I" => ℕ × ℕ × ℕ
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d b : ℕ} (X : Model P d) (H : (convex P).Convex) (C : ℕ) (m : ℝ≥0) (δ : ℝ) (k : Deg H → ℝ≥0)

local notation "𝔽" => X.self.Fn
local notation "𝐡" => Tests.Space.polar H

structure Pair (R V : Type) [Ring R] [BigLength R] [AddCommGroup V] [Module R V] where
  {x : 𝔽 → Module.End R V}
  y : 𝔽 →+* Module.End R V
  {ω : Submodule R V → ℝ≥0∞}
  {M N : Deg H → Submodule R V}
  {η : ℝ≥0}
  pos : 0 < η
  left : Side x ω M
  right : Side y ω N
  mono : Monotone ω
  sup (U U') : ω (U ⊔ U') ≤ ω U + ω U'
  map (s : 𝔽) (U : Submodule R V) : ω (U.map (y s)) ≤ ω U
  share (s : 𝔽) : ω (y s).range ≤ m * ‖s‖ₑ
  {Z : Submodule R V}
  first : 𝔤 (N 0) (M 0 ⊔ Z) ≤ η
  margin : ∀ n ≤ C, 𝔤 (N (n • 𝐡 + δ • 𝐡)) (N (n • 𝐡)) ≤ η
  spans : ∀ n ≤ C, missed y N (n • 𝐡 - d • 𝐡) ≤ η
  meets : ∀ n ≤ C, ∀ U, ω U ≤ 1 → 𝔤 (N (n • 𝐡) ⊓ U) ⊥ ≤ η

abbrev Sect := {s : X.self.Ring // ∃ D, s ∈ X.self.all.sec D}

variable {X H C m δ k} {𝒪 : Subsemiring X.F} (T : Test (X.self.all.axes H))

namespace Pair

variable {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] (p : Pair X H C m δ R V)

def Keeps (ζ : ℝ≥0∞) : 𝒪 × Sect X × 𝒪 × Sect X → Prop
  | (a, β, c, τ) => p.ω (p.y (X.self.embed a) * p.x (X.self.fn β) - p.y (X.self.embed c) * p.x (X.self.fn τ)).range ≤
    ζ + m * ‖X.self.embed a * X.self.fn β - X.self.embed c * X.self.fn τ‖ₑ

def Agrees (b K : ℕ) : Prop := (∀ n ≤ b, 𝔤 (p.N (n • 𝐡)) ⊥ ≤ K * p.η + 𝔤 (p.M (n • 𝐡 + δ • 𝐡)) ⊥) ∧
  ∀ a, (∀ n ≤ C, 𝔤 (p.M (n • 𝐡 + δ • 𝐡)) ⊥ ≤ p.η + 𝔤 (p.N (n • 𝐡)) ⊥) → T.Has p.right.exact.hom C p.N p.η a → T.Has p.left.exact.hom b (fun g => p.M (g + δ • 𝐡)) (K * p.η) a

theorem bot : p.ω ⊥ = 0 := by simpa using p.share 0

end Pair

variable {ι : Type} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {𝒰 : Ultrafilter ι} {V : Tests.Limit.Fam R} (p : ∀ i, Pair X H C m δ (R i) (V i))
  (pads : HasPads 𝒪) {π : ι → I} (t : Tendsto π 𝒰 tripleUltrafilter) (keeps : ∀ e : I → 𝒪 × _, ∀ ζ > 0, ∀ᶠ i in 𝒰, (p i).Keeps ζ (e (π i)))
  (bounds : ∀ i a, 𝔤 ((p i).M a) ⊥ ≤ (k a * (p i).η : ℝ≥0) ∧ 𝔤 ((p i).N a) ⊥ ≤ (k a * (p i).η : ℝ≥0))

open CategoryTheory Limits ZeroObject Tests.Limit in
instance neBot_big [∀ i, Algebra ℚ (R i)] {c} : (big R 𝒰 c).NeBot := frequently_true_iff_neBot _ |>.1 fun no => by
  let F : ModuleCat.{0} ℤ ⥤ Tests.Limit.Fam R := ⟨fun _ i => .of (R i) PUnit, fun _ => 0, fun _ => funext fun _ => by ext, by simp⟩
  have : F.Additive := ⟨(add_zero _).symm⟩
  obtain ⟨_, _, _, _, _, _, _, h, -⟩ := exists_lims (R := fun _ => R) (U := 𝒰) (c := fun _ => c) (fun _ => F) Empty.elim
    (fun _ => ⟨0, by simp, fun _ => tendsto_const_nhds.congr fun _ => (mul_eq_zero_of_right _ imageLength_zero).symm⟩) fun _ => no
  exact (h true).elim fun _ h => h.2 trivial

theorem lim_iSup {c} (L : Lim R 𝒰 c) {n : ℕ} (Z : Fin n → ∀ i, Submodule (R i) (V i)) : lim L (fun i => ⨆ j, Z j i) = ⨆ j, lim L (Z j) := by
  simpa [Finset.sup_univ_eq_iSup, ← iSup_apply] using! Finset.univ.apply_sup_eq_sup_comp (f := Z) (lim L) (lim_sup L) (lim_bot L)

include pads t keeps bounds

theorem exists_agree {L : Lim R 𝒰 fun i => (p i).η⁻¹} (sees : Sees L V) : letI q := (faint L (p · |>.ω)).mkQ
    ∃ (op : _) (y : X.self.flat.Fn →+* _), IsLimit op (fun a => (lim L (p · |>.M a)).map q) ∧ IsLimit (y ∘ X.self.seq) (fun a => (lim L (p · |>.N a)).map q) ∧
      (∀ s, AreSections s → op s ∘ₗ q = q ∘ₗ onEnd L V fun i => (p i).x (X.self.fn (s (π i)))) ∧ (∀ s, y (mk₃ s) ∘ₗ q = q ∘ₗ onEnd L V fun i => (p i).y (s (π i))) ∧
      ∀ a : Deg H, ∀ s ∈ X.self.all.sec a, ∀ τ β, AreSections τ → AreSections β → (termMap X H).ring s * X.self.seq τ = X.self.seq β → y ((termMap X H).ring s) * op τ = op β := by
  set K := faint L (p · |>.ω)
  have ex s (a : AreSections s) : ∃ f : Module.End L.S (_ ⧸ K), f ∘ₗ K.mkQ = K.mkQ ∘ₗ onEnd L V fun i => (p i).x (X.self.fn (s (π i))) :=
    ⟨K.mapQ K _ (faint_le fun i U => (p i).left.map U (a (π i)).choose_spec), rfl⟩
  choose! op e using ex
  have null {s : I → 𝔽} (z : mk₃ s = 0) : Tendsto (fun i => m * ‖s (π i)‖ₑ) 𝒰 (𝓝 0) := by
    simpa [z] using ENNReal.Tendsto.const_mul (a := m) (ENNReal.tendsto_ofReal ((tendsto_mk₃ s).comp t)) (by simp)
  obtain ⟨y, f⟩ : ∃ y : X.self.flat.Fn →+* Module.End L.S (_ ⧸ K), ∀ s, y (mk₃ s) ∘ₗ K.mkQ = K.mkQ ∘ₗ onEnd L V fun i => (p i).y (s (π i)) := by
    obtain ⟨g, eq⟩ : ∃ g : (I → 𝔽) →+* _, ∀ s, g s = onEnd L V fun i => (p i).y (s (π i)) := ⟨(onEnd L V).comp (.pi fun i => (p i).y.comp (Pi.evalRingHom _ (π i))), fun _ => rfl⟩
    let y : (I → 𝔽) →+* Module.End L.S (_ ⧸ K) :=
      .mk' ⟨⟨fun s => K.mapQ K (g s) (eq s ▸ faint_le fun i => (p i).map _), by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp
    refine ⟨RingHom.liftOfSurjective mk₃ mk₃_surjective ⟨y, fun s z => K.linearMap_qext (LinearMap.ext fun v =>
      congr(K.mkQ ($(eq s) v)).trans (mk_onEnd (tendsto_nhds_bot_mono' (null z) fun i => (p i).share _) v))⟩, fun s => ?_⟩
    rw [RingHom.liftOfRightInverse_comp_apply, ← eq]; rfl
  have e' s a v : op s (K.mkQ v) = K.mkQ _ := congr($(e s a) v)
  have f' s v : y (mk₃ s) (K.mkQ v) = K.mkQ _ := congr($(f s) v)
  refine ⟨op, y, isLimit_of (p · |>.bot) (p · |>.sup) (p · |>.left) (bounds · · |>.1) (p · |>.pos) sees t e',
    isLimit_of (p · |>.bot) (p · |>.sup) (p · |>.right) (bounds · · |>.2) (p · |>.pos) sees t fun s _ => f' (X.self.fn <| s ·), e, f, fun a s o τ β u v eq => ?_⟩
  obtain ⟨c, q, unit, frac⟩ := pads.exists_left o
  refine (unit.map y).mul_left_cancel (K.linearMap_qext (LinearMap.ext fun w => (sub_eq_zero.1 ?_).symm))
  rw [← mul_assoc, ← map_mul, frac, LinearMap.comp_apply, LinearMap.comp_apply, Module.End.mul_apply, Module.End.mul_apply, e' _ u, e' _ v, f', f', ← map_sub,
    ← Module.End.mul_apply, ← Module.End.mul_apply, ← LinearMap.sub_apply, ← map_mul, ← map_mul, ← map_sub]
  refine mk_onEnd (ENNReal.tendsto_nhds_zero.2 fun ε z => ?_) w
  filter_upwards [keeps (fun i => (q (i.1, i.2.1), ⟨_, v i⟩, c (i.1, i.2.1), ⟨_, u i⟩)) _ (ENNReal.half_pos z.ne'),
    (null (s := (fun i => X.self.embed (q (i.1, i.2.1))) * (X.self.fn <| β ·) - (fun i => X.self.embed (c (i.1, i.2.1))) * (X.self.fn <| τ ·))
      (by rw [map_sub, map_mul, map_mul, ← seq_apply, ← seq_apply, ← eq, ← frac, mul_assoc, sub_self])).eventually_le_const (ENNReal.half_pos z.ne')] with i a b
  exact le_trans a ((add_le_add le_rfl b).trans (ENNReal.add_halves ε).le)

variable [NeZero d] [∀ i, Algebra ℚ (R i)]

omit pads t keeps bounds in
variable (d b) in
def finiteRelationsBoundCost : ℕ := 4 * (d + 2) ^ (after d 2 b + d) + 2 +
  (after d 1 b + 1) * (after d 2 b * (agreementCostConst d (after d 2 b) * (after d 7 b * (after d 8 b * 2)) + (4 * (d + 2) ^ (after d 2 b + d) + 2)))

theorem eventually_agrees (big : X.IsBig H) (plain : T.IsPlain) (pos : 0 < δ) (far : after d 8 b ≤ C) (small : Tendsto (fun i => (p i).ω (p i).Z) 𝒰 (𝓝 0)) :
    ∀ᶠ i in 𝒰, (p i).Agrees T b (finiteRelationsBoundCost d b) := by
  have lt j : after d j b + d < after d (j + 1) b := lt_next _
  have _ : b + d < after d 1 b ∧ _ < after d 2 b ∧ _ < after d 3 b ∧ _ < after d 4 b ∧ _ < after d 5 b ∧ _ < after d 6 b ∧ _ < after d 7 b ∧ _ < after d 8 b :=
    ⟨lt 0, lt 1, lt 2, lt 3, lt 4, lt 5, lt 6, lt 7⟩
  have c i := inv_pos.2 (p i).pos
  have one {i x} (l : x ≤ ((p i).η : ℝ≥0∞)) := (inv_mul_le (m := 1) (p i).pos).2 (l.trans_eq (by rw [one_mul]))
  have bM a i := (inv_mul_le (p i).pos).2 (bounds i a).1
  have bN a i := (inv_mul_le (p i).pos).2 (bounds i a).2
  have kN i := (p i).right.exact.keeps.2 (p i).right.keeps
  have kM i : PartialClassEmbedding.Keeps _ _ fun g => (p i).M (g + δ • 𝐡) := (p i).left.exact.keeps.2 fun a b s m => (p i).left.keeps s (by rwa [add_sub_add_right_eq_sub])
  obtain ⟨L, sees, hN, hM⟩ := ((eventually_sees (U := 𝒰) fun _ : Unit => V).and
    ((eventually_has (b := after d 7 b) (fun i => plain.acts (p i).right.exact) kN c fun n l i =>
      (bN (n • 𝐡) i).trans (ENNReal.coe_le_coe.2 (Finset.le_sup (f := fun n : ℕ => k (n • 𝐡)) (Finset.mem_Iic.2 l)))).and
    (eventually_has (b := b) (fun i => plain.acts (p i).left.exact) kM c fun n l i =>
      (bM (n • 𝐡 + δ • 𝐡) i).trans (ENNReal.coe_le_coe.2 (Finset.le_sup (f := fun n : ℕ => k (n • 𝐡 + δ • 𝐡)) (Finset.mem_Iic.2 l)))))).exists
  replace sees := sees ()
  obtain ⟨op, y, lM, lN, ex, ey, agree⟩ := exists_agree p pads t keeps bounds sees
  have meets n (l : n ≤ C) := gauge_faint (p · |>.bot) (p · |>.sup) (p · |>.pos) sees (p · |>.meets n l)
  replace small := le_faint (L := L) (ω := (p · |>.ω)) small
  generalize faint L (p · |>.ω) = K at *
  have tM a := lim_bot L ▸ sees.tendsto (.of_forall (bM a))
  have tN a := lim_bot L ▸ sees.tendsto (.of_forall (bN a))
  have le {Z Z' : ∀ i, Submodule (R i) (V i)} (l : ∀ i, 𝔤 (Z i) (Z' i) ≤ (p i).η) : 𝔤 ((lim L Z).map K.mkQ) ((lim L Z').map K.mkQ) ≤ (1 : ℝ≥0) :=
    (QuaternionForms.Gauge.map_le ..).trans (sees.le (.of_forall fun i => one (l i)))
  have first := le (p · |>.first)
  rw [lim_sup, Submodule.map_sup, LinearMap.le_ker_iff_map.1 (small.trans K.ker_mkQ.ge), sup_bot_eq] at first
  have spans n (l : n ≤ C) : missed (fun s => y (mk₃ fun _ => s)) (fun a => (lim L (p · |>.N a)).map K.mkQ) (n • 𝐡 - d • 𝐡) ≤ (1 : ℝ≥0) := by
    simpa only [missed, lim_iSup, Submodule.map_iSup, ← map_onEnd, ← Submodule.map_comp, ey] using le (p · |>.spans n l)
  have full n (l : n ≤ C) : 𝔤 (lim L (p · |>.N (n • 𝐡))) ⊥ ≤ 𝔤 ((lim L (p · |>.N (n • 𝐡))).map K.mkQ) ⊥ + 1 := by
    grw [← meets n l]; simpa only [K.ker_mkQ] using (QuaternionForms.Gauge.map_add_ker _ K.mkQ _).ge
  unfold finiteRelationsBoundCost
  obtain ⟨A, eq⟩ : ∃ A, 4 * (d + 2) ^ (after d 2 b + d) = A := ⟨_, rfl⟩
  have lower n (l : n ≤ after d 2 b) : 𝔤 (lim L (p · |>.N (n • 𝐡))) ⊥ ≤ A + 1 + 𝔤 ((lim L (p · |>.M (n • 𝐡 + δ • 𝐡))).map K.mkQ) ⊥ := by
    have := lM.gauge_le (b := n) big lN pos agree first (fun n _ => le (p · |>.margin n (by omega))) fun n _ => spans n (by omega)
    grw [← lN.le_plus big, plus_le _ _ pos, QuaternionForms.Gauge.closure_right] at this
    grw [full n (by omega), QuaternionForms.Gauge.triangle _ _ ((lim L (p · |>.M (n • 𝐡 + δ • 𝐡))).map K.mkQ), this, add_right_comm, ← eq]
    push_cast; rw [mul_one]; gcongr; exact le_add_left one_le_two
  rw [eq]
  refine .and ((eventually_all_finite (Set.finite_le_nat b)).2 fun n (l : n ≤ b) => ((tN (n • 𝐡)).eventually_lt ((tM (n • 𝐡 + δ • 𝐡)).const_add (A + 2 : ℝ≥0∞))
    ((lower n (by omega)).trans_lt (ENNReal.add_lt_add_of_lt_of_le (lM.ne_top _) (mod_cast by omega) ((QuaternionForms.Gauge.map_bot ..).trans_le (QuaternionForms.Gauge.anti_right _ bot_le))))).mono
      fun i l => ?_) ?_
  · have := mul_le_mul_right l.le (p i).η
    simp only [mul_add, ← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ (p i).pos.ne', ENNReal.coe_one, one_mul] at this
    grw [this, ← Nat.le_add_right]; exact le_of_eq (by push_cast; ring)
  by_contra no
  obtain ⟨a, no⟩ := ((Ultrafilter.eventually_not.2 no).mono fun _ => not_forall.1).choice
  simp only [Classical.not_imp, eventually_and] at no
  obtain ⟨size, has, no⟩ := no
  replace size n (l : n ≤ C) := le_of_tendsto_of_tendsto (tM (n • 𝐡 + δ • 𝐡)) ((tN (n • 𝐡)).const_add 1) (size.mono fun i s => by
    dsimp only; grw [s n l, mul_add, one le_rfl]; rfl)
  obtain ⟨B, bound⟩ := T.exists_bound ((Finset.Iic d).sup fun n => k (n • 𝐡))
  obtain ⟨x, -, near⟩ := (isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds (𝒰.map fun i => a i / (p i).η) (le_principal_iff.2 (has.mono fun i h =>
    mem_closedBall_zero_iff.2 (bound (p i).pos (h.mono (by omega) le_rfl) fun n l =>
      (bounds i _).2.trans (ENNReal.coe_le_coe.2 (mul_le_mul_left (Finset.le_sup (f := fun n : ℕ => k (n • 𝐡)) (Finset.mem_Iic.2 l)) _)))))
  replace near : ∀ᶠ i in 𝒰, |a i - x / ((p i).η⁻¹ : ℝ≥0)| ≤ (p i).η := (Metric.tendsto_nhds.1 near 1 one_pos).mono fun i l => by
    have z : (0 : ℝ) < (p i).η := (p i).pos
    rw [Real.dist_eq, div_sub' z.ne', abs_div, NNReal.abs_eq, div_lt_one z] at l
    simpa [mul_comm] using l.le
  have two : (2 : ℝ≥0) ≤ after d 7 b * (after d 8 b * 2) := mod_cast (by nlinarith : 2 ≤ after d 7 b * (after d 8 b * 2))
  have more := ENNReal.coe_le_coe.2 (one_le_two.trans two)
  have act : IsAction (fun g : Deg H => X.self.all.sec g) fun s => op fun _ => s := lM.action.comp (Pi.constRingHom I _) fun a => ⟨a, fun _ m => NearSection₂.of_mem big fun _ => m⟩
  have h := ((hN 2 x).1 ((has.and near).mono fun i h => (h.1.congr h.2).mono far (by simp [two_mul]))).push (b := after d 6 b) (.lim L kN)
    (ρ' := ((IsAction.of y).res (X.self.constantSectionMap H)).hom) (φ := K.mkQ) (IsAction.commutes_lim _ _ fun _ s _ => (ey fun _ => X.self.fn s).symm) (plain.acts _) fun n (l : n ≤ after d 7 b) => by
      rw [K.ker_mkQ]; exact (meets n (by omega)).trans (mod_cast (by omega : 1 ≤ after d 8 b * 2))
  have size' n (l : n ≤ after d 6 b) : 𝔤 ((lim L (p · |>.M (n • 𝐡 + δ • 𝐡))).map K.mkQ) ⊥ ≤
      (after d 7 b * (after d 8 b * 2) : ℝ≥0) + 𝔤 ((lim L (p · |>.N (n • 𝐡))).map K.mkQ) ⊥ := by
    grw [QuaternionForms.Gauge.map_bot _ _ (lim L (p · |>.M _)), QuaternionForms.Gauge.anti_right _ bot_le, size n (by omega), full n (by omega), ← two]; exact le_of_eq (by push_cast; ring)
  replace h := (lM.has (b := after d 2 b) big lN pos agree plain ⟨first.trans more, by simpa only [zero_smul, zero_add] using size' 0 zero_le,
    fun n (l : n ≤ after d 6 b) => (le (p · |>.margin n (by omega))).trans more, fun n (l : n ≤ after d 6 b) => (spans n (by omega)).trans more⟩ size' h act).mono le_rfl
      (le_self_add (b := (A + 2 : ℝ≥0)))
  replace h := h.pull (b := after d 1 b) (.lim L kM) (IsAction.commutes_lim _ _ fun _ s m => (ex (fun _ => s) fun _ => ⟨_, m⟩).symm)
    (sees.keeps_acts fun i => plain.acts (p i).left.exact) fun n (l : n ≤ after d 2 b) => ENNReal.le_of_add_le_add_left (lM.ne_top (n • 𝐡 + δ • 𝐡))
      ((QuaternionForms.Gauge.map_add_ker ..).trans_le (le_trans (by grw [size n (by omega), lower n l]; exact le_of_eq (by push_cast; ring))
        (add_le_add le_rfl (ENNReal.coe_le_coe.2 le_add_self))))
  obtain ⟨i, h, near, no⟩ := (((hM _ _).2 h (mul_pos (Nat.cast_pos.2 (show 0 < after d 2 b by omega)) (by positivity))).and (near.and no)).exists
  refine no ((h.congr ((abs_sub_comm ..).trans_le near)).mono le_rfl ?_)
  rw [div_inv_eq_mul, ← add_one_mul]
  exact mul_le_mul_left (mod_cast (add_comm ..).trans_le (Nat.add_le_add (by omega) le_rfl)) _

omit t keeps bounds in
variable (m k) in
theorem HasPads.exists_agrees (big : X.IsBig H) (plain : T.IsPlain) (pos : 0 < δ) : ∃ s : Finset (𝒪 × _), ∃ ζ > 0,
    ∀ (R V : Type) [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] (p : Pair X H (after d 8 b) m δ R V), (∀ e ∈ s, p.Keeps ζ e) → p.ω p.Z ≤ ζ →
      (∀ a, 𝔤 (p.M a) ⊥ ≤ (k a * p.η : ℝ≥0) ∧ 𝔤 (p.N a) ⊥ ≤ (k a * p.η : ℝ≥0)) → p.Agrees T b (finiteRelationsBoundCost d b) := by
  by_contra! no
  choose R V _ _ _ _ _ p keeps small bounds no using fun j : _ × ℕ => no j.1 (j.2 : ℝ≥0∞)⁻¹ (by simp)
  obtain ⟨𝒱, l⟩ := Ultrafilter.exists_le ((atTop : Filter (Finset (𝒪 × Sect X × 𝒪 × Sect X))) ×ˢ (atTop : Filter ℕ))
  have all {Q : I × Finset (𝒪 × Sect X × 𝒪 × Sect X) × ℕ → Prop} : (∀ᶠ q in tripleUltrafilter, ∀ᶠ j in 𝒱, Q (q, j)) → ∀ᶠ i in tripleUltrafilter.bind fun q : I => 𝒱.map (q, ·), Q i := id
  exact (eventually_agrees (𝒰 := tripleUltrafilter.bind fun q : I => 𝒱.map (q, ·)) (V := fun i => .of (R i.2) (V i.2)) (π := Prod.fst) T (p ·.2) pads
    (fun U m => all (Q := (·.1 ∈ U)) (by simpa only [eventually_const])) (fun e ζ z => all (.of_forall fun q =>
      l (((eventually_ge_atTop {e q}).prod_mk (ENNReal.tendsto_inv_nat_nhds_zero.eventually_le_const z)).mono fun j o =>
        le_trans (keeps j _ (o.1 (Finset.mem_singleton_self _))) (add_le_add o.2 le_rfl)))) (bounds ·.2) big plain pos le_rfl (ENNReal.tendsto_nhds_zero.2 fun ζ z =>
    all (.of_forall fun _ => l (((ENNReal.tendsto_inv_nat_nhds_zero.eventually_le_const z).prod_inr _).mono fun j => (small j).trans)))).exists.elim (no ·.2)

omit t keeps bounds in
variable (m) in
theorem HasPads.exists_list (big : X.IsBig H) (plain : T.IsPlain) (pos : 0 < δ) (K : ℝ≥0) : ∃ s : Finset (𝒪 × _), ∃ ζ > 0,
    ∀ {R V : Type} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] (p : Pair X H (after d 8 b) m δ R V), (∀ e ∈ s, p.Keeps ζ e) → p.ω p.Z ≤ ζ →
      𝔤 (p.M (δ • 𝐡)) ⊥ ≤ K * p.η → 𝔤 (p.N ((after d 8 b + 2) • 𝐡 + δ • 𝐡)) ⊥ ≤ K * p.η → p.Agrees T b (2 * finiteRelationsBoundCost d b + 1) := by
  choose k hk using exists_growth (X.self.all.rich H) 0 pos
  choose k' hk' using exists_growth (X.self.all.rich H) (-(d • 𝐡)) one_pos
  obtain ⟨s, ζ, z, h⟩ := pads.exists_agrees (b := b) m (fun a => max (k a) (k' a) * K) T big plain pos
  have far : b ≤ after d 8 b := le_after 8
  generalize after d 8 b = C at *
  refine ⟨s, ζ, z, fun {R V _ _ _ _ _} p keeps small bM bN => ?_⟩
  have kM := p.left.exact.keeps.2 p.left.keeps
  have kN := p.right.exact.keeps.2 p.right.keeps
  have one {u : _ → Module.End R V} (h : IsAction (fun g : Deg H => X.self.all.sec g) u) (t : ℝ) (l : 0 ≤ t) : ∃ x ∈ X.self.all.deg H (t • 𝐡), h.hom x = 1 :=
    ⟨_, of_mem _ 1, (h.hom_of (X.self.all.one (smul_nonneg l big.nonneg))).trans h.one⟩
  let M := gen (X.self.all.deg H) p.left.exact.hom (p.M 0) 0
  let N := p.N ⊓ gen (X.self.all.deg H) p.right.exact.hom (p.N ((C + 1 + δ) • 𝐡)) (-(d • 𝐡))
  have le a : M a ≤ p.M a := gen_le fun _ m => kM m
  have eq (t : ℝ) {a} (e : t • 𝐡 = a) (u : 0 ≤ t + d) (v : t ≤ C + 1 + δ) : N a = p.N a := e ▸ inf_eq_left.2 fun w m => by
    obtain ⟨x, o, e⟩ := one p.right.exact _ u
    simpa only [e] using! mem_gen (ρ := p.right.exact.hom) (x := x) (a := t • 𝐡) (c := -(d • 𝐡)) (by convert o using 2; module) (p.right.mono big v m)
  have row n (l : n ≤ C) : N (n • 𝐡) = p.N (n • 𝐡) ∧ N (n • 𝐡 + δ • 𝐡) = p.N (n • 𝐡 + δ • 𝐡) ∧ N (n • 𝐡 - d • 𝐡) = p.N (n • 𝐡 - d • 𝐡) ∧
      N (n • 𝐡 - d • 𝐡 + 𝐡) = p.N (n • 𝐡 - d • 𝐡 + 𝐡) := by
    refine ⟨eq n (by module) ?_ ?_, eq (n + δ) (by module) ?_ ?_, eq (n - d) (by module) ?_ ?_, eq (n - d + 1) (by module) ?_ ?_⟩ <;>
      linarith [Nat.cast_le (α := ℝ).2 l, n.cast_nonneg (α := ℝ), d.cast_nonneg (α := ℝ)]
  obtain ⟨lower, has⟩ := h R V { p with
    M, N
    left := { p.left with keeps := p.left.exact.keeps.1 keeps_gen }
    right := { p.right with keeps := p.right.exact.keeps.1 fun _ _ _ m v o => ⟨kN m v o.1, keeps_gen m v o.2⟩ }
    first := (QuaternionForms.Gauge.mono _ inf_le_left (sup_le_sup_right (fun v m => by
      simpa using mem_gen (ρ := p.left.exact.hom) (a := 0) (c := 0) (x := 1) (by simpa using SetLike.one_mem_graded (X.self.all.deg H)) m) _)).trans p.first
    margin := fun n l => by simpa only [row n l] using p.margin n l
    spans := fun n l => by simpa only [missed, row n l] using p.spans n l
    meets := fun n l => by simpa only [row n l] using p.meets n l } keeps small fun a =>
      ⟨(hk a _ fun t l => one _ t l.le).trans (by grw [zero_add, ← le_max_left, mul_assoc]; exact mul_le_mul_right ((QuaternionForms.Gauge.mono_left _ (le _)).trans bM) _),
      ((QuaternionForms.Gauge.mono_left _ inf_le_right).trans (hk' a _ fun t l => one _ t l.le)).trans (by
        grw [← le_max_right, mul_assoc]
        exact mul_le_mul_right ((QuaternionForms.Gauge.mono_left _ (gen_le fun x m => kN (by convert m using 2; rw [show (X.self.all.axes H).h = 𝐡 from rfl]; module))).trans bN) _)⟩
  dsimp only at lower has
  replace lower n l := (congrArg (𝔤 · ⊥) (row n (le_trans l far)).1).ge.trans (lower n l)
  refine ⟨fun n l => by grw [lower n l, le]; gcongr; omega, fun a size t => ((has a (fun n l => by grw [le, (row n l).1, size n l]) ((t.near (N' := N) (δ := 0) fun n l => by
    rw [show (X.self.all.axes H).h = 𝐡 from rfl, (row n l).1]; simp).mono le_rfl (add_zero _).le)).near (δ := p.η + finiteRelationsBoundCost d b * p.η) fun n l => ⟨(QuaternionForms.Gauge.eq_zero _ (le _)).trans_le zero_le, ?_⟩).mono le_rfl
      (le_of_eq (by push_cast; ring))⟩
  replace size := size n (l.trans far)
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, (t.isNearlyRegularLattice_of_has kN).finite (l.trans far)⟩)
    ((QuaternionForms.Gauge.mono_left _ (le _)).trans size)) (((QuaternionForms.Gauge.add_of_le _ (le _) bot_le).trans_le size).trans ?_)
  grw [lower n l]; exact (add_assoc ..).ge

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
