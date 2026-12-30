import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.BlockInclusion
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.MapsIntoGraded
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLattices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open ValLat PeriodBoundGradedLattices
section
variable {L L' : Type} [RkLat L] [RkLat L']
theorem val_le_rel (a c : L) : val a ≤ val c + rel a c := by linarith [val_sub_val a c, rel_nonneg c a]
theorem rel_sup2 (a c a' c' : L) : rel (a ⊔ c) (a' ⊔ c') ≤ rel a a' + rel c c' :=
  (rel_sup_left_le _ _ _).trans (add_le_add (rel_anti_right _ le_sup_left) (rel_anti_right _ le_sup_right))
theorem rel_inf2 (a c a' c' : L) : rel (a ⊓ c) (a' ⊓ c') ≤ rel a a' + rel c c' :=
  (rel_inf_right_le _ _ _).trans (add_le_add (rel_mono_left inf_le_left _) (rel_mono_left inf_le_right _))
theorem rel_lip {f : L → L'} (m : Monotone f) {C : ℝ} (h : ∀ a c, c ≤ a → val (f a) - val (f c) ≤ C * (val a - val c)) (a c : L) :
    rel (f a) (f c) ≤ C * rel a c := le_trans (sub_le_sub_left (val_mono (m.map_inf_le a c)) _) (h _ _ inf_le_left)
theorem joint_chain_map_bounds (e : L →o L') {c : ℕ → L} {c' : ℕ → L'} {n : ℕ} (h : Chn c n) (h' : Chn c' n) (l : ∀ i, e (c i) ≤ c' i) (v : ∀ i, val (c' i) = val (c i))
    (x y : L) {δ : ℝ} (k : ∀ i < n, ∀ a s, a = x ⊓ c i ⊔ c (i + 1) → s = y ⊓ c i ⊔ c (i + 1) → rel (e a) (e (x ⊓ c i) ⊔ e (c (i + 1))) ≤ δ ∧
      rel (e s) (e (y ⊓ c i) ⊔ e (c (i + 1))) ≤ δ ∧ rel (e (a ⊔ s)) (e a ⊔ e s) ≤ δ ∧ val (a ⊔ s) - val (e (a ⊔ s)) ≤ δ ∧ val (a ⊓ s) - val (e (a ⊓ s)) ≤ δ) :
    jt c n x y - n * (4 * δ) ≤ jt c' n (e x) (e y) ∧ jt c' n (e x) (e y) + val x + val y ≤ jt c n x y + val (e x) + val (e y) + n * (3 * δ) := by
  have q : ∀ z i, rel (e (z ⊓ c i ⊔ c (i + 1))) (e z ⊓ c' i ⊔ c' (i + 1)) ≤ rel (e (z ⊓ c i ⊔ c (i + 1))) (e (z ⊓ c i) ⊔ e (c (i + 1))) := fun z i =>
    rel_anti_right _ (sup_le_sup ((e.monotone.map_inf_le _ _).trans (inf_le_inf_left _ (l i))) (l _))
  have t : ∀ d : ℝ, n * d = ∑ _i ∈ Finset.range n, d := fun d => by simp
  rw [← Gd.sum_graded_pieces_telescope h x, ← Gd.sum_graded_pieces_telescope h y, ← Gd.sum_graded_pieces_telescope h' (e x), ← Gd.sum_graded_pieces_telescope h' (e y), t, t]
  simp only [jt, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum fun i m => ?_, Finset.sum_le_sum fun i m => ?_⟩ <;>
    obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := k i (Finset.mem_range.1 m) _ _ rfl rfl <;>
    rw [sup_sup_distrib_right (x ⊓ c i), sup_sup_distrib_right (e x ⊓ c' i), v] <;> have := q x i <;> have := q y i
  · linarith [val_le_rel (e (x ⊓ c i ⊔ c (i + 1) ⊔ (y ⊓ c i ⊔ c (i + 1)))) (e (x ⊓ c i ⊔ c (i + 1)) ⊔ e (y ⊓ c i ⊔ c (i + 1))),
      val_le_rel (e (x ⊓ c i ⊔ c (i + 1)) ⊔ e (y ⊓ c i ⊔ c (i + 1))) (e x ⊓ c' i ⊔ c' (i + 1) ⊔ (e y ⊓ c' i ⊔ c' (i + 1))),
      rel_sup2 (e (x ⊓ c i ⊔ c (i + 1))) (e (y ⊓ c i ⊔ c (i + 1))) (e x ⊓ c' i ⊔ c' (i + 1)) (e y ⊓ c' i ⊔ c' (i + 1))]
  · linarith [val_mono (e.monotone.map_inf_le (x ⊓ c i ⊔ c (i + 1)) (y ⊓ c i ⊔ c (i + 1))),
      val_le_rel (e (x ⊓ c i ⊔ c (i + 1)) ⊓ e (y ⊓ c i ⊔ c (i + 1))) ((e x ⊓ c' i ⊔ c' (i + 1)) ⊓ (e y ⊓ c' i ⊔ c' (i + 1))),
      rel_inf2 (e (x ⊓ c i ⊔ c (i + 1))) (e (y ⊓ c i ⊔ c (i + 1))) (e x ⊓ c' i ⊔ c' (i + 1)) (e y ⊓ c' i ⊔ c' (i + 1)),
      modular (x ⊓ c i ⊔ c (i + 1)) (y ⊓ c i ⊔ c (i + 1)), modular (e x ⊓ c' i ⊔ c' (i + 1)) (e y ⊓ c' i ⊔ c' (i + 1))]
theorem rat_le {x y : Fil L} {x' y' : Fil L'} (h : ∀ a c : ℚ, val (x.step a ⊓ y.step c) ≤ val (x'.step a ⊓ y'.step c)) (a c : ℝ) :
    val (x.step a ⊓ y.step c) ≤ val (x'.step a ⊓ y'.step c) := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨a', l, p⟩ := left_near x' a (half_pos e)
  obtain ⟨c', l', p'⟩ := left_near y' c (half_pos e)
  obtain ⟨s, i, k⟩ := exists_rat_btwn l
  obtain ⟨t, i', k'⟩ := exists_rat_btwn l'
  linarith [h s t, val_mono (inf_le_inf (x.anti k.le) (y.anti k'.le)), val_mono (inf_le_inf (x'.anti i.le) (y'.anti i'.le)),
    val_le_rel (x'.step a' ⊓ y'.step c') (x'.step a ⊓ y'.step c), rel_inf2 (x'.step a') (y'.step c') (x'.step a) (y'.step c)]
def Same (x y : Fil L) (x' y' : Fil L') : Prop := ∀ a c : ℚ, val (x'.step a ⊓ y'.step c) = val (x.step a ⊓ y.step c)
variable {x y : Fil L} {x' y' : Fil L'}
theorem Same.all (h : Same x y x' y') (a c : ℝ) : val (x'.step a ⊓ y'.step c) = val (x.step a ⊓ y.step c) :=
  le_antisymm (rat_le (fun a c => (h a c).le) a c) (rat_le (fun a c => (h a c).ge) a c)
theorem Same.box (h : Same x y x' y') (c : ℝ) : val ((x' ⊞₂ y').step c) = val ((x ⊞₂ y).step c) := by
  have : Fil.law2 x' y' = Fil.law2 x y := Fil.jointLaw_unique _ _ fun a c => by rw [Fil.jointLaw_Ici_prod_Ici, h.all]
  rw [← Fil.law_Ici, ← Fil.law_Ici, Fil.law_box, Fil.law_box, this]
theorem same_one (h : ∀ a : ℚ, val (x'.step a) = val (x.step a)) (a : ℝ) : val (x'.step a) = val (x.step a) := by
  simpa using Same.all (x := x) (y := x) (x' := x') (y' := x') (fun a c => by
    rcases le_total (a : ℝ) c with l | l
    · rw [inf_eq_right.2 (x.anti l), inf_eq_right.2 (x'.anti l), h]
    · rw [inf_eq_left.2 (x.anti l), inf_eq_left.2 (x'.anti l), h]) a a
theorem dist_of_join (m : mass L = mass L') (h : ∀ a : ℚ, val (x'.step a) = val (x.step a)) (h' : ∀ a : ℚ, val (y'.step a) = val (y.step a))
    (k : ∀ a c : ℚ, val (x'.step a ⊔ y'.step c) = val (x.step a ⊔ y.step c)) : dist x' y' = dist x y := by
  have s : Same x y x' y' := fun a c => by linarith [modular (x.step a) (y.step c), modular (x'.step a) (y'.step c), h a, h' c, k a c]
  have j : ∀ a c, val (x'.step a ⊔ y'.step c) = val (x.step a ⊔ y.step c) := fun a c => by
    linarith [modular (x.step a) (y.step c), modular (x'.step a) (y'.step c), same_one h a, same_one h' c, s.all a c]
  exact le_antisymm (PeriodBoundGradedLattices.joinProperty_holds _ _ _ _ m.symm (same_one h) (same_one h') fun a c => (j a c).le)
    (PeriodBoundGradedLattices.joinProperty_holds _ _ _ _ m (fun a => (same_one h a).symm) (fun a => (same_one h' a).symm) fun a c => (j a c).ge)
end

universe u
variable {𝒰 : Ultrafilter ℕ} {I : Type u}
theorem ev_eps {Φ : Filter I} [CountableInterFilter Φ] {f g : I → ℝ} (C : ℝ) (h : ∀ ε > 0, ∀ᶠ i in Φ, f i ≤ g i + C * ε) : ∀ᶠ i in Φ, f i ≤ g i :=
  (eventually_countable_forall.2 fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)).mono fun i k => ge_of_tendsto' (by
    simpa only [mul_zero, add_zero] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).const_add (g i)) k
structure NearJoinPreservingMaps (𝒰 : Ultrafilter ℕ) (Φ : Filter I) (wt : ℕ → ℝ) where
  T : ℕ → Type
  [rT : ∀ j, RkLat (T j)]
  N : Type
  [rN : RkLat N]
  U : RkLat.IsUltra 𝒰 T N
  g : Grad 𝒰 T
  T' : I → ℕ → Type
  [rT' : ∀ i j, RkLat (T' i j)]
  N' : I → Type
  [rN' : ∀ i, RkLat (N' i)]
  U' : ∀ i, RkLat.IsUltra 𝒰 (T' i) (N' i)
  ev : ∀ i j, T j →o T' i j
  one : ∀ j, 1 ≤ wt j
  mass : ∀ i, mass N = mass (N' i)
  bot : ∀ i j, ev i j ⊥ = ⊥
  lb : ∀ C (F : ∀ j, Set (T j)), (∀ j, (F j).Finite) → (∀ᶠ j in (𝒰 : Filter ℕ), F j ⊆ g.Low C j) →
    ∀ᶠ i in Φ, ∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), ∀ x ∈ F j, wt j * (val x - val (ev i j x)) ≤ ε
  sup : ∀ i C C', ∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), ∀ x ∈ g.Low C j, ∀ y ∈ g.Low C' j, wt j * rel (ev i j (x ⊔ y)) (ev i j x ⊔ ev i j y) ≤ ε
attribute [instance] NearJoinPreservingMaps.rT NearJoinPreservingMaps.rN NearJoinPreservingMaps.rT' NearJoinPreservingMaps.rN'
namespace NearJoinPreservingMaps
variable {Φ : Filter I} {wt : ℕ → ℝ} (E : NearJoinPreservingMaps 𝒰 Φ wt)
def Lo (u : ∀ j, E.T j) : Prop := ∃ C, ∀ᶠ j in (𝒰 : Filter ℕ), u j ∈ E.g.Low C j
def cv (i : I) (u : ∀ j, E.T j) : E.N' i := (E.U' i).cls fun j => E.ev i j (u j)
def JointLawFirstRelation (α : E.N) (z : ∀ i, E.N' i) : Prop := ∀ ε > 0, ∃ u, E.Lo u ∧ rel α (E.U.cls u) ≤ ε ∧ ∀ᶠ i in Φ, rel (E.cv i u) (z i) ≤ ε
def JointLawSecondRelation (α : E.N) (z : ∀ i, E.N' i) : Prop := E.JointLawFirstRelation α z ∧ ∀ᶠ i in Φ, val (z i) ≤ val α
def Rel (x : Fil E.N) (z : ∀ i, Fil (E.N' i)) : Prop := ∀ c, E.JointLawSecondRelation (x.step c) fun i => (z i).step c
include E in
theorem wt_le {j} {a ε : ℝ} (h : wt j * a ≤ ε) (e : 0 < ε) : a ≤ ε := by
  by_contra k; nlinarith [E.one j]
variable {E} {u u' : ∀ j, E.T j} {α α' : E.N} {z z' : ∀ i, E.N' i}
theorem Lo.val (h : E.Lo u) : ∀ᶠ i in Φ, val (E.U.cls u) ≤ val (E.cv i u) := let ⟨C, h⟩ := h
  (E.lb C (fun j => {u j}) (fun _ => Set.finite_singleton _) (h.mono fun _ => Set.singleton_subset_iff.2)).mono fun i k =>
    le_of_forall_pos_le_add fun ε e => sub_le_iff_le_add'.1 (le_of_tendsto ((E.U.tendsto_val u).sub ((E.U' i).tendsto_val _))
      ((k ε e).mono fun _ k => E.wt_le (k _ rfl) e))
theorem Lo.lat (h : E.Lo u) (h' : E.Lo u') : E.Lo (u ⊔ u') ∧ E.Lo (u ⊓ u') := let ⟨C, h⟩ := h; let ⟨C', h'⟩ := h'; let ⟨D, k⟩ := E.g.lat C C'
  ⟨⟨D, by filter_upwards [h, h', k] with j a c k using (k _ a _ c).1⟩, D, by filter_upwards [h, h', k] with j a c k using (k _ a _ c).2⟩
theorem cls_le {T : ℕ → Type} [∀ j, RkLat (T j)] {N : Type} [RkLat N] (U : RkLat.IsUltra 𝒰 T N) {x y}
    (h : ∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), rel (x j) (y j) ≤ ε) : U.cls x ≤ U.cls y :=
  le_of_rel (le_of_forall_pos_le_add fun ε e => (le_of_tendsto (U.tendsto_rel x y) (h ε e)).trans_eq (zero_add _).symm)
theorem Lo.sup (h : E.Lo u) (h' : E.Lo u') (i) : E.cv i (u ⊔ u') ≤ E.cv i u ⊔ E.cv i u' := let ⟨C, h⟩ := h; let ⟨C', h'⟩ := h'
  (cls_le _ fun ε e => by filter_upwards [h, h', E.sup i C C' ε e] with j a c k using E.wt_le (k _ a _ c) e).trans_eq (SupHomClass.map_sup _ _ _)
theorem cv_mono (i) (h : u ≤ u') : E.cv i u ≤ E.cv i u' := OrderHomClass.mono (E.U' i).cls fun j => (E.ev i j).monotone (h j)
theorem in_near (h : ∀ ε > 0, ∃ β w, rel α β ≤ ε ∧ (∀ᶠ i in Φ, rel (w i) (z i) ≤ ε) ∧ E.JointLawFirstRelation β w) : E.JointLawFirstRelation α z := fun ε e =>
  let ⟨β, w, p, q, k⟩ := h _ (half_pos e); let ⟨u, l, p', q'⟩ := k _ (half_pos e)
  ⟨u, l, by linarith [rel_triangle α β (E.U.cls u)], (q.and q').mono fun i a => by linarith [rel_triangle (E.cv i u) (w i) (z i), a.1, a.2]⟩
theorem JointLawFirstRelation.mono (h : E.JointLawFirstRelation α z) (a : α' ≤ α) (a' : ∀ᶠ i in Φ, z i ≤ z' i) : E.JointLawFirstRelation α' z' :=
  in_near fun _ e => ⟨α, z, (rel_of_le a).trans_le e.le, a'.mono fun _ a => (rel_of_le a).trans_le e.le, h⟩
theorem JointLawFirstRelation.lat (h : E.JointLawFirstRelation α z) (h' : E.JointLawFirstRelation α' z') : E.JointLawFirstRelation (α ⊔ α') (z ⊔ z') ∧ E.JointLawFirstRelation (α ⊓ α') (z ⊓ z') := by
  refine ⟨fun ε e => ?_, fun ε e => ?_⟩ <;> obtain ⟨u, l, p, q⟩ := h _ (half_pos e) <;> obtain ⟨u', l', p', q'⟩ := h' _ (half_pos e)
  · exact ⟨_, (l.lat l').1, by rw [SupHomClass.map_sup]; linarith [rel_sup2 α α' (E.U.cls u) (E.U.cls u')], (q.and q').mono fun i a =>
      (rel_mono_left (l.sup l' i) _).trans ((rel_sup2 _ _ _ _).trans (by linarith [a.1, a.2]))⟩
  · exact ⟨_, (l.lat l').2, by rw [InfHomClass.map_inf]; linarith [rel_inf2 α α' (E.U.cls u) (E.U.cls u')], (q.and q').mono fun i a =>
      (rel_mono_left (le_inf (cv_mono i inf_le_left) (cv_mono i inf_le_right)) _).trans ((rel_inf2 _ _ _ _).trans (by linarith [a.1, a.2]))⟩
theorem lo_ends : E.Lo ⊤ ∧ E.Lo ⊥ := let ⟨C, h⟩ := E.g.ends; ⟨⟨C, h.mono fun _ a => a.1⟩, C, h.mono fun _ a => a.2⟩
theorem in_top : E.JointLawFirstRelation α ⊤ := fun _ e => ⟨⊤, lo_ends.1, (rel_of_le (le_top.trans E.U.cls_top.ge)).trans_le e.le,
  .of_forall fun _ => (rel_of_le le_top).trans_le e.le⟩
theorem in_bot : E.JointLawFirstRelation ⊥ z := fun _ e => ⟨⊥, lo_ends.2, (rel_of_le bot_le).trans_le e.le, .of_forall fun i => (rel_of_le
  (((congrArg _ (funext (E.bot i))).trans (E.U' i).cls_bot).le.trans bot_le)).trans_le e.le⟩
theorem in_iSup {J : Type} {f : J → E.N} (h : ∀ a, E.JointLawFirstRelation (f a) z) : E.JointLawFirstRelation (⨆ a, f a) z := in_near fun ε e => by
  obtain ⟨s, l⟩ := RkLat.exists_finset_sup f e
  refine ⟨s.sup f, z, ?_, .of_forall fun _ => (rel_of_le le_rfl).trans_le e.le,
    Finset.sup_induction (p := fun w => E.JointLawFirstRelation w z) in_bot (fun _ a _ c => sup_idem z ▸ (a.lat c).1) fun i _ => h i⟩
  rw [rel, inf_eq_right.2 (Finset.sup_le fun i _ => le_iSup f i)]; linarith
theorem JointLawFirstRelation.map {E₂ : NearJoinPreservingMaps 𝒰 Φ wt} {β w} (h : E.JointLawFirstRelation α z) {C : ℝ} (p : 0 < C) (k : ∀ u, E.Lo u → ∃ u', E₂.Lo u' ∧ rel β (E₂.U.cls u') ≤ C * rel α (E.U.cls u) ∧
    ∀ᶠ i in Φ, rel (E₂.cv i u') (w i) ≤ C * rel (E.cv i u) (z i)) : E₂.JointLawFirstRelation β w := fun ε e =>
  let ⟨u, l, a, c⟩ := h _ (div_pos e p); let ⟨u', l', a', c'⟩ := k u l
  ⟨u', l', a'.trans ((le_div_iff₀' p).1 a), (c.and c').mono fun _ a => a.2.trans ((le_div_iff₀' p).1 a.1)⟩
variable [CountableInterFilter Φ]
theorem JointLawFirstRelation.val (h : E.JointLawFirstRelation α z) : ∀ᶠ i in Φ, val α ≤ val (z i) := ev_eps 2 fun ε e => let ⟨u, l, p, q⟩ := h ε e
  (q.and l.val).mono fun i a => by linarith [val_le_rel α (E.U.cls u), val_le_rel (E.cv i u) (z i), a.1, a.2]
theorem JointLawSecondRelation.eq (h : E.JointLawSecondRelation α z) : ∀ᶠ i in Φ, val (z i) = val α := (h.2.and h.1.val).mono fun _ a => a.1.antisymm a.2
theorem JointLawSecondRelation.lat (h : E.JointLawSecondRelation α z) (h' : E.JointLawSecondRelation α' z') : ∀ᶠ i in Φ, val (z i ⊔ z' i) = val (α ⊔ α') ∧ val (z i ⊓ z' i) = val (α ⊓ α') := by
  filter_upwards [h.2, h'.2, (h.1.lat h'.1).1.val, (h.1.lat h'.1).2.val] with i a a' (c : _ ≤ val (z i ⊔ z' i)) (c' : _ ≤ val (z i ⊓ z' i))
  constructor <;> linarith [modular α α', modular (z i) (z' i)]
omit [CountableInterFilter Φ] in
theorem JointLawSecondRelation.rep (h : E.JointLawSecondRelation α z) {ε : ℝ} (e : 0 < ε) : ∃ u, E.Lo u ∧ ∀ᶠ i in Φ, d1 α (E.U.cls u) ≤ 3 * ε ∧ d1 (E.cv i u) (z i) ≤ 3 * ε ∧
    val (E.cv i u) ≤ val (E.U.cls u) + 2 * ε := let ⟨u, l, p, q⟩ := h.1 ε e
  ⟨u, l, by
    filter_upwards [q, l.val, h.2] with i a c d
    simp only [d1_eq]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [val_sub_val α (E.U.cls u), val_sub_val (E.cv i u) (z i), rel_nonneg (E.U.cls u) α, rel_nonneg (z i) (E.cv i u)]⟩
variable {x x' : Fil E.N} {y y' : ∀ i, Fil (E.N' i)}
theorem rat2 {p : ℚ → ℚ → I → Prop} (h : ∀ a c, ∀ᶠ i in Φ, p a c i) : ∀ᶠ i in Φ, ∀ a c, p a c i :=
  eventually_countable_forall.2 fun a => eventually_countable_forall.2 (h a)
theorem Rel.dist (h : E.Rel x y) (h' : E.Rel x' y') : ∀ᶠ i in Φ, dist (y i) (y' i) = dist x x' :=
  (rat2 fun a c => ((h a).eq.and (h' a).eq).and ((h a).lat (h' c))).mono fun i k =>
    dist_of_join (E.mass i) (fun a => (k a a).1.1) (fun a => (k a a).1.2) fun a c => (k a c).2.1
theorem Rel.box (h : E.Rel x y) (h' : E.Rel x' y') : E.Rel (x ⊞₂ x') fun i => y i ⊞₂ y' i := fun c => by
  have s : ∀ᶠ i in Φ, Same x x' (y i) (y' i) := (rat2 fun a c => (h a).lat (h' c)).mono fun i k a c => (k a c).2
  refine ⟨in_near fun ε e => ?_, s.mono fun i s => (s.box c).le⟩
  obtain ⟨c', l, p⟩ := left_near (x ⊞₂ x') c e
  refine ⟨_, fun i => (y i ⊞₂ y' i).step c', (rel_of_le le_rfl).trans_le e.le, s.mono fun i s => ?_, ?_⟩
  · rw [rel, inf_eq_right.2 (Fil.anti _ l.le)] at p ⊢
    rwa [s.box, s.box]
  · simp only [Fil.box_step]
    exact (in_iSup fun a => ((h a).1.lat (h' (c' - a)).1).2.mono le_rfl (.of_forall fun i => le_iInf₂ fun u k => le_iSup_of_le a
      (inf_le_inf_left _ ((y' i).anti (sub_le_sub_right (le_of_lt k) a))))).mono (iInf₂_le c' l) (.of_forall fun _ => le_rfl)
omit [CountableInterFilter Φ] in
theorem Rel.smul (h : E.Rel x y) (c : ℝ≥0) : E.Rel (c • x) fun i => c • y i := fun a => by
  rcases eq_or_ne c 0 with rfl | n
  · simp only [HCone.zero_smul, Fil.zero_step]; split_ifs
    exacts [⟨in_top, .of_forall fun i => (E.mass i).ge⟩, ⟨in_bot, .of_forall fun i => by simp [RkLat.val_bot]⟩]
  · simp only [Fil.smul_step n]; exact h _
omit [CountableInterFilter Φ] in
theorem Rel.congr (h : E.Rel x y) (e : ∀ᶠ i in Φ, y i = y' i) : E.Rel x y' := fun c =>
  ⟨(h c).1.mono le_rfl (e.mono fun _ e => by rw [e]), ((h c).2.and e).mono fun _ a => by simpa only [a.2] using a.1⟩
end NearJoinPreservingMaps

end TranscendenceDegreeOne.E
