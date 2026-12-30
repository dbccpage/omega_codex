import Gln.GaussianModel.FiniteCovers.ApproximateModules.SpectralTheorem
import Gln.GaussianModel.FiniteCovers.ApproximateModules.ExchangeableArrays

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Set Equiv Filter

variable {K F : Lin} [Tensor K] [Tensor F] {J κ β : Type} [MeasurableSpace β] {R T : Set Site} {j : SitedFieldEmbedding K F} {M : κ → F.Sub Unit} {t ε c η : ℝ}
  {Y : J → K.Sub Unit} {B : Spins}

theorem Members.inv_iff (h : Members R T Y) {u : Label K β} (o : u.In (On Tᶜ)) : (∀ a, u.Inv (Y a)) ↔ ∀ V, Submod T Y (u V) := by
  have k (a) {V} (v : MeasurableSet V) : rk (Y a ⊓ u V ⊔ Y a ⊓ u Vᶜ) = rk (Y a ⊓ u V) + rk (Y a ⊓ u Vᶜ) ∧ rk (u Vᶜ) = 1 - rk (u V) := by
    refine ⟨?_, by simp [u.rk_eq, v, MeasureTheory.measureReal_compl]⟩
    rw [← rk_sup_add_inf, ← inf_inf_distrib_left, (u.isCompl v).inf_eq_bot]; simp [rk_bot]
  simp only [Label.inv_iff, Lin.Sub.pow_unit]
  refine ⟨fun i V => ⟨o V, fun a => ?_⟩, fun s a V v => (eq_of_le_of_rk_le (by simp) ?_).ge⟩
  · by_cases v : MeasurableSet V
    · have := h.thin a (o Vᶜ); rw [(k a v).2] at this; linarith [rk_mono (i a V v), (k a v).1]
    · simp [u.junk v, rk_bot]
  · rw [(k a v).1, h.rk_inf (s _), h.rk_inf (s _), (k a v).2]; linarith

theorem gain_eq [Fintype κ] {Y X' X : F.Sub Unit} (l : X' ≤ X) (e : rk (Y ⊓ X') = rk Y * rk X') : gain M Y X' X = ∑ k, meet Y (M k) X' X :=
  Finset.sum_congr rfl fun k _ => by
    rw [meet, on_inf (on_mem l _), rk_on (on_mem l _).1, e, on, sup_comm _ X', sup_comm _ X', sup_inf_assoc_of_le _ l]; ring

theorem Members.array (h : Members (B.sites {0}) T Y) (d : Disjoint (B.sites univ) T) :
    Members (B.sites univ) T (fun p : ℕ × J => B.copy p.1 (Y p.2)) ∧ (∀ n a, On (B.sites {n} ∪ T) (B.copy n (Y a))) ∧
      ∀ π n a, perm (B.move π) (B.copy n (Y a)) = B.copy (π n) (Y a) := by
  have fix (π) (s) (m : s ∈ T) : B.move π s = s := B.move_fix_compl (A := univ) (by simp) s (d.subset_compl_left m)
  have sub (A) : B.sites A ⊆ B.sites univ := B.sites_mono (subset_univ A)
  have lies (n a) : On (B.sites {n} ∪ T) (B.copy n (Y a)) := by
    simpa [image_union, Site.image_of_fix (fix _)] using On.image (h.lies a) (B.move (swap 0 n))
  refine ⟨⟨by simp, h.spin, d, fun p => On.mono (lies ..) (union_subset_union_left _ (sub _)), fun ⟨n, a⟩ X o => ?_, fun ⟨n, a⟩ ⟨m, b⟩ g f dg => ?_⟩, lies,
    fun π n a => B.move_copy_off (On.compl (h.lies a) (.union_right (B.disjoint_sites (by simp)) (d.mono_left (sub _)))) π n⟩
  · obtain ⟨X, rfl⟩ : ∃ Z, B.copy n Z = X := ⟨_, perm_perm_inv _ X⟩
    simpa [← Hom.map_inf] using h.thin a (X := X) (on_image_perm.1 (by rwa [Equiv.image_compl, Site.image_of_fix (fix (swap 0 n))]))
  rcases eq_or_ne n m with rfl | ne
  · have D : Disjoint (B.sites univ) (g '' T) := by rw [← Site.image_of_fix f]; exact (disjoint_image_iff g.injective).2 d
    have : perm g (B.copy n (Y b)) = B.copy n (perm g (Y b)) := by
      rw [← perm_mul, ← perm_mul]; refine On.congr (h.lies b) fun s m => m.elim (fun m => ?_) fun m => ?_
      · simp [f s (sub _ m), f (B.move (swap 0 n) s) (by simpa using sub _ m)]
      · simp [fix _ s m, B.move_fix_compl (A := univ) (π := swap 0 n) (by simp) _ (D.subset_compl_left ⟨s, m, rfl⟩)]
    simpa [this, ← Hom.map_inf] using h.comm a b (fun s m => f s (sub _ m)) dg
  · have D : Disjoint (B.sites univ) (g '' T) := by rw [← Site.image_of_fix f]; exact (disjoint_image_iff g.injective).2 d
    simp [(On.indep (lies n a) (On.copy (lies m b) fun s m => f s (sub _ m))
      (.union_left (.union_right (B.disjoint_sites (by simpa)) (D.mono_left (sub _))) (.union_right (d.mono_left (sub _)).symm dg))).rk_inf]

theorem Members.add {M : κ → K.Sub Unit} (h : Members R T Y) (o : ∀ k, On T (M k)) : Members R T (Sum.elim Y M) ∧
    ∀ X, Submod T (Sum.elim Y M) X ↔ Submod T Y X := by
  have s (X) : Submod T (Sum.elim Y M) X ↔ Submod T Y X :=
    ⟨fun x => x.comp Sum.inl, fun x => ⟨x.1, Sum.rec x.2 fun k => (On.indep_compl (o k) x.1).rk_inf.ge⟩⟩
  have e : ∀ a, IsExpr R T Y (Sum.elim Y M a) := Sum.rec h.expr_member fun k => h.expr_spin (o k)
  exact ⟨⟨h.1, h.2, h.3, fun a => (e a).1, Sum.rec h.thin fun k _ x => (On.indep_compl (o k) x).rk_inf.le,
    fun a b g f d => by simpa using ((s _).2 ((e b).copy f d)).2 a⟩, s⟩

variable [Fintype J] [Fintype κ]

theorem measurable_decide {α : Type} [MeasurableSpace α] {f : α → ℝ} (r : ℝ) (m : Measurable f) : Measurable fun x => decide (r < f x) :=
  measurable_to_bool (by simpa [preimage] using measurableSet_lt (measurable_const (a := r)) m)

namespace Eigen
variable (e : Eigen (B.sites univ) T (Sum.elim (fun p : ℕ × J => j (B.copy p.1 (Y p.2))) M))

def s (n : ℕ) (x : e.Ξ) : ℝ := ∑ p : J × κ, e.θ (.inl (n, p.1)) (.inr p.2) x

def D (n m : ℕ) (x : e.Ξ) : ℝ := ∑ i, e.θ (.inl (n, i)) (.inl (m, i)) x

theorem ms (n) : Measurable (e.s n) := by unfold s; fun_prop
omit [Fintype κ] in
theorem measurable_D (n m) : Measurable (e.D n m) := by unfold D; fun_prop
omit [Fintype κ] in
theorem D_comm (n m x) : e.D n m x = e.D m n x := Finset.sum_congr rfl fun i _ => (e.point _ _ (.inl (0, i)) x).2.1

theorem triangle {n m x} (l : ∑ i, (rk (Y i) - η) < e.D n m x) : e.s m x ≤ e.s n x + Fintype.card κ * (Fintype.card J * η) := by
  have := Finset.sum_le_sum (s := .univ) fun (p : J × κ) _ => (e.point (.inl (n, p.1)) (.inl (m, p.1)) (.inr p.2) x).2.2
  simp only [D, s, Sum.elim_inl, Emb.rk_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Fintype.sum_prod_type_right, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at this l ⊢
  linear_combination this + (Fintype.card κ : ℝ) * l.le

variable (h : Members (B.sites {0}) T Y) (d : Disjoint (B.sites univ) T) (oM : ∀ k, On T (M k))
include h d

omit [Fintype J] [Fintype κ] in
theorem mv (π n a) : perm (B.move π) (j (B.copy n (Y a))) = j (B.copy (π n) (Y a)) := by rw [← j.map_perm, (h.array d).2.2]

omit [Fintype J] [Fintype κ] in
include oM in
theorem loc {α : Type} (I) (p q : α → ℕ × J ⊕ κ) {f : _ → β} (m : Measurable f) (a : ∀ k, (p k).elim (·.1 ∈ I) fun _ => True)
    (b : ∀ k, (q k).elim (·.1 ∈ I) fun _ => True) : (e.U.map fun x => f fun k => e.θ (p k) (q k) x).In (On (B.sites I)) := fun V => by
  have o : ∀ a : ℕ × J ⊕ κ, a.elim (·.1 ∈ I) (fun _ => True) → On (B.sites I ∪ (B.sites univ)ᶜ) (a.elim (fun p => j (B.copy p.1 (Y p.2))) M) :=
    Sum.rec (fun p m => j.on (On.mono ((h.array d).2.1 ..) (union_subset_union (B.sites_mono (by simpa)) d.subset_compl_left)))
      fun k _ => On.inr (On.compl (oM k) d)
  refine On.mono (On.inter (e.lies.map V) (e.mem_fun p q m (On.closed _) (fun _ _ g X f x => ?_) (fun k => o _ (a k)) (fun k => o _ (b k)) V)) (by grind)
  simpa only [g.image_compl, Site.image_of_fix f] using On.copy x fun s m => f s (B.sites_mono (subset_univ I) m)

include oM in
theorem s_spec {V} (v : MeasurableSet V) : On (B.sites {0}) (e.U (e.s 0 ⁻¹' V)) ∧ B.copy 1 (e.U (e.s 0 ⁻¹' V)) = e.U (e.s 1 ⁻¹' V) := by
  rw [← Label.map_apply (m := e.ms 0) _ v, ← Label.map_apply (m := e.ms 1) _ v]
  exact ⟨e.loc (α := J × κ) h d oM {0} (fun p => .inl (0, p.1)) (fun p => .inr p.2) (f := fun v => ∑ i, v i) (by fun_prop) (by simp) (by simp) V,
    congr($(e.move_fun (κ := J × κ) (fun p => .inl (0, p.1)) (fun p => .inr p.2) (f := fun v => ∑ i, v i) (by fun_prop)
      (fun p => .inl (1, p.1)) (fun p => .inr p.2) (B.move_fix_compl (π := swap 0 1) (by simp)) (fun p => mv h d _ 0 p.1)
      fun p => On.fixed (On.compl (oM _) d) (B.move_fix_compl (by simp))) V)⟩

variable [Complete K] [Complete F]

theorem gain_eq (n) {X' X} (x : Submod T (fun p : ℕ × J => j (B.copy p.1 (Y p.2))) X') (l : X' ≤ X) :
    ∑ a, gain M (j (B.copy n (Y a))) X' X = ∑ p : J × κ, meet (j (B.copy n (Y p.1))) (M p.2) X' X := by
  rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun a _ => ApproximateModules.gain_eq l (((h.array d).1.image j).rk_inf x (n, a))

theorem exists_bad (w : Witness T j M t c (B.sites {0}) Y) (oM : ∀ k, On T (M k)) : ∃ c', ∑ a, (c + t * rk (Y a)) < c' ∧ e.U (e.s 0 ⁻¹' Ici c') ≠ ⊥ := by
  obtain ⟨X', X, l, x', x, o', o, w⟩ := w
  have sub := (((h.array d).1.image j).add oM).2
  have up {X} (x : Submod T (fun a => j (Y a)) X) (o : On (B.sites {0}) X) : Submod T (fun p : ℕ × J => j (B.copy p.1 (Y p.2))) X := by
    refine ⟨x.1, fun ⟨n, a⟩ => ?_⟩
    rcases eq_or_ne n 0 with rfl | ne
    · simpa using x.2 a
    · exact (On.indep (j.on ((h.array d).2.1 n a)) o (.union_left (B.disjoint_sites (by simpa)) h.disjoint.symm)).rk_inf.ge
  rw [← Finset.sum_mul] at w
  obtain ⟨c', lc, w⟩ := ((continuous_mul_const (rk X - rk X')).continuousAt.eventually_lt_const w).exists_gt
  refine ⟨c', lc, fun z => w.not_ge ?_⟩
  have := e.le (κ := J × κ) (fun p => .inl (0, p.1)) (fun p => .inr p.2) (c := c') ((sub _).2 (up x' o')) ((sub _).2 (up x o)) l <| by
    have := (e.U.isCompl (e.ms 0 (measurableSet_Ici (a := c')))).sup_eq_top
    rw [z, bot_sup_eq] at this
    exact le_top.trans (this.ge.trans (e.U.mono (measurableSet_le (e.ms 0) measurable_const) fun _ m => le_of_not_ge (α := ℝ) m))
  simpa using (gain_eq h d 0 (up x' o') l).trans_le this

omit [Fintype κ] [Complete F] in
include oM in
theorem exists_array (r : ℝ) : ∃ U : Label K _, IsArray B U ∧ (∀ V, (U.image j.toEmb).Inv (e.U V)) ∧
    (∀ V, Submod T (fun p : ℕ × J => B.copy p.1 (Y p.2)) (U V)) ∧ ∀ n m b, j (U {h | h n m = b}) = e.U {x | decide (r < e.D n m x) = b} := by
  have mh : Measurable fun x n m => decide (r < e.D n m x) := .of_eval fun n => .of_eval fun m => measurable_decide r (e.measurable_D n m)
  obtain ⟨U, eU⟩ := Label.exists_image (u := e.U.map _ mh) j.toEmb fun V =>
    let ⟨X, _, x⟩ := e.mem_fun (κ := ℕ × ℕ × J) (P := j.range.toClass) (fun p => .inl (p.1, p.2.2)) (fun p => .inl p.2)
      (f := fun v n m => decide (r < ∑ i, v (n, m, i))) (.of_eval fun n => .of_eval fun m => measurable_decide r (by fun_prop)) j.range.closed
      (fun _ _ g _ _ => j.range.perm_mem g) (fun _ => ⟨_, trivial, rfl⟩) (fun _ => ⟨_, trivial, rfl⟩) V
    ⟨X, x⟩
  have jU {V} (v : MeasurableSet V) : j (U V) = e.U {x | (fun n m => decide (r < e.D n m x)) ∈ V} := congr($eU V).trans (Label.map_apply _ v)
  have eh (n m) : (U.map (· n m)).image j.toEmb = e.U.map _ (measurable_decide r (e.measurable_D n m)) := by rw [Label.image_map, eU, Label.map_map]
  have mf := measurable_decide r (f := fun v : J → ℝ => ∑ i, v i) (by fun_prop)
  refine ⟨U, ⟨fun n m V => j.on_iff.1 ?_, fun π n m => (Label.image_inj j.toEmb).1 ?_, ?_⟩, fun V => eU ▸ e.U.inv_le_map (e.U.in_inv V), fun V => ?_,
    fun n m b => jU (measurableSet_eq_fun (by fun_prop) measurable_const)⟩
  · rw [← Label.image_apply, eh]
    exact e.loc h d oM {n, m} (fun i => .inl (n, i)) (fun i => .inl (m, i)) mf (by simp) (by simp) V
  · rw [Label.image_perm, eh, eh]
    exact e.move_fun (fun i => .inl (n, i)) (fun i => .inl (m, i)) mf (fun i => .inl (π n, i)) (fun i => .inl (π m, i)) (B.move_fix_compl (by simp))
      (mv h d π n) (mv h d π m)
  · rw [← U.law_image j.toEmb, eU, Label.law_map, MeasureTheory.ae_map_iff mh.aemeasurable (by measurability)]
    exact .of_forall fun x n m => by beta_reduce; rw [e.D_comm]
  · by_cases v : MeasurableSet V
    exacts [(submod_image j).1 (jU v ▸ (e.submod _).comp Sum.inl), U.junk v ▸ (h.array d).1.isLat.bot]

theorem no_cluster (bl : IsBlindHiddenFromClosedField j T M t ε) (lt : ∑ a, (ε + t * rk (Y a)) < c - 2 * (Fintype.card κ * (Fintype.card J * η)))
    (ne : e.U (e.s 0 ⁻¹' Ici c) ≠ ⊥) : e.U (e.s 0 ⁻¹' Ici c ∩ e.s 1 ⁻¹' Ici c ∩ e.D 0 1 ⁻¹' Iic (∑ i, (rk (Y i) - η))) ≠ ⊥ := fun z => by
  obtain ⟨hW, lies, -⟩ := h.array d
  have sub := ((hW.image j).add bl.lies).2
  obtain ⟨U, arr, inv, sK, jU⟩ := e.exists_array h d bl.lies (∑ i, (rk (Y i) - η))
  generalize eq : c - 2 * (Fintype.card κ * (Fintype.card J * η)) = c₂ at lt
  obtain ⟨γ, g0, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) |c₂|
  have E := e.s_spec h d bl.lies (measurableSet_Ici (a := c))
  have mE (n) := e.ms n (measurableSet_Ici (a := c))
  have mG (n m) : MeasurableSet {x | decide (∑ i, (rk (Y i) - η) < e.D n m x) = true} := measurable_decide _ (e.measurable_D n m) (.singleton true)
  obtain ⟨u, ou, iu, few⟩ := arr.exists_event bl.toClosed j E.1 (e.s_spec h d bl.lies (measurableSet_Iio (a := c₂))).1 (inv _) (inv _) ne (by
    have mZ := ((mE 0).inter (mE 1)).inter (e.measurable_D 0 1 (measurableSet_Iic (a := ∑ i, (rk (Y i) - η))))
    rw [E.2, jU, ← e.U.inter (mE 0) (mE 1)]
    refine le_trans ?_ (sup_le le_rfl (z.le.trans bot_le))
    rw [← e.U.union (mG 0 1) mZ]
    exact e.U.mono ((mG 0 1).union mZ) fun x m => (lt_or_ge _ (e.D 0 1 x)).imp decide_eq_true (⟨m, ·⟩)) (by
    have v (n m : ℕ) : MeasurableSet {h : ℕ → ℕ → Bool | h n m} := measurableSet_eq_fun (by fun_prop) measurable_const
    have mN := e.ms 0 (measurableSet_Iio (a := c₂))
    rw [E.2, ofPred_and, U.inter (v ..) (v ..), Hom.map_inf, jU, jU, ← e.U.inter mN (mE 1), ← e.U.inter (mG ..) (mG ..),
      ← e.U.inter (mN.inter (mE 1)) ((mG ..).inter (mG ..)), eq_empty_of_forall_notMem (s := _ ∩ _), e.U.empty]
    exact fun x ⟨⟨(a : e.s 0 x < c₂), (b : c ≤ e.s 1 x)⟩, p, q⟩ => by
      linarith [e.triangle (of_decide_eq_true p), e.triangle (e.D_comm 1 2 x ▸ of_decide_eq_true q)]) g0
  have oR := ou.subset (B.sites_mono (subset_univ _))
  have sB := (hW.inv_iff (oR.subset d.subset_compl_right)).1 (fun ⟨n, a⟩ => by
    rcases eq_or_ne n 0 with rfl | ne
    · exact iu _ (On.compl (lies 0 a) (.union_right (B.disjoint_sites disjoint_compl_left) (d.mono_left (B.sites_mono (subset_univ _)))))
        ((hW.inv_iff fun V => (sK V).1).2 sK (0, a))
    · exact Label.inv_of_indep fun V => On.indep (lies n a) (ou V) (.union_left (B.disjoint_sites (by simpa)) h.disjoint.symm)) {true}
  have pos : 0 < rk (u {true}) := pos_of_mul_pos_right ((rk_nonneg _).trans_lt few) g0.le
  obtain ⟨X, n, x, sX, big⟩ := e.chain (κ := J × κ) (fun p => .inl (0, p.1)) (fun p => .inr p.2) (c := c₂) (s := (∑ a, (ε + t * rk (Y a))) * rk (u {true}))
    ((sub _).2 ((submod_image j).2 sB)) (j.on (oR _)) (by rw [Ne, ← rk_eq_zero, j.rk_eq]; exact pos.ne') (by
      change _ < c₂ * (_ - rk (_ ⊓ e.U (e.s 0 ⁻¹' Iio c₂))); rw [j.rk_eq]
      linear_combination mul_le_mul (le_abs_self c₂) few.le (rk_nonneg _) (abs_nonneg _) + mul_lt_mul_of_pos_right small pos)
  replace sX a := (sub _).1 (sX a)
  refine big.not_ge ((Finset.sum_congr rfl fun a _ => gain_eq h d 0 (sX a) (x.mono a.le_succ)).ge.trans ?_)
  rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => by simpa using bl.submod hW sB (oR _) (mt rk_eq_zero.2 pos.ne') x.mono x.bot x.top (fun a => (sX a).1) (0, a)

end Eigen

variable [Complete K] [Complete F]

theorem IsBlindHiddenFromClosedField.polarise [Nonempty J] (bl : IsBlindHiddenFromClosedField j T M t ε) (h : Members R T Y) (w : Witness T j M t c R Y) (e0 : 0 ≤ η)
    (lt : ε + 2 * Fintype.card κ * η < c) : ∃ γ > 0, ∀ δ > 0, ∃ ρ ∈ {ρ : J × Bool → ℝ | 2 * ∑ i, (rk (Y i) ^ 2 + η ^ 2) ≤ ∑ p, ρ p ^ 2},
      ∃ R E' E Y X' X, Nearly T j M t c γ δ ρ R E' E Y X' X := by
  obtain ⟨B, rfl, d⟩ := exists_spins h.space h.spin
  replace d : Disjoint (B.sites univ) T := by
    rw [show (univ : Set ℕ) = {0} ∪ Ici 1 by clear * -; grind, B.sites_union]; exact h.disjoint.union_left d.symm
  have hW := (h.array d).1
  obtain ⟨hA, sub⟩ := (hW.image j).add bl.lies
  obtain ⟨e⟩ := hA.eigen ((bl.rich.packings.image j).mono le_top)
  obtain ⟨c', lc, ne⟩ := e.exists_bad h d w bl.lies
  have z := e.no_cluster (η := η) h d bl (by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at lc ⊢; linear_combination lc + (Fintype.card J : ℝ) * lt.le) ne
  have mD := e.measurable_D 0 1 (measurableSet_Iic (a := ∑ i, (rk (Y i) - η)))
  have mE (n) := e.ms n (measurableSet_Ici (a := c'))
  obtain ⟨X, n, x, sX, big⟩ := e.chain (κ := Bool × J × κ) (fun p => .inl (cond p.1 0 1, p.2.1)) (fun p => .inr p.2.2) (c := 2 * c')
    (e.submod _) (e.lies _) z <| (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left lc two_pos) ((rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 z))).trans_eq <| by
      rw [← e.U.inter (((mE 0).inter (mE 1)).inter mD) (measurableSet_lt (by fun_prop) measurable_const),
        eq_empty_of_forall_notMem (s := _ ∩ _ ∩ _ ∩ _), e.U.empty, rk_bot, sub_zero]
      rintro x ⟨⟨⟨a, b⟩, -⟩, l⟩
      rw [mem_ofPred, Fintype.sum_prod_type, Fintype.sum_bool, two_mul] at l
      exact l.not_ge (add_le_add a b)
  replace sX a := (sub _).1 (sX a)
  rw [← x.top n le_rfl, ← sub_zero (rk (X n)), ← rk_bot (α := F.Sub Unit), ← x.bot, ← Finset.sum_range_sub fun a => rk (X a), Finset.mul_sum] at big
  obtain ⟨a, m, big⟩ := Finset.exists_lt_of_sum_lt big
  obtain ⟨U, -, -, sK, jU⟩ := e.exists_array h d bl.lies (∑ i, (rk (Y i) - η))
  have eA := jU 0 1 false; simp only [decide_eq_false_iff_not, not_lt] at eA
  refine hW.polarise (Y := fun p : J × Bool => B.copy (cond p.2 0 1) (Y p.1)) (fun p => ⟨(_, _), rfl⟩) bl.lies (by simp) (sK {h | h 0 1 = false}) e0
    (fun E' E e' e'' l k => ?_) (x.mono a.le_succ) ?_ (sX _) (sX _) ?_
  · simpa only [Sum.elim_inl, meet, on, ← Hom.map_inf, ← Hom.map_sup, j.rk_eq, Bool.cond_true, Bool.cond_false] using
      e.le (fun i => .inl (0, i)) (fun i => .inl (1, i)) ((sub _).2 ((submod_image j).2 e')) ((sub _).2 ((submod_image j).2 e'')) (j.mono l) ((j.mono k).trans eA.le)
  · rw [eA]; exact (x.mono (Finset.mem_range.1 m)).trans ((x.top n le_rfl).trans_le (e.U.mono mD inter_subset_right))
  · rw [Fintype.sum_prod_type] at big
    simp only [Fintype.sum_prod_type_right (α₂ := Bool), Eigen.gain_eq h d _ (sX a) (x.mono a.le_succ)]
    refine lt_of_eq_of_lt ?_ big; simp [Finset.sum_mul, mul_assoc]

theorem IsBlindHiddenFromClosedField.not_witness (bl : IsBlindHiddenFromClosedField j T M t ε) (h : Members R T Y) (lt : ε < c) : ¬Witness T j M t c R Y := by
  obtain ⟨η, e0, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (2 * Fintype.card κ)
  obtain ⟨n, big⟩ := exists_nat_gt (1 / η ^ 2)
  replace big : (1 - n * η ^ 2) * Fintype.card J ≤ ∑ a, rk (Y a) ^ 2 :=
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((div_le_iff₀ (by positivity)).1 big.le)) (by positivity)).trans (by positivity)
  induction n using Nat.strong_induction_on generalizing K F J R with | _ n ih
  intro w
  have : Nonempty J := let ⟨_, _, _, _, _, _, _, l⟩ := w; ⟨(Finset.exists_lt_of_sum_lt l).choose⟩
  obtain ⟨γ, g0, k⟩ := bl.polarise h w e0.le (by linarith)
  obtain ⟨R', Y', h', w', l⟩ := bl.exists_limit (isClosed_le continuous_const (by fun_prop)) g0 k
  simp only [mem_ofPred, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at l
  rcases n with _ | n
  · have := Finset.sum_le_card_nsmul .univ _ 1 fun a _ => pow_le_one₀ (n := 2) (rk_nonneg _) (rk_le_one (Y' a))
    have p : 0 < Fintype.card J * η ^ 2 := by positivity
    simp at this big; linarith
  · exact ih n n.lt_succ_self bl.upow h' (by simp at big ⊢; linarith) w'

theorem IsBlindHiddenFromClosedField.not_nearly (bl : IsBlindHiddenFromClosedField j T M t ε) (lt : ε < c) {γ : ℝ} (g0 : 0 < γ) :
    ∃ δ > 0, ∀ (ρ : J → ℝ) R E' E Y X' X, ¬Nearly T j M t c γ δ ρ R E' E Y X' X := by
  by_contra! h
  obtain ⟨R, Y, h, w, -⟩ := bl.exists_limit (J := J) (c := c) isClosed_univ g0 (by simpa using h)
  exact bl.upow.not_witness h lt w

end FiniteCoverTheory.ApproximateModules
