import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.CyclicThickPoint
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ApproximateInclusion
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SharpLaw.DegreeHalving

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Volume Filter Topology FormsAsCovers.Blur.Thick.Ladder
open Grand.Variety hiding Term
open Submodule (span subset_span span_le)
open FormsAsCovers.Blur.True (Close)
open FormsAsCovers.Blur.Dense (Thin)
open scoped Pointwise

variable {k F Q E V : Type} [OpField k] [OpField F] [OpField Q] [Consts k F] [Consts F Q] [VField V] {θ θ' δ δ' ρ ρ' ε : ℝ}

theorem thin_multiples {R : Type} [Ring R] {z : R →+* V} {S : Set R} (int : ∀ a, 0 ≤ v (z a)) : Thin θ δ (z '' S) → Thin θ δ (z '' multiples ⊤ S)
  | ⟨e, n, h⟩ => ⟨e, n, Set.forall_mem_image.2 fun _ => AddSubgroup.closure_induction (p := fun a _ => ∃ b, rks θ (z a - e * b) ≤ 0)
    (Set.forall_mem_image2.2 fun a m c _ => let ⟨b, l⟩ := h _ ⟨a, m, rfl⟩; ⟨b * z c, by grw [map_mul, ← mul_assoc, ← sub_mul, rks_mul_int_le (int c), l]⟩) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨a, l⟩ ⟨b, k⟩ => ⟨a + b, by grw [map_add, mul_add, add_sub_add_comm, rks_add_le, l, k, add_zero]⟩)
    fun _ _ ⟨a, l⟩ => ⟨-a, by rwa [map_neg, mul_neg, neg_sub_neg, rks_sub_comm]⟩⟩

theorem exists_tens {S T : Finset F} (h : Volume.Sep S T) : ∃ g : 𝔖, (∀ s ∈ S, g • s = ev s) ∧ ∀ t ∈ T, g • t = od t := by
  obtain ⟨⟨u, e⟩, v, o⟩ := And.intro (exists_move_on TestsBoundedBy.even S.countable_toSet) (exists_move_on TestsBoundedBy.odd T.countable_toSet)
  obtain ⟨g, a, b⟩ := Apart.exists_glue (x := ((↑) : S → F)) (y := ((↑) : T → F)) (g := u) (h := v)
    (pi_apart.2 fun s => (pi_apart.2 fun t : T => (h s s.2 t t.2).symm).symm)
    (pi_apart.2 fun s => (pi_apart.2 fun t => by simpa only [Pi.smul_apply, ← e s s.2, ← o t t.2] using! (evenEmbedding_apart_oddEmbedding s.1 t.1).symm).symm)
  exact ⟨g, fun s m => (congrFun a ⟨s, m⟩).trans (e s m).symm, fun s m => (congrFun b ⟨s, m⟩).trans (o s m).symm⟩

structure Valued (x : F →ₒ Q) where
  V : Type
  [field : VField V]
  z : poly x →+* V
  int (h : poly x) : 0 ≤ v (z h)
  copy {g : 𝔖} {a b : poly x} : g • a.1 = b → g • z a = z b

attribute [instance] Valued.field

variable {x : F →ₒ Q}

variable (x) in
def px : F →+* poly x := x.toRingHom.codRestrict _ (x_mem x)

variable (x) in
def py : F →+* poly x := (emb F Q).toRingHom.codRestrict _ (y_mem x)

@[simp] theorem val_firstPoint (s) : (px x s).1 = x s := rfl
@[simp] theorem val_secondPoint (s) : (py x s).1 = emb F Q s := rfl

theorem Valued.apart (t : Valued x) {a b : poly x} (h : a.1 ⫫ b.1) : t.z a ⫫ t.z b := ((h.of fun _ => t.copy).symm.of fun _ => t.copy).symm

variable (𝓩 : Set (Valued x)) (σ : F →ₒ F)

def Reduces (θ δ ρ : ℝ) (A : Set F) : Prop :=
  0 ≤ ρ ∧ ∃ N : Set (poly x), (∀ t ∈ 𝓩, Thin θ δ (t.z '' N)) ∧ Rk (span Fᵐᵒᵖ (x.comp σ '' A)) (span Fᵐᵒᵖ (Subtype.val '' N)) ≤ .ofReal ρ

def Congruent (θ ε : ℝ) (a : F) : Prop := ∀ t ∈ 𝓩, rks θ (t.z (px x a - py x a)) ≤ ε

variable {𝓩 σ} {A B C : Set F}

theorem Congruent.copy {a} (h : Congruent 𝓩 θ ε a) (g : 𝔖) : Congruent 𝓩 θ ε (g • a) := fun t m => by
  rw [← t.copy (g := g) (a := px x a - py x a) (by simp [smul_sub]), rks_smul]; exact h t m

namespace Reduces

theorem mono (a : θ' ≤ θ) (b : δ ≤ δ') (c : ρ ≤ ρ') (s : B ⊆ A) : Reduces 𝓩 σ θ δ ρ A → Reduces 𝓩 σ θ' δ' ρ' B
  | ⟨z, N, h, l⟩ => ⟨z.trans c, N, fun t m => (h t m).mono a b le_rfl, by grw [s, l, c]⟩

theorem image (h : Reduces 𝓩 σ θ δ ρ A) : Reduces 𝓩 (.id F) θ δ ρ (σ '' A) := by rw [Reduces, Set.image_image]; exact h

theorem left (d : F) : Reduces 𝓩 σ θ δ ρ A → Reduces 𝓩 σ θ δ ρ ({d} * A)
  | ⟨z, N, h, l⟩ => ⟨z, (px x (σ d) * ·) '' N, fun t m => let ⟨e, n, h⟩ := h t m
    ⟨t.z (px x (σ d)) * e, (rank_mul_le_right ..).trans n, Set.forall_mem_image.2 <| Set.forall_mem_image.2 fun a i => (h _ ⟨a, i, rfl⟩).imp fun b l => by
      grw [map_mul, mul_assoc, ← mul_sub, rks_int_mul_le (t.int _), l]⟩,
    by simpa [Submodule.map_span, Set.image_image] using (Rk.map_le (lmul F (x (σ d))) ..).trans l⟩

theorem exists_word {ι : Type} {t t' a : ι → F} {c : F} : ∀ l r, ∀ b ∈ ball (fun i => px x (σ (t i))) (fun i => px x (σ (t' i)) * py x (σ (a i))) l r,
    l.Pairwise (fun i j => (t i, t' i, a i) ⫫ (t j, t' j, a j)) → (∀ i ∈ l, a i ⫫ c) →
      ∃ w ∈ ball t t' l r, ∃ u, (∀ q : F, (∀ j ∈ l, (t j, t' j, a j) ⫫ q) → w ⫫ q) ∧ b.1 * x (σ c) = x (σ (w * c)) * emb F Q u := by
  refine ball_induction (fun _ _ _ => ⟨1, rfl, 1, by simp⟩) ?_ ?_ <;> intro j l r b ih p o <;> simp only [List.pairwise_cons, List.forall_mem_cons] at p o ⊢ <;>
    obtain ⟨w, m, u, ap, e⟩ := ih p.2 o.2
  · refine ⟨_, mul_mem_ball j m, σ (a j) * u, fun q k => (k.1.of fun _ e => congrArg (·.2.1) e).mul (ap q k.2), ?_⟩
    have : w * c ⫫ a j := (ap _ fun i m => ((p.1 i m).of fun _ e => congrArg (·.2.2) e).symm).mul o.1.symm
    rw [Subring.coe_mul, mul_assoc, e, Subring.coe_mul, mul_assoc, val_secondPoint, ((emb F Q).apart (σ.apart (x.apart (σ.apart this)).symm)).commute.left_comm]
    simp [mul_assoc]
  exact ⟨_, Or.inr (Set.mul_mem_mul rfl m), u, fun q k => (k.1.of fun _ e => congrArg (·.1) e).mul (ap q k.2), by simp [mul_assoc, e]⟩

set_option maxHeartbeats 400000 in
theorem trade {ι : Type} {t t' a : ι → F} {l : List ι} {r : ℕ} (pair : l.Pairwise fun i j => (t i, t' i, a i) ⫫ (t j, t' j, a j)) (off : ∀ c ∈ C, ∀ i ∈ l, a i ⫫ c)
    (near : ∀ i, ‖t i - t' i * a i‖ ≤ 2⁻¹ ^ 20) (con : ∀ i, Congruent 𝓩 θ' (2⁻¹ ^ 20) (σ (a i))) (len : l.length = 16 * r) (r0 : 0 < r) (pos : 0 < θ')
    (deeper : θ ≤ (r - 2) * θ') (h : Reduces 𝓩 σ θ δ ρ (ball t t' l (r + r) * C ∪ B)) : Reduces 𝓩 σ θ (δ + 2⁻¹ ^ r) ρ ({(l.map t).prod} * C ∪ B) := by
  obtain ⟨z, N, thin, rank⟩ := h
  let X (i) := px x (σ (t i))
  let Y (i) := px x (σ (t' i)) * py x (σ (a i))
  obtain ⟨b, m, rest⟩ := prod_mem_ball (X := X) (Y := Y) (P := ⊤) (by simp) (by simp) (pair.imp fun h => Subtype.ext (Apart.commute
    ((h.of (by simp +contextual [Y, -map_smul, ← map_smul])).symm.of (by simp +contextual [X, Y, smul_sub, -map_smul, ← map_smul])).symm).eq) (r + r - 1)
  replace m := AddSubgroup.closure_mono (ball_mono ..) m
  rw [Nat.sub_add_cancel (by omega)] at m rest
  refine ⟨z, N ∪ multiples ⊤ (deep (X - Y) l (r + r) : Set (poly x)), fun p i => Set.image_union .. ▸ (thin p i).union (thin_multiples p.int ?_),
    ?_⟩
  · refine (thin_deep (f := fun j => p.z ((X - Y) j)) (ε := 2⁻¹ ^ 20 + 2⁻¹ ^ 20) (pair.imp fun h => p.apart ((h.of ?_).symm.of ?_).symm) pos (by positivity) (p.int <| X · - Y _)
      (fun j => ?_) r).mono deeper (by rw [len, pow_mul, ← mul_pow]; norm_num) (by rw [deep_map]; simp)
    iterate 2 simp +contextual [X, Y, smul_sub, -map_smul, ← map_smul]
    grw [show (X - Y) j = px x (σ (t j - t' j * a j)) + px x (σ (t' j)) * (px x (σ (a j)) - py x (σ (a j))) by simp [X, Y, mul_sub], map_add, rks_add_le, p.z.map_mul,
      rks_int_mul_le (p.int _), con j p i, rks_le_rank, ← p.z.comp_apply, norm_hom, σ.rank_map, near]
  refine le_trans ?_ ((Rk.anti_right (Submodule.span_mono (Set.image_mono (Set.subset_union_left (t := multiples ⊤ (deep (X - Y) l (r + r) : Set (poly x))))))).trans rank)
  refine (Rk.mono_left (span_le.2 ?_)).trans (Rk.sup_self ..).le
  rintro _ ⟨s, ⟨_, rfl, c, i, rfl⟩ | i, rfl⟩; swap
  · exact Submodule.mem_sup_left (subset_span (Set.mem_image_of_mem _ (Or.inr i)))
  refine Submodule.mem_sup.2 ⟨b.1 * x (σ c), ?_, _, subset_span (Set.mem_image_of_mem _ (Or.inr (right_multiples (px x (σ c)) rest))), ?_⟩
  · refine AddSubgroup.closure_induction (fun b m => ?_) (by simp) (fun _ _ _ _ p q => by rw [Subring.coe_add, add_mul]; exact add_mem p q) (by simp) m
    obtain ⟨w, m, u, -, e⟩ := exists_word (σ := σ) _ _ b m pair (off c i)
    rw [e]; exact Submodule.smul_mem _ (MulOpposite.op u) (subset_span (Set.mem_image_of_mem (x.comp σ) (Or.inl (Set.mul_mem_mul m i))))
  simp [sub_mul, map_list_prod, X, Function.comp_def]

variable (same : ∀ a, x (σ (emb k F a)) = emb F Q (σ (emb k F a)))
include same

theorem close : Reduces 𝓩 σ θ δ ρ B → Close k δ' ρ' A B → Reduces 𝓩 σ θ (δ + δ') (ρ + ρ') A
  | ⟨z, N, h, l⟩, ⟨p, w, n, c⟩ => ⟨add_nonneg z p, N ∪ .range (px x (σ w) * ·), fun t m => Set.image_union .. ▸ (h t m).union
    ⟨(t.z.comp (px x)) (σ w), by rwa [norm_hom, σ.rank_map], Set.forall_mem_image.2 (Set.forall_mem_range.2 fun a => ⟨t.z a, by simp⟩)⟩, by
      rw [add_comm, ENNReal.ofReal_add p z, Set.image_union, Submodule.span_union]
      refine (Rk.triangle _ (span _ (x.comp σ '' B) ⊔ span _ (Subtype.val '' .range (px x (σ w) * ·))) _).trans (add_le_add (c.trans' ?_) ((Rk.sup_sup ..).trans (by simpa using l)))
      refine Rk_image_le (σ.comp (emb k F)).toRingHom (x.comp σ).toRingHom.toAddMonoidHom (by simp [same]) A ((Submodule.forall_mem_sup ..).2 ?_)
      rintro a m _ ⟨b, rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup (map_mem_span (σ.comp (emb k F)).toRingHom (x.comp σ).toRingHom.toAddMonoidHom (by simp [same]) m)
        (subset_span ⟨_, ⟨px x (σ b), rfl⟩, by simp⟩)⟩

theorem under (h : Reduces 𝓩 σ θ δ ρ B) : Under k ε A B → Reduces 𝓩 σ θ (δ + ε) ρ A := by
  rintro ⟨_, w, ⟨d, rfl⟩, n, m⟩
  have : Close k ε 0 ((d.1 * ·) '' A) B := ⟨le_rfl, w, n, (Rk.eq_zero (span_le.2 (Set.forall_mem_image.2 fun a i => mem_sup_ideal.2 (m a i)))).trans_le bot_le⟩
  simpa [-Set.image_mul_left, Set.image_image] using (h.close same this).left d⁻¹.1

end Reduces

variable [AddCommGroup E] [Module ℚ E] {𝓒 : Counter k F late} {W N N' M : ℕ → Finset F}

variable (𝓩 σ 𝓒) in
def Sinks (θ δ : ℝ) (N N' : ℕ → Finset F) : Prop := ∀ η > 0, ∀ᶠ j in terms 𝓒, ∀ ⦃δ₀ ρ⦄,
  Reduces 𝓩 σ θ δ₀ ρ (N' j.n * j.P) → Reduces 𝓩 σ θ (δ₀ + δ + η) (ρ + j.κ * η) (N j.n * j.P)

namespace Sinks

theorem of (h : ∀ᶠ j in terms 𝓒, ∀ ⦃δ₀ ρ⦄, Reduces 𝓩 σ θ δ₀ ρ (N' j.n * j.P) → Reduces 𝓩 σ θ (δ₀ + δ) ρ (N j.n * j.P)) : Sinks 𝓩 σ 𝓒 θ δ N N' := fun _ q =>
  (h.and (eventually_sep 1)).mono fun _ h _ _ r => (h.1 r).mono le_rfl (by linarith) (by linarith [mul_pos h.2.1 q]) le_rfl

theorem trans (h : Sinks 𝓩 σ 𝓒 θ δ N M) (k : Sinks 𝓩 σ 𝓒 θ δ' M N') (l : δ + δ' ≤ ε) : Sinks 𝓩 σ 𝓒 θ ε N N' := fun _ q =>
  ((h _ (half_pos q)).and (k _ (half_pos q))).mono fun _ h _ _ r => (h.1 (h.2 r)).mono le_rfl (by linarith) (by linarith) le_rfl

theorem finsetSup {ι : Type} {N N' : ι → ℕ → Finset F} (h : ∀ i X, Sinks 𝓩 σ 𝓒 θ δ (N i ⊔ X) (N' i ⊔ X)) (s : Finset ι) :
    ∀ X, Sinks 𝓩 σ 𝓒 θ (s.card * δ) (s.sup N ⊔ X) (s.sup N' ⊔ X) := by
  classical
  refine s.induction (fun X => .of (by simp)) fun i s new ih X => ?_
  rw [Finset.sup_insert, Finset.sup_insert, sup_assoc, sup_assoc]
  exact (h i _).trans (by simpa only [sup_left_comm (N' i)] using ih (N' i ⊔ X)) (by rw [Finset.card_insert_of_notMem new]; push_cast; linarith)

theorem close (same : ∀ a, x (σ (emb k F a)) = emb F Q (σ (emb k F a))) (w : 𝓒.HasMult W ρ) (le : 𝓒.StableHullLe N W) : Sinks 𝓩 σ 𝓒 θ 0 N W := fun η p => ⟨[W, N ⊔ W], fun P κ r =>
  (w.eventually_excess_lt (θ := η) le_sup_right r.1 r.2 one_pos (by rw [w.sup le _ (by linarith [w.nonneg])]; simp [p])).mono fun n l _ _ f =>
    (f.close same (.of_excess (r.1.pos n).le (l.trans_le' (excess_mono (one_mul _).le (Finset.coe_subset.2 (Finset.mul_subset_mul_right Finset.subset_union_left))
      (by simp))))).mono le_rfl (by simp) le_rfl (by simp)⟩

end Sinks

theorem ball_eq (t t' : F) : ∀ l r, Blur.Thick.ball t t' l r = ball (· • t) (· • t') l r
  | [], _ => rfl
  | _ :: l, 0 | _ :: l, _ + 1 => by simp only [Blur.Thick.ball, ball, ball_eq t t' l]

variable [Serves k F] {𝓜 : Monos E 𝓒} {P : Set E} {d : ℕ} (R : Rungs 𝓜 P d)
include R

set_option maxHeartbeats 600000 in
variable (x) in
theorem exists_sinks : ∃ (J : Type) (_ : Fintype J) (a : J → F), ∀ (𝓩 : Set (Valued x)) (σ : F →ₒ F), (∀ a, x (σ (emb k F a)) = emb F Q (σ (emb k F a))) →
    ∀ θ' > 0, (∀ j, Congruent 𝓩 θ' (2⁻¹ ^ 20) (σ (a j))) → ∀ r > (0 : ℕ), θ ≤ (r - 2) * θ' → ∀ T ≥ (0 : ℚ), ∀ N N', 𝓜.Below N (T • P) → 𝓜.Fills N' ((8 * r : ℚ) • P) →
      Sinks 𝓩 σ 𝓒 θ (2 * Fintype.card J / r) N N' := by
  obtain ⟨S, sub, net⟩ := R.exists_net
  obtain ⟨τ, unit, low, h⟩ := R.exists_common (ε := 2⁻¹ ^ 20) (by positivity) S (t := 8⁻¹) (by norm_num)
  choose a U s mono low' near using fun ψ : S => h ψ ψ.2
  refine ⟨S, inferInstance, a, fun 𝓩 σ same θ' pos con r z deeper T T0 N N' below fills => ?_⟩
  obtain ⟨i, big⟩ := pow_unbounded_of_one_lt (T / (8 * r)) one_lt_two
  replace below := R.mono below T0 ((div_le_iff₀ (by positivity)).1 big.le)
  clear big
  induction i generalizing r N' with
  | zero => exact (Sinks.close same (R.hasMult (by positivity) fills) (below.sub (by simpa using fills.above)).le).trans (.of (δ := 0) (by simp)) (by rw [add_zero]; positivity)
  | succ i ih =>
  have r0 : (0 : ℚ) < r := mod_cast z
  obtain ⟨W, -, w, -⟩ := R.fills (t := 4 * r) (by positivity)
  obtain ⟨l, len, pair, off⟩ := exists_copies (τ, U, s, a) (fun x : (n : ℕ) × W n => x.2.1) (16 * r)
  have powers (i : S) (l : List 𝔖) : 𝓜.Mono (l.length • i.1) (l.map (· • U i)).prod := by
    induction l with
    | nil => simpa using 𝓜.one
    | cons g l ih => rw [List.length_cons, succ_nsmul']; exact 𝓜.mul (𝓜.copy (mono i) fun _ => g) ih
  have cover : 𝓜.Fills (Finset.univ.sup fun i : S => single (l.map (· • U i)).prod * W) ((8 * (2 * r : ℕ) : ℚ) • P) := by
    convert Monos.Fills.finsetSup fun i _ => w.mono_mul (powers i l) using 1
    conv_lhs => rw [show (8 * (2 * r : ℕ) : ℚ) = 16 * r by push_cast; ring, net, smul_add, smul_smul, show (16 * r * 4⁻¹ : ℚ) = 4 * r by ring]
    ext x; simp [-Set.singleton_add, Set.mem_add, Set.mem_smul_set (t := (S : Set E)), len, ← Nat.cast_smul_eq_nsmul ℚ]
  have small : 𝓜.Below (Finset.univ.sup fun i => balls (τ * U i) (s i) l (r + r) * W) ((8 * r : ℚ) • P) := .finsetSup fun i _ =>
    R.mono (R.balls (t := τ * U i) (map_mul (single (F := F)) τ (U i) ▸ R.mul low (.of_mono (mono i) ((one_smul ℚ P).ge (sub i.2))) (by norm_num) one_pos (by norm_num))
      (low' i) w.below (by positivity) l (r + r)) (by clear T0; positivity) (by rw [len]; push_cast; linarith)
  have trades := Sinks.finsetSup (𝓩 := 𝓩) (σ := σ) (𝓒 := 𝓒) (θ := θ) (δ := 2⁻¹ ^ r) (N := fun i => single (l.map (· • (τ * U i))).prod * W)
    (N' := fun i => balls (τ * U i) (s i) l (r + r) * W) (fun i X => .of <| by
      classical
      filter_upwards [tendsto_term.eventually (near i), eventually_sep fun _ => l.toFinset.image (· • a i)] with j near sep δ ρ h
      simp only [Pi.sup_apply, Pi.mul_apply, Finset.sup_eq_union, Finset.coe_union, Finset.coe_mul, Set.union_mul, mul_assoc, coe_balls, ball_eq, single_apply,
        Finset.coe_singleton, Pi.list_prod_apply, List.map_map] at h ⊢
      have e (g f : 𝔖) (e : f • g • (τ, U, s, a) = g • (τ, U, s, a)) : f • g • ((τ * U i) j.n, s i j.n, a i) = g • ((τ * U i) j.n, s i j.n, a i) := by
        simpa [-Prod.mk.injEq] using congrArg (fun x => (x.1 j.n * x.2.1 i j.n, x.2.2.1 i j.n, x.2.2.2 i)) e
      exact h.trade (a := (· • a i)) (pair.imp fun k => ((k.of (e _)).symm.of (e _)).symm) (Set.forall_mem_image2.2 fun c m p n g o =>
        ((((off g o).of fun _ e => congrArg (·.2.2.2 i) e).symm.apply ⟨_, c, m⟩).mul (sep.2 _ (Finset.mem_image_of_mem _ (by simpa)) p n).symm).symm)
        (fun g => by simpa [smul_sub] using (rank_smul g _).trans_le near) (fun g => map_smul σ g _ ▸ (con i).copy g) len z pos deeper) .univ ⊥
  simp only [sup_bot_eq, fun i => prod_copies (x := τ) (y := U i) (pair.imp fun k => ((k.of fun _ e => congrArg (·.2.1 i) e).symm.of fun _ e => congrArg (·.1) e).symm),
    map_mul, mul_assoc] at trades
  obtain ⟨D, eq⟩ : IsUnit (l.map (· • τ)).prod := List.prod_isUnit (List.forall_mem_map.2 fun g _ => unit.map (MulDistribMulAction.toMonoidHom _ g))
  rw [← eq, ← Function.comp_def (single D.1 * ·), ← Finset.apply_sup_eq_sup_comp _ (mul_sup' _) (funext fun _ => Finset.mul_empty _)] at trades
  refine (((ih (2 * r) (by omega) (by grw [deeper]; gcongr; omega) _ cover (by convert below using 2; push_cast; ring)).trans (.of (δ := 0) (.of_forall fun j _ _ h => ?_)) le_rfl).trans
    trades le_rfl).trans (.close same (R.hasMult (by positivity) fills) (small.sub fills.above).le) ?_
  · simpa [-Set.singleton_mul, -Finset.singleton_mul, ← mul_assoc, Set.singleton_mul_singleton, show D⁻¹.1 j.n * D.1 j.n = 1 from congrFun D.inv_mul _, Set.singleton_one]
      using h.left (D⁻¹.1 j.n)
  grw [Finset.card_univ, inv_pow, ← show (r : ℝ) ≤ 2 ^ r from mod_cast Nat.lt_two_pow_self.le]; exact le_of_eq (by push_cast; ring)

end FormsAsCovers.Summit.Diagonal.True
