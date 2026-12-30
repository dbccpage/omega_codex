import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.StandardCorank.ProductHomology
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.LimitComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Standard

open CategoryTheory RamanujanBound Filter Topology Finset
open FormsAsCovers.Sheaf (kos kos_apply KoszulIndex defect)
open scoped ENNReal

structure Errors (I : Type*) extends AddSubmonoid (I → ℝ≥0∞) where
  of_le {x y : I → ℝ≥0∞} : y ∈ carrier → (∀ i, x i ≤ y i) → x ∈ carrier

theorem Errors.sum {I : Type*} {κ : Type} [Fintype κ] (l : Errors I) {x : κ → I → ℝ≥0∞} (h : ∀ k, x k ∈ l.1) : (fun i => ∑ k, x k i) ∈ l.1 :=
  sum_fn univ x ▸ sum_mem fun k _ => h k

variable {G B S α J : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : J → Axes 𝒜 r}
  {I : Type*} {π : I → J} {l : Errors I} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {M : ∀ i, α → GrMod 𝒜 (ModuleCat.{0} (R i))}
  {f : ∀ i a b, M i a ⟶ M i b} {𝒲 : Submodule ℝ (I → ℝ)} {s t a b c : J → G} {T U : Set (J → G)}

theorem range_kos_le {𝔸 : Axes 𝒜 r} {a b c : G} {R : Type} [Ring R] {M : GrMod 𝒜 (ModuleCat.{0} R)} (e : b - a = 𝔸.h) : (kos 𝔸 M a b).range ≤ (kos 𝔸 M b c).ker := by
  obtain ⟨g, rfl, rfl⟩ : ∃ g, GenericFibreTheory.Test.deg 𝔸 g 0 = a ∧ GenericFibreTheory.Test.deg 𝔸 g (0 + 1) = b := ⟨a, by simp [GenericFibreTheory.Test.deg, ← e]⟩
  rintro _ ⟨v, rfl⟩; apply GenericFibreTheory.Test.kos_kos

variable (π l M 𝔸 a b c) in
structure Exact : Prop where
  left (j) : b j - a j = (𝔸 j).h
  right (j) : c j - b j = (𝔸 j).h
  null (v) : (fun i => defect (𝔸 (π i)) (M i v) (a (π i)) (b (π i)) (c (π i))) ∈ l.1

variable (π l M a b) in
def Generates : Prop := ∃ (κ : Type) (_ : Fintype κ) (x : κ → J → B), (∀ k j, x k j ∈ 𝒜 (b j - a j)) ∧
  ∀ v, (fun i => 𝔤 ⊤ (⨆ k, ((M i v).act (a (π i)) (b (π i)) (x k (π i))).hom.range)) ∈ l.1

variable (π l M a b) in
def Embeds : Prop := ∃ (κ : Type) (_ : Fintype κ) (x : κ → J → B), (∀ k j, x k j ∈ 𝒜 (b j - a j)) ∧
  ∀ v, (fun i => 𝔤 (⨅ k, ((M i v).act (a (π i)) (b (π i)) (x k (π i))).hom.ker) ⊥) ∈ l.1

theorem Generates.refl : Generates π l M a a := ⟨Unit, inferInstance, 1, fun _ _ => by simpa using SetLike.one_mem_graded 𝒜, fun _ => l.of_le l.1.zero_mem (by simp)⟩

theorem Embeds.refl : Embeds π l M a a := ⟨Unit, inferInstance, 1, fun _ _ => by simpa using SetLike.one_mem_graded 𝒜, fun _ => l.of_le l.1.zero_mem (by simp)⟩

theorem Generates.trans : Generates π l M a b → Generates π l M b c → Generates π l M a c := by
  rintro ⟨κ, _, x, p, h⟩ ⟨μ, _, y, q, k⟩
  refine ⟨μ × κ, inferInstance, fun k j => y k.1 j * x k.2 j, fun _ j => sub_add_sub_cancel (c j) (b j) (a j) ▸ SetLike.mul_mem_graded (q ..) (p ..), fun v =>
    l.of_le (l.1.add_mem (k v) (l.sum fun _ : μ => h v)) fun i => ?_⟩
  refine (QuaternionForms.Gauge.triangle ..).trans (add_le_add le_rfl ((QuaternionForms.Gauge.iSup_le_sum ..).trans (sum_le_sum fun k _ => ?_)))
  refine le_trans (QuaternionForms.Gauge.mono _ (Submodule.map_top _).ge ?_) (QuaternionForms.Gauge.map_le _ ((M i v).act (b (π i)) (c (π i)) (y k (π i))).hom ..)
  rw [Submodule.map_iSup]
  exact iSup_le fun j => le_iSup_of_le (k, j) (by rw [← (M i v).act_comp (p j _), ModuleCat.hom_comp, LinearMap.range_comp])

theorem Exact.generates (h : Exact 𝔸 π l M a b c) : Generates π l M a b := ⟨_, inferInstance, fun k j => (𝔸 j).x k, fun k j => h.1 j ▸ (𝔸 j).mem k, fun v => l.of_le (h.3 v) fun i => by
  refine le_trans (QuaternionForms.Gauge.mono _ (fun x _ => ?_) ?_) (QuaternionForms.Gauge.comap_le _ (.single (R i) (fun _ : KoszulIndex r => (M i v).obj (b (π i))) univ) ..)
  · exact funext fun T => by simp [kos_apply, fun j => ne_of_mem_of_not_mem' (mem_univ j) (T.notMem_erase j)]
  rintro x ⟨y, e⟩
  rw [show x = kos (𝔸 (π i)) _ (a (π i)) (b (π i)) y univ by simp [e], kos_apply]
  exact Submodule.sum_mem_iSup fun _ => zsmul_mem (LinearMap.mem_range_self ..) _⟩

theorem Exact.embeds (h : Exact 𝔸 π l M a b c) : Embeds π l M b c := ⟨_, inferInstance, fun k j => (𝔸 j).x k, fun k j => h.2 j ▸ (𝔸 j).mem k, fun v => l.of_le (h.3 v) fun i => by
  refine le_trans (QuaternionForms.Gauge.mono _ (fun x m => ?_) ?_) (QuaternionForms.Gauge.comap_le _ (.single (R i) (fun _ : KoszulIndex r => (M i v).obj (b (π i))) ∅) ..)
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at m
    exact funext fun T => by simp [kos_apply, Pi.single_apply, apply_ite, m]
  exact fun x ⟨y, e⟩ => by simpa [kos_apply] using (congrFun e ∅).symm⟩

variable (𝒜 α J) in
structure Blocks : Type 1 where
  {P Q : Type}
  [left : Fintype P]
  [right : Fintype Q]
  src : P → α × (J → G)
  tgt : Q → α × (J → G)
  entry : P → Q → J → B
  mem (p q j) : entry p q j ∈ 𝒜 ((tgt q).2 j - (src p).2 j)

attribute [instance] Blocks.left Blocks.right

abbrev Blocks.on (m : Blocks α J 𝒜) (j : J) : Block 𝒜 α := ⟨fun p => ((m.src p).1, (m.src p).2 j), fun q => ((m.tgt q).1, (m.tgt q).2 j), (m.entry · · j), (m.mem · · j)⟩

variable (π f 𝒲 T U) in
def Known : Prop := ∀ m : Blocks α J 𝒜, (∀ p, (m.src p).2 ∈ T) → (∀ q, (m.tgt q).2 ∈ U) → (fun i => ((m.on (π i)).rank (f i)).toReal) ∈ 𝒲

theorem rank_step {R P Q : Type} [Ring R] [BigLength R] [Fintype P] [Fintype Q] [DecidableEq Q] {M : α → GrMod 𝒜 (ModuleCat.{0} R)} {f : ∀ a b, M a ⟶ M b} {𝔸 : Axes 𝒜 r}
    {s a b c : G} (one : ∀ v, f v v = 𝟙 _) (u : P → α) (v : Q → α) (x : P → Q → B) (mem : ∀ p q, x p q ∈ 𝒜 (c - s)) (w : P → Q → KoszulIndex r → B) (mw : ∀ p q T, w p q T ∈ 𝒜 (b - s)) (ex : b - a = 𝔸.h)
    (eq : ∀ p q T, ∑ j ∈ T, Koszul.sign j T • (𝔸.x j * w p q (T.erase j)) = if T = univ then x p q else 0) :
    let k : Block 𝒜 α := ⟨fun p : Q × KoszulIndex r => (v p.1, a), fun q : Q × KoszulIndex r => (v q.1, b),
      fun p q => ∑ j ∈ q.2 with q.1 = p.1 ∧ q.2.erase j = p.2, Koszul.sign j q.2 • 𝔸.x j, fun _ _ => sum_mem fun j _ => zsmul_mem (ex ▸ 𝔸.mem j) _⟩
    let n : Block 𝒜 α := ⟨Sum.elim (u ·, s) k.src, k.tgt, Sum.elim (fun p q => w p q.1 q.2) k.entry, Sum.rec (fun _ _ => mw ..) k.mem⟩
    letI m := Block.rank ⟨(u ·, s), (v ·, c), x, mem⟩ f; ∃ y, n.rank f = k.rank f + y ∧ m ≤ y ∧ y ≤ m + ∑ q, defect 𝔸 (M (v q)) a b c := by
  intro k n
  let y p := LinearMap.pi fun q => LinearMap.pi fun T => ((M (u p)).act s b (w p q T) ≫ (f _ (v q)).app b).hom
  let z (p : Q × KoszulIndex r) := .single R (fun q => KoszulIndex r → (M (v q)).obj b) p.1 ∘ₗ kos 𝔸 _ a b ∘ₗ .single R (fun _ => (M (v p.1)).obj a) p.2
  let o (q : Q × KoszulIndex r) := .proj q.2 ∘ₗ .proj (R := R) (φ := fun q => KoszulIndex r → (M (v q)).obj b) q.1
  have ker : ⨅ q, (o q).ker = ⊥ := by ext; simp [o, funext_iff]
  have all : ⨆ p, (z p).range = .pi .univ fun q => (kos 𝔸 (M (v q)) a b).range := by
    rw [iSup_prod, ← Submodule.iSup_map_single]
    exact iSup_congr fun q => by rw [LinearMap.range_eq_map (kos ..), ← LinearMap.iSup_range_single]; simp only [z, LinearMap.range_comp, Submodule.map_iSup]
  have hz p q ξ : ((M (v p.1)).act a b (k.entry p q) ≫ (f _ (v q.1)).app b) ξ = o q (z p ξ) := by
    obtain ⟨⟨p, U⟩, ⟨q, T⟩, rfl, rfl⟩ : ∃ p' q', p' = p ∧ q' = q := ⟨_, _, rfl, rfl⟩
    obtain rfl | ne := eq_or_ne q p
    exacts [by simp [k, o, z, one, kos_apply, Pi.single_apply, apply_ite, sum_ite, -zsmul_eq_mul], by simp [k, o, z, ne]]
  have hk : k.rank f = 𝔤 (⨆ p, (z p).range) ⊥ := ker ▸ rk_eq z o hz
  have hn : n.rank f = k.rank f + 𝔤 (⨆ p, (y p).range) (⨆ p, (z p).range) :=
    (rk_eq (S := fun p => (M (n.src p).1).obj (n.src p).2) (Sum.rec y z) o (Sum.rec (fun _ _ _ => rfl) hz)).trans <| by
      erw [ker, iSup_sum, sup_comm, QuaternionForms.Gauge.sup_left, sup_bot_eq, hk]
  have hm : Block.rank ⟨(u ·, s), (v ·, c), x, mem⟩ f = 𝔤 (⨆ p, (y p).range) (.pi .univ fun q => (kos 𝔸 (M (v q)) b c).ker) := by
    rw [show Submodule.pi .univ _ = (LinearMap.piMap fun q => kos 𝔸 (M (v q)) b c).ker by ext; simp [funext_iff], ← QuaternionForms.Gauge.map_bot, Block.rank, rk,
      ← QuaternionForms.Gauge.map_eq _ (f := .piMap fun q => .single R (fun _ : KoszulIndex r => (M (v q)).obj c) univ) (fun _ _ e => funext fun q => by simpa using congr($e q univ)), Submodule.map_bot]
    simp only [Submodule.map_iSup, ← LinearMap.range_comp]
    congr! 4 with p
    refine LinearMap.ext fun ξ => funext₂ fun q T => ?_
    have e j : (M (u p)).act s c (𝔸.x j * w p q (T.erase j)) ≫ (f _ (v q)).app c = (M _).act s b (w p q (T.erase j)) ≫ (f _ _).app b ≫ (M _).act b c (𝔸.x j) := by
      rw [← (f _ _).comm, reassoc_of% (M _).act_comp (mw ..)]
    have := congr((M (u p)).act s c $(eq p q T) ≫ (f _ (v q)).app c)
    simp only [map_sum, Preadditive.sum_comp, map_zsmul, Preadditive.zsmul_comp, e] at this
    refine .trans ?_ (congr($this ξ).symm.trans (by simp [y, kos_apply]))
    split_ifs <;> simp [*]
  refine ⟨_, hn, ?_⟩
  rw [hm, all]
  exact ⟨QuaternionForms.Gauge.anti_right _ (Submodule.pi_mono fun _ _ => range_kos_le ex), (QuaternionForms.Gauge.triangle ..).trans (add_le_add le_rfl (QuaternionForms.Gauge.pi ..).le)⟩

theorem Block.rank_ne_top {R : Type} [Ring R] [BigLength R] {M : α → GrMod 𝒜 (ModuleCat.{0} R)} (m : Block 𝒜 α) (f : ∀ a b, M a ⟶ M b)
    (fin : ∀ v c, elen ((M v).obj c) ≠ ∞) : m.rank f ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (QuaternionForms.Gauge.mono_left _ le_top)
  rw [← Submodule.pi_univ_bot, ← Submodule.pi_top .univ, QuaternionForms.Gauge.pi]
  exact ENNReal.sum_ne_top.2 fun q _ => by simpa [Transport.Frame.erank_eq] using (imageLength_of_epi (𝟙 _)).trans_ne (fin (m.tgt q).1 (m.tgt q).2)

variable (null : ∀ ⦃x⦄, x ∈ l.1 → (x · |>.toReal) ∈ 𝒲)
include null

theorem mem_iff {x y e : I → ℝ≥0∞} (lim : e ∈ l.1) (p : ∀ i, x i ≠ ∞) (q : ∀ i, y i ≠ ∞) (h : ∀ i, x i ≤ y i + e i ∧ y i ≤ x i + e i) :
    (x · |>.toReal) ∈ 𝒲 ↔ (y · |>.toReal) ∈ 𝒲 := by
  have k {x y : I → ℝ≥0∞} (h : ∀ i, x i ≤ y i + e i) := null (l.of_le lim (tsub_le_iff_left.2 <| h ·))
  rw [← 𝒲.add_mem_iff_left (k (h · |>.2)), Iff.comm, ← 𝒲.add_mem_iff_left (k (h · |>.1))]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  dsimp
  rw [← ENNReal.toReal_add (p i) (by simp [q]), ← ENNReal.toReal_add (q i) (by simp [p]), add_tsub_eq_max, add_tsub_eq_max, max_comm]

variable (fin : ∀ i v c, elen ((M i v).obj c) ≠ ∞)
include fin

theorem Known.spread (h : Known π f 𝒲 {s} {t}) (gen : ∀ c ∈ T, Generates π l M s c) (emb : ∀ c ∈ U, Embeds π l M c t) : Known π f 𝒲 T U := fun m hp hq => by
  choose κ _ x mx gen using fun p => gen _ (hp p)
  choose μ _ y my emb using fun q => emb _ (hq q)
  let n : Blocks α J 𝒜 := ⟨fun p : Σ p, κ p => ((m.src p.1).1, s), fun q : Σ q, μ q => ((m.tgt q.1).1, t), fun p q j => y _ q.2 j * m.entry p.1 q.1 j * x _ p.2 j,
    fun p q j => by simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded (my _ q.2 j) (m.mem p.1 q.1 j)) (mx _ p.2 j)⟩
  have lim := l.1.add_mem (l.sum fun p => gen p (m.src p).1) (l.sum fun q => emb q (m.tgt q).1)
  refine (mem_iff null lim (fun i => (n.on (π i)).rank_ne_top _ (fin i)) (fun i => (m.on (π i)).rank_ne_top _ (fin i)) fun i => .imp_left le_add_right ?_).1 (h n (fun _ => rfl) fun _ => rfl)
  have := rk_frames (fun p q => (M i (m.src p).1).act ((m.src p).2 (π i)) ((m.tgt q).2 (π i)) (m.entry p q (π i)) ≫ (f i _ (m.tgt q).1).app _)
    (fun p k => (M i _).act (s (π i)) _ (x p k (π i))) fun q k => (M i _).act _ (t (π i)) (y q k (π i))
  refine (congrArg rk (funext₂ fun p q => ?_)).subst (motive := fun x => x ≤ (m.on (π i)).rank (f i) ∧ (m.on (π i)).rank (f i) ≤ x + _) this
  rw [Category.assoc, ← (f i _ _).comm, reassoc_of% (M i _).act_comp (m.mem ..), reassoc_of% (M i _).act_comp (mx ..)]

theorem Known.step (h : Known π f 𝒲 {s, a} {b}) (one : ∀ i v, f i v v = 𝟙 _) (ex : Exact 𝔸 π l M a b c) (gen : ∀ n, ∀ x ∈ 𝒜 (c n - s n), ∃ w : KoszulIndex r → B,
    (∀ T, w T ∈ 𝒜 (b n - s n)) ∧ ∀ T, ∑ j ∈ T, Koszul.sign j T • ((𝔸 n).x j * w (T.erase j)) = if T = univ then x else 0) : Known π f 𝒲 {s} {c} := by
  classical
  rintro @⟨P, Q, _, _, src, tgt, x, mem⟩ hp hq
  obtain ⟨u, rfl⟩ : ∃ u : P → α, src = (u ·, s) := ⟨(src · |>.1), funext fun p => Prod.ext rfl (hp p)⟩
  obtain ⟨v, rfl⟩ : ∃ v : Q → α, tgt = (v ·, c) := ⟨(tgt · |>.1), funext fun q => Prod.ext rfl (hq q)⟩
  choose w mw eq using fun n p q => gen n _ (mem p q n)
  let k : Blocks α J 𝒜 := ⟨fun p : Q × KoszulIndex r => (v p.1, a), fun q : Q × KoszulIndex r => (v q.1, b),
    fun p q n => ∑ j ∈ q.2 with q.1 = p.1 ∧ q.2.erase j = p.2, Koszul.sign j q.2 • (𝔸 n).x j, fun _ _ n => sum_mem fun j _ => zsmul_mem (ex.1 n ▸ (𝔸 n).mem j) _⟩
  let n : Blocks α J 𝒜 := ⟨Sum.elim (u ·, s) k.src, k.tgt, Sum.elim (fun p q n => w n p q.1 q.2) k.entry, Sum.rec (fun _ _ _ => mw ..) k.mem⟩
  choose y hn lo hi using fun i => rank_step (one i) u v _ (mem · · (π i)) _ (mw _) (ex.1 _) (eq (π i))
  replace hn i : (n.on (π i)).rank (f i) = (k.on (π i)).rank (f i) + y i := .trans (congrArg (Block.rank · (f i)) (by unfold Blocks.on; congr 1 <;> ext (_ | _) : 1 <;> rfl)) (hn i)
  have ne i := ENNReal.add_ne_top.1 (hn i ▸ (n.on _).rank_ne_top (f i) (fin i))
  refine (mem_iff null (l.sum fun q => ex.3 (v q)) (fun i => Block.rank_ne_top _ _ (fin i)) (ne · |>.2) fun i => ⟨le_add_right (lo i), hi i⟩).2 ?_
  convert sub_mem (h n (Sum.rec (fun _ => .inl rfl) fun _ => .inr rfl) fun _ => rfl) (h k (fun _ => .inr rfl) fun _ => rfl) with i
  simp [hn, ENNReal.toReal_add (ne i).1 (ne i).2]

end FormsAsCovers.Summit.Far.Standard
