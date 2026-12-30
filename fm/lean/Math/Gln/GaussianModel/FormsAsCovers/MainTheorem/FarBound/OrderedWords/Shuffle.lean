import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.IndependentSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.RamseyUltrafilter

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open Filter Topology Function

theorem tendsto_limUnder {ι : Type*} {𝒰 : Ultrafilter ι} {f : ι → ℝ} (h : ∀ i, f i ∈ Set.Icc 0 1) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter ι) f)) :=
  let ⟨x, _, l⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map f) (le_principal_iff.2 (mem_map.2 (univ_mem' h)))
  tendsto_nhds_limUnder ⟨x, l⟩

theorem spread_congr {ι β : Type*} [Nonempty ι] {D : Finset ι} {g : (ι → ℕ) → β} (h : DependsOn g D) {u u' : ι → ℚ} (same : ∀ a ∈ D, ∀ b ∈ D, u a < u b ↔ u' a < u' b) :
    map (fun p : ℚ → ℕ => g (p ∘ u')) spread = map (fun p : ℚ → ℕ => g (p ∘ u)) spread := by
  have e (a) (m : a ∈ D) : u' (invFunOn u D (u a)) = u' a := by
    obtain ⟨n, e⟩ := invFunOn_pos (f := u) (s := D) ⟨a, m, rfl⟩
    have := same _ n _ m; have := same _ m _ n; grind
  refine .trans ?_ (map_spread (F := D.image u) (f := u' ∘ invFunOn u D) (fun p q e => h fun i m => e _ (Finset.mem_image_of_mem u m)) ?_)
  · congr 1; exact funext fun p => h fun a m => by simp [e a m]
  · simp +contextual [StrictMonoOn, e, ← same]

variable {α : Type*} [Lattice α] (τ : α → ℝ) (𝓛 : ℕ → Sublattice α) {E F F' : Finset ℚ} {U V K : (ℚ → ℕ) → α} {f f' : ℚ → ℚ}

def spreadDim (U : (ℚ → ℕ) → α) : ℝ := limUnder (spread : Filter _) fun p => τ (U p)

def uses (F : Finset ℚ) : Sublattice ((ℚ → ℕ) → α) where
  carrier := {U | DependsOn U F ∧ ∀ p m, (∀ a ∈ F, p a < m) → U p ∈ 𝓛 m}
  supClosed' _ a _ b := ⟨fun _ _ e => congr($(a.1 e) ⊔ $(b.1 e)), fun p m l => Sublattice.sup_mem (a.2 p m l) (b.2 p m l)⟩
  infClosed' _ a _ b := ⟨fun _ _ e => congr($(a.1 e) ⊓ $(b.1 e)), fun p m l => Sublattice.inf_mem (a.2 p m l) (b.2 p m l)⟩

def copy (K : (ℚ → ℕ) → α) (f : ℚ → ℚ) (p : ℚ → ℕ) : α := K (p ∘ f)

def late (K : (ℚ → ℕ) → α) (μ : ((ℚ → ℕ) → α) → ℝ) (U : (ℚ → ℕ) → α) : ℝ := limUnder atTop fun t : ℚ => μ (U ⊓ copy K (· + t))

def After (E F : Finset ℚ) (f : ℚ → ℚ) : Prop := StrictMonoOn f E ∧ ∀ a ∈ E, ∀ b ∈ F, b < f a

theorem eventually_after (E F) : ∀ᶠ t in atTop, After E F (· + t) := (Eventually.of_forall fun _ => add_left_strictMono.strictMonoOn _).and <|
  E.eventually_all.2 fun a _ => F.eventually_all.2 fun b _ => (tendsto_atTop_add_const_left _ a tendsto_id).eventually_gt_atTop b

theorem After.spread (h : After E F f) : ∀ᶠ p : ℚ → ℕ in spread, ∃ m, (∀ b ∈ F, p b < m) ∧ ∀ a ∈ E, m ≤ p (f a) := by
  filter_upwards [E.eventually_all.2 fun a m => F.eventually_all.2 fun b n => spread_lt (h.2 a m b n)] with p l
  exact ⟨F.sup (p · + 1), fun b m => Finset.le_sup (f := (p · + 1)) m, fun a m => Finset.sup_le (l a m)⟩

variable {τ 𝓛}

theorem uses_mono (l : F ⊆ F') : uses 𝓛 F ≤ uses 𝓛 F' := fun _ h => ⟨h.1.mono l, fun p m k => h.2 p m fun a n => k a (l n)⟩

theorem copy_mem (h : K ∈ uses 𝓛 E) (f) : copy K f ∈ uses 𝓛 (E.image f) :=
  ⟨fun _ _ e => h.1 fun _ m => e _ (Finset.mem_image_of_mem f m), fun _ _ l => h.2 _ _ fun _ m => l _ (Finset.mem_image_of_mem f m)⟩

theorem inf_mem (a : U ∈ uses 𝓛 F) (b : V ∈ uses 𝓛 F') : U ⊓ V ∈ uses 𝓛 (F ∪ F') := Sublattice.inf_mem (uses_mono (by simp) a) (uses_mono (by simp) b)

section

variable (k : K ∈ uses 𝓛 E) (u : U ∈ uses 𝓛 F)
include k u

theorem spreadDim_copy (m : StrictMonoOn f E) (m' : StrictMonoOn f' E) (same : ∀ a ∈ E, ∀ b ∈ F, b < f a ∧ b < f' a ∨ f a < b ∧ f' a < b) :
    spreadDim τ (U ⊓ copy K f') = spreadDim τ (U ⊓ copy K f) := by
  refine congrArg lim (spread_congr (D := F.disjSum E) (g := fun p => τ (U (p ∘ .inl) ⊓ K (p ∘ .inr))) (u := Sum.elim id f) (u' := Sum.elim id f')
    (fun p q e => congr(τ ($(u.1 fun i n => e _ (by simpa)) ⊓ $(k.1 fun i n => e _ (by simpa))))) ?_)
  rintro (a | a) x (b | b) y <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Sum.elim_inl, Sum.elim_inr, id] at x y ⊢
  exacts [by grind, by grind, (m.lt_iff_lt x y).trans (m'.lt_iff_lt x y).symm]

theorem eq_spreadDim_inf_copy (h : After E F f) : late K (spreadDim τ) U = spreadDim τ (U ⊓ copy K f) :=
  (tendsto_nhds_of_eventually_eq ((eventually_after E F).mono fun _ l => spreadDim_copy k u h.1 l.1 fun a x b y => .inl ⟨h.2 a x b y, l.2 a x b y⟩)).limUnder_eq

theorem eventual_eventual_spreadDim_eq_inf_copy (h : After E F f) : late K (late K (spreadDim τ)) U = late K (spreadDim τ) (U ⊓ copy K f) := by
  refine (tendsto_nhds_of_eventually_eq ((eventually_after E F).mono fun t l => ?_)).limUnder_eq
  obtain ⟨s, p, q⟩ := ((eventually_after E (F ∪ E.image f)).and (eventually_after E (F ∪ E.image (· + t)))).exists
  rw [eq_spreadDim_inf_copy k (inf_mem u (copy_mem k _)) p, eq_spreadDim_inf_copy k (inf_mem u (copy_mem k _)) q, inf_right_comm, inf_right_comm _ (copy K f)]
  exact spreadDim_copy k (inf_mem u (copy_mem k _)) h.1 l.1 (by have := h.2; have := l.2; have := p.2; have := q.2; grind)

end

variable [BoundedOrder α] (mono : Monotone τ) (val : IsValuation τ) (bot : τ ⊥ = 0) (top : τ ⊤ ≤ 1) (ends : ∀ m, ⊥ ∈ 𝓛 m ∧ ⊤ ∈ 𝓛 m) (k : K ∈ uses 𝓛 E)
  (exact : ∀ p m, (∀ a ∈ E, m ≤ p a) → ∀ U ∈ 𝓛 m, ∀ V ∈ 𝓛 m, τ ((U ⊔ V) ⊓ K p) = τ (U ⊓ K p) + τ (V ⊓ K p) - τ (U ⊓ V ⊓ K p))
include mono val bot top ends k exact

theorem le_eventual_spreadDim_of_family (u : V ∈ uses 𝓛 F) {c : ℝ} {f : ℕ → ℚ → ℚ} (m : ∀ n, StrictMonoOn (f n) E) (leans : ∀ n, spreadDim τ (V ⊓ copy K (f n)) = c)
    (free : ∀ n, ∀ U ∈ uses 𝓛 ((Finset.range n).biUnion fun i => E.image (f i)), spreadDim τ (U ⊓ copy K (f n)) ≤ late K (spreadDim τ) U) : c ≤ late K (spreadDim τ) V := by
  have lim (U) : Tendsto (fun p => τ (U p)) spread (𝓝 (spreadDim τ U)) := tendsto_limUnder fun _ => ⟨bot ▸ mono bot_le, (mono le_top).trans top⟩
  have both {U V} : (∃ F, U ∈ uses 𝓛 F) → (∃ F, V ∈ uses 𝓛 F) → ∃ F, U ∈ uses 𝓛 F ∧ V ∈ uses 𝓛 F := fun ⟨F, a⟩ ⟨G, b⟩ => ⟨F ∪ G, uses_mono (by simp) a, uses_mono (by simp) b⟩
  let 𝓕 : Sublattice ((ℚ → ℕ) → α) := ⟨{U | ∃ F, U ∈ uses 𝓛 F}, fun _ a _ b => (both a b).imp fun _ h => Sublattice.sup_mem h.1 h.2,
    fun _ a _ b => (both a b).imp fun _ h => Sublattice.inf_mem h.1 h.2⟩
  have b (F) : ⊥ ∈ uses 𝓛 F := ⟨fun _ _ _ => rfl, fun _ m _ => (ends m).1⟩
  have t (F) : ⊤ ∈ uses 𝓛 F := ⟨fun _ _ _ => rfl, fun _ m _ => (ends m).2⟩
  let : BoundedOrder 𝓕 := Subtype.boundedOrder ⟨∅, b _⟩ ⟨∅, t _⟩
  have v₀ : IsValuation (spreadDim τ) := fun U V => ((((lim U).add (lim V)).sub (lim (U ⊓ V))).congr fun p => (val ..).symm).limUnder_eq
  have v₁ {F U V f} (x : U ∈ uses 𝓛 F) (y : V ∈ uses 𝓛 F) (l : After E F f) :
      spreadDim τ ((U ⊔ V) ⊓ copy K f) = spreadDim τ (U ⊓ copy K f) + spreadDim τ (V ⊓ copy K f) - spreadDim τ (U ⊓ V ⊓ copy K f) :=
    ((((lim _).add (lim _)).sub (lim _)).congr' (l.spread.mono fun p ⟨m, a, b⟩ => (exact _ m b _ (x.2 p m a) _ (y.2 p m a)).symm)).limUnder_eq
  have up : Monotone (spreadDim τ) := fun U V l => le_of_tendsto_of_tendsto' (lim U) (lim V) fun p => mono (l p)
  have v₂ {F U V} (x : U ∈ uses 𝓛 F) (y : V ∈ uses 𝓛 F) : late K (spreadDim τ) (U ⊔ V) = late K (spreadDim τ) U + late K (spreadDim τ) V - late K (spreadDim τ) (U ⊓ V) := by
    obtain ⟨_, l⟩ := (eventually_after E F).exists
    rw [eq_spreadDim_inf_copy k x l, eq_spreadDim_inf_copy k y l, eq_spreadDim_inf_copy k (Sublattice.sup_mem x y) l, eq_spreadDim_inf_copy k (Sublattice.inf_mem x y) l, v₁ x y l]
  have vals : IsValuation (fun U : 𝓕 => spreadDim τ U.1) ∧ IsValuation (fun U : 𝓕 => late K (spreadDim τ) U.1) ∧ IsValuation fun U : 𝓕 => late K (late K (spreadDim τ)) U.1 := by
    refine ⟨fun _ _ => v₀ .., fun U V => (both U.2 V.2).elim fun _ h => v₂ h.1 h.2, fun ⟨U, x⟩ ⟨V, y⟩ => ?_⟩
    obtain ⟨F, x, y⟩ := both x y
    obtain ⟨s, l⟩ := (eventually_after E F).exists
    have x' := inf_mem x (copy_mem k (· + s)); have y' := inf_mem y (copy_mem k (· + s))
    obtain ⟨r, l'⟩ := (eventually_after E (F ∪ E.image (· + s))).exists
    dsimp only [Sublattice.coe_sup, Sublattice.coe_inf]
    rw [eventual_eventual_spreadDim_eq_inf_copy k x l, eventual_eventual_spreadDim_eq_inf_copy k y l, eventual_eventual_spreadDim_eq_inf_copy k (Sublattice.sup_mem x y) l, eventual_eventual_spreadDim_eq_inf_copy k (Sublattice.inf_mem x y) l, inf_inf_distrib_right, ← v₂ x' y',
      eq_spreadDim_inf_copy k (Sublattice.sup_mem x' y') l', eq_spreadDim_inf_copy k (inf_mem (Sublattice.sup_mem x y) (copy_mem k _)) l']
    have null {A B} (C) (l : A ≤ B) (e : spreadDim τ B = spreadDim τ A) : spreadDim τ (B ⊓ C) = spreadDim τ (A ⊓ C) := by
      have := up (sup_le l (inf_le_left (b := C)))
      rw [v₀, ← inf_assoc, inf_of_le_left l] at this
      linarith [up (inf_le_inf_right C l)]
    exact null _ (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) (by rw [v₁ x y l, v₀, ← inf_inf_distrib_right])
  have first (n) : After E ∅ (f n) := ⟨m n, by simp⟩
  have z : spreadDim τ ⊥ = 0 := (tendsto_const_nhds (x := τ ⊥)).limUnder_eq.trans bot
  refine IsTail.le_subspace_value (α := 𝓕) (V := ⟨V, F, u⟩) (K := fun n => ⟨_, _, copy_mem k (f n)⟩) (P := fun n => (uses 𝓛 ((Finset.range n).biUnion fun i => E.image (f i))).comap 𝓕.subtype)
    ⟨fun _ _ l => up l, vals, show _ = _ ∧ late K _ ⊥ = _ ∧ late K _ ⊥ = _ from ⟨z, by simp [eventual_eventual_spreadDim_eq_inf_copy k (b _) (first 0), eq_spreadDim_inf_copy k (b _) (first 0), z]⟩,
      le_of_tendsto' (lim _) fun _ => top, variance_mono (fun _ _ l => up l) vals.1 vals.2.1 vals.2.2 fun U V => ?_⟩
    (fun _ _ l _ => by exact fun h => uses_mono (by gcongr) h) ⟨b _, t _⟩ (fun n => uses_mono (Finset.subset_biUnion_of_mem (fun i => E.image (f i)) (by simp)) (copy_mem k (f n)))
    (fun n U => free n U) (fun n => by simpa using! (eventual_eventual_spreadDim_eq_inf_copy k (t _) (first n)).symm) fun n => (leans n).ge
  obtain ⟨F, x, y⟩ := both U.2 V.2
  obtain ⟨s, l⟩ := (eventually_after E F).exists
  exact ⟨⟨_, _, copy_mem k (· + s)⟩, ⟨(eq_spreadDim_inf_copy k x l).symm, (eventual_eventual_spreadDim_eq_inf_copy k x l).symm⟩, (eq_spreadDim_inf_copy k y l).symm, (eventual_eventual_spreadDim_eq_inf_copy k y l).symm⟩

theorem spreadDim_inf_copy_le_of_block {s : ℚ} (mem : s ∈ E) (u : V ∈ uses 𝓛 F) (m : StrictMonoOn f E) (off : ∀ a ∈ E, f a ∉ F) (block : ∀ a ∈ E, ∀ b ∈ F, b < f s → b < f a) :
    spreadDim τ (V ⊓ copy K f) ≤ late K (spreadDim τ) V := by
  induction count : (E.filter (s < ·)).card using Nat.strong_induction_on generalizing s F V f with | _ _ ih
  obtain ⟨δ, gap, pos⟩ : ∃ δ, (∀ x ∈ F ∪ E.image f, ∀ y ∈ F ∪ E.image f, x < y → δ < (y - x) / 2) ∧ 0 < δ := (Eventually.and (f := 𝓝[>] 0)
    (by simp only [eventually_all_finset, eventually_imp_distrib_left]; exact fun _ _ _ _ l => nhdsWithin_le_nhds (gt_mem_nhds (by linarith))) self_mem_nhdsWithin).exists
  obtain ⟨e, small, lt₁, lt₂⟩ : ∃ e : ℕ → ℚ → ℚ, (∀ n a, 0 < e n a ∧ e n a < δ) ∧ (∀ n a b, a < b → e n a < e n b) ∧ ∀ i n a b, i < n → e i a < e n b := by
    have : Countable (ℕ ×ₗ ℚ) := inferInstanceAs (Countable (ℕ × ℚ))
    have := (Set.Ioo_infinite pos).to_subtype
    obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (ℕ ×ₗ ℚ) (Set.Ioo 0 δ)
    exact ⟨fun n a => e (toLex (n, a)), fun _ _ => (e _).2, fun _ _ _ l => e.strictMono (.right _ l), fun _ _ _ _ l => e.strictMono (.left _ _ l)⟩
  have im {a} (x : a ∈ E) : f a ∈ F ∪ E.image f := Finset.mem_union_right _ (Finset.mem_image_of_mem f x)
  have g₁ {a b} (x : a ∈ E) (y : b ∈ E) (l : a < b) := gap _ (im x) _ (im y) (m x y l)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℚ → ℚ, ∀ n a, g n a = if a ≤ s then f s + e n a else f a - e n 0 := ⟨_, fun _ _ => rfl⟩
  have cross (i n) {a b} (x : a ≤ s) (y : b ∈ E) (l : s < b) : g i a < g n b := by
    simp only [hg, x, l.not_ge, ite_true, ite_false]; linarith [g₁ mem y l, small i a, small n 0]
  have up (n) : StrictMonoOn (g n) E := fun a x b y l => by
    obtain q | q := le_or_gt b s
    · simp [hg, q, l.le.trans q, lt₁, l]
    obtain p | p := le_or_gt a s
    exacts [cross n n p y q, by simp [hg, p.not_ge, q.not_ge, m x y l]]
  refine le_eventual_spreadDim_of_family mono val bot top ends k exact u up (fun n => spreadDim_copy k u m (up n) fun a x b y => ?_) fun n U u => ?_
  · have ne {a} (x : a ∈ E) := (ne_of_mem_of_not_mem y (off a x)).lt_or_gt
    have z := Finset.mem_union_left (E.image f) y
    rw [hg]; split_ifs with p
    · exact (ne mem).imp (fun l => ⟨block a x b y l, by linarith [small n a]⟩) fun l => ⟨(m.monotoneOn x mem p).trans_lt l, by linarith [small n a, gap _ (im mem) _ z l]⟩
    · exact (ne x).imp (fun l => ⟨l, by linarith [small n 0, gap _ z _ (im x) l]⟩) fun l => ⟨l, by linarith [small n 0]⟩
  have lo (i) (l : i < n) (a) (x : a ∈ E) (b) (y : b ≤ s) : g i b < g n a := (le_or_gt a s).elim (fun p => by simp [hg, y, p, lt₂, l]) (cross i n y x)
  obtain none | some := (E.filter (s < ·)).eq_empty_or_nonempty
  · exact (eq_spreadDim_inf_copy k u ⟨up n, fun a x _ z => by
      obtain ⟨i, l, b, y, rfl⟩ := by simpa using z
      exact lo i l a x b (not_lt.1 (Finset.filter_eq_empty_iff.1 none y))⟩).ge
  obtain ⟨t, mt, least⟩ := Finset.exists_min_image _ id some
  simp only [Finset.mem_filter, id] at mt least
  refine ih _ (count ▸ Finset.card_lt_card ⟨by clear * - mt; grind, fun l => by simpa using @l t (by simpa)⟩) mt.1 u (up n) ?_ ?_ rfl <;>
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  · rintro a x ⟨i, l, b, y, eq⟩
    have q : s < b := not_le.1 fun q => (lo i l a x b q).ne eq
    have p : s < a := not_le.1 fun p => (cross n i p y q).ne' eq
    simp only [hg, p.not_ge, q.not_ge, ite_false] at eq
    obtain c | rfl | c := lt_trichotomy a b
    exacts [by linarith [g₁ x y c, small i 0, small n 0], by linarith [lt₂ i n 0 0 l], by linarith [g₁ y x c, small i 0, small n 0]]
  · rintro a x _ ⟨i, l, b, y, rfl⟩ lt
    refine lo i l a x b (not_lt.1 fun big => ?_)
    simp only [hg, big.not_ge, mt.2.not_ge, ite_false] at lt
    linarith [lt₂ i n 0 0 l, m.monotoneOn mt.1 y (least b ⟨y, big⟩)]

theorem le_shift (u : V ∈ uses 𝓛 F) (off : Disjoint E F) (l : After E F f) : spreadDim τ (V ⊓ K) ≤ spreadDim τ (V ⊓ copy K f) := by
  rw [← eq_spreadDim_inf_copy k u l]
  obtain rfl | some := E.eq_empty_or_nonempty
  · exact (eq_spreadDim_inf_copy k u (f := id) (by simp [After, StrictMonoOn])).ge
  exact spreadDim_inf_copy_le_of_block mono val bot top ends k exact (f := id) (E.min'_mem some) u strictMonoOn_id (Finset.disjoint_left.1 off) fun a x b _ l => l.trans_le (E.min'_le a x)

end FormsAsCovers.Summit.Far.Orders
