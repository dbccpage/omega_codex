import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.LatticeTerms

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Flat GaussianFoundations.Laurent Filter Topology Set
open FreeRing (of)
open GaussianFoundations (Site)

section
variable {F G H : Type} {S : Set H} {T : Set G} {U : Formula H} {j j' : H → G}

variable (j U) in
def Formula.named : Formula G := fun X => U (X.comap j)

theorem Formula.reindex_reindex₂ (k : G → F) : (U.named j).named k = U.named (k ∘ j) := funext fun X =>
  congrArg (β := Submodule X.V.R X.X.M) (fun a : _ →+* Module.End X.V.R X.X.M => U ⟨X.V, X.X.M, X.X.finite, a⟩)
    (FreeRing.hom_ext (f := (X.X.act.comp (FreeRing.map k)).comp (FreeRing.map j)) (g := X.X.act.comp (FreeRing.map (k ∘ j))) (by simp))

theorem Formula.reindex_id₂ : U.named id = U := funext fun X =>
  congrArg (β := Submodule X.V.R X.X.M) (fun a : _ →+* Module.End X.V.R X.X.M => U ⟨X.V, X.X.M, X.X.finite, a⟩)
    (FreeRing.hom_ext (f := X.X.act.comp (FreeRing.map id)) (g := X.X.act) (by simp))

theorem Made.named (h : Made S U) (m : MapsTo j S T) : Made T (U.named j) := by
  induction h with
  | bot => exact .bot
  | top => exact .top
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b
  | map _ i a => exact a.map (map_mem i m)
  | comap _ i a => exact a.comap (map_mem i m)

theorem Made.finite (h : Made S U) : ∃ s : Finset H, ↑s ⊆ S ∧ Made s U := by
  classical
  suffices ∀ᶠ s : Finset H in atTop, Made (↑s ∩ S) U from let ⟨s, h⟩ := this.exists; ⟨s.filter (· ∈ S), by simp [subset_def], by simpa using! h⟩
  have key {a} (i : a ∈ polys S) : ∀ᶠ s : Finset H in atTop, a ∈ polys (↑s ∩ S) :=
    let ⟨s, l, i⟩ := exists_finset i; (eventually_ge_atTop s).mono fun _ k => polys_mono (subset_inter k l) i
  induction h with
  | bot => exact .of_forall fun _ => .bot
  | top => exact .of_forall fun _ => .top
  | sup _ _ a b => exact (a.and b).mono fun _ h => h.1.sup h.2
  | inf _ _ a b => exact (a.and b).mono fun _ h => h.1.inf h.2
  | map _ i a => exact (a.and (key i)).mono fun _ h => h.1.map h.2
  | comap _ i a => exact (a.and (key i)).mono fun _ h => h.1.comap h.2

theorem Made.reindex_le_comap_of_semiconjBy (h : Made S U) {X : Tuple G} {θ} (c : ∀ g ∈ S, SemiconjBy θ (X.X.act (of (j g))) (X.X.act (of (j' g)))) : U.named j X ≤ (U.named j' X).comap θ := by
  have key {a} (i : a ∈ polys S) : SemiconjBy θ (X.X.act (FreeRing.map j a)) (X.X.act (FreeRing.map j' a)) := by
    induction i using Subring.closure_induction with
    | mem _ m => obtain ⟨g, i, rfl⟩ := m; simpa using c g i
    | _ => simp_all
  induction h with
  | bot => exact bot_le
  | top => exact le_top
  | sup _ _ a b => exact sup_le (a.trans (Submodule.comap_mono le_sup_left)) (b.trans (Submodule.comap_mono le_sup_right))
  | inf _ _ a b => exact inf_le_inf a b
  | map _ i a => rintro _ ⟨v, m, rfl⟩; exact ⟨θ v, a m, congr($((key i).eq.symm) v)⟩
  | comap _ i a => exact (Submodule.comap_mono a).trans (congrArg (Submodule.comap · _) (key i).eq).le

theorem Made.reindex_congr (h : Made S U) (e : EqOn j j' S) : U.named j = U.named j' := funext fun _ =>
  le_antisymm (h.reindex_le_comap_of_semiconjBy (θ := 1) fun _ i => e i ▸ .one_left _) (h.reindex_le_comap_of_semiconjBy (θ := 1) fun _ i => e i ▸ .one_left _)

theorem tendsto_bind_share {α : Type*} (𝒱 : Ultrafilter α) (𝒰 : α → Ultrafilter (Tuple H)) (U) : Tendsto (fun i => share (𝒰 i) U) 𝒱 (𝓝 (share (𝒱.bind 𝒰) U)) := by
  have t := tendsto_limUnder (𝒰 := 𝒱) fun i => share_mem (𝒰 i) U
  rwa [tendsto_nhds_unique (tendsto_share (𝒱.bind 𝒰) U) (tendsto_nhds.2 fun s o m => mem_bind'.2 <|
    (t.eventually (o.eventually_mem m)).mono fun i m => tendsto_share (𝒰 i) U (o.mem_nhds m))]

end

variable {K J I : Type} [OpField K] (𝒰 : Ultrafilter (Tuple (Gen K J ℕ I))) {S : Set (Gen K J ℕ I)} {U : Formula (Gen K J ℕ I)}

abbrev moved (g : GaussianFoundations.Laurent.Sym) (p : ℕ → ℕ) : Gen K J ℕ I → Gen K J ℕ I := Sum.map (g • ·) (Sum.map id (Prod.map p id))

def rise (p : ℚ → ℕ) : ℕ → ℕ | 0 => p 0 | n + 1 => max (rise p n + 1) (p (n + 1))

theorem rise_mono (p) : StrictMono (rise p) := strictMono_nat_of_lt_succ fun _ => by simp [rise]

theorem eventually_rise : ∀ n, ∀ᶠ p : ℚ → ℕ in spread, rise p n = p n
  | 0 => .of_forall fun _ => rfl
  | n + 1 => ((eventually_rise n).and (spread_lt (lt_add_one (n : ℚ)))).mono fun _ h => by simpa [rise, h.1] using h.2

def spaced : Ultrafilter (Tuple (Gen K J ℕ I)) := spread.bind fun p => 𝒰.map (.comap (moved 1 (rise p)))

theorem tendsto_rise (U : Formula _) : Tendsto (fun p => share 𝒰 (U.named (moved 1 (rise p)))) spread (𝓝 (share (spaced 𝒰) U)) :=
  tendsto_bind_share spread (fun p => 𝒰.map (.comap (moved 1 (rise p)))) U

theorem Made.depends (h : Made S U) : ∃ s : Finset ℕ, DependsOn (fun p => share 𝒰 (U.named (moved 1 p))) s := by
  obtain ⟨s, -, h⟩ := h.finite
  refine ⟨s.toRight.toRight.image Prod.fst, fun _ _ e => congrArg _ (h.reindex_congr ?_)⟩
  rintro (a | j | z) i
  exacts [rfl, rfl, congr(.inr (.inr ($(e z.1 (Finset.mem_image_of_mem _ (by simpa))), z.2)))]

theorem Made.tendsto_spaced (h : Made S U) : Tendsto (fun p : ℚ → ℕ => share 𝒰 (U.named (moved 1 (p ∘ (↑))))) spread (𝓝 (share (spaced 𝒰) U)) :=
  let ⟨s, d⟩ := h.depends 𝒰; (tendsto_rise 𝒰 U).congr' ((s.eventually_all.2 fun n _ => eventually_rise n).mono fun _ e => d e)

theorem spread_order {ι : Type} (s : Finset ι) (q : ι → ℚ) : ∀ᶠ p : ℚ → ℕ in spread, ∀ a ∈ s, ∀ b ∈ s, p (q a) < p (q b) ↔ q a < q b :=
  s.eventually_all.2 fun a _ => s.eventually_all.2 fun b _ => by
    obtain l | e | l := lt_trichotomy (q a) (q b)
    exacts [(spread_lt l).mono fun _ k => iff_of_true k l, by simp [e], (spread_lt l).mono fun _ k => iff_of_false k.not_gt l.not_gt]

theorem meanRank_spaced : meanRank (spaced 𝒰) = meanRank 𝒰 := funext fun f => by
  obtain ⟨_, -, T, m⟩ := exists_on f
  unfold meanRank mean meanOn
  congr! 4
  generalize order _ _ = q
  refine (tendsto_const_nhds.congr' ((spread_order T q).mono fun p e => tendsto_nhds_unique (tendsto_limUnder fun _ => share_mem ..) ?_)).limUnder_eq
  refine (spread_congr (g := fun p => rank 𝒰 (rename 1 p f)) (u := fun s => p (q s)) (u' := q) (D := T)
    (fun _ _ e => congrArg _ (rename_congr m (fun _ _ => rfl) e)) (by simpa)).trans_le (((made_side (mem_polys _) true).tendsto_spaced 𝒰).congr fun r => ?_)
  exact congrArg (rank 𝒰) (rename_rename 1 1 ..)

variable {𝒰}

theorem Made.share_moved (h : Made S U) (word : ∀ᶠ X : Tuple _ in 𝒰.toFilter, IsWord X.X.act) (g g' p) : share 𝒰 (U.named (moved g p)) ≤ share 𝒰 (U.named (moved g' p)) := by
  obtain ⟨s, -, h⟩ := h.finite
  obtain ⟨x, all⟩ := countable_iff_exists_subset_range.1 s.toLeft.countable_toSet
  obtain ⟨θ, u, -, e⟩ := OpField.swaps (g' * g⁻¹) ∅ (g • x ·) countable_empty nofun
  refine le_of_tendsto_of_tendsto (tendsto_share 𝒰 _) (tendsto_share 𝒰 _) (word.mono fun X w => div_le_div_of_nonneg_right ?_ (X.X.dim_top ▸ X.X.dim_nonneg ⊤))
  obtain ⟨c, eq⟩ := w.hom
  refine le_trans ?_ (X.X.dim_mono (Submodule.map_le_iff_le_comap.2 (h.reindex_le_comap_of_semiconjBy (j := moved g p) (θ := c θ) ?_)))
  · simp [Mod.dim_map, LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 (u.map c)).1]
  rintro (a | z) i
  · obtain ⟨n, rfl⟩ := all (Finset.mem_toLeft.2 i)
    simpa [eq, SemiconjBy, mul_smul] using congrArg c (e n)
  · exact eq θ ▸ w.const θ _

theorem Made.share_spaced (h : Made S U) (word : ∀ᶠ X : Tuple _ in 𝒰.toFilter, IsWord X.X.act) (g) {q} (mono : StrictMono q) :
    share (spaced 𝒰) (U.named (moved g q)) = share (spaced 𝒰) U := by
  refine tendsto_nhds_unique (le_of_eq_of_le (spread_congr (u := (q ·)) (u' := (↑)) (h.depends 𝒰).choose_spec (by simp [mono.lt_iff_lt]))
    (((h.named (mapsTo_univ ..)).tendsto_spaced 𝒰).congr fun p => ?_)) (h.tendsto_spaced 𝒰)
  rw [U.reindex_reindex₂, h.reindex_congr (j' := moved g (p ∘ (q ·))) (by rintro (a | j | z) - <;> simp [Prod.map])]
  exact (h.share_moved word ..).antisymm (h.share_moved word ..)

end FormsAsCovers.Summit.Far.Orders
