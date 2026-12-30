import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.WordExactness
import Gln.GaussianModel.FormsAsCovers.Bounds.FlatModules.ModuleMixtures
import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.PieceLimit

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Flat GaussianFoundations.Laurent Filter Topology Set CategoryTheory
open FormsAsCovers.Bound.Field (size RightExact LeftExact)
open FreeRing (of)
open GaussianFoundations (Site)

section Types

variable (B : Type) [Ring B]

def types : Set (B → ℝ) := {r | ∃ (V : Values) (X : Mod B V), X.len = 1 ∧ ∀ a, X.corank a = 1 - r a}

theorem convex_types : Convex ℝ (types B) := convex_iff_forall_pos.2 fun _ ⟨_, X, a, p⟩ _ ⟨_, Y, b, q⟩ s t s0 t0 e => by
  obtain ⟨_, Z, h, -⟩ := X.exists_mix Y s0 t0
  exact ⟨_, Z, by simpa [a, b, e] using h 0, fun a => by simp [h, p, q]; linarith⟩

variable {B}

theorem rank_mem_types {G : Type} {𝒰 : Ultrafilter (Tuple G)} (h : ∀ᶠ X : Tuple G in 𝒰, 0 < X.X.len) : rank 𝒰 ∈ closure (types _) :=
  mem_closure_of_tendsto (tendsto_pi_nhds.2 fun _ => tendsto_share 𝒰 _) <| h.mono fun X pos => by
    obtain ⟨_, Z, e, -⟩ := X.X.exists_smul (inv_pos.2 pos)
    exact ⟨_, Z, by simpa [pos.ne'] using e 0, fun a => by rw [e, Mod.corank]; field_simp⟩

theorem exists_of_mem_types {r : B → ℝ} (h : r ∈ closure (types B)) :
    ∃ (D : Type) (_ : SmallCategory D) (_ : Abelian D) (_ : RamanujanBound.Length D) (Y : D) (β : B →+* End Y), RamanujanBound.len Y = 1 ∧ ∀ b, size (β b) = r b := by
  rw [mem_closure_iff_comap_neBot] at h
  have (t : types B) : ∃ (C : RamanujanBound.LenCat ℚ) (X : C) (ρ : B →+* End X), t.1 1 = 1 ∧ ∀ a, size (ρ a) = t.1 a := by
    obtain ⟨_, X, one, e⟩ := t.2
    obtain ⟨C, Y, ρ, k⟩ := X.exists_action one_pos
    exact ⟨C, Y, ρ, by linarith [e 1, X.corank_one], fun a => (k a).trans (by linarith [show _ - _ = _ from e a])⟩
  choose C X ρ one e using this
  obtain ⟨D, _, _, _, Y, β, lim⟩ := Bound.Field.exists_ultraproduct (.of (comap ((↑) : types B → _) (𝓝 r))) X (fun _ => ⊤) (fun t => (ρ t).comp (Subring.subtype _))
    (by simp) (fun b t => t.1 b) fun t b => by simp [e, ← Bound.Field.size_one, ← (ρ t).map_one, one, -map_one]
  have k (b) := ((continuous_apply b).tendsto r).comp ((tendsto_comap (f := ((↑) : types B → _))).mono_left (Ultrafilter.of_le _))
  exact ⟨D, _, _, inferInstance, Y, β, by simpa [one, Bound.Field.size_one, eq_comm, -End.one_def] using lim 1, fun b => tendsto_nhds_unique (lim b) (k b)⟩

end Types

section Mean

open Classical

variable {ι : Type} {T : Finset Site}

def inOrder (h : (Site → ℕ) → ℝ) (q : Site → ℚ) : ℝ := limUnder (spread : Filter (ℚ → ℕ)) fun p => h (p ∘ q)

def order (E : Finset Site) (π : Equiv.Perm E) (s : Site) : ℚ := E.toList.idxOf (π.ofSubtype s)

def meanOn (h : (Site → ℕ) → ℝ) (E : Finset Site) : ℝ := ∑ π, (Fintype.card (Equiv.Perm E) : ℝ)⁻¹ * inOrder h (order E π)

def mean (h : (Site → ℕ) → ℝ) : ℝ := limUnder (Ultrafilter.of (atTop : Filter (Finset Site))).toFilter (meanOn h)

theorem mean_mem {h : ι → (Site → ℕ) → ℝ} (b : ∀ i p, h i p ∈ Icc 0 1) {C : Set (ι → ℝ)} (closed : IsClosed C) (convex : Convex ℝ C)
    (m : ∀ q, InjOn q T → (fun i => inOrder (h i) q) ∈ C) : (fun i => mean (h i)) ∈ C := by
  refine closed.mem_of_tendsto (tendsto_pi_nhds.2 fun i => tendsto_limUnder (f := meanOn (h i)) fun E => (convex_Icc (𝕜 := ℝ) 0 1).sum_mem (by simp) (by simp) fun _ _ =>
    isClosed_Icc.mem_of_tendsto (tendsto_limUnder fun _ => b ..) (.of_forall fun _ => b ..)) ?_
  filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop T)] with E (l : T ⊆ E)
  convert convex.sum_mem (t := .univ) (w := fun _ => (Fintype.card (Equiv.Perm E) : ℝ)⁻¹) (by simp) (by simp) fun π _ => m (order E π) fun a x b _ e =>
    π.ofSubtype.injective ((List.idxOf_inj (by simp [π.ofSubtype_apply_of_mem (l x)])).1 (Nat.cast_injective e)) using 2
  simp [meanOn]

theorem mean_comp {h : (Site → ℕ) → ℝ} (d : DependsOn h T) (g : GaussianFoundations.Laurent.Sym) : mean (fun p => h (p ∘ g)) = mean h := by
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop (T ∪ T.image g))] with E (l : _ ⊆ E)
  obtain ⟨σ, e⟩ := Equiv.Perm.exists_extending_pair (fun s : T => (⟨s, l (by simp)⟩ : E)) (fun s => ⟨g s, l (by simp)⟩) (by simp [Function.Injective]) (by simp [Function.Injective])
  refine Fintype.sum_equiv (.mulRight σ) _ _ fun π => congrArg _ (congrArg (limUnder _) (funext fun p => d fun s m => ?_))
  simp [order, σ.ofSubtype_apply_of_mem (l (Finset.mem_union_left _ m)), e ⟨s, m⟩]

theorem sum_mean_le [Fintype ι] {h : ι → (Site → ℕ) → ℝ} (b : ∀ i p, h i p ∈ Icc 0 1) (c : ι → ℝ)
    (m : ∀ q : Site → ℚ, InjOn q T → ∀ r, Tendsto (fun p : ℚ → ℕ => ∑ i, c i * h i (p ∘ q)) spread (𝓝 r) → r ≤ 0) : ∑ i, c i * mean (h i) ≤ 0 :=
  mean_mem b (C := {r | c ⬝ᵥ r ≤ 0}) (isClosed_le (by fun_prop) continuous_const) (convex_halfSpace_le ⟨dotProduct_add c, (dotProduct_smul · c)⟩ 0)
    fun q i => m q i _ (tendsto_finsetSum _ fun _ _ => (tendsto_limUnder fun _ => b ..).const_mul _)

end Mean

variable {K J I ι : Type} [OpField K] {𝒰 : Ultrafilter (Tuple (Gen K J ℕ I))} {P : Set I}

def meanRank (𝒰 : Ultrafilter (Tuple (Gen K J ℕ I))) (f : FreeRing (Gen K J Site I)) : ℝ := mean fun p => rank 𝒰 (rename 1 p f)

theorem sum_meanRank_le [Fintype ι] (c : ι → ℝ) (𝒰 : ι → Ultrafilter (Tuple (Gen K J ℕ I))) (f : ι → FreeRing (Gen K J Site I)) (T : Finset Site)
    (h : ∀ p : Site → ℕ, InjOn p T → ∑ i, c i * rank (𝒰 i) (rename 1 p (f i)) ≤ 0) : ∑ i, c i * meanRank (𝒰 i) (f i) ≤ 0 := by
  refine sum_mean_le (T := T) (fun _ _ => share_mem ..) c fun q i r t => le_of_tendsto t (Eventually.mono ?_ fun p => h _)
  refine T.eventually_all.2 fun a x => T.eventually_all.2 fun b y => ?_
  obtain l | e | l := lt_trichotomy (q a) (q b)
  exacts [(spread_lt l).mono fun _ l e => absurd e l.ne, .of_forall fun _ _ => i x y e, (spread_lt l).mono fun _ l e => absurd e l.ne']

theorem IsOrderedIn.rank_rename (h : IsOrderedIn 𝒰 P) (g x) : rank 𝒰 (rename g id x) = rank 𝒰 x :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_share 𝒰 _) (tendsto_share 𝒰 _) <| h.word.mono fun X w => by
    obtain ⟨θ, u, e, -⟩ := w.1.exists_conj g x x
    rw [Module.End.isUnit_iff] at u
    replace e : LinearMap.range (θ ∘ₗ _) = LinearMap.range (_ ∘ₗ θ) := congrArg _ e
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 u.2), LinearMap.range_comp] at e
    simp [Mod.im, ← e, Mod.dim_map, LinearMap.ker_eq_bot.2 u.1]

theorem IsWord.units {L : Type} {Ω : Type*} [Ring Ω] {ρ : FreeRing (Gen K J L I) →+* Ω} (h : IsWord ρ) [Fintype ι] [DecidableEq ι] {E : ι → ι → K} (u : Hall.IsUnits E) :
    Hall.IsUnits fun i j => ρ (of (.inl (E i j))) := let ⟨c, e⟩ := h.hom; by simpa only [e] using u.map c

structure IsMixed {D : Type*} [Category D] [Abelian D] [RamanujanBound.SemiLength D] {X : D} (ρ : FreeRing (Gen K J Site I) →+* End X) (P : Set I) : Prop extends IsWord ρ where
  one : RamanujanBound.len X = 1
  symm (g : GaussianFoundations.Laurent.Sym) (f) : size (ρ (rename g g f)) = size (ρ f)
  exact {S x y} : x ∈ polys (on S True S) → y ∈ polys (on Sᶜ False Sᶜ) → y ∈ polys (letters P) → RightExact (ρ y) (ρ x) ∧ LeftExact (ρ y) (ρ x)

theorem IsOrderedIn.meanRank_exact (h : IsOrderedIn 𝒰 P) {S T : Set Site} {x y : FreeRing (Gen K J Site I)} (mx : x ∈ polys (on S True S)) (my : y ∈ polys (on Sᶜ False Sᶜ))
    (ty : y ∈ polys (letters P)) (ox : x ∈ polys (on T True univ)) (oy : y ∈ polys (on T True univ)) {E : Bool → Bool → K} (u : Hall.IsUnits E) (o : ∀ i j, Lies Tᶜ (E i j)) (b) :
    meanRank 𝒰 x + meanRank 𝒰 y = meanRank 𝒰 (cond b (y * x) (x * y)) + 2 * meanRank 𝒰 (of (.inl (E true true)) * y + of (.inl (E b !b)) * x) := by
  classical
  obtain ⟨_, s₁, -, F, f₁, mx⟩ := exists_small mx; obtain ⟨_, s₂, -, G, f₂, my⟩ := exists_small my
  have key (s : ℝ) := sum_mean_le (T := F ∪ G) (h := fun i p => rank 𝒰 (rename 1 p (![x, y, cond b (y * x) (x * y), of (.inl (E true true)) * y + of (.inl (E b !b)) * x] i)))
    (fun _ _ => share_mem ..) ![s, s, -s, -2 * s] fun q i r t => by
      refine ((tendsto_nhds_unique t (((h.tendsto_zero (rename_mem (g := 1) mx s₁ (mapsTo_image q _))
        (rename_mem (g := 1) (p := q) my s₂ fun a m ⟨c, n, e⟩ => f₂ m (i (Finset.mem_union_left _ n) (Finset.mem_union_right _ m) e ▸ f₁ n)) (rename_letters ty) b).const_mul s).congr fun p => ?_)).trans
        (mul_zero s)).le
      have l (z) := tendsto_share 𝒰 (·.X.im (rename 1 (p ∘ q) z))
      rw [rename_rename, rename_rename, mul_one, tendsto_nhds_unique_of_eventuallyEq (tendsto_gap 𝒰 _ _ _) ((((l x).add (l y)).sub (l (cond b (y * x) (x * y)))).sub
        ((l (of (.inl (E true true)) * y + of (.inl (E b !b)) * x)).const_mul 2)) (h.word.mono fun X w => ?_)]
      · simp only [Fin.sum_univ_four, Matrix.cons_val, rank]; ring
      have c {z} (m : z ∈ polys (on T True univ)) (i j) := (w.1.commute (rename_mem (g := 1) m (fun _ => id) (mapsTo_univ (p ∘ q) _)) (of_mem' (.inl _) (o i j))).symm
      dsimp only; rw [defect_eq (w.1.units u) (c ox) (c oy)]
      cases b <;> simp [add_div, sub_div, mul_div_assoc]
  simp only [Fin.sum_univ_four, Matrix.cons_val] at key
  unfold meanRank; linarith [key 1, key (-1)]

theorem IsOrderedIn.exists_mixed (h : IsOrderedIn 𝒰 P) : ∃ (D : Type) (_ : SmallCategory D) (_ : Abelian D) (_ : RamanujanBound.Length D) (X : D) (ρ : FreeRing (Gen K J Site I) →+* End X),
    IsMixed ρ P ∧ ∀ f, size (ρ f) = meanRank 𝒰 f := by
  classical
  obtain ⟨D, _, _, _, X, ρ, one, same⟩ := exists_of_mem_types (r := meanRank 𝒰) <| mean_mem (T := ∅) (fun _ _ => share_mem ..) isClosed_closure (convex_types _).closure
    fun q _ => isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.2 fun _ => tendsto_limUnder fun _ => share_mem ..) <| .of_forall fun p =>
      map_mem_closure (f := fun r f => r (rename 1 (p ∘ q) f)) (by fun_prop) (rank_mem_types (h.word.mono fun _ => And.right))
        fun _ ⟨V, X, a, b⟩ => by exact ⟨V, ⟨X.M, X.finite, X.act.comp (rename 1 (p ∘ q))⟩, a, fun _ => b _⟩
  have rel {x y} (T : Finset Site) (k : ∀ p : Site → ℕ, InjOn p T → ∀ X : Tuple (Gen K J ℕ I), IsWord X.X.act → X.X.act (rename 1 p x) = X.X.act (rename 1 p y)) : ρ x = ρ y := by
    have := sum_meanRank_le 1 (fun _ : Unit => 𝒰) (fun _ => x - y) T fun p i => by
      simpa only [Fintype.sum_unique, Pi.one_apply, one_mul] using! (share_le (U := (·.X.im (rename 1 p (x - y)))) (h.word.mono fun X w => by simp [Mod.im, k p i X w.1])).trans (share_bot 𝒰).le
    exact sub_eq_zero.1 (RamanujanBound.rank_eq_zero_iff.1 (le_antisymm (by simpa [← same] using! this) (RamanujanBound.rank_nonneg _)))
  have comm {x y} (T : Finset Site) (k : ∀ p : Site → ℕ, InjOn p T → ∀ X : Tuple (Gen K J ℕ I), IsWord X.X.act → X.X.act (rename 1 p (x * y)) = X.X.act (rename 1 p (y * x))) :
    Commute (ρ x) (ρ y) := by simpa only [map_mul] using! rel T k
  have word : IsWord ρ := by
    refine ⟨⟨.mk' ⟨⟨fun a => ρ (of (.inl a)), (rel ∅ ?_).trans ρ.map_one⟩, fun _ _ => (rel ∅ ?_).trans (ρ.map_mul ..)⟩ fun _ _ => (rel ∅ ?_).trans (ρ.map_add ..), fun _ => rfl⟩,
      fun _ _ => comm ∅ fun _ _ _ w => by simpa using (w.const ..).eq, fun _ _ => comm ∅ fun _ _ _ w => by simpa using (w.wild ..).eq,
      fun {x y} n => comm {x.1, y.1} fun p i _ w => by simpa using (w.copies (x := x.map p id) (y := y.map p id) (i.ne (by simp) (by simp) n)).eq⟩
    all_goals rintro _ _ _ ⟨⟨c, e⟩⟩; simp [e]
  refine ⟨D, _, _, inferInstance, X, ρ, ⟨word, one, fun g f => ?_, fun {S x y} mx my ty => ?_⟩, same⟩
  · obtain ⟨_, -, T, m⟩ := exists_on f
    rw [same, same]
    refine .trans (congrArg mean (funext fun p => ?_)) (mean_comp (T := T) (fun _ _ e => congrArg _ (rename_congr m (fun _ _ => rfl) e)) g)
    rw [← h.rank_rename g (rename 1 _ f)]; simp [rename_rename]
  obtain ⟨A, cA, _, ox⟩ := exists_on x; obtain ⟨B, cB, _, oy⟩ := exists_on y
  have grow {z : FreeRing (Gen K J Site I)} {U F} (m : z ∈ polys (on U True F)) (l : U ⊆ A ∪ B) : z ∈ polys (on (A ∪ B) True univ) :=
    polys_mono (by rintro (c | j | x) m; exacts [Lies.mono m l, m, trivial]) m
  replace ox := grow ox (by simp); replace oy := grow oy (by simp)
  obtain ⟨E, _, u, -, d, o⟩ := Hall.exists_units (R := K) (ι := Bool) (cA.union cB)
  replace o (i j) := (o i j).mono d.subset_compl_left
  have c {z} (m : z ∈ polys (on (A ∪ B) True univ)) (i j) := word.commute m (of_mem' (.inl _) (o i j))
  have key := h.meanRank_exact mx my ty ox oy u o
  simp only [← same, Bool.forall_bool, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false, map_mul, map_add, (word.commute mx my).eq] at key
  rw [Bound.Field.rightExact_iff, Bound.Field.leftExact_iff, Bound.Field.row_units (word.units u) (c oy) (c ox), Bound.Field.column_units (word.units u) (c oy) (c ox)]
  constructor <;> linarith

end FormsAsCovers.Summit.Far.Orders
