import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.LargeQuotientRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LiftLength

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Flat GaussianFoundations.Laurent Filter Topology Set Words
open FreeRing (of)
open GaussianFoundations (Site)

variable {G K J I A : Type} [OpField K] {α : Type*} {V V' : α → Values} {𝒰 : Ultrafilter α} {T : Set I} {o : A} {l : Site}

variable (𝒰) in
abbrev along (X : ∀ i, Ops G (V i)) : Ultrafilter (Tuple G) := 𝒰.map (X · |>.tuple)

theorem tendsto_dim {X : ∀ i, Ops G (V i)} {ℓ : ℝ} (len : Tendsto (X · |>.space.len) 𝒰 (𝓝 ℓ)) (pos : 0 < ℓ) (U : ∀ i, Submodule (V i).R (X i).M) :
    Tendsto (fun i => (X i).space.dim (U i)) 𝒰 (𝓝 (portion 𝒰 (X := (X · |>.space)) U * ℓ)) :=
  ((tendsto_portion 𝒰 (X := (X · |>.space)) U).mul len).congr' ((len.eventually_ne pos.ne').mono fun _ => div_mul_cancel₀ _)

theorem share_along {H} (j : H → G) (X : ∀ i, Ops G (V i)) (U) : share (along 𝒰 (X · |>.comap j)) U = share (along 𝒰 X) (U.named j) := by
  simp only [along, ← Ops.tuple_comap]; rfl

theorem share_all {𝒳 : Ultrafilter (Tuple G)} (h : ∀ᶠ X : Tuple G in 𝒳, 0 < X.X.len) : share 𝒳 ⊤ = 1 :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_share 𝒳 ⊤) tendsto_const_nhds (h.mono fun _ p => by simp [p.ne'])

theorem share_type {X : ∀ i, Ops G (V i)} {Y : ∀ i, Ops G (V' i)} {r : ℝ} (e : ∀ i, (Y i).type = r • (X i).type) {S U} (m : Made S U) (pos : r ≠ 0 := by positivity) :
    share (along 𝒰 Y) U = share (along 𝒰 X) U := let ⟨p, h⟩ := Ops.exists_system m
  tendsto_nhds_unique ((tendsto_share (along 𝒰 Y) U).comp tendsto_map) <| ((tendsto_share (along 𝒰 X) U).comp tendsto_map).congr fun i =>
    .symm ((congrArg₂ (· / ·) (by simpa [h] using! congrFun (e i) p) (by simpa using! congrFun (e i) (.image 1))).trans (mul_div_mul_left _ _ pos))

theorem share_like {X : ∀ i, Ops G (V i)} {Y : ∀ i, Ops G (V' i)} {r} (e : ∀ i, (Y i).Like r (X i)) {S U} (m : Made S U) (pos : r ≠ 0 := by positivity) :
    share (along 𝒰 Y) U = share (along 𝒰 X) U := share_type (e · |>.type) m pos

theorem IsFree.like {X : ∀ i, Ops (Gen K J ℕ I) (V i)} {Y : ∀ i, Ops _ (V' i)} {r} (h : IsFree (along 𝒰 X) T) (e : ∀ i, (Y i).Like r (X i)) (pos : 0 < r) :
    IsFree (along 𝒰 Y) T := fun _ _ _ y m k b => by
  have n := made_side (mem_polys y) b
  rw [share_like e m, share_like e n, share_like e ((made_mono m (subset_univ _)).inf n), h m k]

theorem Dominates.congr {𝒱 𝒲 : Ultrafilter (Tuple (Gen K J ℕ I))} {x x' : A → I} (h : Dominates (meanRank 𝒲) o (gens {a | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ T)) l x x')
    (mem : ∀ a, x a ∈ T ∧ x' a ∈ T) (e : ∀ y ∈ polys (gens univ False {z | z.2 ∈ T}), rank 𝒱 y = rank 𝒲 y) :
    Dominates (meanRank 𝒱) o (gens {a | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ T)) l x x' := fun u d p q => by
  have same (k) : meanRank 𝒱 (Orders.terms o u d l x x' k) = meanRank 𝒲 (Orders.terms o u d l x x' k) := congrArg Orders.mean <| funext fun _ => e _ <|
    map_mem (terms_mem (S' := gens univ False {z | z.2 ∈ T}) p q (by rintro (c | j | x) m; exacts [trivial, m, m.2]) mem k) (by rintro (c | j | x) m; exacts [trivial, m, m])
  have := sum_terms (o := o) (x := x) (x' := x') (meanRank 𝒱) 1 u d l
  simp only [same, sum_terms] at this
  linarith [h p q]

variable {X : ∀ i, Ops (Gen K J ℕ I) (V i)} {Q : ∀ i, Ops (Gen K J ℕ I) (V' i)}

theorem share_spaced_congr {𝒱 𝒲 : Ultrafilter (Tuple (Gen K J ℕ I))} (h : ∀ ⦃U⦄, Made univ U → share 𝒱 U = share 𝒲 U) {S U} (m : Made S U) :
    share (spaced 𝒱) U = share (spaced 𝒲) U := tendsto_nhds_unique ((tendsto_rise 𝒱 U).congr fun _ => h (m.named (mapsTo_univ ..))) (tendsto_rise 𝒲 U)

variable (𝒰 X Q) in
structure Covers (𝒲 : Ultrafilter (Tuple (Gen K J ℕ I))) : Prop where
  source (i) : IsWord (X i).act
  word : ∀ᶠ Y : Tuple (Gen K J ℕ I) in 𝒲, IsWord Y.X.act ∧ 0 < Y.X.len
  same ⦃U⦄ : Made univ U → share (along 𝒰 Q) U = share 𝒲 U
  len : ∃ r > 0, Tendsto (fun i => (Q i).space.len / (X i).space.len) 𝒰 (𝓝 r)
  onto : ∀ ε > 0, ∃ D > (0 : ℝ), ∀ᶠ i in 𝒰, Onto .univ (ε * (Q i).space.len) (D • (X i).type) (Q i).type

theorem Covers.share_mem {𝒲} (h : Covers 𝒰 X Q 𝒲) (free : IsFree (along 𝒰 X) T) {S m W y} (made : Made (on S True (Iio m)) W) (mem : y ∈ polys (on Sᶜ False (Ici m) ∩ letters T))
    {ε : ℝ} (pos : 0 < ε) : rank (spaced (along 𝒰 X)) y * share (spaced 𝒲) W ∈ Icc (share (spaced 𝒲) (W ⊓ (·.X.im y)) - ε) (share (spaced 𝒲) (W.map y) + ε) := by
  obtain ⟨⟨r, r0, len⟩, D, D0, onto⟩ := And.intro h.len (h.onto ε pos)
  choose _ Y s using fun i => (X i).exists_scale D0.le
  choose U X' Q' π x q hom ker using fun i => (Y i).exists_hom (Q i) (η := ⨆ p, ((Y i).type p - (Q i).type p)) fun p => sub_le_iff_le_add'.1 <|
    le_ciSup (f := fun p => (Y i).type p - (Q i).type p) ⟨_, forall_mem_range.2 fun _ => (sub_le_self _ (Mod.dim_nonneg ..)).trans (Mod.dim_le ..)⟩ p
  let 𝒱 := spread.bind fun p => 𝒰.map (p, ·)
  have snd : Tendsto Prod.snd 𝒱.toFilter 𝒰 := fun s m => show ∀ᶠ _ in spread.toFilter, s ∈ 𝒰 from .of_forall fun _ => m
  have e (Y : ∀ i, Ops (Gen K J ℕ I) (U i)) : 𝒱.map (fun z => ((Y z.2).comap (moved 1 (rise z.1))).tuple) = spaced (along 𝒰 Y) := by
    simp only [along, ← Ops.tuple_comap]; rfl
  have sx {U} := share_spaced_congr (𝒱 := along 𝒰 X') (𝒲 := along 𝒰 X) (S := univ) (U := U) fun _ m => (share_like x m).trans (share_like s m)
  have sq {U} := share_spaced_congr (𝒱 := along 𝒰 Q') (𝒲 := 𝒲) (S := univ) (U := U) fun _ m => (share_like q m).trans (h.same m)
  have key := IsFree.share_cover (T := T) (𝒰 := 𝒱) (X := fun z => (X' z.2).comap (moved 1 (rise z.1))) (Q := fun z => (Q' z.2).comap (moved 1 (rise z.1))) (π := (π ·.2)) (ε := ε)
    ((congrArg (IsFree · T) (e X')).mpr ((free.like s D0).like x one_pos).spaced) (fun z _ _ => hom z.2 _ trivial) (div_pos r0 D0)
    (by simpa only [(x _).len, (q _).len, (s _).len, one_mul, div_div, mul_comm D] using! (len.div_const D).comp snd)
    ((snd.eventually onto).mono fun ⟨_, i⟩ k => by
      have : Nonempty (System (Gen K J ℕ I)) := ⟨.image 0⟩
      dsimp only at k ⊢; rw [← (s i).type] at k
      have := (ker i).trans (ciSup_le (c := (Y i).space.len - (Q i).space.len + ε * (Q i).space.len) fun p => by linarith [p.subst_univ ▸ k p, (Y i).type_one, (Q i).type_one])
      rw [codim_eq, (x i).len, (q i).len]; linarith)
    (by rintro _ (rfl | rfl) _ m g _ k <;> simp only [e, sx m, sq m, sx (m.named (mapsTo_univ ..)), sq (m.named (mapsTo_univ ..))]
        exacts [m.share_spaced (univ_mem' (f := 𝒰) h.source) g k, m.share_spaced (h.word.mono fun _ => And.left) g k]) made mem
  have a := made_mono made (subset_univ _); have b : Made univ (·.X.im y) := made_side (mem_polys y) true
  simpa only [e, rank, sx b, sq a, sq (a.inf b), sq (a.map (mem_polys y))] using key

theorem Covers.ordered {𝒲} (h : Covers 𝒰 X Q 𝒲) (free : IsFree (along 𝒰 X) T) :
    IsOrderedIn (spaced 𝒲) T ∧ ∀ y ∈ polys (gens univ False {z | z.2 ∈ T}), rank (spaced 𝒲) y = rank (spaced (along 𝒰 X)) y := by
  have key {S m W y} (made : Made (on S True (Iio m)) W) (mem : y ∈ polys (on Sᶜ False (Ici m) ∩ letters T)) :=
    And.intro (le_of_forall_sub_le fun _ p => (h.share_mem free made mem p).1) (le_of_forall_pos_le_add fun _ p => (h.share_mem free made mem p).2)
  have word : ∀ᶠ Y : Tuple _ in (spaced 𝒲).toFilter, IsWord Y.X.act ∧ 0 < Y.X.len := mem_bind'.2 (univ_mem' fun p => h.word.mono fun _ k => ⟨k.1.moved (rise_mono p).injective, k.2⟩)
  refine ⟨⟨word, fun {_ _ _ y} m a b => (key m ?_).elim le_trans⟩, fun y m => ?_⟩
  · rw [← keep_eq b]
    refine polys_le (P := (polys _).comap (keep _)) (fun g m => ?_) a
    by_cases k : g ∈ letters T
    exacts [by simpa [keep, k] using! of_mem (S := _ ∩ _) ⟨m, k⟩, by simp [keep, k]]
  have := key (S := ∅) (m := 0) .top (polys_mono (by rintro (a | _ | z) <;> simp [Nominal.lies]) m)
  rw [share_all (word.mono fun _ => And.right), mul_one, top_inf_eq, show Formula.map ⊤ y = (·.X.im y) from funext fun _ => Submodule.map_top _] at this
  exact this.elim le_antisymm

theorem Covers.dominates [RamanujanBound.IsHard (lin K)] {X : ∀ i, Ops (Gen K J ℕ (Fin 3 × A)) (V i)} {Q : ∀ i, Ops _ (V' i)} {𝒲} (h : Covers 𝒰 X Q 𝒲)
    (free : IsFree (along 𝒰 X) {z | z.1 ∈ ({1, 2} : Set _)}) (null : ∀ l, Dominates (rank (along 𝒰 X)) o (others K J l {1, 2}) l (1, ·) (2, ·))
    (onto : ∀ l, Dominates (rank 𝒲) o (others K J l {0, 1}) l (2, ·) (0, ·)) (idem : ∀ l b, letI e := of (.inr (.inr (l, b, o))); rank 𝒲 (e * e - e) = 0) :
    Dominates (meanRank 𝒲) o (gens {a | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ {z | z.1 ∈ ({0, 1} : Set _)})) l (1, ·) (0, ·) := fun u d p q => by
  obtain ⟨ordered, same⟩ := h.ordered free
  obtain ⟨_, _, _, _, _, ρ, m, e⟩ := ordered.exists_mixed
  replace null := dominates_meanRank (l := l) (T := {z : Fin 3 × A | z.1 ∈ ({1, 2} : Set _)}) null
  rw [← meanRank_spaced (along 𝒰 X)] at null
  replace null := null.congr (by simp) same
  rw [meanRank_spaced] at e null
  have i (b) := idem_of_rank (f := of (.inr (.inr (l, b, o)))) (fun p => by simpa using idem _ b) e
  refine (dominates_meanRank (l := l) (T := {z : Fin 3 × A | z.1 ∈ ({0, 1} : Set _)}) onto p q).trans ?_
  rw [← funext e] at null ⊢
  exact (m.dominates (by simp) (by simp [i]) null).mono gens_subset p q

end FormsAsCovers.Summit.Far.Orders
