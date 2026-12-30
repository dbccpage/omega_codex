import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.DefiningRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.Main

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Flat GaussianFoundations.Laurent Filter Topology
open FreeRing (of)

section

variable {G μ : Type} [Fintype μ] [DecidableEq μ] {X : Tuple G}

theorem dim_unit {e : μ → μ → Module.End X.V.R X.X.M} (u : Hall.IsUnits e) {U : Submodule X.V.R X.X.M} (h : ∀ i j, U.map (e i j) ≤ U) (k) :
    X.X.dim U = Fintype.card μ * X.X.dim (U.map (e k k)) := by
  have mul (i j k l v) : e i j (e k l v) = if j = k then e i l v else 0 := by rw [← Module.End.mul_apply, u.mul]; split <;> rfl
  have a (i j) : U.map (e i i) ≤ (U.map (e j j)).map (e i j) := by rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨_, h j i ⟨v, m, rfl⟩, rfl⟩, by simp [mul]⟩
  replace a (i j) := (X.X.dim_mono (a i j)).trans ((Mod.dim_map ..).trans_le (sub_le_self _ (X.X.dim_nonneg _)))
  suffices ∀ s : Finset μ, X.X.dim (U.map (∑ i ∈ s, e i i)) = s.card * X.X.dim (U.map (e k k)) by simpa [u.sum, Module.End.one_eq_id] using this .univ
  refine Finset.induction (by simp) fun i s new ih => ?_
  have := Mod.dim_map (e i i) (U.map (∑ j ∈ insert i s, e j j))
  rw [← Submodule.map_comp, show e i i ∘ₗ _ = e i i by ext; simp [mul], show _ ⊓ _ = U.map (∑ i ∈ s, e i i) from le_antisymm ?_ ?_, ih] at this
  · rw [s.card_insert_of_notMem new]; push_cast; linarith [a i k, a k i]
  · rintro _ ⟨⟨v, m, rfl⟩, z⟩; exact ⟨v, m, by simpa [new, mul] using z⟩
  · rintro _ ⟨v, m, rfl⟩; exact ⟨⟨∑ j ∈ s, e j j v, sum_mem fun j _ => h j j ⟨v, m, rfl⟩, by simp +contextual [mul]⟩, by simp [mul, new]⟩

open Classical in
theorem Link.dim_eq (R : Link G) {E : Option (R.ι ⊕ R.κ) → Option (R.ι ⊕ R.κ) → FreeRing G} (u : Hall.IsUnits fun i j => X.X.act (E i j)) {S} (uses : R.Uses S) {o}
    (mem : o ∈ polys S) (comm : ∀ x ∈ polys S, ∀ i j, Commute (X.X.act x) (X.X.act (E i j))) :
    letI c := ∑ i, (E none (some (.inl i)) * R.q i + ∑ k, E (some (.inr k)) (some (.inl i)) * R.c k i)
    X.X.dim (X.X.im o ⊔ R.push ⊤ X) - X.X.dim (R.push ⊤ X) = Fintype.card (Option (R.ι ⊕ R.κ)) * (X.X.dim (X.X.im (E none none * o + c)) - X.X.dim (X.X.im c)) ∧
      X.X.act ((E none none * o + c) * (1 - E none none * o)) = X.X.act (c - (o * o - o) * E none none) := by
  have mul (i j k l v) : X.X.act (E i j) (X.X.act (E k l) v) = if j = k then X.X.act (E i l) v else 0 := by rw [← Module.End.mul_apply, u.mul]; split <;> rfl
  have cm {x} (m : x ∈ polys S) (i) (j) (v) : X.X.act x (X.X.act (E i j) v) = X.X.act (E i j) (X.X.act x v) := congr($(comm x m i j) v)
  have cq (i) := cm (uses i).2.1; have cc (k) (i) := cm ((uses i).2.2 k)
  generalize hc : ∑ i, (E none (some (.inl i)) * R.q i + ∑ k, E (some (.inr k)) (some (.inl i)) * R.c k i) = c
  have z (v) : X.X.act c (X.X.act (E none none) v) = 0 := by simp [← hc, cq, cc, mul]
  refine ⟨?_, by ext v; simp [z, cm mem, mul]; abel⟩
  have so (i) (j) : (X.X.im o).map (X.X.act (E i j)) ≤ X.X.im o := map_side (comm o mem i j).symm true
  have a := dim_unit u so none
  have b := dim_unit u (U := X.X.im o ⊓ R.push ⊤ X) (fun i j => (Submodule.map_inf_le _).trans (inf_le_inf (so i j) (by
    rintro _ ⟨_, m, rfl⟩
    obtain ⟨_, -, x, e, -, rfl⟩ := mem_push.1 m
    exact mem_push.2 ⟨_, trivial, X.X.act (E i j) ∘ x, fun k => by simpa [Tuple.row_apply, cc] using congr(X.X.act (E i j) $(e k)), rfl, by simp [Tuple.row_apply, cq]⟩))) none
  have sup : X.X.im (E none none * o + c) = (X.X.im o).map (X.X.act (E none none)) ⊔ X.X.im c := by
    rw [← Mod.im_mul]
    refine le_antisymm (by rw [Mod.im, map_add]; exact LinearMap.range_add_le ..) (sup_le ?_ ?_) <;> rintro _ ⟨v, rfl⟩
    exacts [⟨X.X.act (E none none) v, by simp [z, cm mem, mul]⟩, ⟨v - X.X.act (E none none) v, by simp [z, cm mem, mul]⟩]
  have inf : (X.X.im o).map (X.X.act (E none none)) ⊓ X.X.im c = (X.X.im o ⊓ R.push ⊤ X).map (X.X.act (E none none)) := by
    refine le_antisymm ?_ (le_inf (Submodule.map_mono inf_le_left) ?_)
    · rintro _ ⟨⟨v, m, rfl⟩, w, e⟩
      exact ⟨_, ⟨so none none ⟨v, m, rfl⟩, mem_push.2 ⟨_, trivial, fun i => X.X.act (E none (some (.inl i))) w,
        fun k => by simpa [Tuple.row_apply, ← hc, cc, mul] using congr(X.X.act (E none (some (.inr k))) $e), rfl,
        by simpa [Tuple.row_apply, ← hc, cq, mul] using congr(X.X.act (E none none) $e)⟩⟩, by simp [mul]⟩
    · rintro _ ⟨_, m, rfl⟩
      obtain ⟨_, -, x, e, -, rfl⟩ := mem_push.1 m.2
      refine ⟨∑ i, X.X.act (E (some (.inl i)) none) (x i), .trans (b := X.X.act (E none none) (X.row R.q x) + ∑ k, X.X.act (E (some (.inr k)) none) (X.row (R.c k) x)) ?_ (by simp [e])⟩
      have (i) (v) : X.X.act c (X.X.act (E (some (.inl i)) none) v) = X.X.act (E none none * R.q i + ∑ k, E (some (.inr k)) none * R.c k i) v := by
        simp [← hc, cq, cc, mul, Finset.sum_add_distrib]
      simpa [this, Tuple.row_apply, Finset.sum_add_distrib] using Finset.sum_comm
  rw [sup, Mod.dim_sup, Mod.dim_sup, inf]; linarith

abbrev Tuple.comap {H : Type} (f : H → G) (X : Tuple G) : Tuple H := ⟨X.V, X.X.M, X.X.finite, X.X.act.comp (FreeRing.map f)⟩

theorem rank_comap {H : Type} (f : H → G) (𝒰 : Ultrafilter (Tuple G)) (x) : rank (𝒰.map (.comap f)) x = rank 𝒰 (FreeRing.map f x) := rfl

end

variable {K J A G E : Type} [OpField K] [RamanujanBound.IsHard (lin K)] {o : A}

def view (𝒰 : Ultrafilter (Tuple G)) (own : Gen K J ℕ (Fin 3 × A) → G) (shared : ℕ → Fin 3 → E → G) (b : Fin 3) (l : ℕ) : Ultrafilter (Tuple ((A ⊕ K ⊕ J) ⊕ E)) :=
  𝒰.map (.comap (Sum.elim (own ∘ Sum.elim (fun a => .inr (.inr (l, b, a))) (Sum.map id .inl)) (shared l b)))

set_option maxHeartbeats 800000 in
theorem eventually_excess_le {T} {V : Formula ((A ⊕ K ⊕ J) ⊕ E)} (m : Made T V) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (.Ioi 0), ∀ {G : Type} {𝒰 : Ultrafilter (Tuple G)} {𝒱 o} {own : Gen K J ℕ (Fin 3 × A) → G} {shared : ℕ → Fin 3 → E → G}, Compares (𝒰.map (.comap own)) 𝒱 o →
      (∀ s, .inr s ∈ T → DefinesAt (view 𝒰 own shared 1) (view 𝒰 own shared 0) (.range .inl) (of (.inr s)) δ) →
        ∃ l, excess (view 𝒰 own shared 0 l) (·.X.im (of (.inl (.inl o)))) V ≤ excess (view 𝒰 own shared 1 l) (·.X.im (of (.inl (.inl o)))) V + ε := by
  classical
  filter_upwards [nhdsWithin_le_nhds (m.eventually_solved (L := ℕ) (S := .range .inl) (ε := ε / 3) (by positivity)), self_mem_nhdsWithin] with δ solved δ0 G 𝒰 𝒱 o own shared h defined
  obtain ⟨_, ⟨R, uses, rfl⟩, near⟩ := @solved (view 𝒰 own shared 1) (view 𝒰 own shared 0) <| by
    rintro (a | s) m; exacts [Defines.of_mem (of_mem (Set.mem_range_self a)) δ δ0, defined s m]
  obtain ⟨s, uses, mo⟩ : ∃ s : Finset (A ⊕ K ⊕ J), R.Uses (.inl '' s) ∧ of (Sum.inl (Sum.inl o)) ∈ polys (Sum.inl '' ↑s : Set ((A ⊕ K ⊕ J) ⊕ E)) := by
    have key {x} (m : x ∈ polys (.range .inl)) : ∀ᶠ s : Finset (A ⊕ K ⊕ J) in atTop, x ∈ polys (Sum.inl '' ↑s : Set ((A ⊕ K ⊕ J) ⊕ E)) := by
      obtain ⟨t, l, m⟩ := exists_finset m
      exact (eventually_ge_atTop t.toLeft).mono fun s k => polys_mono (fun _ n => by obtain ⟨a, rfl⟩ := l n; exact ⟨a, k (by simpa), rfl⟩) m
    exact ((eventually_all.2 fun i => (key (uses i).1).and ((key (uses i).2.1).and (eventually_all.2 fun k => key ((uses i).2.2 k)))).and (key (of_mem ⟨_, rfl⟩))).exists
  obtain ⟨Q, cQ, oQ⟩ := exists_lies fun a : s.toRight.toLeft => a.1
  obtain ⟨e, _, u, -, off, oe⟩ := Hall.exists_units (R := K) (ι := Option (R.ι ⊕ R.κ)) cQ
  let e' (i j) : FreeRing ((A ⊕ K ⊕ J) ⊕ E) := of (.inl (.inr (.inl (e i j))))
  obtain ⟨c, hc⟩ : ∃ c, ∑ i, (e' none (some (.inl i)) * R.q i + ∑ k, e' (some (.inr k)) (some (.inl i)) * R.c k i) = FreeRing.map .inl c := by
    have l : polys (Sum.inl '' ↑s) ≤ (FreeRing.map (@Sum.inl (A ⊕ K ⊕ J) E)).range := polys_le (by rintro _ ⟨a, -, rfl⟩; exact ⟨of a, by simp⟩)
    have m (i) (j) : e' i j ∈ (FreeRing.map (@Sum.inl (A ⊕ K ⊕ J) E)).range := ⟨of _, FreeRing.map_of ..⟩
    exact (sum_mem fun i _ => add_mem (mul_mem (m ..) (l (uses i).2.1)) (sum_mem fun k _ => mul_mem (m ..) (l ((uses i).2.2 k))) : _ ∈ RingHom.range _).imp fun _ => .symm
  let d : FreeRing (A ⊕ K ⊕ J) := of (.inr (.inl (e none none)))
  obtain ⟨l, le⟩ := h.exists_le (d * of (.inl o) + c) d (ε := ε / 3 / Fintype.card (Option (R.ι ⊕ R.κ))) (by positivity)
  have key (b) : excess (view 𝒰 own shared b l) (·.X.im (of (.inl (.inl o)))) (R.push ⊤) = Fintype.card (Option (R.ι ⊕ R.κ)) *
      piece (rank (𝒰.map (.comap own))) o (FreeRing.map (Sum.map id (Sum.map id .inl)) (d * of (.inl o) + c)) (FreeRing.map (Sum.map id (Sum.map id .inl)) d) l (b, ·) := by
    have same (x) : rank (𝒰.map (.comap own)) (subst l (b, ·) (FreeRing.map (Sum.map id (Sum.map id .inl)) x)) = rank (view 𝒰 own shared b l) (FreeRing.map .inl x) := by
      rw [view, rank_comap, rank_comap]; congr 1
      induction x with | of a => rcases a with a | a <;> simp [subst] | _ => simp_all only [map_add, map_mul, map_neg, map_one]
    have good : ∀ᶠ X : Tuple _ in (view 𝒰 own shared b l).toFilter, Hall.IsUnits (fun i j => X.X.act (e' i j)) ∧ ∀ x ∈ polys (.inl '' s), ∀ i j, Commute (X.X.act x) (X.X.act (e' i j)) := by
      refine eventually_map.2 ((eventually_map.1 h.left.word).mono fun X ⟨w, _⟩ => ⟨by simpa [e'] using w.units u, fun x m i j => .symm (commute_polys _ m ?_)⟩)
      rintro _ ⟨a | a | a, m, rfl⟩
      · simpa [e'] using w.const (e i j) (.inr (l, b, a))
      · simpa [e'] using (w.commute (S := Q) (w := True) (F := ∅) (of_mem' (.inl a) (oQ.apply ⟨a, by simpa⟩)) (of_mem' (.inl _) ((oe i j).mono off.subset_compl_left))).symm
      · simpa [e'] using w.const (e i j) (.inl a)
    replace good := good.mono fun X g => R.dim_eq g.1 uses mo g.2
    have idem := (same (of (.inl o) * of (.inl o) - of (.inl o))).symm.trans (.trans (by simp [subst]) (h.idem l b).1)
    have p := same ((d * of (.inl o) + c) * (1 - d * of (.inl o)))
    rw [piece, same]
    simp only [hc, map_mul (FreeRing.map _), map_add (FreeRing.map _), map_sub (FreeRing.map _), map_one, d, FreeRing.map_of, Sum.map_inl, id] at good idem p ⊢
    rw [p]
    generalize view 𝒰 own shared b l = 𝒲 at *
    have null {x y : FreeRing ((A ⊕ K ⊕ J) ⊕ E)} {z} (t) (zero : rank 𝒲 z = 0) (e : ∀ᶠ X : Tuple _ in 𝒲.toFilter, X.X.act x = X.X.act (y - z * t)) : rank 𝒲 x ≤ rank 𝒲 y := by
      have := share_le (U := (·.X.im x)) (V := (·.X.im y) ⊔ (·.X.im z)) (e.mono fun X e => by
        rintro _ ⟨v, rfl⟩; simpa [e] using Submodule.sub_mem_sup ((X.X.act y).mem_range_self v) ((X.X.act z).mem_range_self (X.X.act t v)))
      rw [share_sup] at this
      unfold rank at zero ⊢; linarith [(share_mem 𝒲 ((·.X.im y) ⊓ (·.X.im z))).1]
    rw [(null _ idem (good.mono fun _ => And.right)).antisymm (null (-e' none none) idem (good.mono fun X e => by rw [map_sub, e.2]; simp))]
    exact tendsto_nhds_unique_of_eventuallyEq ((tendsto_share 𝒲 _).sub (tendsto_share 𝒲 _)) (((tendsto_share 𝒲 _).sub (tendsto_share 𝒲 _)).const_mul _)
      (good.mono fun X e => by simpa only [← sub_div, ← mul_div_assoc] using! congrArg (· / X.X.len) e.1)
  replace le := mul_le_mul_of_nonneg_left le (Fintype.card (Option (R.ι ⊕ R.κ))).cast_nonneg
  rw [mul_add (_ : ℝ), ← key, ← key, mul_div_cancel₀ _ (by positivity)] at le
  exact ⟨l, by grw [excess_trans _ _ (R.push ⊤), le, excess_trans _ _ V (R.push ⊤)]; linarith [near l]⟩

theorem Compares.exists_excess_le {𝒰 : Ultrafilter (Tuple G)} {𝒱} {own : Gen K J ℕ (Fin 3 × A) → G} {shared : ℕ → Fin 3 → E → G} (h : Compares (𝒰.map (.comap own)) 𝒱 o)
    (defined : ∀ s, Defines (view 𝒰 own shared 1) (view 𝒰 own shared 0) (.range .inl) (of (.inr s))) {T V} (m : Made T V) {ε : ℝ} (pos : 0 < ε) :
    ∃ l, excess (view 𝒰 own shared 0 l) (·.X.im (of (.inl (.inl o)))) V ≤ excess (view 𝒰 own shared 1 l) (·.X.im (of (.inl (.inl o)))) V + ε :=
  let ⟨δ, k, p⟩ := ((eventually_excess_le m pos).and self_mem_nhdsWithin).exists; k h fun s _ => defined s δ p

end FormsAsCovers.Summit.Far.Orders
