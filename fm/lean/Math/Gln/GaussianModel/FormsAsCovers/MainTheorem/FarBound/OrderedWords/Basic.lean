import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.Shuffle
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Flat GaussianFoundations.Laurent Filter Topology Set
open FreeRing (of)
open GaussianFoundations (Site)

section Polys

variable {G G' : Type} {Ω : Type*} [Ring Ω] {S T : Set G} {x y : FreeRing G}

theorem of_mem' (a : G) (m : a ∈ S := by trivial) : of a ∈ polys S := Subring.subset_closure (mem_image_of_mem _ m)

theorem of_mem {a : G} (m : a ∈ S) : of a ∈ polys S := Subring.subset_closure (mem_image_of_mem _ m)

theorem polys_le {P : Subring (FreeRing G)} (h : ∀ a ∈ S, of a ∈ P) : polys S ≤ P := Subring.closure_le.2 (image_subset_iff.2 h)

theorem polys_mono (l : S ⊆ T) : polys S ≤ polys T := polys_le fun _ m => of_mem (l m)

theorem map_mem {f : G → G'} {T} (m : x ∈ polys S) (h : MapsTo f S T) : FreeRing.map f x ∈ polys T :=
  polys_le (P := (polys T).comap (FreeRing.map f)) (fun _ m => by simpa using of_mem (h m)) m

theorem hom_congr {f g : FreeRing G →+* Ω} (m : x ∈ polys S) (h : ∀ a ∈ S, f (of a) = g (of a)) : f x = g x := polys_le (P := f.eqLocus g) h m

theorem exists_finset (m : x ∈ polys S) : ∃ s : Finset G, ↑s ⊆ S ∧ x ∈ polys (s : Set G) := by
  classical
  induction m using Subring.closure_induction with
  | mem _ m => obtain ⟨a, m, rfl⟩ := m; exact ⟨{a}, by simpa, of_mem (by simp)⟩
  | zero | one => exact ⟨∅, by simp⟩
  | neg _ _ h => simpa using h
  | add _ _ _ _ p q | mul _ _ _ _ p q =>
    obtain ⟨s, a, p⟩ := p; obtain ⟨t, b, q⟩ := q
    replace p := polys_mono (subset_union_left (t := t)) p; replace q := polys_mono (subset_union_right (s := s)) q
    exact ⟨s ∪ t, by simp [a, b, add_mem p q, mul_mem p q]⟩

theorem mem_polys (x : FreeRing G) : x ∈ polys univ := x.induction_on (by simp) (fun _ => of_mem trivial) (fun _ _ => add_mem) fun _ _ => mul_mem

theorem commute_polys (ρ : FreeRing G →+* Ω) {w : Ω} (m : x ∈ polys S) (h : ∀ a ∈ S, Commute w (ρ (of a))) : Commute w (ρ x) :=
  polys_le (P := (Subring.centralizer {w}).comap ρ) (by rintro a m _ rfl; exact h a m) m w rfl

end Polys

section Copies

variable {K J L L' L'' I : Type} [OpField K] {Ω : Type*} [Ring Ω] {S : Set Site} {F : Set L} {w : Prop} {x y : FreeRing (Gen K J L I)}

abbrev on (S : Set Site) (w : Prop) (F : Set L) : Set (Gen K J L I) := gens {a | Lies S a} w {x | x.1 ∈ F}

omit [OpField K] in
@[simp] theorem mem_gens {S : Set K} {T : Set (L × I)} : (∀ a, .inl a ∈ gens (J := J) S w T ↔ a ∈ S) ∧ (∀ j : J, .inr (.inl j) ∈ gens S w T ↔ w) ∧
    ∀ x, .inr (.inr x) ∈ gens (J := J) S w T ↔ x ∈ T := by simp [gens]

abbrev rename (g : GaussianFoundations.Laurent.Sym) (p : L → L') : FreeRing (Gen K J L I) →+* FreeRing (Gen K J L' I) := FreeRing.map (Sum.map (g • ·) (Sum.map id (Prod.map p id)))

theorem rename_rename (g h) (p : L → L') (q : L' → L'') : rename h q (rename g p x) = rename (h * g) (q ∘ p) x :=
  hom_congr (f := (rename h q).comp (rename g p)) (mem_polys x) (by simp [mul_smul])

theorem rename_congr {g h} {p q : L → L'} (m : x ∈ polys (on S w F)) (a : ∀ s ∈ S, g s = h s) (b : EqOn p q F) : rename g p x = rename h q x :=
  hom_congr m (by rintro (c | j | ⟨l, i⟩) m; exacts [by simp [Lies.congr m a], by simp, by simp [b m]])

theorem rename_mem {g : GaussianFoundations.Laurent.Sym} {p : L → L'} {T F'} (m : x ∈ polys (on S w F)) (a : MapsTo g S T) (b : MapsTo p F F') : rename g p x ∈ polys (on T w F') :=
  map_mem m (by rintro (c | j | x) m; exacts [(Lies.image m g).mono a.image_subset, m, b m])

theorem exists_small (m : x ∈ polys (on S w F)) : ∃ T ⊆ S, T.Countable ∧ ∃ E : Finset L, ↑E ⊆ F ∧ x ∈ polys (on T w (E : Set L)) := by
  classical
  obtain ⟨s, sub, m⟩ := exists_finset m
  have (a : s) : ∃ T ⊆ S, T.Countable ∧ ∃ E : Finset L, ↑E ⊆ F ∧ a.1 ∈ on T w (E : Set L) := by
    obtain ⟨c | j | x, m⟩ := a
    · obtain ⟨T, l, c, o⟩ := Lies.exists_countable (sub m); exact ⟨T, l, c, ∅, by simp, o⟩
    exacts [⟨∅, by simp, by simp, ∅, by simp, sub m⟩, ⟨∅, by simp, by simp, {x.1}, by simpa using sub m⟩]
  choose T l c E k o using this
  refine ⟨_, iUnion_subset l, countable_iUnion c, Finset.univ.biUnion E, by simp [k], polys_mono (fun a m => ?_) m⟩
  have := o ⟨a, m⟩
  obtain c | j | x := a
  exacts [Lies.mono this (subset_iUnion T _), this, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, this⟩]

theorem exists_on (x : FreeRing (Gen K J L I)) : ∃ T : Set Site, T.Countable ∧ ∃ E : Finset L, x ∈ polys (on T True (E : Set L)) := by
  simpa using exists_small (S := univ) (w := True) (F := univ) (polys_mono (by simp [subset_def, Nominal.lies]) (mem_polys x))

variable {ρ : FreeRing (Gen K J L I) →+* Ω} (h : IsWord ρ)
include h

theorem IsWord.commute (a : x ∈ polys (on S w F)) (b : y ∈ polys (on Sᶜ False Fᶜ)) : Commute (ρ x) (ρ y) := by
  obtain ⟨c, e⟩ := h.hom
  refine commute_polys ρ b fun v n => .symm <| commute_polys ρ a fun u m => ?_
  obtain v | v | v := v <;> obtain u | u | u := u <;> try exact n.elim
  exacts [by rw [e, e]; exact (Apart.commute ⟨S, m, n⟩).symm.map c, h.const .., h.const .., (h.const ..).symm, (h.wild ..).symm, h.copies (ne_of_mem_of_not_mem (s := F) m n).symm]

theorem IsWord.exists_conj (g) (x y : FreeRing (Gen K J L I)) : ∃ θ, IsUnit θ ∧ SemiconjBy θ (ρ x) (ρ (rename g id x)) ∧ SemiconjBy θ (ρ y) (ρ (rename g id y)) := by
  classical
  obtain ⟨c, e⟩ := h.hom
  obtain ⟨s, -, a⟩ := exists_finset (mem_polys x); obtain ⟨t, -, b⟩ := exists_finset (mem_polys y)
  obtain ⟨f, all⟩ := countable_iff_exists_subset_range.1 (s ∪ t).toLeft.countable_toSet
  obtain ⟨θ, u, -, swap⟩ := OpField.swaps g ∅ f countable_empty (by simp)
  suffices ∀ z ∈ polys (↑(s ∪ t) : Set (Gen K J L I)), SemiconjBy (c θ) (ρ z) (ρ (rename g id z)) from
    ⟨c θ, u.map c, this _ (polys_mono (by simp) a), this _ (polys_mono (by simp) b)⟩
  refine fun z => Subring.closure_induction ?_ (by simp) (by simp) (fun _ _ _ _ p q => by simpa using p.add_right q) (by simp) fun _ _ _ _ p q => by simpa using p.mul_right q
  rintro _ ⟨z | z, m, rfl⟩
  · obtain ⟨n, rfl⟩ := all (Finset.mem_toLeft.2 m)
    simpa [e] using SemiconjBy.map (swap n) c
  · simpa [e] using! h.const θ z

end Copies

section Defect

open Submodule

variable {Λ : Type} [Ring Λ] {V : Values} (X : Mod Λ V) {x y x' y' : Λ}

def side (b : Bool) (x : Λ) : Submodule V.R X.M := cond b (X.im x) (X.act x).ker

def defect (b : Bool) (x y : Λ) : ℝ := X.dim (side X b x ⊓ side X true y) + X.dim (side X b x ⊓ side X false y) - X.dim (side X b x)

variable {X}

theorem map_side {θ : Module.End V.R X.M} (h : SemiconjBy θ (X.act x) (X.act x')) (b) : (side X b x).map θ ≤ side X b x' := by
  have e (v) : θ (X.act x v) = X.act x' (θ v) := congr($h v)
  cases b <;> simp +contextual [side, SetLike.le_def, ← e]
  exact fun v => ⟨_, (e v).symm⟩

theorem defect_nonneg (c : Commute (X.act x) (X.act y)) (b) : 0 ≤ defect X b x y := by
  have : _ ≤ X.dim (side X b x ⊓ side X true y) := X.dim_mono (le_inf (map_side c.symm b) LinearMap.map_le_range)
  rw [Mod.dim_map] at this
  exact sub_nonneg.2 (sub_le_iff_le_add.1 this)

theorem defect_conj {θ : Module.End V.R X.M} (u : IsUnit θ) (p : SemiconjBy θ (X.act x) (X.act x')) (q : SemiconjBy θ (X.act y) (X.act y')) (b) :
    defect X b x' y' = defect X b x y := by
  have i := ((Module.End.isUnit_iff θ).1 u).1
  obtain ⟨θ, rfl⟩ := u
  have e {x x'} (p : SemiconjBy θ.1 (X.act x) (X.act x')) (b) : side X b x' = (side X b x).map θ.1 :=
    le_antisymm (fun v m => ⟨_, map_side p.units_inv_symm_left b (mem_map_of_mem m), congr($θ.mul_inv v)⟩) (map_side p b)
  simp [defect, e p, e q, ← Submodule.map_inf _ i, Mod.dim_map, LinearMap.ker_eq_bot.2 i]

variable {E : Bool → Bool → Λ} (u : Hall.IsUnits fun i j => X.act (E i j)) (p : ∀ i j, Commute (X.act (E i j)) (X.act x)) (q : ∀ i j, Commute (X.act (E i j)) (X.act y))
include u

theorem dim_corner {U : Submodule V.R X.M} (h : ∀ i j, U.map (X.act (E i j)) ≤ U) : X.dim U = 2 * X.dim (U.map (X.act (E true true))) := by
  have mul (i j k l v) : X.act (E i j) (X.act (E k l) v) = if j = k then X.act (E i l) v else 0 := by rw [← Module.End.mul_apply, u.mul]; split <;> rfl
  have a (i j) : U.map (X.act (E i i)) ≤ (U.map (X.act (E j j))).map (X.act (E i j)) := by
    rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨_, h j i (mem_map_of_mem m), rfl⟩, by simp [mul]⟩
  replace a (i j) := (X.dim_mono (a i j)).trans ((Mod.dim_map ..).trans_le (sub_le_self _ (X.dim_nonneg _)))
  have : U ⊓ (X.act (E true true)).ker = U.map (X.act (E false false)) :=
    le_antisymm (fun v m => ⟨v, m.1, by simpa [LinearMap.mem_ker.1 m.2] using congr($u.sum v)⟩) (le_inf (h ..) (by rintro _ ⟨v, -, rfl⟩; simp [mul]))
  linarith [a true false, a false true, this ▸ Mod.dim_map (X.act (E true true)) U]

include p q

theorem defect_eq (b) : defect X b x y =
    X.dim (X.im x) + X.dim (X.im y) - X.dim (X.im (cond b (y * x) (x * y))) - 2 * X.dim (X.im (E true true * y + E b (!b) * x)) := by
  have mul (i j k l v) : X.act (E i j) (X.act (E k l) v) = if j = k then X.act (E i l) v else 0 := by rw [← Module.End.mul_apply, u.mul]; split <;> rfl
  have cx (i j v) : X.act x (X.act (E i j) v) = X.act (E i j) (X.act x v) := congr($(p i j) v).symm
  have cy (i j v) : X.act y (X.act (E i j) v) = X.act (E i j) (X.act y v) := congr($(q i j) v).symm
  cases b
  · have st (i j) := (Submodule.map_inf_le _).trans (inf_le_inf (map_side (p i j) false) (map_side (q i j) false))
    have e : (X.act (E true true * y + E false true * x)).ker = (side X false x ⊓ side X false y).comap (X.act (E true true)) := by
      ext v
      simp only [side, Bool.cond_false, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker, cx, cy]
      exact ⟨fun h => ⟨by simpa [mul] using congr(X.act (E true false) $h), by simpa [mul] using congr(X.act (E true true) $h)⟩,
        fun h => by simpa [mul, h.2] using congr(X.act (E false true) $(h.1))⟩
    have k := Mod.dim_map (X.act (E true true)) ((side X false x ⊓ side X false y).comap (X.act (E true true)))
    rw [inf_of_le_right (LinearMap.ker_le_comap _), show Submodule.map _ _ = (side X false x ⊓ side X false y).map (X.act (E true true)) from
      le_antisymm (by rintro _ ⟨v, m, rfl⟩; exact ⟨_, m, by simp [mul]⟩) (Submodule.map_mono (Submodule.map_le_iff_le_comap.1 (st ..))), ← e] at k
    have a := dim_corner u st
    have t := dim_corner u (U := ⊤) fun _ _ => le_top
    simp only [defect, side, Bool.cond_false, Bool.cond_true, Bool.not_false, ← X.corank_eq_ker, Mod.corank, Submodule.map_top, X.dim_top] at k a t ⊢
    rw [X.im_mul, Mod.dim_map, inf_comm _ (X.im y)]; linarith
  · have a := dim_corner u (U := X.im x ⊔ X.im y) fun i j => (Submodule.map_sup ..).trans_le (sup_le_sup (map_side (p i j) true) (map_side (q i j) true))
    have e : X.im (E true true * y + E true false * x) = (X.im x ⊔ X.im y).map (X.act (E true true)) := by
      refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.2 (sup_le ?_ ?_)) <;> rintro _ ⟨v, rfl⟩
      exacts [⟨_, add_mem_sup ⟨X.act (E true false) v, rfl⟩ ⟨v, rfl⟩, by simp [mul, cx, add_comm]⟩, ⟨X.act (E false true) v, by simp [mul, cx, cy]⟩,
        ⟨X.act (E true true) v, by simp [mul, cx, cy]⟩]
    rw [← e, X.dim_sup] at a
    simp only [defect, side, Bool.cond_false, Bool.cond_true, Bool.not_true, X.im_mul, Mod.dim_map]; linarith

end Defect

end FormsAsCovers.Summit.Far.Orders
