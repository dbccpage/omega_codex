import Gln.GaussianModel.MaassForms.Curve.Ideals
import Gln.GaussianModel.MaassForms.RichFields.CauchyCriterion
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Basic

noncomputable section

namespace Grand.Reduce
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Maass Maass.Curve

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

section
variable {V V' : L.Div}

def ex (V : L.Div) (X Y : L.Sub ι) : ℝ := ddeg V * exc (red V X) (red V Y)

theorem ex_eq (p : 0 ≤ V) (X Y : L.Sub ι) : ex V X Y = lenAt V (.fst + .snd) (X.prod Y) - ddeg V * rk Y := by
  rw [← mul_rk_map_red p, Lax.map_prod, ← Lin.Sub.sup_eq_map, ex, exc, Spec.rk_eq]; ring

theorem ex_nonneg (p : 0 ≤ V) (X Y : L.Sub ι) : 0 ≤ ex V X Y := mul_nonneg ((Degrees.divisors L).degree_nonneg _ p) (exc_nonneg ..)

theorem ex_mono (p : 0 ≤ V) (l : V ≤ V') (X Y : L.Sub ι) : ex V X Y ≤ ex V' X Y := by
  have q : 0 ≤ V' - V := sub_nonneg.2 l
  have a := le_lenAt_add (.fst + .snd) (X.prod Y) p q
  have b := ex_nonneg q X Y
  rw [add_sub_cancel] at a; rw [ex_eq q, map_sub] at b; rw [ex_eq p, ex_eq (p.trans l)]; linarith

theorem ex_le_add (p : 0 ≤ V) (l : V ≤ V') (X Y : L.Sub ι) : ex V' X Y ≤ ex V X Y + (ddeg V' - ddeg V) * exc X Y := by
  have a := lenAt_sub_le (.fst + .snd) (X.prod Y) p l
  rw [← Lin.Sub.sup_eq_map] at a; rw [ex_eq p, ex_eq (p.trans l), exc]; linarith

theorem ex_add (h : V ⊓ V' = 0) (X Y : L.Sub ι) : ex (V + V') X Y = ex V X Y + ex V' X Y := by
  have p : 0 ≤ V := h ▸ inf_le_left; have q : 0 ≤ V' := h ▸ inf_le_right
  rw [ex_eq p, ex_eq q, ex_eq (add_nonneg p q), lenAt_add _ _ h, map_add]; ring

theorem le_ex (p : 0 ≤ V) {X Y : L.Sub ι} (x : Bdl X) (y : Bdl Y) : ddeg V * exc X Y ≤ ex V X Y + ht X + ht Y := by
  have b : Bdl (X.prod Y) := Class.prod _ x y
  have a := lenAt_liouville (.fst + .snd) V b
  have c := Degrees.ht_nonneg (Class.inf _ b (Class.comap _ (f := (.fst + .snd : Mat (ι ⊕ ι) ι)) (Class.bot _)))
  have d := Degrees.ht_nonneg (Class.sup _ x y)
  rw [← Lin.Sub.sup_eq_map, Degrees.ht_prod x y] at a; rw [ex_eq p, exc]; linarith

theorem ex_perm (p : 0 ≤ V) (g) (X Y : L.Sub ι) : ex V (perm g X) (perm g Y) = ex V X Y := by
  rw [ex_eq p, ex_eq p, ← Lax.map_prod, lenAt_perm, Emb.rk_eq]

theorem ddeg_mul_exc_map_red_eq (V : L.Div) (f : Mat κ ι) (Z : L.Sub κ) (Y : L.Sub ι) :
    ddeg V * exc ((red V Z).map f) (red V Y) = ex V (Z.map (.pair (1 : Mat κ κ) f)) (prod ⊤ Y) := by
  have e : (red V Z).map (.pair (1 : Mat κ κ) f) = red V (Z.map (.pair 1 f)) := eq_of_le_of_rk_le (Lax.map_le ..) <| by
    rw [Spec.rk_eq, rk_map_eq (X := red V Z) fun x _ h => funext fun k => by simpa using congrFun h (.inl k), Spec.rk_eq]; exact rk_map_le ..
  rw [ex, ← e, Lax.map_prod, Ideals.excess_map_eq_excess_comap₅, Ideals.excess_map_eq_excess_comap₅, comap_pair_prod]; simp

end

variable {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve L G P} {v : C.Var} (W : v.IsFunctionFieldOf) (T : Frame L G P) (E : Divisor G P)

def Near (Y : (Red (W.div E)).Sub ι) (S : L.Sub ι) (η : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (Z : L.Sub κ) (f : Mat κ ι), On T.sitesᶜ Z ∧
    exc S ((v.Γ T Z).map f) + T.unit * E.mass * exc ((red (W.div E) Z).map f) Y ≤ η

def Below (Y : (Red (W.div E)).Sub ι) (S : L.Sub ι) : Prop := ∀ η > 0, Near W T E Y S η

variable (ι) in
def cap (r : ℝ) : ℝ := T.unit * (Nat.card ι * (T.width - E.mass) + E.mass * r)

structure IsRed (Y : (Red (W.div E)).Sub ι) (S : L.Sub ι) : Prop where
  below : Below W T E Y S
  rk_eq : rk S = cap ι T E (rk Y)

variable (v) in
structure Fits : Prop where
  mem : T ∈ v.frames
  div : v.Div E
  le : E.mass ≤ T.width

variable {W T E} {E' : Divisor G P} {Y Y' : (Red (W.div E)).Sub ι} {A S S' X : L.Sub ι} {η η' : ℝ}

theorem weight_nonneg (T : Frame L G P) (E : Divisor G P) : 0 ≤ T.unit * E.mass := mul_nonneg T.unit_pos.le E.mass_nonneg

theorem map_pairs {K : Lin} {μ : Type} [Finite μ] (X : K.Sub κ) (Y : K.Sub μ) (f : Mat κ ι) (g : Mat μ ι) :
    (X.prod Y ⊓ ker (f.comp .fst - g.comp .snd)).map (f.comp .fst) = X.map f ⊓ Y.map g := by
  ext z; constructor
  · rintro ⟨x, ⟨a, b⟩, rfl⟩
    exact ⟨⟨_, (mem_prod.1 a).1, by simp⟩, ⟨_, (mem_prod.1 a).2, by have := mem_comap.1 b; simp_all [sub_eq_zero]⟩⟩
  · rintro ⟨⟨x, a, rfl⟩, y, b, e⟩
    exact mem_map.2 ⟨Sum.elim x y, mem_inf.2 ⟨mem_prod.2 ⟨a, b⟩, by simp [e]⟩, by simp⟩

namespace Near

theorem of_Γ (o : On T.sitesᶜ A) : Near W T E (red _ A) (v.Γ T A) 0 := ⟨ι, ‹_›, A, 1, o, by simp⟩

theorem move (h : Near W T E Y S η) (l : η + exc S' S + T.unit * E.mass * exc Y Y' ≤ η') : Near W T E Y' S' η' := by
  obtain ⟨κ, _, Z, f, o, h⟩ := h
  refine ⟨κ, _, Z, f, o, ?_⟩
  have := mul_le_mul_of_nonneg_left (excess_triangle₄ ((red _ Z).map f) Y Y') (weight_nonneg T E)
  linarith [excess_triangle₄ S' S ((v.Γ T Z).map f)]

theorem mono (h : Near W T E Y S η) (y : Y ≤ Y') (s : S' ≤ S) (l : η ≤ η') : Near W T E Y' S' η' :=
  h.move (by rw [excess_eq_zero₂.2 y, excess_eq_zero₂.2 s]; linarith)

protected theorem map (h : Near W T E Y S η) (g : Mat ι κ) : Near W T E (Y.map g) (S.map g) η := by
  obtain ⟨κ, _, Z, f, o, h⟩ := h
  refine ⟨κ, _, Z, g.comp f, o, le_trans ?_ h⟩
  rw [← Lin.Sub.map_map, ← Lin.Sub.map_map]
  exact add_le_add (excess_map_le₃ ..) (mul_le_mul_of_nonneg_left (excess_map_le₃ ..) (weight_nonneg T E))

protected theorem sup (h : Near W T E Y S η) (m : T ∈ v.frames) (h' : Near W T E Y' S' η') : Near W T E (Y ⊔ Y') (S ⊔ S') (η + η') := by
  obtain ⟨κ, _, Z, f, o, h⟩ := h
  obtain ⟨κ', _, Z', f', o', h'⟩ := h'
  refine ⟨_, inferInstance, Z.prod Z', f.copair f', Class.prod _ o o', ?_⟩
  rw [v.Γ_prod m (Ideals.dom W o) (Ideals.dom W o'), Lax.map_prod, map_copair_prod, map_copair_prod]
  have := mul_le_mul_of_nonneg_left (excess_sup_sup ((red _ Z).map f) ((red _ Z').map f') Y Y') (weight_nonneg T E)
  linarith [excess_sup_sup S S' ((v.Γ T Z).map f) ((v.Γ T Z').map f')]

protected theorem inf (h : Near W T E Y S η) (m : T ∈ v.frames) (h' : Near W T E Y' S' η') : Near W T E (Y ⊓ Y') (S ⊓ S') (η + η') := by
  obtain ⟨κ, _, Z, f, o, h⟩ := h
  obtain ⟨κ', _, Z', f', o', h'⟩ := h'
  refine ⟨_, inferInstance, Z.prod Z' ⊓ ker (f.comp .fst - f'.comp .snd), f.comp .fst, by in_class, ?_⟩
  have k : On T.sitesᶜ (ker (f.comp .fst - f'.comp .snd) : L.Sub (κ ⊕ κ')) := by in_class
  rw [v.Γ_inf m (Ideals.dom W (Class.prod _ o o')) (Ideals.dom W k), v.Γ_const m (Class.comap _ (Class.bot _)) k, inf_left_comm,
    inf_eq_left.2 (v.Γ_le T (Z.prod Z')), inf_comm _ (v.Γ T _), v.Γ_prod m (Ideals.dom W o) (Ideals.dom W o'), map_pairs]
  have l : (red (W.div E) (Z.prod Z' ⊓ ker (f.comp .fst - f'.comp .snd))).map (f.comp .fst) ≤ (red _ Z).map f ⊓ (red _ Z').map f' := by
    rw [← map_pairs, ← Lax.map_prod]
    exact Lin.Sub.map_mono _ ((Reduction.inf_comap_le _).trans (by simp))
  have := mul_le_mul_of_nonneg_left ((excess_mono₃ l le_rfl).trans (excess_inf_inf _ _ Y Y')) (weight_nonneg T E)
  linarith [excess_inf_inf S S' ((v.Γ T Z).map f) ((v.Γ T Z').map f')]

theorem iff_ex (d : v.Div E) : Near W T E (red _ A) S η ↔ ∃ (κ : Type) (_ : Finite κ) (Z : L.Sub κ) (f : Mat κ ι), On T.sitesᶜ Z ∧
    exc S ((v.Γ T Z).map f) + T.unit * ex (W.div E) (Z.map (.pair (1 : Mat κ κ) f)) (prod ⊤ A) ≤ η := by
  simp only [← ddeg_mul_exc_map_red_eq, W.divisorDegree_div d, Near, mul_assoc]

protected theorem perm (h : Near W T E (red _ A) S η) (d : v.Div E) (g) : Near W (T.move g) E (red _ (perm g A)) (perm g S) η := by
  obtain ⟨κ, _, Z, f, o, h⟩ := (iff_ex d).1 h
  refine (iff_ex d).2 ⟨κ, _, perm g Z, f, by rw [Frame.move_sites, ← Equiv.image_compl]; exact On.image o g, ?_⟩
  rw [← ex_perm (W.div_nonneg E) g, ← (perm g).excess_hom_eq] at h
  simpa [v.Γ_move] using h

theorem anti (h : Near W T E (red _ A) S η) (d : v.Div E) (l : E' ≤ E) : Near W T E' (red _ A) S η := by
  obtain ⟨κ, _, Z, f, o, h⟩ := (iff_ex d).1 h
  exact (iff_ex (d.mono l)).2 ⟨κ, _, Z, f, o, (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (ex_mono (W.div_nonneg _) (W.div_mono l) ..) T.unit_pos.le)).trans h⟩

theorem of_sub (h : Near W (T.sub E') E Y S η) (m : T ∈ v.frames) (d : v.Div E') : Near W T E Y S η := by
  obtain ⟨κ, _, Z, f, o, h⟩ := h
  refine ⟨κ, _, Z, f, o, (add_le_add (excess_mono₃ le_rfl (Lin.Sub.map_mono _ ?_)) le_rfl).trans h⟩
  rw [v.Γ_sub m (Ideals.dom W o) d]; exact inf_le_left

theorem rk_sup_le (h : Near W T E Y S η) (c : Fits v T E) : rk (S ⊔ (T.K E).pow ι) ≤ cap ι T E (rk Y) + η := by
  obtain ⟨κ, _, Z, f, o, h⟩ := h
  have z := W.field Z
  have a := (Ideals.lenAt_sub_excess_mem_Icc W c.mem c.div (W.bdl_iff.2 (v.subbundle_step z T.width)) (v.on_step z o _) f).1
  rw [v.Γ_step c.mem ⟨z, o⟩ le_rfl, ← mul_rk_map_red (W.div_nonneg E), W.divisorDegree_div c.div, sub_nonneg, div_le_iff₀ T.unit_pos] at a
  have b := mul_le_mul_of_nonneg_left ((rk_mono (Lin.Sub.map_mono f ((red (W.div E)).mono (v.step_le z T.width)))).trans (rk_le_rk_add_excess _ Y))
    (weight_nonneg T E)
  have t := excess_triangle₄ S ((v.Γ T Z).map f) ((T.K E).pow ι)
  rw [exc, rk_pow, T.rk_K_of_le c.le] at t; rw [cap]; linarith

theorem rk_le (h : Near W T E Y S η) (c : Fits v T E) : rk S ≤ cap ι T E (rk Y) + η := (rk_mono le_sup_left).trans (h.rk_sup_le c)

theorem below (h : Near W T E Y S 0) : Below W T E Y S := fun _ p => h.mono le_rfl le_rfl p.le

end Near

namespace Below

protected theorem sup (h : Below W T E Y S) (m : T ∈ v.frames) (h' : Below W T E Y' S') : Below W T E (Y ⊔ Y') (S ⊔ S') := fun η p =>
  add_halves η ▸ (h _ (half_pos p)).sup m (h' _ (half_pos p))

protected theorem inf (h : Below W T E Y S) (m : T ∈ v.frames) (h' : Below W T E Y' S') : Below W T E (Y ⊓ Y') (S ⊓ S') := fun η p =>
  add_halves η ▸ (h _ (half_pos p)).inf m (h' _ (half_pos p))

theorem rk_le (h : Below W T E Y S) (c : Fits v T E) : rk S ≤ cap ι T E (rk Y) := le_of_forall_pos_le_add fun η p => (h η p).rk_le c

theorem le (h : Below W T E Y S) : S ≤ (T.K 0).pow ι := excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' <| le_of_forall_pos_le_add fun η p => by
  obtain ⟨κ, _, Z, f, -, h⟩ := h η p
  have := excess_mono₃ (le_refl S) (map_le_iff.2 ((v.Γ_le T Z).trans (pow_le_comap _ f)))
  linarith [mul_nonneg (weight_nonneg T E) (exc_nonneg ((red _ Z).map f) Y)]

end Below

namespace IsRed
variable (h : IsRed W T E Y S) (c : Fits v T E)
include h c

theorem excess_le_of_near (n : Near W T E Y X η) : exc X S ≤ η := le_of_forall_pos_le_add fun ε p => by
  have := (n.sup c.mem (h.below ε p)).rk_le c
  rw [sup_idem] at this; rw [exc, h.rk_eq]; linarith

theorem ge (b : Below W T E Y X) : X ≤ S :=
  excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' <| le_of_forall_pos_le_add fun η p => (zero_add η).symm ▸ h.excess_le_of_near c (b η p)

theorem K_le : (T.K E).pow ι ≤ S := sup_eq_left.1 <| .symm <| eq_of_le_of_rk_le le_sup_left <| le_of_forall_pos_le_add fun η p =>
  h.rk_eq ▸ (h.below η p).rk_sup_le c

theorem const : v.const S := (v.const.closed ι).closure_subset <| Metric.mem_closure_iff.2 fun η p => by
  obtain ⟨κ, _, Z, f, o, n⟩ := h.below (η / 3) (by positivity)
  have a := h.excess_le_of_near c (X := (v.Γ T Z).map f) (η := η / 3) ⟨κ, _, Z, f, o, by rw [excess_self₃]; linarith [exc_nonneg S ((v.Γ T Z).map f)]⟩
  refine ⟨_, Class.map _ (f := f) (v.const_Γ T Z), ?_⟩
  rw [dist_eq_excess_add_excess]; linarith [mul_nonneg (weight_nonneg T E) (exc_nonneg ((red _ Z).map f) Y)]

theorem excess_eq_of_isRed (h' : IsRed W T E Y' S') : exc S S' = T.unit * E.mass * exc Y Y' := by
  have a := (h.below.sup c.mem h'.below).rk_le c
  have b := (h.below.inf c.mem h'.below).rk_le c
  refine le_antisymm ?_ ?_
  · rw [exc, exc, h'.rk_eq]; unfold cap at *; linarith
  · rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, h.rk_eq]; unfold cap at *; linarith

end IsRed

theorem exists_isRed_of_near (c : Fits v T E) (h : ∀ η > 0, ∃ X, Near W T E Y X η ∧ cap ι T E (rk Y) ≤ rk X + η) : ∃ S, IsRed W T E Y S := by
  choose X n r using fun k : ℕ => h (1 / (k + 1)) (by positivity)
  have z : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨S, t, d⟩ := exists_tendsto_of_dist_le_add (X := X) (mul_zero (3 : ℝ) ▸ z.const_mul 3) fun i j => by
    have := ((n i).sup c.mem (n j)).rk_le c
    rw [sup_idem] at this; rw [dist_eq_two_mul_excess, exc]; linarith [r i, r j]
  have b : Below W T E Y S := fun η p => by
    obtain ⟨k, l⟩ := (z.eventually_le_const (show 0 < η / 4 by positivity)).exists
    exact (n k).move (by rw [excess_self₃]; linarith [excess_le_dist₂ S (X k), dist_comm S (X k), d k])
  exact ⟨S, b, (b.rk_le c).antisymm (add_zero (rk S) ▸ ge_of_tendsto' (((continuous_rk.tendsto S).comp t).add z) r)⟩

end Grand.Reduce
