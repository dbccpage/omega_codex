import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.LiftIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Sites
import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Example

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Orders GaussianFoundations.Laurent Filter Topology Set
open FreeRing (of)
open GaussianFoundations (Site)
open GaussianFoundations.TestsBoundedBy (even odd)

variable {G A B K Φ J I α : Type} [OpField K] [OpField Φ] {L : Layout G A B} {R : α → Rule A B} {π : Fin 3 ↪ B} {j : Gen K J ℕ (Fin 3 × I) → G}
  {𝒰 : Ultrafilter α} {V V' : α → Values} {X : ∀ i, Ops G (V i)} {own : ℕ → Set G} {S : Set Site} {F : Set ℕ} {n : ℕ} {ℓ : ℝ}

def Roomy (S : Set Site) : Prop := ∃ (e : Site ↪ Site) (Q : Set Site), Q.Countable ∧ range e \ Q ⊆ S

theorem Roomy.exists_units (h : Roomy S) (μ : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] (s : Finset K) :
    ∃ E : μ → μ → K, Hall.IsUnits E ∧ ∀ u v, Lies S (E u v) ∧ ∀ a ∈ s, Commute (E u v) a := by
  obtain ⟨⟨e, Q, c, sub⟩, T, k, on⟩ := And.intro h (exists_lies fun a : s => a.1)
  obtain ⟨E, _, u, -, d, o⟩ := Hall.exists_units (R := K) (ι := μ) ((c.union k).preimage e.injective)
  have l (u v) : Lies (range e \ (Q ∪ T)) (QuaternionForms.moveHom e (E u v)) := (QuaternionForms.lies_move e (o u v)).mono (image_subset_iff.2 fun x m => ⟨⟨x, rfl⟩, d.subset_compl_left m⟩)
  exact ⟨_, u.map (QuaternionForms.moveHom e), fun u v => ⟨(l u v).mono (.trans (by gcongr; simp) sub), fun a m => ((l u v).apart (on.apply ⟨a, m⟩) (disjoint_sdiff_left.mono_right (by simp))).commute⟩⟩

variable (Φ L j 𝒰 X own) in
structure Generic where
  val : α → G → Φ
  const : K →+* Φ
  sites : Site ↪ Site
  block : ℕ → Set Site
  apart : Pairwise fun m k => Disjoint (block m) (block k)
  aside (m : ℕ) : Disjoint (range sites) (block m)
  val_const (i : α) (a : K) : val i (j (.inl a)) = const a
  lies_const {S : Set Site} {a : K} : Lies S a → Lies (sites '' S) (const a)
  lies (i : α) {m : ℕ} {g : G} : g ∈ own m → Lies (block m) (val i g)
  other (g : G) : (∃ a, j (.inl a) = g) ∨ ∀ i, Lies (range sites)ᶜ (val i g)
  tag {m k : ℕ} {g : G} : g ∈ own m → k ≠ m → L.tag k g = 1
  arr (m : ℕ) (a : A) : L.arr m a ∈ own m
  letter (m : ℕ) (z : Fin 3 × I) : j (.inr (.inr (m, z))) ∈ own m
  comm {i : α} {g h : G} : Commute (val i g) (val i h) → Commute ((X i).op g) ((X i).op h)
  rank (a : FreeRing G) : Alike 𝒰 (X · |>.type (.image a)) fun i => ‖FreeRing.lift (val i) a‖ * (X i).space.len

variable (j own S F) in
def half : Set G := (j <| .inl ·) '' {a | Lies S a} ∪ ⋃ m ∈ F, own m

theorem share_meet (𝒳 : Ultrafilter (Tuple G)) (x y) : share 𝒳 ((side ·.X true x) ⊓ (side ·.X false y)) = rank 𝒳 x - rank 𝒳 (y * x) := by
  have := share_map 𝒳 (side ·.X true x) y
  rw [show Formula.map (side ·.X true x) y = (·.X.im (y * x)) from funext fun _ => by rw [Mod.im, map_mul]; exact (LinearMap.range_comp ..).symm] at this
  exact eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 this)

namespace Generic
variable (h : Generic Φ L j 𝒰 X own)

theorem exists_sites (S F) : ∃ D : Set Site, ∀ i, (∀ g ∈ half j own S F, Lies D (h.val i g)) ∧ ∀ g ∈ half j own Sᶜ Fᶜ, Lies Dᶜ (h.val i g) := by
  have key (i) {S F} : ∀ g ∈ half j own S F, Lies (h.sites '' S ∪ ⋃ m ∈ F, h.block m) (h.val i g) := by
    rintro _ (⟨a, l, rfl⟩ | k)
    exacts [h.val_const i a ▸ (h.lies_const l).mono subset_union_left, let ⟨m, f, k⟩ := mem_iUnion₂.1 k; (h.lies i k).mono (subset_union_of_subset_right (subset_biUnion_of_mem f) _)]
  refine ⟨_, fun i => ⟨key i, fun g m => (key i g m).mono (Disjoint.subset_compl_left ?_)⟩⟩
  simp only [disjoint_union_left, disjoint_union_right, disjoint_iUnion_left, disjoint_iUnion_right, disjoint_image_iff h.sites.injective]
  have a (S m) := (h.aside m).mono_left (image_subset_range _ S)
  exact ⟨⟨disjoint_compl_right, fun _ _ => (a ..).symm⟩, fun _ n => ⟨a .., fun _ k => h.apart (ne_of_mem_of_not_mem k n)⟩⟩

theorem commute_const {a g} (k : Commute a (Function.invFun (j <| .inl ·) g)) (i) : Commute (h.val i (j (.inl a))) (h.val i g) := by
  obtain e | l := h.other g
  · rw [← Function.invFun_eq (f := (j <| .inl ·)) e, h.val_const, h.val_const]; exact k.map _
  exact h.val_const .. ▸ ((h.lies_const (Nominal.lies _)).apart (l i) (by simpa using disjoint_compl_right)).commute

open Classical in
theorem exists_units (room : Roomy S) (μ : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] (s : Finset G) :
    ∃ E : μ → μ → K, Hall.IsUnits E ∧ ∀ u v, Lies S (E u v) ∧ ∀ g ∈ s, ∀ i, Commute (h.val i (j (.inl (E u v)))) (h.val i g) :=
  (room.exists_units μ (s.image (Function.invFun (j <| .inl ·)))).imp fun _ => .imp_right fun k u v => (k u v).imp_right fun k _ m => h.commute_const (k _ (Finset.mem_image_of_mem _ m))

theorem commute {Y : ∀ i, Ops G (V' i)} {l} (tag : L.HasCompatibleIndexing π j) (obeys : ∀ i, Rule.Obeys l L (X i) (Y i)) {a g i} (c : Commute (h.val i (j (.inl a))) (h.val i g)) :
    Commute ((Y i).op (j (.inl a))) ((Y i).op g) := (obeys i).comm (fun k _ => tag k (.inl a) ▸ .one_left _) (h.comm c)

include h in
theorem indep (word : ∀ i, IsWord ((X i).comap j).act) (len : Tendsto (X · |>.space.len) 𝒰 (𝓝 ℓ)) (pos : 0 < ℓ) (room : Roomy S) :
    Indep (half j own S F) (half j own Sᶜ Fᶜ) (along 𝒰 X) := fun x mx y my => by
  classical
  obtain ⟨D, on⟩ := h.exists_sites S F
  have lies {i T D z} (m : z ∈ polys T) (k : ∀ g ∈ T, Lies D (h.val i g)) : Lies D (FreeRing.lift (h.val i) z) := by
    induction m using Subring.closure_induction <;> try simp only [map_zero, map_one, map_add, map_neg, map_mul]
    case mem m => obtain ⟨g, m, rfl⟩ := m; simpa using k g m
    exacts [QuaternionForms.lies_zero, QuaternionForms.lies_one, QuaternionForms.lies_add ‹_› ‹_›, QuaternionForms.lies_neg ‹_›, QuaternionForms.lies_mul ‹_› ‹_›]
  have apart (i) := (lies mx (on i).1).apart (lies my (on i).2) disjoint_compl_right
  have t (z) : Tendsto (fun i => ‖FreeRing.lift (h.val i) z‖) 𝒰 (𝓝 (Orders.rank (along 𝒰 X) z)) := by
    have := ((tendsto_dim len pos fun i => ((X i).act z).range).sub (h.rank z)).div len pos.ne'
    rw [sub_zero, mul_div_cancel_right₀ _ pos.ne'] at this
    exact this.congr' ((len.eventually_ne pos.ne').mono fun i n => by simp [Ops.type_image, n])
  have mul {x y} (d : ∀ i, FreeRing.lift (h.val i) x ⫫ FreeRing.lift (h.val i) y) := tendsto_nhds_unique (t (x * y)) (((t x).mul (t y)).congr fun i => by rw [map_mul, (d i).rank_mul])
  obtain ⟨⟨s, p, ox⟩, r, q, oy⟩ := And.intro (exists_finset mx) (exists_finset my)
  obtain ⟨E, units, comm⟩ := h.exists_units room Bool (s ∪ r)
  replace ox := polys_mono (Finset.coe_subset.2 (s.subset_union_left (s₂ := r))) ox; replace oy := polys_mono (Finset.coe_subset.2 (s.subset_union_right (s₂ := r))) oy
  have gap (b) : gap (along 𝒰 X) b x y = 0 := by
    let w := of (j (.inl (E true true))) * y + of (j (.inl (E b !b))) * x
    have u (z) := (tendsto_share (along 𝒰 X) (·.X.im z)).comp (tendsto_map (x := 𝒰.toFilter))
    refine (tendsto_nhds_unique ((tendsto_gap (along 𝒰 X) b x y).comp tendsto_map) (((((u x).add (u y)).sub (u (cond b (y * x) (x * y)))).sub ((u w).const_mul 2)).congr fun i => ?_)).trans
      (tendsto_nhds_unique ((((t x).add (t y)).sub (t _)).sub ((t w).const_mul 2)) (tendsto_const_nhds.congr fun i => ?_))
    · have c {z} (m : z ∈ polys (↑(s ∪ r) : Set G)) (u v) := commute_polys (X i).act (w := (X i).act (of (j (.inl (E u v))))) m fun g m => by simpa using h.comm ((comm u v).2 g m i)
      simp only [Function.comp_apply]
      rw [defect_eq (X := (X i).tuple.X) (by simpa using (word i).units units) (c ox) (c oy)]; ring
    have c {z} (m : z ∈ polys (↑(s ∪ r) : Set G)) (u v) := (commute_polys (FreeRing.lift (h.val i)) (w := h.const (E u v)) m fun g m => by
      simpa [h.val_const] using (comm u v).2 g m i).symm.map (Hall.Glue.own Φ)
    have key := Bound.Field.exact_field (Hall.Glue.own Φ) (apart i).symm
    replace key := key.imp (Bound.Field.rightExact_iff (x := Hall.Glue.own Φ _) (y := Hall.Glue.own Φ _)).1 (Bound.Field.leftExact_iff (x := Hall.Glue.own Φ _) (y := Hall.Glue.own Φ _)).1
    rw [Bound.Field.row_units ((units.map h.const).map _) (c oy) (c ox), Bound.Field.column_units ((units.map h.const).map _) (c oy) (c ox)] at key
    simp only [← map_mul (Hall.Glue.own Φ), ← map_add (Hall.Glue.own Φ), show ∀ z, Bound.Field.size (Hall.Glue.own Φ z) = ‖z‖ from fun _ => Hall.Glue.rank_act_self ..] at key
    cases b <;> simp [w, h.val_const, (apart i).commute.eq] <;> linarith
  have meet := share_meet (along 𝒰 X)
  have ker := share_ker (share_all (𝒳 := along 𝒰 X) (len.eventually_const_lt pos))
  have im (z) : share (along 𝒰 X) (side ·.X true z) = Orders.rank (along 𝒰 X) z := rfl
  have back := meet y x; rw [inf_comm] at back
  simp only [Bool.forall_bool, Orders.gap, ker, im] at gap ⊢
  and_intros <;> linarith [meet x y, mul apart, mul (apart · |>.symm)]

include h in
set_option maxHeartbeats 600000 in
theorem isFree (tag : L.HasCompatibleIndexing π j) (v : ∀ i, L.Valid (X i)) (word : ∀ i, IsWord ((X i).comap j).act)
    (len : ∀ m ≤ n, ∃ ℓ > 0, Tendsto (fun i => (R i).type L (.range m) (X i) (.image 1)) 𝒰 (𝓝 ℓ))
    (cont : ∀ m < n, ∃ P, Continues R 𝒰 P ∧ Regular L 𝒰 m (fun i => (R i).type L (.range m) (X i)) P) {Z : ∀ i, Ops G (V' i)} (eq : ∀ i, (Z i).type = (R i).type L (.range n) (X i)) :
    IsFree (along 𝒰 (Z · |>.comap j)) univ := fun k Q U y made mem b => by
  obtain ⟨⟨s, p, made⟩, t, q, mem⟩ := And.intro made.finite (exists_finset mem)
  obtain ⟨P, l, cP, oP⟩ := (lies_pi (S := Q) (x := fun a : s.toLeft => a.1) |>.2 fun a => (p (Finset.mem_toLeft.1 a.2)).1).exists_countable
  obtain ⟨P', l', cP', oP'⟩ := (lies_pi (S := Qᶜ) (x := fun a : t.toLeft => a.1) |>.2 fun a => (q (Finset.mem_toLeft.1 a.2)).1).exists_countable
  obtain ⟨S, room, room', in₁, in₂⟩ : ∃ S, Roomy S ∧ Roomy Sᶜ ∧ P ⊆ S ∧ P' ⊆ Sᶜ := ⟨P ∪ range even \ P', ⟨_, _, cP', subset_union_right⟩,
    ⟨odd, _, cP, fun _ m => (·.elim m.2 (odd_even.subset_compl_right m.1 ·.1))⟩, subset_union_left, fun _ m => (·.elim (l' m <| l ·) (·.2 m))⟩
  choose _ Y obeys type using fun m i => (R i).exists_obeys (v i) (.range m)
  simp only [← type, Ops.type_one] at len cont
  have passive {S F m g} (i : g ∈ half j own S F) (no : m ∉ F) : L.tag m g = 1 := by
    obtain ⟨a, -, rfl⟩ | i := i
    exacts [tag m (.inl a), let ⟨_, f, i⟩ := mem_iUnion₂.1 i; h.tag i (ne_of_mem_of_not_mem f no).symm]
  have comm (m i) {S F} (g) (a : g ∈ half j own S F) (f) (b : f ∈ half j own Sᶜ Fᶜ) : Commute ((Y m i).op g) ((Y m i).op f) := let ⟨_, on⟩ := h.exists_sites S F
    (obeys m i).comm (fun k _ => by by_cases e : k ∈ F; exacts [passive b (not_not.2 e) ▸ .one_right _, passive a e ▸ .one_left _])
      (h.comm (((on i).1 g a).apart ((on i).2 f b) disjoint_compl_right).commute)
  classical
  let T (S F) (r : Finset G) := {g ∈ half j own S F | ∀ f ∈ r, ∀ i, Commute (h.val i g) (h.val i f)}
  have more (m) {S} (F r) (room : Roomy S) : HasUnits (Y m · |>.mask (T S F r)) := fun μ _ _ _ s => by
    obtain ⟨E, u, c⟩ := h.exists_units room μ (s ∪ r)
    have mem (u v) : j (.inl (E u v)) ∈ T S F r := ⟨.inl ⟨_, (c u v).1, rfl⟩, fun f m => (c u v).2 f (by simp [m])⟩
    refine ⟨fun u v => j (.inl (E u v)), fun i => ⟨by simpa [mem] using (tag.isWord (obeys m i) (word i)).units u, fun g a u v => ?_⟩⟩
    by_cases e : g ∈ T S F r <;> simp only [indicator, mem, e, ite_true, ite_false, Commute.zero_right]
    exact h.commute tag (obeys m) ((c u v).2 g (by simp [a]) i)
  have units (m) {S} (F) (room : Roomy S) : HasUnits (Y m · |>.mask (half j own S F)) := by simpa [T] using more m F ∅ room
  have indep : ∀ m ≤ n, ∀ {S} F, Roomy S → Roomy Sᶜ → Indep (half j own S F) (half j own Sᶜ Fᶜ) (along 𝒰 (Y m)) := fun m le => by
    induction m with
    | zero =>
      intro S F room _ x p y q a b
      obtain ⟨_, pos, len⟩ := len 0 le
      have e {U} := share_type (𝒰 := 𝒰) (X := X) (Y := Y 0) (S := univ) (U := U) (pos := one_ne_zero) fun i => (type 0 i).trans (one_smul ℝ _).symm
      have m (x : FreeRing G) := made_side (mem_polys x)
      rw [e (m x a), e (m y b), e ((m x a).inf (m y b))]
      exact h.indep word (len.congr fun i => by simp only [← Ops.type_one, type]; rfl) pos room x p y q a b
    | succ m ih =>
      obtain ⟨⟨_, p, a⟩, _, q, b⟩ := And.intro (len m (by omega)) (len _ le)
      have key {S F} (no : m ∉ F) (x : Roomy S) (y : Roomy Sᶜ) : Indep (half j own S F) (half j own Sᶜ Fᶜ) (along 𝒰 (Y (m + 1))) := by
        have sub : own m ⊆ half j own Sᶜ Fᶜ := subset_union_of_subset_right (subset_biUnion_of_mem (s := Fᶜ) no) _
        have s (k i) : Splits (half j own S F) (half j own Sᶜ Fᶜ) [m] L (Y k i) :=
          ⟨(obeys k i).valid, fun _ ⟨_, i, a, e⟩ => e ▸ List.mem_singleton.1 i ▸ sub (h.arr m a), fun _ i => List.forall_mem_singleton.2 (passive i no), comm k i⟩
        obtain ⟨_, cont, reg⟩ := cont m le
        refine (ih (by omega) F x y).step (s m) (units m _ y) cont reg a p b q (fun i => by rw [type, (R i).type_append (v i) (s m i).valid (type m i), List.range_succ]) fun z mz w mw => ?_
        obtain ⟨t, l, mw⟩ := exists_finset mw
        obtain ⟨E, u, c⟩ := h.exists_units y Bool t
        have mem (u v) : j (.inl (E u v)) ∈ half j own Sᶜ Fᶜ := .inl ⟨_, (c u v).1, rfl⟩
        let r := Finset.univ.image fun p : Bool × Bool => j (.inl (E p.1 p.2))
        have beside (k) : Beside (T Sᶜ Fᶜ r) (Y k) (j <| .inl <| E · ·) z :=
          have cz (i g) (m : g ∈ half j own Sᶜ Fᶜ) := commute_polys (Y k i).act (w := (Y k i).op g) mz fun f n => by simpa using (comm k i f n g m).symm
          ⟨fun i => by simpa using (tag.isWord (obeys k i) (word i)).units u, fun i u v => cz i _ (mem u v), fun i g m =>
            ⟨(cz i g m.1).symm, fun u v => h.commute tag (obeys k) (m.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (u, v))) i).symm⟩, more k _ r y⟩
        refine ⟨_, sep_subset .., polys_mono (fun g m => ?_) mw, fun a => ?_, _, fun u v => ⟨mem u v, tag m (.inl _)⟩, beside m, beside _⟩
        · exact ⟨l m, Finset.forall_mem_image.2 fun _ _ i => ((c ..).2 g m i).symm⟩
        exact ⟨sub (h.arr m a), Finset.forall_mem_image.2 fun _ _ i => h.val_const .. ▸
          ((h.lies i (h.arr m a)).apart (h.lies_const (Nominal.lies _)) (by simpa using (h.aside m).symm)).commute⟩
      intro S F x y
      by_cases e : m ∈ F
      exacts [by simpa using (key (S := Sᶜ) (F := Fᶜ) (not_not.2 e) y (by simpa)).symm, key e x y]
  have early : Made (half j own S (Iio k)) (U.named j) := made.named <| by
    rintro (a | _ | z) i
    exacts [.inl ⟨a, (oP.apply ⟨a, by simpa⟩).mono in₁, rfl⟩, (p i).1.elim, .inr (mem_biUnion (p i).1 (h.letter ..))]
  have late : FreeRing.map j y ∈ polys (half j own Sᶜ (Iio k)ᶜ) := map_mem mem <| by
    rintro (a | _ | z) i
    exacts [.inl ⟨a, (oP'.apply ⟨a, by simpa⟩).mono in₂, rfl⟩, (q i).1.elim, .inr (mem_biUnion (s := (Iio k)ᶜ) (x := z.1) (Nat.not_lt.2 (q i).1) (h.letter ..))]
  obtain ⟨_, pos, len⟩ := len n le_rfl
  have key := (indep n le_rfl _ room room').symm.term (fun i _ a _ b => (comm n i _ b _ a).symm) (units n _ room) len pos late early b
  have e {T W} (m : Made T W) : share (along 𝒰 (Z · |>.comap j)) W = share (along 𝒰 (Y n)) (W.named j) := (share_along j Z W).trans <|
    share_type (Y := Z) (r := 1) (fun i => by rw [eq, type, one_smul]) (m.named (mapsTo_univ ..))
  rw [e made, e (made_side mem b), e ((made_mono made (subset_univ _)).inf (made_side (mem_polys y) b))]
  cases b <;> exact key

end Generic

end FormsAsCovers.Summit.Far.Words
