import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Connected
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Lefschetz
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Gluing
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety

instance : Fact (ringChar 𝔊.k).Prime := by rw [ringChar.eq 𝔊.k 𝔊.p]; infer_instance

namespace Extend
variable {E : Embedding 𝔖} (M : E.Moduli) (γ : G.points 𝔊.F.K) {t t' : Tour 𝔊.k 𝔖} {r r' N N' : ℕ} {x : M.X.Point}
  [CommRing R] [IsDomain R] [Algebra 𝔊.k R] [Algebra.FiniteType 𝔊.k R]

def point (t : Tour 𝔊.k 𝔖) : M.X.Point := (M.germ (t.path γ)).pt

theorem exists_param (f : Tour R 𝔖) : ∃ φ : Param M.X R, ∀ a, φ.pt a = point M γ (f.map a) := by
  obtain ⟨φ, h, -⟩ := M.existsUnique_eval (f.path γ)
  simp only [Tour.map_path] at h
  refine ⟨⟨φ, Germs.Model.eq_top_of_points (𝔊 := 𝔊) fun a => ?_⟩, fun a => congrArg Coords.pt (Coords.ext (AlgHom.ext (h a)))⟩
  obtain ⟨b, m, ne⟩ := (M.germ ((f.map a).path γ)).relevant
  exact ⟨_, Ideal.mem_map_of_mem _ m, (h a b).trans_ne ne⟩

def param (f : Tour R 𝔖) : Param M.X R := (exists_param M γ f).choose

theorem pt_param (f : Tour R 𝔖) (a) : (param M γ f).pt a = point M γ (f.map a) := (exists_param M γ f).choose_spec a

def below (r N : ℕ) : Set M.X.Point := closure (point M γ '' {t | t.rank < r ∧ t.moving.card ≤ N})

theorem pt_mem_Z (z) : (M.germ z).pt ∈ M.cover.Z := M.cover_I.trans_le (Variety.le_of_forms fun s h => (M.mem_I s).1 h z)
theorem nice_Z : Nice M.cover.Z := ⟨isClosed_zeros _, fun x z => M.smooth.regular x (M.cover_I.ge.trans z)⟩

theorem below_subset : below M γ r N ⊆ M.cover.Z := closure_minimal (Set.forall_mem_image.2 fun _ _ => pt_mem_Z M _) (isClosed_zeros _)
theorem nice_below (r N) : Nice (below M γ r N) := (nice_Z M).mono isClosed_closure (below_subset M γ)

variable {M γ}

theorem point_eq : point M γ t = point M γ t' ↔ t.Equiv t' :=
  M.pt_eq.trans ⟨fun ⟨_, m, p⟩ => ((Tour.moves_iff m).1 p).2, fun e => ⟨1, one_mem _, e.moves γ⟩⟩

theorem isMax_point : IsMax (point M γ t) := Coords.isMax_pt _
theorem mem_below (a : t.rank < r) (b : t.moving.card ≤ N) : point M γ t ∈ below M γ r N := subset_closure ⟨t, ⟨a, b⟩, rfl⟩

theorem below_mono (a : r ≤ r') (b : min N w.length ≤ N') : below M γ r N ⊆ below M γ r' N' :=
  closure_mono (Set.image_mono fun _ h => ⟨h.1.trans_le a, (le_min h.2 (card_finset_fin_le _)).trans b⟩)

variable {A : Cell 𝔖} {W : A.Sheet}

theorem Cell.Limit.centre {Ω : Type} [Field Ω] [Algebra 𝔊.k Ω] {α : _ →ₐ[𝔊.k] Ω} {V} (L : A.Limit W α V) (c : (param M γ (A.family W)).Centre α V x) :
    (param M γ L.tour).Centre L.B.val V x := by
  rw [← L.left_eq] at c; rw [← L.right_eq]
  exact Param.Centre.congr (φ := (param M γ (A.family W)).map L.left) (ψ := (param M γ L.tour).map L.right) (α := L.D.val) c fun a =>
    (pt_param M γ _ (a.comp L.right)).trans ((point_eq.2 (L.equiv.map a)).trans (pt_param M γ (A.family W) (a.comp L.left)).symm)

theorem exists_generic (h : x ∈ below M γ r N) :
    ∃ (A : Cell 𝔖) (W : _), (param M γ (A.family W)).generic ≤ x ∧ A.span.card ≤ N ∧ ∃ t, A.Has t ∧ t.rank < r := by
  choose J _ W cover using Cell.exists_sheets (𝔖 := 𝔖)
  have := closure_minimal (t := ⋃ (A : Cell 𝔖) (j) (_ : A.span.card ≤ N ∧ ∃ t, A.Has t ∧ t.rank < r), .Ici (param M γ (A.family (W A j))).generic)
    (Set.forall_mem_image.2 fun t m => ?_) (isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_Ici) h
  · simp only [Set.mem_iUnion] at this
    exact have ⟨_, _, p, q⟩ := this; ⟨_, _, q, p⟩
  obtain ⟨A, F, has⟩ := t.exists_cell subset_rfl Finset.inter_subset_left
  obtain ⟨j, ⟨a, e⟩, -⟩ := cover A t has
  simp only [Set.mem_iUnion, ← point_eq.2 e, ← pt_param]
  exact ⟨A, j, ⟨(Finset.card_le_card (has.span.trans (Finset.union_subset subset_rfl (F ▸ Finset.inter_subset_right)))).trans m.2, t, has, m.1⟩, Param.generic_le _⟩

theorem exists_tour (h : x ∈ below M γ r N) (max : IsMax x) : ∃ t : Tour _ 𝔖, x = point M γ t ∧ t.rank < r ∧ t.moving.card ≤ N := by
  obtain ⟨A, W, l, card, t, has, rank⟩ := exists_generic h
  obtain ⟨V, c⟩ := Param.exists_valuation _ l
  obtain int | pole := em (∀ r, algebraMap W.R _ r ∈ V)
  · obtain ⟨a, p, -⟩ := exists_special (α := IsScalarTower.toAlgHom 𝔊.k ..) int 1 (by simp)
    exact ⟨_, (max.eq_of_le (c.le int p)).trans (pt_param ..), ((A.has_family W a).rank has).trans_lt rank, (Finset.card_le_card (A.has_family W a).moving).trans card⟩
  obtain ⟨L⟩ := A.nonempty_limit (α := IsScalarTower.toAlgHom 𝔊.k ..) c.const pole
  obtain ⟨a, p, -⟩ := exists_special L.integral 1 (by simp)
  exact ⟨_, (max.eq_of_le ((L.centre c).le L.integral p)).trans (pt_param ..), (L.lower p has).trans rank, (Finset.card_le_card (L.moving a)).trans card⟩

theorem of_mem_below (h : point M γ t ∈ below M γ r N) : t.rank < r ∧ t.moving.card ≤ N := by
  obtain ⟨t', e, p⟩ := exists_tour h isMax_point
  rwa [(point_eq.1 e).rank, (point_eq.1 e).moving]

variable (M γ W) in
theorem Cell.Has.isCell (h : A.Has t) : (param M γ (A.family W)).IsCell (below M γ t.rank w.length) where
  notMem a m := (of_mem_below (pt_param M γ _ a ▸ m)).1.ne ((A.has_family W a).rank h)
  injective e := AlgHom.ext_of_adjoin_eq_top W.generates (Set.forall_mem_range.2 (congrFun (A.family_inj (by rwa [pt_param, pt_param, point_eq] at e))))
  proper c := not_imp_comm.1 fun pole => have ⟨L⟩ := A.nonempty_limit c.const pole
    (L.centre c).mem L.integral isClosed_closure fun a p => pt_param M γ _ a ▸ mem_below (L.lower p h) (card_finset_fin_le _)

theorem generic_mem_below (h : ∀ t, A.Has t → t.rank < r ∧ t.moving.card ≤ N) : Set.Ici (param M γ (A.family W)).generic ⊆ below M γ r N := fun _ =>
  Point.mem_of_isClosed isClosed_closure (Param.generic_mem _ isClosed_closure fun a => pt_param M γ _ a ▸ subset_closure ⟨_, h _ (A.has_family W a), rfl⟩)

theorem linked (one : 1 ≤ N) {S} (h : ∀ t : Tour _ 𝔖, t.free = ∅ → point M γ t ∈ S) : Linked (below M γ r N) S := fun p base step y m max => by
  obtain ⟨t, rfl, rank, card⟩ := exists_tour m max
  clear m max
  induction t using (measure Tour.rank).wf.induction with | _ t ih
  obtain e | ne := t.free.eq_empty_or_nonempty
  · exact base _ ⟨mem_below rank card, h t e⟩ isMax_point
  obtain ⟨A, W, a, e, span, V, ⟨L⟩⟩ := t.descent ne
  replace span := span.trans (max_le one card)
  have has := (A.has_family W a).equiv e
  obtain ⟨b, special, -⟩ := exists_special L.integral 1 (by simp)
  obtain ⟨x, c⟩ := (param M γ (A.family W)).exists_centre (V := V) (IsScalarTower.toAlgHom ..) fun c => L.integral (algebraMap _ _ c)
  refine step _ (generic_mem_below (W := W) (fun _ h => ⟨(h.rank has).trans_lt rank, (Finset.card_le_card h.moving).trans span⟩) Set.self_mem_Ici) _ ?_ _ ?_ isMax_point
    (ih _ (L.lower special has) ((L.lower special has).trans rank) ((Finset.card_le_card (L.moving b)).trans span))
  · refine le_trans ?_ (((L.centre c).le L.integral special).trans_eq (pt_param ..))
    exact Variety.le_of_forms fun s m => by_contra fun ne => c.ne_zero s.mem ne ((Param.mem_pt _ s.mem).1 m)
  · rw [← point_eq.2 e, ← pt_param]; exact Param.generic_le _

theorem Tour.card_free (t : Tour 𝔊.k 𝔖) (h : t.free.card < 2) : t.moving.card ≤ 2 := by
  have := t.card_moving; have := Finset.card_le_card (Finset.inter_subset_left (s₁ := t.free) (s₂ := t.moving)); omega

theorem inter_below (h : x ∈ below M γ r N) (h' : x ∈ below M γ r' N') (max : IsMax x) : x ∈ below M γ r N' := by
  obtain ⟨t, rfl, p, -⟩ := exists_tour h max; exact mem_below p (of_mem_below h').2

set_option maxHeartbeats 800000 in
theorem extend_below {g f₀} (h : IsFormal (below M γ r 2) g f₀) : ∃ f, IsFormal (below M γ r w.length) g f ∧ Same (below M γ r 2) f f₀ := by
  classical
  induction r with
  | zero => exact ⟨f₀, by simpa [below] using IsFormal.empty, .refl⟩
  | succ r ih => ?_
  obtain ⟨f, formal, same⟩ := ih (h.mono (below_mono le_self_add inf_le_left))
  choose J _ W cover using Cell.exists_sheets (𝔖 := 𝔖)
  let I := Σ A : {A : Cell 𝔖 // ∃ t, A.Has t ∧ t.rank = r ∧ A.F = t.free}, J A
  let η (i : I) := (param M γ (i.1.1.family (W _ i.2))).generic
  have inside (i : I) {x} (l : η i ≤ x) (max : IsMax x) (out : x ∉ below M γ r w.length) :
      ∃ a, x = point M γ ((i.1.1.family (W _ i.2)).map a) ∧ i.1.1.F = ((i.1.1.family (W _ i.2)).map a).free := by
    obtain ⟨t, has, e, F⟩ := i.1.2
    exact ((has.isCell M γ _).exists_pt l max (by rwa [e])).imp fun a e => ⟨e.trans (pt_param ..), F.trans (has.free (Cell.has_family ..))⟩
  have unique {i j : I} {x} (l : η i ≤ x) (l' : η j ≤ x) (max : IsMax x) (out : x ∉ below M γ r w.length) : i = j := by
    obtain ⟨⟨a, p, F⟩, b, q, F'⟩ := And.intro (inside i l max out) (inside j l' max out)
    have e := point_eq.1 (p.symm.trans q)
    have has := (Cell.has_family ..).equiv e
    have := has.unique (Cell.has_family ..) (F.trans (((Cell.has_family ..).free has).trans F'.symm))
    obtain ⟨A, i⟩ := i; obtain ⟨B, j⟩ := j
    obtain rfl : A = B := Subtype.ext this
    exact congrArg _ ((cover _ _ has).unique ⟨a, e⟩ ⟨b, fun _ _ => .refl⟩)
  have this (i : I) : ∃ F, IsFormal (.Ici (η i)) g F ∧ Same (.Ici (η i) ∩ below M γ r w.length) F f ∧ (i.1.1.F = ∅ → F = f₀) := by
    obtain ⟨t, has, e, F⟩ := i.1.2
    have rank {t} (h : i.1.1.Has t) : t.rank < r + 1 := by rw [h.rank has]; omega
    obtain low | high := lt_or_ge i.1.1.F.card 2
    · have sub : Set.Ici (η i) ⊆ _ := generic_mem_below fun t h => ⟨rank h, t.card_free (by rwa [h.free has, ← F])⟩
      exact ⟨f₀, h.mono sub, .of_max fun x m max => same.symm.at (inter_below m.2 (sub m.1) max), fun _ => rfl⟩
    obtain ⟨F, p, q⟩ := (has.isCell M γ (W _ i.2)).extend (g := g) (f := f) ((W _ i.2).hartogs (by simpa)) (nice_below ..)
      ((nice_below M γ ..).mono isClosed_Ici (generic_mem_below fun t h => ⟨rank h, card_finset_fin_le _⟩)) (by rwa [e])
    exact ⟨F, p, by rwa [e] at q, fun z => by simp [z] at high⟩
  choose F part edge small using this
  obtain ⟨f', old, new⟩ : ∃ f' : Jets M.X, (∀ v, v.pt ∈ below M γ r w.length → f' v = f v) ∧ ∀ i v, v.pt ∉ below M γ r w.length → η i ≤ v.pt → f' v = F i v :=
    ⟨fun v => if h : v.pt ∉ below M γ r w.length ∧ ∃ i, η i ≤ v.pt then F h.2.choose v else f v, fun v m => dite_eq_right fun h => h.1 m, fun i v out l =>
      have h : ∃ i, η i ≤ v.pt := ⟨i, l⟩; (dite_eq_left ⟨out, h⟩).trans (congrArg (F · v) (unique h.choose_spec l v.isMax_pt out))⟩
  have all : IsFormal (below M γ (r + 1) w.length) g f' := .of_components (nice_below ..) fun x m => by
    obtain m | m := closure_minimal (t := below M γ r w.length ∪ ⋃ i, .Ici (η i)) (Set.forall_mem_image.2 fun t m =>
      (Nat.lt_succ_iff_lt_or_eq.1 m.1).imp (mem_below · m.2) fun e => by
        obtain ⟨A, F, has⟩ := t.exists_cell Finset.inter_subset_left subset_rfl
        obtain ⟨j, ⟨a, p⟩, -⟩ := cover A t has
        rw [← point_eq.2 p, ← pt_param]
        exact Set.mem_iUnion.2 ⟨⟨⟨A, t, has, e, F⟩, j⟩, Param.generic_le _⟩) (isClosed_closure.union (isClosed_iUnion_of_finite fun _ => isClosed_Ici)) m
    · exact (formal.same (.of_eq old)).mono fun _ => Point.mem_of_isClosed isClosed_closure m
    obtain ⟨i, l⟩ := Set.mem_iUnion.1 m
    refine ((part i).same fun n v l => ?_).mono (Set.Ici_subset_Ici.2 l)
    by_cases m : v.pt ∈ below M γ r w.length
    · simpa only [Pi.sub_apply, old v m] using (edge i).symm n v ⟨l, m⟩
    · simp [new i v m l]
  refine ⟨f', all, (linked (S := point M γ '' {t | t.free = ∅}) one_le_two fun t e => ⟨t, e, rfl⟩).same (nice_below ..)
    (all.mono (below_mono le_rfl inf_le_right)) h fun n v ⟨z, t, free, e⟩ => ?_⟩
  by_cases m : v.pt ∈ below M γ r w.length
  · simpa only [Pi.sub_apply, old v m] using same n v (inter_below m z v.isMax_pt)
  obtain ⟨A, F, has⟩ := t.exists_cell Finset.inter_subset_left subset_rfl
  obtain ⟨j, ⟨a, p⟩, -⟩ := cover A t has
  let i : I := ⟨⟨A, t, has, (Nat.lt_succ_iff_lt_or_eq.1 (of_mem_below (e ▸ z)).1).resolve_left fun l => m (e ▸ mem_below l (card_finset_fin_le _)), F⟩, j⟩
  simp [new i v m (by rw [← e, ← point_eq.2 p, ← pt_param]; exact Param.generic_le _), small i (F.trans free)]

end Extend
end ArthurParameters.Carrier
