import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Ball
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Dimension

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety Extend
variable {y z : Path 𝔊.k 𝔖}

theorem Path.moving_iff {j} : j ∈ z.moving ↔ (z.ch j)⁻¹ * z.ch (j + 1) ∉ G.I (𝔊.disc 𝔊.k) := by
  rw [z.ch_eq (j + 1), G.chain_succ _ _ _ j.2, ← mul_assoc (z.ch 0), ← z.ch_eq, inv_mul_cancel_left, affineRootSL2_mem_iwahori_iff, ← Disc.isUnit_iff, Δ.isUnit_iff,
    isUnit_iff_ne_zero, mem_moving]; rfl

theorem Path.Moves.moving {δ} (h : y.Moves δ z) : y.moving = z.moving := by
  ext j
  rw [moving_iff, moving_iff, ← mul_mem_cancel_right (h _ j.2), ← mul_mem_cancel_left (inv_mem (h j j.2.le))]; simp [mul_assoc]

namespace Extend
variable {E : Embedding 𝔖} (M : E.Moduli) {γ : G.points 𝔊.F.K} {x : M.X.Point} {a N : ℕ}

theorem Tour.moving_path (t : Tour 𝔊.k 𝔖) : (t.path γ).moving = t.moving := by
  ext; rw [Path.mem_moving, path, Ball.path_moves, mem_moving', pow_ne_zero_iff q_pos.ne']; rfl

theorem mem_of_max {S} (c : IsClosed S) (h : ∀ y ≥ x, IsMax y → y ∈ S) : x ∈ S :=
  by_contra fun ne => have ⟨y, l, max, ne⟩ := x.exists_isMax_mem c.isOpen_compl ne; ne (h y l max)

theorem exists_below (h : x ∈ closure ((fun z => (M.germ z).pt) '' {z | z.moving.card ≤ N})) :
    ∃ γ, x ∈ below M γ ((𝔖.small + w.length + 1) * 2 ^ w.length) N := by
  obtain ⟨T, fin, all⟩ := 𝔖.exists_finite
  refine (Set.mem_iUnion₂.1 (closure_minimal (Set.forall_mem_image.2 fun z card => ?_)
    (fin.isClosed_biUnion fun γ _ => (nice_below M γ _ N).1) h)).imp fun _ => Exists.snd
  obtain ⟨β, m, near⟩ := z.exists_around
  obtain ⟨γ, mem, δ, d, e⟩ := all β m
  obtain ⟨y, p⟩ := z.exists_moves (𝔖.lattice.le d)
  obtain ⟨t, rank, q⟩ := (Tour.around_iff (γ := γ) (a := 𝔖.small + w.length) (z := y) (by have := 𝔖.roomy; omega)).1
    (((Joined.of_mem (by rw [← map_inv, ← map_mul]; exact (hom_base (R := 𝔊.k)).maps.mem_group G e)).trans (near.moves p)).mono (zero_add _).le)
  rw [(M.pt_eq.2 ⟨δ, d, p⟩).trans (M.pt_eq.2 ⟨1, one_mem _, q⟩).symm]
  exact Set.mem_biUnion mem (mem_below rank (by rwa [← t.moving_path, q.moving, ← p.moving]))

theorem zeros₂ : M.X.zeros M.I₂ = closure ((fun z => (M.germ z).pt) '' {z | z.moving.card ≤ 2}) := (closure_eq_zeros _).symm

theorem mem_zeros₂ : (M.germ z).pt ∈ M.X.zeros M.I₂ ↔ z.moving.card ≤ 2 := by
  rw [zeros₂]
  refine ⟨fun h => ?_, fun h => subset_closure ⟨z, h, rfl⟩⟩
  obtain ⟨γ, m⟩ := exists_below M h
  obtain ⟨t, e, -, card⟩ := exists_tour m (Coords.isMax_pt _)
  obtain ⟨δ, -, p⟩ := M.pt_eq.1 e
  rwa [p.moving, t.moving_path]

theorem dim_le (h : x ∈ closure ((fun z => (M.germ z).pt) '' {z | z.moving.card ≤ N})) : x.dim ≤ N := by
  obtain ⟨γ, m⟩ := exists_below M h
  obtain ⟨A, W, l, card, -⟩ := exists_generic m
  have := Nat.cast_le.1 ((param M γ (A.family W)).dim_le.trans W.trdeg.le)
  rw [Fintype.card_coe] at this
  exact (l.eq_or_lt.elim (·  ▸ le_rfl) fun l => (Point.dim_lt l).le : x.dim ≤ _).trans
    (this.trans ((Finset.card_le_card fun j m => by simp [Cell.span, m]).trans card))

theorem exists_path (h : x ∈ M.cover.Z) (max : IsMax x) (δ) : ∃ z, (M.germ z).pt = x ∧ M.sheet z = δ := by
  obtain ⟨y, rfl⟩ := M.exists_pt (M.cover_I.ge.trans h) max
  obtain ⟨z, p⟩ := y.exists_moves (𝔖.lattice.le (δ * (M.sheet y)⁻¹).2)
  exact ⟨z, (M.pt_eq.2 ⟨_, Subtype.prop _, p⟩).symm, (M.sheet_eq p).trans (inv_mul_cancel_right ..)⟩

def IsBall (T : M.cover.Piece) (a : ℕ) (γ : G.points 𝔊.F.K) : Prop := ∀ z, ((M.germ z).pt, M.sheet z) ∈ T.pts ↔ z.Around a γ

theorem exists_ball (le : a ≤ 2 * 𝔖.radius) (γ) : ∃ T, IsBall M T a γ := by
  have := (List.finite_length_le C.Node a).to_subtype
  choose T h using fun u : {u : List C.Node | u.length ≤ a} => M.piece ⟨γ.1, γ.2, u, u.2.trans le⟩
  have mem (z) : (∃ u, ((M.germ z).pt, M.sheet z) ∈ (T u).pts) ↔ z.Around a γ := 
    (exists_congr fun u => (h u z).trans (Tour.exists_moves (γ := γ) u.1 _ z)).trans (by simp [Path.Around, Chevalley.Joined])
  refine ⟨.union T fun i j x δ ε p q => ?_, mem⟩
  obtain ⟨x', l, max⟩ := x.exists_isMax
  replace p := (T i).spec p l; replace q := (T j).spec q l
  obtain ⟨⟨y, a, b⟩, z, c, d⟩ := And.intro (exists_path M ((T i).mem_Z p) max (δ * M.cover.move x x')) (exists_path M ((T i).mem_Z p) max (ε * M.cover.move x x'))
  obtain ⟨ζ, m, moves⟩ := M.pt_eq.1 (a.trans c.symm)
  obtain rfl : ζ = 1 := 𝔖.eq_of_joined γ.2 m (one_mem _) (((mem z).1 ⟨j, by rwa [c, d]⟩).back moves)
    (by rw [map_one, one_mul]; exact (mem y).1 ⟨i, by rwa [a, b]⟩) (by omega)
  simpa [b, d] using (M.sheet_eq (δ := 1) moves).symm

namespace IsBall
variable {M} {T U : M.cover.Piece} (h : IsBall M T a γ)
include h

theorem base (le : a ≤ 2 * 𝔖.radius) : T.base = below M γ ((a + 1) * 2 ^ w.length) w.length := by
  refine subset_antisymm (fun x ⟨δ, m⟩ => mem_of_max M isClosed_closure fun y l max => ?_)
    (closure_minimal (Set.forall_mem_image.2 fun t m => ⟨_, (h _).2 ((Tour.around_iff le).2 ⟨t, m.1, Tour.Equiv.moves (fun _ _ => .refl) γ⟩)⟩) T.closed)
  obtain ⟨z, rfl, e⟩ := exists_path M (T.mem_Z (T.spec m l)) max (δ * M.cover.move x y)
  obtain ⟨t, rank, p⟩ := (Tour.around_iff le).1 ((h z).1 (e ▸ T.spec m l))
  exact M.pt_eq.2 ⟨1, one_mem _, p⟩ ▸ mem_below rank (card_finset_fin_le _)

theorem smul (δ : 𝔖.Γ) : IsBall M (δ • T) a ⟨δ * γ, mul_mem (𝔖.lattice.le δ.2) γ.2⟩ := fun z => by
  obtain ⟨y, p⟩ := z.exists_moves (𝔖.lattice.le δ⁻¹.2)
  rw [Covering.Piece.mem_smul, ← M.sheet_eq p, M.pt_eq.2 ⟨_, δ⁻¹.2, p⟩, h]
  exact ⟨fun h => by simpa using h.moves p.symm, fun h => by simpa using h.moves p⟩

theorem le {b β} (h' : IsBall M U b β) (sub : ∀ z : Path _ 𝔖, z.Around a γ → z.Around b β) : T ≤ U := fun (x, δ) m => by
  have this (y) (l : x ≤ y) (max : IsMax y) : (y, δ * M.cover.move x y) ∈ U.pts := by
    obtain ⟨z, rfl, e⟩ := exists_path M (T.mem_Z (T.spec m l)) max (δ * M.cover.move x y)
    exact e ▸ (h' z).2 (sub z ((h z).1 (e ▸ T.spec m l)))
  obtain ⟨ε, p⟩ := mem_of_max M U.closed fun y l max => ⟨_, this y l max⟩
  obtain ⟨y, l, max⟩ := x.exists_isMax
  rwa [← mul_right_cancel (U.unique (U.spec p l) (this y l max))]

end IsBall

def paving : NestedBallCover M.cover (M.X.zeros M.I₂) where
  balls := {P | ∃ γ, IsBall M P (𝔖.small + w.length) γ}
  cover x h δ := by
    have le : 𝔖.small + w.length ≤ 2 * 𝔖.radius := by have := 𝔖.roomy; omega
    obtain ⟨γ, m⟩ := exists_below M (N := w.length) (mem_of_max M isClosed_closure fun y l max =>
      subset_closure ((M.exists_pt (M.cover_I.ge.trans (mem_zeros_of_le h l)) max).imp fun _ e => ⟨card_finset_fin_le _, e⟩))
    obtain ⟨T, ball⟩ := exists_ball M le γ
    obtain ⟨ε, m⟩ := (ball.base le).ge m
    exact ⟨_, ⟨_, ball.smul (δ * ε⁻¹)⟩, by simpa⟩
  linked P := fun ⟨γ, h⟩ => by
    rw [h.base (by have := 𝔖.roomy; omega), (below_mono le_rfl (inf_le_left.trans w.length.le_succ)).antisymm (below_mono le_rfl inf_le_right)]
    exact linked le_add_self fun t e => (mem_zeros₂ M).2 (t.moving_path ▸ t.card_free (by simp [e]))
  large P := fun ⟨γ, h⟩ => by
    have le : 3 * (𝔖.small + w.length) ≤ 2 * 𝔖.radius := by have := 𝔖.roomy; omega
    obtain ⟨T, ball⟩ := exists_ball M le γ
    refine ⟨T, ?_, fun Q ⟨β, h'⟩ (x, δ) p q => h'.le ball fun z near => ?_⟩
    · rw [ball.base le]
      refine fun g f F => (extend_below (F.of_max fun x m max => ⟨below_mono le_rfl inf_le_right m, ?_⟩)).imp fun _ =>
        And.imp_right fun e => .of_max fun x m max => e.at ?_
      · obtain ⟨t, rfl, -, card⟩ := exists_tour m max
        exact (mem_zeros₂ M).2 (t.moving_path ▸ card)
      · obtain ⟨t, rfl, rank, -⟩ := exists_tour m.1 max
        exact mem_below rank (t.moving_path ▸ (mem_zeros₂ M).1 m.2)
    obtain ⟨y, l, max⟩ := x.exists_isMax
    obtain ⟨y, rfl, e⟩ := exists_path M (P.mem_Z (P.spec p l)) max (δ * M.cover.move x y)
    exact ((Chevalley.Joined.trans ((h y).1 (e ▸ P.spec p l)) (Chevalley.Joined.symm ((h' y).1 (e ▸ Q.spec q l)))).trans near).mono (by omega)

end Extend
end ArthurParameters.Carrier
