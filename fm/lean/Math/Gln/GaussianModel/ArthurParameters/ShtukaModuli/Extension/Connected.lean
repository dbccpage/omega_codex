import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.AffinePaving
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Covering.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open Extend

theorem Path.Moves.trans_one {x y z : Path 𝔊.k 𝔖} (p : x.Moves 1 y) (q : y.Moves 1 z) : x.Moves 1 z := by simpa using p.trans q

namespace Extend.Tour
variable {t t' : Tour 𝔊.k 𝔖} {γ : G.points 𝔊.F.K}

theorem moves_iff {δ} (m : δ ∈ 𝔖.Γ) : (t.path γ).Moves δ (t'.path γ) ↔ δ = 1 ∧ t.Equiv t' :=
  Ball.moves_iff (b := t.ball γ) (b' := t'.ball γ) rfl _ _ m

theorem Equiv.moves (h : t.Equiv t') (γ) : (t.path γ).Moves 1 (t'.path γ) := (moves_iff (one_mem _)).2 ⟨rfl, h⟩

theorem exists_moves (u : List C.Node) (le) (z : Path 𝔊.k 𝔖) : (∃ m h, ((⟨γ.1, γ.2, u, le⟩ : Ball 𝔖).path (m := m) h).Moves 1 z) ↔
    ∃ μ, (𝔊.const _ γ.1 * G.chain (𝔊.disc 𝔊.k) u μ u.length)⁻¹ * z.ch 0 ∈ G.I (𝔊.disc 𝔊.k) := by rw [Ball.exists_moves]

theorem around_iff {a} (le : a ≤ 2 * 𝔖.radius) {z : Path 𝔊.k 𝔖} : z.Around a γ ↔ ∃ t : Tour _ 𝔖, t.rank < (a + 1) * 2 ^ w.length ∧ (t.path γ).Moves 1 z := by
  simp only [rank_lt_iff]
  refine ⟨fun ⟨u, μ, l, h⟩ => ?_, fun ⟨t, l, p⟩ => ?_⟩
  · obtain ⟨m, h, p⟩ := (exists_moves (γ := γ) u (l.trans le) z).2 ⟨μ, h⟩
    exact ⟨⟨u, l.trans le, m, h⟩, (length_le _).trans l, p⟩
  obtain ⟨A, -, has⟩ := t.exists_cell Finset.inter_subset_left subset_rfl
  have ⟨c, h, e⟩ := has
  obtain ⟨μ, h⟩ := (exists_moves (γ := γ) (word A.v) (A.tour h).le z).1 ⟨_, (A.tour h).closed, (e.moves γ).trans_one p⟩
  exact ⟨word A.v, μ, by rwa [has.pos (Nat.zero_le _), add_zero, A.reduced] at l, h⟩

theorem descent (h : t.free.Nonempty) : ∃ (A : Cell 𝔖) (W : A.Sheet) (a : _), ((A.family W).map a).Equiv t ∧ A.span.card ≤ max 1 t.moving.card ∧
    ∃ V : ValuationSubring (FractionRing W.R), Nonempty (A.Limit W (IsScalarTower.toAlgHom ..) V) := by
  obtain ⟨F, ge, le, ne, card⟩ : ∃ F, t.free ∩ t.moving ⊆ F ∧ F ⊆ t.free ∧ F.card ≠ 0 ∧ (t.moving ∪ F).card ≤ max 1 t.moving.card := by
    obtain e | ne := t.moving.eq_empty_or_nonempty
    · exact h.elim fun j m => ⟨{j}, by simp [e, m]⟩
    · exact ⟨_, subset_rfl, Finset.inter_subset_left, by have := t.card_moving; have := ne.card_pos; omega, by simp [Finset.union_eq_left.2]⟩
  obtain ⟨A, rfl, has⟩ := t.exists_cell ge le
  obtain ⟨W, a, e⟩ : ∃ W a, ((A.family W).map a).Equiv t := have ⟨_, _, _, h⟩ := A.exists_sheets; have ⟨_, h, _⟩ := h t has; ⟨_, h⟩
  obtain ⟨r, free⟩ := (trdeg_ne_zero_iff (R := 𝔊.k) (A := W.R)).1 (by simpa [W.trdeg] using ne)
  obtain ⟨V, const, pole⟩ := exists_pole (k := 𝔊.k) (c := algebraMap _ (FractionRing W.R) r) fun h =>
    free (h.tower_bot (IsFractionRing.injective _ _)).isAlgebraic
  exact ⟨A, W, a, e, (Finset.card_le_card has.span).trans card, V, A.nonempty_limit const fun h => pole (h r)⟩

variable (𝔖) in
def centre : Tour 𝔊.k 𝔖 := ⟨[], Nat.zero_le _, 1, by
  have this (j) : G.chamber w (1 : Gal 𝔊.k) j = 1 := by induction j <;> simp [chamber, *]
  simp [Over, this]⟩

theorem chamber_centre_eq_one (j) : (centre 𝔖).ch j = 1 := by simp only [ch, centre, List.length_nil, zero_add]; induction j <;> simp_all [chamber]

theorem path_centre : ((centre 𝔖).path γ).ch 0 = 𝔊.const _ γ.1 := by rw [path, Ball.path_chamber]; simp [Ball.ch, ball, centre]

end Extend.Tour

theorem Path.connected (all : ∀ s, s ∈ w) {P : Path 𝔊.k 𝔖 → Prop} (moves : ∀ y z : Path 𝔊.k 𝔖, y.Moves 1 z → P y → P z)
    (family : ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra 𝔊.k R] [Algebra.FiniteType 𝔊.k R] (b : Ball 𝔖) (m : Gal R) (h : Over G 𝔊 b.u w m)
      (a a' : R →ₐ[𝔊.k] 𝔊.k), P ((b.path h).map a) → P ((b.path h).map a')) (y z : Path 𝔊.k 𝔖) : P y → P z := by
  replace moves {y z : Path 𝔊.k 𝔖} (h : y.Moves 1 z) : P y ↔ P z := ⟨moves _ _ h, moves _ _ (by simpa using h.symm)⟩
  replace family {R : Type} [CommRing R] [IsDomain R] [Algebra 𝔊.k R] [Algebra.FiniteType 𝔊.k R] (t : Tour R 𝔖) (γ) (a a' : R →ₐ[𝔊.k] 𝔊.k) :
    P ((t.map a).path γ) ↔ P ((t.map a').path γ) := by rw [← Tour.map_path, ← Tour.map_path]; constructor <;> apply family
  have ball (γ) (t : Tour 𝔊.k 𝔖) : P (t.path γ) ↔ P ((Tour.centre 𝔖).path γ) := by
    induction t using (measure Tour.rank).wf.induction with | _ t ih
    obtain e | ne := t.free.eq_empty_or_nonempty
    · exact moves (Tour.Equiv.moves (fun j l => Tour.chamber_centre_eq_one (𝔖 := 𝔖) j ▸ (t.like_one all e l).symm) γ)
    obtain ⟨A, W, a, e, -, V, ⟨L⟩⟩ := t.descent ne
    have := L.finite; have := L.finite'
    obtain ⟨b, special, -⟩ := exists_special L.integral 1 (by simp)
    obtain ⟨d, -⟩ := exists_point 𝔊.k (⊥ : Ideal L.D) (Ideal.one_notMem _)
    rw [← moves (e.moves γ), ← ih _ (L.lower special ((A.has_family W a).equiv e)), family _ γ a (d.comp L.left), family _ γ b (d.comp L.right)]
    exact moves ((L.equiv.symm.map d).moves γ)
  have around {a γ} {z : Path 𝔊.k 𝔖} (m : γ ∈ G.points _) (h : z.Around a γ) (le : a ≤ 𝔖.small + w.length + 1) : P z ↔ P ((Tour.centre 𝔖).path ⟨γ, m⟩) :=
    have ⟨t, _, p⟩ := (Tour.around_iff (γ := ⟨γ, m⟩) (by have := 𝔖.roomy; omega)).1 h; (moves p).symm.trans (ball _ t)
  have rational {γ} (m : γ ∈ G.points _) : ∃ m, P ((Tour.centre 𝔖).path ⟨γ, m⟩) ↔ P ((Tour.centre 𝔖).path 1) := by
    refine G.affine_induction (base 𝔊) (G.points_le_scheme m) ⟨one_mem _, .rfl⟩ (fun g i h ⟨m, e⟩ => ?_) fun g s h ⟨m, e⟩ => ?_
    · refine ⟨mul_mem m (G.scheme_eq_points.le h.1), (around m (Joined.of_mem ?_) (Nat.zero_le _)).trans e⟩
      rw [Tour.path_centre, map_mul, inv_mul_cancel_left]; exact (hom_base (R := 𝔊.k)).maps.mem_group G h
    · refine ⟨mul_mem m (G.scheme_eq_points.le (G.affineRootSL2_mem_scheme _ _ _)), (around (a := 1) m ⟨[s], fun _ => h.map (algebraMap _ _), le_rfl, ?_⟩ le_add_self).trans e⟩
      rw [Tour.path_centre, map_mul, show 𝔊.const _ (G.affineRootSL2 _ s.aff h) = _ from (hom_base (R := 𝔊.k)).generalLinearGroup_map_affineRootSL2 ..]; simp [chain, link]
  have this (z) : P z ↔ P ((Tour.centre 𝔖).path 1) := have ⟨_, m, h⟩ := z.exists_around; (around m h le_self_add).trans (rational m).2
  rw [this y, this z]; exact id

end ArthurParameters.Carrier
