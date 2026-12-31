import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.BaseAfterLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.ConvexEnvelope

noncomputable section
namespace FormsAsCovers.Summit.Diagonal.True
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Seeds
open FormsAsCovers.Cover.Model (Special)

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] {P α : Type} [Limit.Divisors P] [Fintype α] {𝓖 : Grand.Setting L n} {X : Model P d}
  {turn : (α → Special n) → P → P} {u v H : P → ℝ} {U : Set (GL (Fin n) 𝔸)} {ε : ℝ}

variable (𝓖 X turn) in
structure Footed where
  Γ : Set (Special n)
  countable : Γ.Countable
  inv_mem {g} : g ∈ Γ → g⁻¹ ∈ Γ
  label : (α → Special n) → X.F →ₒ X.F
  ready : Ready 𝓖 X Γ turn label
  label_inv (g m φ) : label g (label g⁻¹ ((X.chart m).x φ)) = (X.chart m).x φ
  turn_inv (g p) : turn g (turn g⁻¹ p) = p
  pulls (g) : Exact.Pulls (turn g)
  glides : IsBoundedNearIdentity (𝓝 1) turn X.weak
  envelops {D : P → ℝ} : IsConvex D → HasConvexEnvelope (𝓝 1) turn X.weak D
  {Q : Type}
  [divisors : Limit.Divisors Q]
  {e : ℕ}
  {model : Model Q e}
  {pull : (Q → ℝ) → P → ℝ}
  map : model.Hom X pull
  flow_over_base : ready.Φ.Footing map
  onto (q) : ∃ p, ∀ u, pull u p = u q
  fixed (g) {u} : IsConvex u → pull u ∘ turn g = pull u

namespace Footed
attribute [instance] divisors
variable (R : Footed 𝓖 X turn)

def line : Footed 𝓖 X.line fun g => Prod.map (turn g) id where
  Γ := R.Γ
  countable := R.countable
  inv_mem := R.inv_mem
  label g := onLine (R.label g)
  ready := R.ready.line
  label_inv g m (φ : X.E m × ℚ) := show onLine _ (onLine _ (new X φ.2 * old X ((X.chart m).x φ.1))) = new X φ.2 * old X ((X.chart m).x φ.1) by
    rw [map_mul, map_mul, (onLine_spec _).1, (onLine_spec _).1, (onLine_spec _).2, (onLine_spec _).2, R.label_inv]
  turn_inv g p := Prod.ext (R.turn_inv g p.1) rfl
  pulls g _ := Line.isConvex_map (R.pulls g ·)
  glides := R.glides.line
  envelops := HasConvexEnvelope.line R.envelops
  map := R.map.ends
  flow_over_base := R.flow_over_base.ends
  onto := R.map.isPull.onEnds_onto R.onto
  fixed g _ c := funext fun p => by
    have h := R.map.isPull
    refine Ends.induction (p := fun u => h.onEnds u (turn g p.1, p.2) = h.onEnds u p) (fun w t c => ?_) (fun u v a b => ?_) (fun u near => eq_of_forall_dist_le fun ε z => ?_) c
    · rw [h.onEnds_join w (s := (t * ·)) (mul_zero t)]; exact congrArg (· + _) (congrFun (R.fixed g c) p.1)
    · simp only [h.onEnds_sup, Pi.sup_apply, a, b]
    obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z (h.onEnds majorant (turn g p.1, p.2) + h.onEnds majorant p)
    obtain ⟨v, e, l⟩ := near δ pos
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [abs_le.1 (h.ends.abs_sub_le l p), abs_le.1 (h.ends.abs_sub_le l (turn g p.1, p.2))]

def Comes (u : P → ℝ) : Prop := ∃ v, IsConvex v ∧ R.pull v = u

def size : P → ℝ := R.pull majorant

theorem comes_size : R.Comes R.size := ⟨_, Divisors.majorant_mem, rfl⟩

theorem size_nonneg : 0 ≤ R.size := fun p => (R.map.isPull.apply p).elim (fun ⟨q, e⟩ => (majorant_pos q).le.trans (e _).ge) (· _ |>.ge)

theorem size_line : R.line.size = fun p => R.size p.1 + |p.2| := R.map.isPull.onEnds_majorant

variable {R}

theorem mem_cone : u ∈ R.map.base.cone ↔ R.Comes u ∧ 0 ≤ u :=
  ⟨fun ⟨v, c, e⟩ => ⟨⟨v, c.1, e⟩, e ▸ fun p => (R.map.isPull.apply p).elim (fun ⟨q, e⟩ => (c.2 q).trans (e _).ge) (· _ |>.ge)⟩,
    fun ⟨⟨v, c, e⟩, z⟩ => ⟨v, ⟨c, fun q => (R.onto q).elim fun p k => (z p).trans ((congrFun e p).ge.trans (k v).le)⟩, e⟩⟩

namespace Comes

theorem convex : R.Comes u → IsConvex u | ⟨_, c, e⟩ => e ▸ R.map.isPull.convex c

theorem fixed (h : R.Comes u) (g) : u ∘ turn g = u := let ⟨_, c, e⟩ := h; e ▸ R.fixed g c

theorem add : R.Comes u → R.Comes v → R.Comes (u + v) | ⟨u, a, x⟩, ⟨v, b, y⟩ => ⟨_, Divisors.add_mem a b, x ▸ y ▸ (R.map.pull_linear u v 0).1⟩

theorem smul (h : R.Comes u) {t : ℝ} (z : 0 ≤ t) : R.Comes (t • u) := let ⟨u, a, x⟩ := h; ⟨_, Divisors.smul_mem z a, x ▸ (R.map.pull_linear u u t).2⟩

theorem sup : R.Comes u → R.Comes v → R.Comes (u ⊔ v) | ⟨u, a, x⟩, ⟨v, b, y⟩ => ⟨_, Divisors.sup_mem a b, funext fun p => by
  obtain ⟨_, e⟩ | e := R.map.isPull.apply p <;> simp [← x, ← y, e]⟩

theorem exists_le (h : R.Comes u) : ∃ M : ℝ, u ≤ M • R.size := h.elim fun v ⟨c, e⟩ => (Divisors.exists_le c).imp fun _ l p => by
  obtain ⟨q, k⟩ | k := R.map.isPull.apply p <;> simp [← e, size, k, fun q => le_of_abs_le (l q)]

theorem of_limit (h : ∀ ε > 0, ∃ v, R.Comes v ∧ ∀ p, |u p - v p| ≤ ε * R.size p) : R.Comes u := by
  choose x e using R.onto
  replace h (ε) (z : ε > 0) : ∃ v, IsConvex v ∧ (∀ q, |u (x q) - v q| ≤ ε * majorant q) ∧ ∀ p, |u p - R.pull v p| ≤ ε * R.pull majorant p := by
    obtain ⟨_, ⟨v, c, rfl⟩, l⟩ := h ε z
    exact ⟨v, c, fun q => by simpa only [size, e] using l (x q), l⟩
  refine ⟨(u <| x ·), Divisors.limit_mem fun ε z => (h ε z).imp fun _ => .imp_right And.left, funext fun p => eq_of_forall_dist_le fun ε z => ?_⟩
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z (2 * R.pull majorant p)
  obtain ⟨v, -, a, b⟩ := h δ pos
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [abs_le.1 (R.map.isPull.abs_sub_le a p), abs_le.1 (b p)]

theorem line (h : R.Comes u) (t : ℝ) : R.line.Comes fun p => u p.1 + t * p.2 :=
  let ⟨v, c, e⟩ := h; ⟨_, Ends.isConvex_affine c t, e ▸ R.map.isPull.onEnds_join v (s := (t * ·)) (mul_zero t)⟩

end Comes

variable (R)

abbrev labels (U : Set (GL (Fin n) 𝔸)) : Set (α → Special n) := {g | ∀ i, g i ∈ R.Γ ∧ resGL n (g i).toGL ∈ U}

abbrev cell (U : Set (GL (Fin n) 𝔸)) : Set (X.self.Fn →ₒ X.self.Fn) := twice '' True.cell R.Γ R.label U

theorem countable_labels (U) : (R.labels U).Countable := (countable_pi fun _ => R.countable).mono fun _ m i => (m i).1

theorem cell_eq (U) : R.cell U = (twice <| R.label ·) '' R.labels U := image_image ..

theorem moves {g} (m : g ∈ R.labels U) : LatticeTranslates.Moves (X := X) (twice (R.label g)) (turn g) :=
  R.ready.moves (fun i => ⟨(m i).1, R.inv_mem (m i).1⟩) (R.pulls g) (R.turn_inv g) (R.label_inv g)

include R in
theorem eventually_ball (c : IsConvex H) (z : 0 ≤ H) (pos : 0 < ε) : ∀ᶠ g in 𝓝 1, H ∘ turn g ∈ LatticeTranslates.ball X H ε :=
  (R.glides.convex c pos).mono fun g l => ⟨R.pulls g c, fun p => ⟨z _, l p⟩⟩

include R in
theorem exists_envelope (c : IsConvex H) (z : 0 ≤ H) (pos : 0 < ε) : ∃ W ∈ LatticeTranslates.ball X H ε, H ≤ W ∧ ∀ᶠ g in 𝓝 1, H ∘ turn g ≤ W := by
  obtain ⟨W, k, le, all⟩ := R.envelops c ε pos
  refine ⟨H ⊔ W, ⟨Divisors.sup_mem c k, fun p => ⟨le_sup_of_le_left (z p), ?_⟩⟩, le_sup_left, all.mono fun _ l => le_sup_of_le_right l⟩
  exact (abs_of_nonneg (sub_nonneg.2 (le_max_left ..))).trans_le (sub_le_iff_le_add'.2 (max_le (le_add_of_nonneg_right (mul_pos pos (X.weak_pos p)).le) (le p)))

theorem exists_cell {p : (α → Special n) → Prop} (h : ∀ᶠ g in 𝓝 1, p g) : ∃ U ∈ 𝓝 1, ∀ g ∈ R.labels U, p g := by
  have k : IsInducing fun g : Special n => resGL n g.toGL := (isClosedEmbedding_restrictScalarsGL n).isInducing.comp Matrix.SpecialLinearGroup.isInducing_toGL
  rw [nhds_pi] at h
  obtain ⟨I, -, V, m, sub⟩ := Filter.mem_pi.1 h
  choose U u le using fun i => mem_comap.1 ((k.nhds_eq_comap 1).ge (m i))
  exact ⟨⋂ i, U i, iInter_mem.2 (by simpa using u), fun g m => sub fun i _ => le i (mem_iInter.1 (m i).2 i)⟩

end Footed

end FormsAsCovers.Summit.Diagonal.True
