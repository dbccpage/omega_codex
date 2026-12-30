import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.LevelData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.GoodPrimeNode
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.Band

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Steady
open Finset Filter Grand.Limit NumberField
open Wild.Base (surface Pencils)
open scoped NNReal

variable {P E : Type} [Graph.Meets 1 P] [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E} {X : Summit.Model P 2} {T : Strip Ω} {τ : Torus E X} {v : P → ℝ}

variable (T τ v) in
def Passes : Prop := ∃ c : ℝ≥0, ∀ p, (∀ i, 0 < τ.ord (T.u i) p) → 0 < τ.ord T.ξ p → min (τ.ord T.y p) (τ.ord T.ξ p) ≤ c * v p

namespace Foot
variable (B : Foot T τ) (Y : X.Over) {Λ : ℕ} (l : B.K ≤ Λ)

theorem eventually_nil : Passes T τ v → ∀ᶠ c : ℕ in atTop, ∀ p, letI m := min ((B.cross Y l).U p) ((B.cross Y l).z p); 0 < m → m ≤ c * v p
  | ⟨a, le⟩ => (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((Λ + 1) * a : ℝ)).mono fun c large p pos => by
    rw [show (B.cross Y l).z p = Λ * max (τ.ord T.ξ p) 0 from (nsmul_eq_mul ..).trans (congrArg _ (show max (-τ.ord T.ξ p) 0 - -τ.ord T.ξ p = _ by
      rw [← max_sub_sub_right]; simp [max_comm]))] at pos ⊢
    obtain ⟨U0, z0⟩ := lt_min_iff.1 pos
    replace z0 : 0 < τ.ord T.ξ p := by simpa using pos_of_mul_pos_right z0 Λ.cast_nonneg
    obtain ⟨y, on⟩ := B.on_curve Y l U0
    have y0 := U0.trans_le y; replace le := le p on z0
    have := pos_of_mul_pos_right ((lt_min y0 z0).trans_le le) a.2
    grw [y, max_eq_left z0.le, ← large, mul_assoc, ← le, mul_min_of_nonneg _ _ (by positivity)]
    exact min_le_min (le_mul_of_one_le_left y0.le (by simp)) (by linarith only [z0])

theorem exists_nil (h : Passes T τ v) (regular : 0 ≤ v + (B.cross Y l).A) : ∃ c : ℕ, (B.cross Y l).U ⊓ (B.cross Y l).z ≤ c • (v + (B.cross Y l).A) :=
  (B.eventually_nil Y l h).exists.imp fun c le p => (le_or_gt _ 0).elim (·.trans (nsmul_nonneg regular c p)) fun pos =>
    ((le p pos).trans (nsmul_eq_mul ..).ge).trans (nsmul_le_nsmul_right (le_add_of_nonneg_right ((B.cross Y l).nonneg p)) c)

theorem holds (pos : 0 < Λ) {π : Pencils Y} (eq : B.A = π.A) (fast : ∃ t : ℕ, (-τ.ord T.ξ)⁺ ≤ t • π.A) (den : ∃ L, IsConvex L ∧ L + (T.core τ.ord 0)⁻ ≤ π.A)
    (nil : Passes T τ (-π.u) ∧ Passes T τ (-π.v)) : π.Holds (B.cross Y l) := by
  obtain ⟨⟨t, fast⟩, L, convex, den⟩ := And.intro fast den
  refine ⟨⟨1, by rw [one_smul, ← eq]; exact (B.le_poles Y l).trans (B.le_chart Y l)⟩, ⟨Λ * t, by grw [fast, mul_smul]⟩, ⟨(6 : ℝ) • L, Divisors.smul_mem (by simp) convex, 18 + 2 * Λ * t, ?_⟩,
    ((B.eventually_nil Y l nil.1).and (B.eventually_nil Y l nil.2)).exists.imp fun c h p => ?_⟩
  · have each (i) : -τ.ord (T.cut 0 i) ≤ (T.core τ.ord 0)⁻ := (neg_le_neg (Strip.core_le i)).trans le_sup_left
    have A0 := nsmul_nonneg π.chart.2 2
    have poles : ((-τ.ord T.y + 0 • (-τ.ord T.ξ)⁺) ⊔ B.q)⁺ ≤ 2 • π.A + (T.core τ.ord 0)⁻ := by
      rw [zero_smul, add_zero, q, eq]
      exact sup_le (sup_le (le_add_of_nonneg_of_le A0 (each (.inl false))) (sup_le (sup'_le _ _ fun _ _ => le_add_of_nonneg_of_le A0 (each _)) (add_le_add le_rfl (each (.inl false)))))
        (add_nonneg A0 (negPart_nonneg _))
    have le := ((B.crosses Y).bounds pos).2.1
    grw [show (B.cross Y l).A ≤ _ from add_le_add le ((B.le.trans (B.le_poles Y l)).trans le), poles, fast, le_sub_iff_add_le'.2 den]
    exact le_of_eq (by module)
  obtain neg | pos := le_or_gt (min ((B.cross Y l).U p) ((B.cross Y l).z p)) 0
  · exact add_nonpos neg (mul_nonpos_of_nonneg_of_nonpos c.cast_nonneg (min_le_right ..))
  grw [min_le_left (max _ _) 0]
  obtain e | e := max_choice (π.u p) (π.v p) <;> rw [e]
  exacts [by linarith only [show _ ≤ c * -π.u p from h.1 p pos], by linarith only [show _ ≤ c * -π.v p from h.2 p pos]]

abbrev empty : Boxes.Cross (surface Y ⊤) (Λ • (-τ.ord T.ξ)⁺) :=
  have mem : (B.cross Y l).z ∈ (surface Y ⊤).cone := (B.framed Y l).zeros ▸ Fibres.Finer.convex_pos (neg_mem (B.framed Y l).fast.unit)
  { B.cross Y l with
    A := (B.cross Y l).A + (B.cross Y l).z, U := 0, mem := add_mem (B.cross Y l).mem mem, nonneg := add_nonneg (B.cross Y l).nonneg (B.cross Y l).z_nonneg
    band := by simpa only [Boxes.Chart.Dom, one_smul, add_zero, sub_zero, and_self] using add_mem (B.cross Y l).mem mem
    fibre := (B.cross Y l).fibre.imp ((surface Y ⊤).congr <| add_mem · mem) ((surface Y ⊤).congr <| add_mem · mem)
    fast := (B.cross Y l).fast.imp_right (.imp_right (.imp_right (le_add_of_le_of_nonneg · (B.cross Y l).z_nonneg)))
    apart := by rw [inf_eq_left.2 (B.cross Y l).z_nonneg]; exact inf_eq_right.2 (add_nonneg (B.cross Y l).nonneg (B.cross Y l).z_nonneg) }

theorem takes_empty {I J : Type} {φ : I → P → ℝ} {u : J → P → ℝ} (x : ∀ i, -φ i ≤ B.A) (y : ∀ j, (B.cross Y l).Divides (B.cross Y l).U (u j)) (zero : v = 0) (s t) :
    (B.empty Y l).Takes φ s u v t := by
  subst zero
  replace x (i) := neg_le_iff_add_nonneg'.1 ((x i).trans ((B.le_poles Y l).trans (B.le_chart Y l)))
  have z := (B.cross Y l).z_nonneg
  have le (i) : (B.cross Y l).z ≤ 1 • (φ i + ((B.cross Y l).A + (B.cross Y l).z)) := by rw [one_smul, ← add_assoc]; exact le_add_of_nonneg_left (x i)
  exact ⟨.of_forall fun _ _ h => (lt_irrefl _ h).elim, fun i => ⟨1, one_pos, z.trans (le i)⟩, fun i _ => ⟨1, one_pos, le i⟩, ⟨1, one_pos, nsmul_nonneg (add_nonneg le_rfl (B.empty Y l).nonneg) _⟩,
    fun j => (y j).imp fun c => .imp_right fun h => ((B.cross Y l).U_nonneg.trans h).trans (nsmul_le_nsmul_right (add_le_add (zero_add _).ge (le_add_of_nonneg_right z)) c)⟩

theorem fibre_empty (pos : 0 < Λ) : (B.empty Y l).Divides 0 (-τ.ord T.ξ) := ⟨1, one_pos, nsmul_nonneg (le_neg_add_iff_le.2 <| le_add_of_nonneg_of_le (B.cross Y l).nonneg <|
  le_trans (b := (-τ.ord T.ξ)⁺ - -τ.ord T.ξ) (by rw [sub_neg_eq_add]; exact le_add_of_nonneg_left (posPart_nonneg _)) (le_self_nsmul (sub_nonneg.2 (le_posPart (-τ.ord T.ξ))) pos.ne')) _⟩

theorem framed_empty : (B.empty Y l).Framed (-τ.ord B.slow) (Λ • -τ.ord T.ξ) (τ.fn Y T.ξ ^ Λ) :=
  { B.framed Y l with slow := le_add_of_le_of_nonneg (B.framed Y l).slow (B.cross Y l).z_nonneg }

theorem holds_empty {π : Pencils Y} (h : π.Holds (B.cross Y l)) : π.Holds (B.empty Y l) := by
  obtain ⟨⟨t, fast⟩, L, convex, s, den⟩ := And.intro h.fast h.den
  refine ⟨h.chart.imp fun _ k => k.trans (nsmul_le_nsmul_right (le_add_of_nonneg_right (B.cross Y l).z_nonneg) _), h.fast,
    ⟨_, Divisors.add_mem convex (B.cross Y l).fast.2.1, s + t, le_of_eq_of_le (by dsimp only; abel) ((add_le_add den fast).trans (add_smul ..).ge)⟩, 0, by simp⟩

end Foot

theorem area_eq {Y : X.Over} (π : Pencils Y) (vol : X.vol = Tests.volume) : π.area = Wild.Base.dot π.u⁺ π.v⁺ := by
  have := π.vol; simp only [vol, Wild.Base.volume_eq] at this
  have x := this 1 1; have y := this 1 0; have z := this 0 1
  simp [Wild.Base.dot_comm π.v⁺ π.u⁺] at x y z; linarith

variable {P' : Type} [Divisors P'] {Y : X.Over} {b : Far.Scales.Band P'} {ord : E →+ P' → ℝ} {x : Bool → Far.Scales.Point b} {o N : ℕ} [Grand.HasField o]
  [IsPrincipalIdealRing (𝓞 (Grand.Fld o))] [NeZero o] [NeZero N] [Graph.IsGauss (Grand.Fld o)] {G : Tests.Hecke.Good o N} {pr : P' → Graph.Pair o} {guides : Finset (Option ℝ)}

structure Leads {r : Line.PrimeToPointPath Y Ω ord τ.ord x} (ν : r.Node G pr guides) (B : Foot T τ) : Prop where
  cuts : T.Cuts ord b.V b.z
  covers (p : P') : 0 < b.V p → ∀ i, ord T.y p ≤ ord (T.u i) p + T.K * b.z p
  onto (p : P) : ∃ q, ∀ φ : Ω, ord φ q = τ.ord φ p
  finite : ∃ C u v, x false = .finite C u v
  leg : ∃ i, ∃ m : ℕ, b.z ≤ m • (ord (r.φ false i))⁻
  curve (n j) : r.u n j ∈ Set.range T.u
  fibre : r.t = -T.ξ
  regular (i) : -τ.ord (r.φ false i) ≤ B.A
  nil : ∀ i ∈ r.s false, Passes T τ (τ.ord (r.φ false i))
  holds (n : ℕ) {Λ} (l : B.K ≤ Λ) : 0 < Λ → (ν.legs n).Holds (B.cross Y l)
  last (n : ℕ) : (ν.legs n).Holds (r.X n)
  flat : Boxes.Flattens B.A

end FormsAsCovers.Summit.Far.Steady
