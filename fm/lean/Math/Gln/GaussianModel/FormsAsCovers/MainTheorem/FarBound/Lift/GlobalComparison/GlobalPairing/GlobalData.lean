import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GlobalPairing.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors)
open Grand.GradedComplexes (Kills)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers huge)
open Lift.Wider (widen Under HoldsOnQuotients localRule)
open Lift.Worlds (ruleOf)
open _root_.FormsAsCovers.Summit.Far.Wide (IsGood ActsByAnnihilator Fills)
open scoped Grand.GradedComplexes NNReal

variable {P P' ι K Φ κ I E G J V : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n N M : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  [Grand.Variety.Serves K Φ] {D : Degrees K Φ} {Q : Set GaussianFoundations.Site} [Fintype κ] {a : ℕ → ℝ} {c ε C : ℝ}

local notation "𝐀" => X'.self.all.rich H'

variable [AddCommGroup G] [Module ℚ G] [Countable G] [Fintype J] [NeZero d] [Algebra ℚ Φ] {L : Levels f.lines H H'} {z : Sizes d d' (Fintype.card ι)} {𝓓 : Set Φ} {𝔠 : Subring Φ}
  {F : D.Frame fun v w => sectionsOfDegree X H (centred N (L.fits.mid L.h) w - centred N (L.fits.mid L.h) v)} (σ : Scalars f G F.act) (ρ : Ray N (centred N (L.fits.mid L.h)) (L.fits.mid L.h) F)
  (μ : Torus G X)

structure _root_.FormsAsCovers.Summit.Far.Words.Letters.KeepRows {A : Type} {Λ : Degrees K Φ} {sec : Fin (4 * N + 1) → _ → AddSubgroup X.self.Fn} (low : Words.Letters A I E D Q) (F : Λ.Frame sec) :
    Prop where
  sites : low.S = F.S
  ring : low.ring = F.ring
  rises (i : I ⊕ E) : Wide.Rises F Fin.val 0 (low.letter i)
  comm (i : I ⊕ E) (v w) : ∀ s ∈ sec v w, Commute (low.letter i).1 (QuaternionForms.move low.J (F.act v w s))

variable (𝔠) in
structure Scalars.IsNarrow (g : Deg H) (v : ℕ) where
  (A B : Deg H)
  polytope : μ.IsPolytope A σ.Ω ∧ μ.IsPolytope B σ.Ω
  pos : 0 ≤ A.1 ∧ 0 ≤ B.1
  le : g.1 ≤ (A + B).1
  linear : ∀ φ ∈ σ.Ω, ∀ v w t, F.act v w (t * X.self.embed (μ.x φ)) = F.act v w t * σ.χ φ
  narrow (k : ℕ) : ∀ φ ∈ μ.monomials σ.Ω (k • A.1), (σ.χ φ).1 ∈ D.sec (k * v)
  contracted (k : ℕ) : ∃ c, ∀ φ ∈ μ.monomials σ.Ω (k • B.1), (σ.χ φ).1 ∈ 𝔠 ∧ (σ.χ φ).1 ∈ D.sec c

namespace Scalars.IsNarrow
variable {σ μ} {g : Deg H'} {v : ℕ} (h : σ.IsNarrow 𝔠 μ (L.fits.mid g) v)

abbrev widths := (μ.widths σ.Ω σ.χ h.pos.1).times (μ.widths σ.Ω σ.χ h.pos.2)

theorem subset (k) : ∃ c, h.widths.of k ⊆ D.sec c := let ⟨c, l⟩ := h.contracted k
  ⟨k * v + c, by rintro _ ⟨_, ⟨_, a, rfl⟩, _, ⟨_, b, rfl⟩, rfl⟩; exact D.mul (h.narrow k _ a) (l _ b).2⟩

variable (row : ∀ j : ℤ, |j| ≤ N → (ρ.row j).1 = j + N) (big : 0 < X.vol (L.fits.mid L.h)) (pos : 0 ≤ g.1)

include row big pos in
theorem widens : Wide.Widens (L.fits.mid g) h.widths ρ := Torus.widens σ.χ ρ row (L.fits.ample (Y := X.self) L.ample) big h.linear h.polytope.1 h.polytope.2 h.pos.1 h.pos.2
  ⟨fun _ => pos _, h.le⟩ fun k => (h.subset k).imp fun _ l => ⟨1, by simp, by simpa using! l⟩

abbrev ray (n : ℕ) : Ray N _ (L.fits.mid (L.pol n + g)) (h.widens ρ row big pos).frame := (h.widens ρ row big pos).ray.cast (by rw [map_add, L.mid_pol])

def letters (n : ℕ) (T : ℕ+) (far : (numbers d').b ≤ N) {ξ : Frac 𝐀 → Submonoid.center Φ} (scalar : ∀ q, ∃ c, (ξ q).1 ∈ D.sec c) {low : Words.Letters (Lift.Sym 𝐀) I E D Q} (k : low.KeepRows F) :
    Words.Letters (Lift.Sym 𝐀) I E D Q := (h.widens ρ row big pos).letters low ⟨k.sites, k.ring⟩ k.rises k.comm ((h.ray ρ row big pos n).arrow T ξ)
  fun s => (Ray.arrow_cases _ (by have := (numbers d').wide; omega) s).imp_right fun ⟨q, e⟩ => e ▸ ⟨(ξ q).2, scalar q⟩

end Scalars.IsNarrow

set_option maxHeartbeats 1000000 in
theorem exists_global {φ : J → σ.Ω} {core s} (c : Lift.PointClass X'.self.all core L.h (σ.ord <| φ ·) (σ.roots φ) s (N : ℝ)⁻¹) (Γ : σ.GlobalClass N H' D 𝓓)
    (sizes : (numbers d').N < M ∧ M ≤ N ∧ huge d' ≤ N ∧ 3 * (N + 2) ≤ 16 * (z.M : ℕ)) (late : L.Late z n) (deep : relativeErrorConstant ι κ d' N M a ≤ 2 ^ n)
    {g : Deg H'} (eq : Γ.S.h = L.pol n + g) (ample : IsAmple 𝐀 (L.h + g)) (slope : ∀ e, f.lines.slope (L.h + g).1 e ≤ 2 ^ n)
    (flat : 0 ≤ g.1 ∧ ∃ m : ℕ, g.1 ≤ m • ∑ j, (Sum.elim c.frac (Sum.elim Γ.frac Γ.wall) j).1.u.g.1) (small : ∀ j, Dom 𝐀 ((N : ℝ)⁻¹ • Γ.S.h) (c.frac j).1.u.g)
    (regular : ∀ j, σ.IsRegular D ((c.k : ℚ)⁻¹ • φ j : σ.Ω)) (central : 𝓓 ⊆ Submonoid.center Φ) (nil : ∀ j ∈ s, ∃ i : ℕ, (σ.χ ((c.k : ℚ)⁻¹ • φ j : σ.Ω)).1 ^ i ∈ 𝓓)
    [Nonempty κ] {near far : κ → Lift.Worlds.Part 𝐀} (parts : ∀ p, (near p).D.charts = c.D.charts ∧ (far p).D = Γ.S) (sums : Sums M (L.pol n) c.D.charts near a (c.frac '' s))
    {u : ℝ} (tiny : u ∈ Set.Icc 0 (huge d')⁻¹ ∧ u ≤ 1 / 2 ^ n) (close : ∀ p 𝒱 Y, (near p).D.Has Y → (far p).D.Has Y → Lift.charge Γ.S.h Y = Lift.charge (L.pol n) Y →
      |(near p).t 𝒱 Y - (far p).t 𝒱 Y| ≤ u * size (L.pol n) Y)
    {v} (h : σ.IsNarrow 𝔠 μ (L.fits.mid g) v) (row : ∀ j : ℤ, |j| ≤ N → (ρ.row j).1 = j + N) (big : 0 < X.vol (L.fits.mid L.h)) {ξ : Frac 𝐀 → Submonoid.center Φ}
    (scalar : ∀ q, ∃ c, (ξ q).1 ∈ D.sec c) (same : ∀ q : Frac 𝐀, q.1 ∈ Γ.S.charts → ξ q = σ.value D q) {low : Words.Letters (Lift.Sym 𝐀) I E D Q} (k : low.KeepRows F)
    (arrows : low.arrow = ρ.arrows z n (σ.value D)) (le : (numbers d').b ≤ N) :
    ∃ π : Pairing κ I E N M L.fits D Q a (ρ.const κ M z a) (relativeErrorConstant ι κ d' N M a / 2 ^ n), π.low = low ∧ π.top = h.letters ρ row big flat.1 n (z.period n) le scalar k ∧
      π.near = near ∧ π.far = far ∧ π.𝓓 = 𝓓 ∧ π.ξ' = ξ ∧ ActsByAnnihilator L.fits π.F' = ActsByAnnihilator L.fits F ∧ Cone.Extends D low.ring π.top.ring 𝔠 (4 * N * v) := by
  have wide := (numbers d').wide
  obtain ⟨π, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := exists_pairing σ ρ c Γ sizes late deep eq ample slope flat small regular central nil parts sums tiny close (h.ray ρ row big flat.1 n) ⟨rfl, rfl, rfl⟩
    (fun e => by have x := row (d' + 1 : ℕ) (by rw [abs_le]; omega); rw [e, row _ (by rw [abs_le]; omega)] at x; omega)
    (Subring.closure_le.2 fun _ ⟨k, x, m, r, y, i, e⟩ => e ▸ Subring.mul_mem _ (le_sup_left (α := Subring Φ) ⟨Wide.mem_of_rises m fun _ _ l => r _ _ (by omega), m⟩)
      (le_sup_right (α := Subring Φ) (Subring.subset_closure ⟨h.widths.central i, (h.subset k).imp fun _ l => l i⟩))) (ξ := ξ)
    (top := h.letters ρ row big flat.1 n (z.period n) le scalar k) ⟨k.ring, arrows⟩ ⟨rfl, rfl⟩ same ⟨rfl, fun _ => rfl⟩ k.comm
  refine ⟨π, e₁, e₂, e₃, e₄, e₅, e₆, e₇, ?_⟩
  rw [k.ring, e₂]
  exact extends_times ρ (fun k => Set.image_subset_iff.2 (h.narrow k)) fun k => Set.image_subset_iff.2 fun _ m => ((h.contracted k).choose_spec _ m).1

end FormsAsCovers.Summit.Far.Line
