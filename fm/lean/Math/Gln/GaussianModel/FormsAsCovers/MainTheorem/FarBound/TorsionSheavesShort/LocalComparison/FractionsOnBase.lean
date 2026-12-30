import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointClass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.SimpleFamilies

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology
open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors)
open Lift (Frac)
open scoped Grand.GradedComplexes

variable {P P' ι V K Φ E J : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {Λ : Degrees K Φ} {deg : V → Deg H} [AddCommGroup E] [Module ℚ E] [Countable E] {act : V → V → X.self.Fn →+ Φ}

local notation "𝐀" => X'.self.all.rich H'

structure Scalars (f : Product ι X X') (E : Type) [AddCommGroup E] [Module ℚ E] (act : V → V → X.self.Fn →+ Φ) where
  χ : AddChar E (Submonoid.center Φ)
  Ω : Submodule ℚ E
  ord : E →+ P' → ℝ
  unit (φ) : ord φ ∈ Grand.Limit.units P'
  x : Ω → X'.self.Ring
  one : x 0 = 1
  monomial (φ : Ω) : Lift.IsMonomial X'.self.all (ord φ) (x φ)
  ratio (φ : Ω) (v w t t') : act v w (t * f.lower (X'.self.fn (x φ)) * t') = χ φ * act v w (t * t')

namespace Scalars
variable (σ : Scalars f E act)

def nth : ℕ → E := (exists_surjective_nat E).choose

def exponent (q : Frac 𝐀) : E := if q.1.n ≤ 2 then (Classical.epsilon fun φ : σ.Ω => q.RepresentsFunction (σ.x φ)).1 else nth (q.1.n - 3)

open Classical in
variable (Λ) in
def value (q : Frac 𝐀) : Submonoid.center Φ := if ∃ c, (σ.χ (σ.exponent q)).1 ∈ Λ.sec c then σ.χ (σ.exponent q) else ⟨0, Set.zero_mem_center⟩

theorem value_mem (q : Frac 𝐀) : ∃ c, (σ.value Λ q).1 ∈ Λ.sec c := by
  unfold value; split_ifs with h; exacts [h, ⟨0, by simpa using Λ.const 0 0⟩]

variable (Λ) in
def IsRegular (φ : E) : Prop := ∃ c, (σ.χ φ).1 ∈ Λ.sec c

def HasCharacterValue (q : Frac 𝐀) (φ : E) : Prop := σ.χ (σ.exponent q) = σ.χ φ

variable {σ} in
theorem HasCharacterValue.value {q : Frac 𝐀} {φ} (h : σ.HasCharacterValue q φ) (m : σ.IsRegular Λ φ) : σ.value Λ q = σ.χ φ := by rw [Scalars.value, show σ.χ _ = _ from h]; exact if_pos m

variable (H') in
theorem exists_hasCharacterValue (φ : E) : ∃ q : Frac 𝐀, σ.HasCharacterValue q φ := by
  obtain ⟨m, rfl⟩ := (exists_surjective_nat E).choose_spec φ
  refine ⟨⟨⟨1, fun _ : Fin (m + 3) => 1, fun _ => rfl, fun i => ⟨0, Ideal.subset_span ⟨0, (pow_zero _).symm⟩⟩, zero_mem _⟩, 0⟩, congrArg σ.χ ?_⟩
  simp [exponent, nth]

variable {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (σ : Scalars f E F.act)

theorem represents_fraction_of_n_eq_two {q : Frac 𝐀} {φ} (two : q.1.n = 2) (h : q.RepresentsFunction (σ.x φ)) : σ.HasCharacterValue q φ := by
  have k := Classical.epsilon_spec (p := fun φ : σ.Ω => q.RepresentsFunction (σ.x φ)) ⟨φ, h⟩
  have e := (X'.self.all.value_of k.2.2.1).symm.trans ((congrArg X'.self.all.value (k.2.2.2.symm.trans h.2.2.2)).trans (X'.self.all.value_of h.2.2.1))
  have sum (ψ : σ.Ω) : (σ.χ ψ).1 = ∑ v, F.act v v (1 * f.lower (X'.self.fn (σ.x ψ)) * 1) := by simp only [σ.ratio, ← Finset.mul_sum]; simp [F.sum_one]
  rw [HasCharacterValue, exponent, if_pos two.le, Subtype.ext_iff, sum, sum, e]

abbrev roots (φ : J → σ.Ω) (j : J) (k : ℕ) : X'.self.Ring := σ.x ((k : ℚ)⁻¹ • φ j)

theorem ord_smul (t : ℚ) (φ : E) : σ.ord (t • φ) = (t : ℝ) • σ.ord φ := by rw [map_rat_smul, Rat.cast_smul_eq_qsmul]

theorem isMonomial_roots (φ : J → σ.Ω) (j) (k : ℕ) : Lift.IsMonomial X'.self.all ((k : ℝ)⁻¹ • σ.ord (φ j)) (σ.roots φ j k) := by
  simpa [ord_smul] using σ.monomial ((k : ℚ)⁻¹ • φ j)

theorem ratio_of_is {q : Frac 𝐀} {φ} (h : q.RepresentsFunction (σ.x φ)) (v w t t') :
    F.act v w (t * f.low H' (q.1.s q.2).x * t') = σ.χ φ * F.act v w (t * f.low H' q.1.u.x * t') := by
  have one : f.low H' q.1.u.x = 1 := by
    rw [h.2.1, form_x h.1]; exact (congrArg (f.lower.comp X'.self.fn) (X'.self.all.value_of (X'.self.all.one h.1))).trans (RingHom.map_one _)
  rw [one, mul_one, h.2.2.2, ← σ.ratio]
  exact congrArg (fun s => F.act v w (t * f.lower (X'.self.fn s) * t')) (X'.self.all.value_of h.2.2.1)

theorem areLocal {φ : J → σ.Ω} {C h s g} (c : Lift.PointClass X'.self.all C (H := H') h (σ.ord <| φ ·) (σ.roots φ) s (n : ℝ)⁻¹) (le : g - h ∈ (𝐀).nef)
    (regular : ∀ j, σ.IsRegular Λ ((c.k : ℚ)⁻¹ • φ j : σ.Ω)) : AreLocal n f g F c.D.charts (σ.value Λ) := by
  have key {q : Frac 𝐀} (m : q.1 ∈ c.D.charts) : ∃ ψ, q.RepresentsFunction (σ.x ψ) ∧ σ.value Λ q = σ.χ ψ := by
    obtain ⟨_, i⟩ := q; obtain ⟨j, (rfl : (c.frac j).1 = _)⟩ := c.charts.le m
    obtain rfl | is := (c.pencil j).other i
    · exact ⟨_, (c.pencil j).is, (σ.represents_fraction_of_n_eq_two (c.pencil j).two (c.pencil j).is).value (regular j)⟩
    rw [← σ.one] at is
    exact ⟨_, is, (σ.represents_fraction_of_n_eq_two (q := ⟨_, i⟩) (c.pencil j).two is).value ⟨0, by simpa using Λ.const 0 1⟩⟩
  refine ⟨c.charts ▸ Set.forall_mem_range.2 fun j => ((c.small j).add (.zero ((𝐀).nef.smul_mem (inv_nonneg.2 n.cast_nonneg) le))).congr (by module) (add_zero _),
    fun _ => σ.value_mem _, fun m => ?_⟩
  obtain ⟨ψ, is, e⟩ := key m
  rw [e]; exact σ.ratio_of_is is

end Scalars
end FormsAsCovers.Summit.Far.Line
