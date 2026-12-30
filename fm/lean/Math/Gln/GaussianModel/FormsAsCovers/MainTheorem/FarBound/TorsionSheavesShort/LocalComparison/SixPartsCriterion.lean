import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.CriterionProof
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.UniformSimplicity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.FractionsOnBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Pencils

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far

open RamanujanBound Transport Filter
open GaussianFoundations.Laurent (OpField Lies)
open QuaternionForms (moveHom exists_move_eq)
open Grand.Limit (Divisors)
open Lift (Frac numbers)
open Lift.Worlds (ruleOf)
open scoped NNReal

open Wild.Base Boxes in
theorem Boxes.areReached {P : Type} [Graph.Meets 1 P] {M : Model P 2} {Y : M.Over} {u v w e f x ξ γ} {R : ℕ → Cross (surface Y ⊤) f} {X : ℕ → Cross (surface Y ⊤) e}
    (h : ∀ j, (R j).Framed u v ξ) (k : ∀ j, (X j).Framed u w γ) (s : ∀ j, (R j).Shares (X j)) (vol) (slow : Wild.Base.IsMonomial Y u x) (meet) (narrow : ∃ a, ∀ j, (X j).width ≤ a) :
    letI ρ j := (h j).reference vol slow meet; AreReached ρ X ∧ AreReached ρ (ρ · |>.cross) :=
  have first : AreReached (fun j => (h j).reference vol slow meet) X := ⟨fun _ => rfl, fun j => (h j).reaches vol slow meet (k j) (s j), narrow⟩
  ⟨first, fun _ => rfl, fun j => (h j).reaches_self vol slow meet, narrow.imp fun _ l j => (first.width j).trans_le (l j)⟩

namespace Line

variable {P P' P₀ ι V K Φ E J : Type} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ] [Grand.Variety.Serves K Φ] {Λ₀ : Degrees K Φ} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι]
  [DecidableEq ι] {d d' N M : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex}
  [Fintype V] {deg : V → Deg H} {L : Levels f.lines H H'} (z : Sizes d d' (Fintype.card ι)) {F : Λ₀.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (ρ : Ray N deg (L.fits.mid L.h) F) [AddCommGroup E]
  [Module ℚ E] [Countable E] (σ : Scalars f E F.act) {C : ℝ≥0}

theorem HasPencils.areSimple_sixPartsOrZero {e : ℝ} (p : HasPencils ι d d' M N e) (e0 : 0 ≤ e) (far : (numbers d').N < M) (late : ∀ᶠ n in atTop, L.Late z n) (wide : 3 * (N + 2) ≤ 16 * (z.M : ℕ))
    {Λ : ℕ → Degrees K Φ} (tame : ∀ j, (Λ j).IsTame F.ring) {φ : J → σ.Ω} {core s} (c : Lift.PointClass X'.self.all core L.h (σ.ord <| φ ·) (σ.roots φ) s (N : ℝ)⁻¹)
    (le : ∀ n, L.pol n - c.D.h ∈ (X'.self.all.rich H').nef) (regular : ∀ j i, σ.IsRegular (Λ j) ((c.k : ℚ)⁻¹ • φ i : σ.Ω)) {𝒩 : Set Φ}
    (scalar : ∀ j, ∀ x ∈ 𝒩, Lies ∅ x ∧ ∃ c, x ∈ (Λ j).sec c) (nil : ∀ i ∈ s, (σ.χ ((c.k : ℚ)⁻¹ • φ i : σ.Ω)).1 ∈ 𝒩) (big : 18 * Lift.huge d' ≤ C) (t : ℕ → _)
    (w : Fin 3 × Bool → Fin 3 × Bool → ℤ) :
    Boxes.AreSimple (ρ.const (Fin 3 × Bool) M z (Lift.coefficient d')) C Λ 𝒩 F.ring (fun n j => ρ.arrows z n (σ.value (Λ j)))
      fun n => ruleOf (Lift.sixPartsOrZero (c.D.raise (L.pol n) (le n)) (t n)) w := by
  refine p.areSimple z ρ e0 far late wide tame (𝒰 := c.D.charts) (fun n j => Scalars.areLocal (F := F.chart (tame j)) σ c (by simpa only [c.eq] using le n) (regular j)) _
    (.of_forall fun n => c.sums (le n) _ _ far le_rfl) scalar (fun j => Set.forall_mem_image.2 fun i m => ⟨c.charts.ge ⟨i, rfl⟩, ?_⟩) (by norm_num; linarith)
  rw [(σ.represents_fraction_of_n_eq_two (c.pencil i).two (c.pencil i).is).value (regular j i)]; exact nil i m

omit [Grand.Variety.Serves K Φ] in
theorem Ray.arrows_cases (far : d' + 1 ≤ N ∧ (numbers d').b ≤ N) (Λ Λ' : Degrees K Φ) (n a) : letI x := ρ.arrows z n (σ.value Λ) a
    x = ρ.arrows z n (σ.value Λ') a ∧ x ∈ F.ring ∨ (∃ c, x ∈ Λ.sec c) ∧ Lies ∅ x := by
  by_cases frac : ∃ q, a = .frac q
  · obtain ⟨q, rfl⟩ := frac
    exact .inr ⟨σ.value_mem q, ∅, le_rfl, by simp, fun γ _ => FormsAsCovers.Near.Lift.fixed_of_central (σ.value _ q).2 γ⟩
  have same (ξ ξ') : ρ.arrows z n ξ a = ρ.arrows z n ξ' a := by cases a; exacts [rfl, rfl, (frac ⟨_, rfl⟩).elim]
  refine .inl ⟨same .., same 1 _ ▸ ?_⟩
  obtain ⟨_, _, _, m, e⟩ | ⟨_, e⟩ := (ρ.level F.isRing.tame n).arrow_cases (T := z.period n) (ξ := 1) far a <;> rw [Ray.arrows, e]
  exacts [F.mem m, F.ring.one_mem]

theorem decides [Algebra ℚ Φ] {S : Boxes.Surface K Φ P₀} {r D₀ g c 𝒩₀ 𝒩} {R : ℕ → Boxes.Reference S r D₀} {Z : ℕ → Boxes.Cross S g} {B : Type} [Fintype B] {π : Fin 3 ↪ B}
    {w : B → B → ℤ} (bits : ∀ k b, w k b = 0 ∨ w k b = 1)
    {parts₀ parts : ℕ → B → Lift.Worlds.Part (X'.self.all.rich H')} (pos : 0 < c) (reach : Boxes.AreReached R Z ∧ Boxes.AreReached R (R · |>.cross))
    (kills : ∀ j, (R j).cross.Kills r D₀ 𝒩₀ ∧ (Z j).Kills r D₀ 𝒩) (tame : ∀ j, (R j).cross.degrees.IsTame F.ring) (far : d' + 1 ≤ N ∧ (numbers d').b ≤ N) :
    letI a₀ n j := ρ.arrows z n (σ.value (R j).cross.degrees); letI a n j := ρ.arrows z n (σ.value (Z j).degrees)
    letI R₀ n := ruleOf (parts₀ n) w; letI R₁ n := ruleOf (parts n) w
    Boxes.AreSimple c C (R · |>.cross.degrees) 𝒩₀ F.ring a₀ R₀ → Boxes.AreSimple c C (Z · |>.degrees) 𝒩 F.ring a R₁ → Boxes.AreTied C R (R · |>.cross) F.ring a₀ a₀ R₀ R₀ →
      Boxes.AreTied C R Z F.ring a₀ a R₀ R₁ → Boxes.Dominated c R F.ring a₀ R₀ π → Boxes.Decides c r D₀ Z 𝒩 F.ring a R₁ π := fun h₀ h tied₀ tied null => by
  refine Boxes.decides pos h₀ h reach.2 reach.1 kills tame (fun n j => ρ.arrows_cases z σ far _ _ n) tied₀ tied null fun _ _ _ _ Y o m one => ?_
  obtain ⟨n, e⟩ | ⟨n, e⟩ := m <;> exact Lift.Worlds.rank_idem e.symm one fun _ _ => bits ..

end Line

end FormsAsCovers.Summit.Far
