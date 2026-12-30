import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.LiftsNearGlobalTest

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Tests.Filtration Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers)
open scoped Grand.GradedComplexes
open Grand.GradedComplexes (Kills)
open Grand.Limit (IsConvex)
open Lift (huge huge_pos lean partAlongDirection)
open Lift.Wider (Walled gap Bonds)
open Far.Scales (Lies)
open FormsAsCovers.Bound.Flat (Values)

section
variable {𝒱 : Values} {N : Type} [AddCommGroup N] [Module 𝒱.R N] {W : Words.Pair N 𝒱} {f g : Module.End 𝒱.R N}

theorem Sends.power (h : Sends W W f) : ∀ n : ℕ, Sends W W (f ^ n) ∧ isoError (onPairs W W (f ^ n)) ≤ n * isoError (onPairs W W f)
  | 0 => have k : Sends W W (f ^ 0) := ⟨le_rfl, le_rfl⟩; ⟨k, by rw [onPairs_id k (by simp), isoError_of_isIso]; simp⟩
  | n + 1 => let ⟨k, l⟩ := h.power n
    ⟨h.comp k, (congrArg isoError (h.comp_eq k)).ge.trans ((isoError_comp ..).trans (by push_cast; linarith))⟩

theorem Sends.commutes (h : Sends W W f) (c : Commute f g) : onPairs W W g ≫ onPairs W W f = onPairs W W f ≫ onPairs W W g := by
  by_cases k : Sends W W g
  · rw [h.comp_eq k, k.comp_eq h]; exact congrArg _ c
  rw [show onPairs W W g = 0 from dif_neg k]; simp

end

def HasLands (ι : Type) [Fintype ι] [DecidableEq ι] (d d' n : ℕ) [NeZero d'] (C : ℝ) : Prop :=
  ∀ {P P' V K Φ J : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype V] [Fintype J] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H H'} {k : f.lines.Fits H H'} {Λ : Degrees K Φ} {deg : V → Deg H}
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {h T δ} (ρ : Ray n deg (k.mid h) F), IsLong n k h T δ →
  ∀ {𝒱 N} [AddCommGroup N] [Module (Values.R 𝒱) N] {φ} {W : Words.Pair N 𝒱} {m η θ ξ 𝒩 num den z} {j : ℕ} {γ : Fence J X'.self H'} {D : Lift.Support (X'.self.all.rich H')},
  letI A := X'.self.all.rich H'
  IsWord F φ W → 0 ≤ m ∧ 0 ≤ η → (∀ x ∈ ρ.list, IsGeneric φ W m η x) → θ ∈ Set.Icc 0 δ ∧ Dom A h (θ • k.ends) ∧ (θ • k.ends + θ • k.ends).1 ≤ h →
  (∀ p, 2 * n * γ.ν * γ.t.1 p ≤ θ * k.ends.1 p) → Ray.Acts f F φ W (insert (Sigma.fst z) D.charts) ξ →
  (∀ c ∈ insert z.1 D.charts ∪ .range (γ.q · |>.1), Dom A ((n : ℝ)⁻¹ • h) c.u.g) →
  Set.Finite 𝒩 ∧ (∀ q ∈ 𝒩, Sigma.fst q ∈ D.charts ∧ ∃ j : ℕ, W.hi ≤ W.lo.comap (φ (ξ q ^ j))) →
  (∀ Q : (X'.self.all.axes H').Mod 𝒱.R, (∀ q ∈ 𝒩, ∃ j : ℕ, Kills (q.1.s q.2 ^ j) (𝟙 Q.obj)) → D.Has Q) → Sends W W (φ (ξ den)) →
  (∀ i, Sends W W (φ (ξ (num i))) ∧ W.hi ≤ W.lo.comap (φ (ξ (num i) ^ γ.ν)) ∧ IsRatio f F (γ.q i) (ξ (num i)) (ξ den)) →
  ((γ.ν ^ Fintype.card J + 2) * (Fintype.card J * γ.ν) + j : ℕ) * isoError (onPairs W W (φ (ξ den))) ≤ η →
  γ.Lands h z num den j (C * (m + η)) (C * (δ / (T : ℕ) * m + η)) D (W.ops (φ <| ρ.arrow T ξ ·)).spaces

set_option maxHeartbeats 1600000 in
theorem eventually_lands (ι : Type) [Fintype ι] [DecidableEq ι] (d d' : ℕ) [NeZero d'] : ∃ C ≥ 1, ∀ᶠ n in atTop, HasLands ι d d' n C := by
  obtain ⟨L, A, A1, cleared⟩ := exists_cleared d'
  obtain ⟨B, B1, free⟩ := eventually_free ι d d' L
  refine ⟨A * (B + 1), by nlinarith, ?_⟩
  filter_upwards [cleared, free, eventually_ge_atTop (L + d' + 1 + (numbers d').b)] with n cleared free far
  intro P P' V K Φ J _ _ _ _ _ _ _ _ X X' f H H' k Λ deg F h T δ ρ long 𝒱 N _ _ φ W m η θ ξ 𝒩 num den z j γ D w ⟨m0, η0⟩ all narrow thin acts small nil has c a tiny
  obtain ⟨mem, dom, twice⟩ := narrow
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (X'.self.all.axes H') 𝔸 ∧ 𝔸.h = h := ⟨long.ample.axes, inferInstance, rfl⟩
  obtain ⟨E, carries, s⟩ := ρ.exists_scales (T := T) w ξ (by omega)
  have fair := free 𝔸 ρ long w m0 all mem dom
  have e0 : η ≤ δ / (T : ℕ) * m + η := le_add_of_nonneg_left (by have := long.mem.1; positivity)
  have e1 : δ / (T : ℕ) * m + η ≤ m + η := by grw [div_le_one_of_le₀ long.mem.2 (by simp), one_mul]
  generalize δ / (T : ℕ) * m + η = e at fair e0 e1 ⊢
  have pos := η0.trans e0; have less := e0.trans (le_mul_of_one_le_left pos B1)
  have more : A * (B * e) ≤ A * (B + 1) * e := by nlinarith only [A1, pos]
  replace tiny (i : ℕ) (l : i ≤ (γ.ν ^ Fintype.card J + 2) * (Fintype.card J * γ.ν) + j) :=
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (isoError_nonneg _)).trans tiny).trans less
  rw [show (W.ops (φ <| ρ.arrow T ξ ·)).spaces = ⟨spaceOf W, fun s => onPairs W W (φ (ρ.arrow T ξ s))⟩ from congrArg (Ops.mk _) (spaces_ops ..).symm]
  obtain ⟨Q, q⟩ := cleared (γ := γ) (𝔸 := 𝔸) (𝒰 := insert z.1 D.charts) (𝒩 := 𝒩) (num := num) (den := den) (Z := ⟨spaceOf W, fun s => onPairs W W (φ (ρ.arrow T ξ s))⟩)
    ⟨E, carries.mono (η0.trans less), fair, fun q i => ⟨⟨ξ q, acts.sends i⟩, ⟨q.1.deg _, fun a b => (s.ratio (x := ⟨ξ q, acts.sends i⟩) (y := 1)
      (fun _ _ _ _ => (one_mul _).trans (acts.ratio i ..)) a b).trans (by rw [E.map_one]; exact Category.id_comp _)⟩, s.comm ⟨ξ q, _⟩, fun i => (nil.2 q i).2.imp fun _ k => s.zero k⟩,
    ⟨ξ den, c⟩, s.comm ⟨ξ den, c⟩, fun i l a m => by
      refine le_trans ?_ (tiny _ le_self_add)
      rw [Nat.cast_mul, mul_assoc]; refine mul_le_mul (by simp) ((s.near _ (j := i) ?_).trans ?_) (isoError_nonneg _) (by positivity)
      · convert Ray.isAt (k := k) (h := 𝔸.h) (show i ≤ n by omega) using 1
        obtain rfl | rfl := List.mem_pair.1 m <;> simp
      exact (congrArg (isoError <| onPairs W W ·) (φ.map_pow (ξ den) _)).trans_le (c.power _).2,
    fun i => ⟨⟨_, (a i).1⟩, s.comm ⟨_, (a i).1⟩, s.zero (a i).2.1, s.ratio (a i).2.2⟩⟩
    long.ample ⟨m0, η0.trans less⟩ ⟨nil.1, fun q i => .inr (nil.2 q i).1⟩ small ⟨PointedCone.smul_mem _ mem.1 k.convex_ends, dom, twice⟩ thin
  have size : A * (m + B * e) ≤ A * (B + 1) * (m + η) := by grw [e1]; nlinarith only [A1, η0]
  obtain ⟨u, v⟩ := q.carries
  exact ⟨⟨_, _, Q, ⟨q.inv, q.nil, q.kill, (q.reg · · |>.trans more), q.small.imp (·.trans size) (·.trans size), q.ker.trans more, u.mono more, v⟩, le_rfl, has Q q.nil⟩,
    fun _ => c.commutes (((ξ den).2.comm _).map φ), ((tiny j le_add_self).trans (le_mul_of_one_le_left (η0.trans less) A1)).trans more⟩

end FormsAsCovers.Summit.Far.Line
