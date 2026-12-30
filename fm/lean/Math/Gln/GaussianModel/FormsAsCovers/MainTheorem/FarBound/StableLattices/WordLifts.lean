import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.SimplicityRates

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

variable {P P' ι K Φ κ B I E : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n L : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  [Grand.Variety.Serves K Φ] {D : Degrees K Φ} {Q : Set GaussianFoundations.Site} [Fintype κ] {a : ℕ → ℝ} {c ε C : ℝ}

local notation "𝐀" => X'.self.all.rich H'

namespace Pairing
variable (π : Line.Pairing κ I E n L k D Q a c ε) (w : κ → B → ℤ) {N : Type} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] {φ : Φ →+* Module.End 𝒱.R N}
  {U : Words.Pair N 𝒱} {m e : ℝ} (𝓒 𝓓 : Set Φ)

abbrev charts := ⋃ p, (π.far p).D.charts

structure IsGlobal : Prop where
  mem {q : Frac 𝐀} : q.1 ∈ π.charts → (π.ξ' q).1 ∈ 𝓒
  has {𝒱 : FormsAsCovers.Bound.Flat.Values} {Y : (X'.self.all.axes H').Mod 𝒱.R} : Lift.Inv π.charts Y →
    (∀ ⦃q : Frac 𝐀⦄ ⦃j : ℕ⦄, q.1 ∈ π.charts → (π.ξ' q).1 ^ j ∈ 𝓓 → Kills (q.1.s q.2 ^ j) (𝟙 Y.obj)) →
    (∀ ⦃z⦄, ActsByAnnihilator k π.F' 𝓒 𝓓 z → Dom 𝐀 ((n : ℝ)⁻¹ • π.h') z.g → Kills z (𝟙 Y.obj)) → ∀ p, (π.far p).D.Has Y
  sum {𝒱 : FormsAsCovers.Bound.Flat.Values} {Y : (X'.self.all.axes H').Mod 𝒱.R} : (∀ p, (π.far p).D.Has Y) →
    ∑ p, ((Lift.charge π.h' Y).re + (π.far p).t 𝒱 Y) = ∑ j ∈ Ico 1 L, a j * Y.obj.chi (j • π.h')

theorem far_eq (p) : (π.far p).D.h = π.h' := by rw [(π.under p).eq, π.sums.deg, ← π.below.eq]

set_option maxHeartbeats 1000000 in
variable {π 𝓒 𝓓} in
theorem IsGlobal.far_word (h : π.IsGlobal 𝓒 𝓓) (p : HasRounds ι d d' L n C) (pos : 0 ≤ C) (far : (numbers d').N < L ∧ L ≤ n) (m0 : 0 ≤ m) (small : ε * m ≤ e)
    (good : IsGood 𝓒 π.F' π.ρ'.list 𝓓 m (3 * e) φ U) : letI Z := U.ops (φ <| π.top.arrow ·); letI R := ruleOf π.far w; letI η := pencilLiftConstant κ d' L a * (8 * C + 2) * e
    |R.len Z - c * m| ≤ η ∧ R.LiftContinuousAt (3 * R.C) η Z.type ∧ ∃ Y, π.ρ'.Rounds π.T m (C * (π.δ / (π.T : ℕ) * m + 3 * e)) φ U π.charts π.ξ' L Y ∧
      ∀ p, Nonempty ((π.far p).D.Near Z.spaces.e Y (4 * C * e)) := by
  have sub : π.charts ⊆ π.𝒰 := Set.iUnion_subset (π.under · |>.sub.2)
  obtain ⟨Y, q⟩ := p π.ρ' π.long.2 (𝒰 := π.charts) (ξ := π.ξ') good.word m0 good.generic ⟨fun m => good.sends _ (h.mem m),
    fun m => by rw [(Set.mem_iUnion.1 m).elim fun p => π.same p, π.below.act]; exact π.ratio (sub m)⟩ fun c m => π.narrow.2 c (sub m)
  have le := π.error_le pos m0 small
  have has := h.has q.inv (fun _ _ m z => q.nil m (good.kills _ z)) fun _ z dom => q.kill good.word dom (free_eq_zero _ (z.act good π.ρ'))
  rw [π.top_eq.2]
  let Z := U.ops (φ <| π.ρ'.arrow π.T π.ξ' ·)
  have car : Carries _ π.h' _ _ Z.spaces.e := (spaces_ops U (φ <| π.ρ'.arrow π.T π.ξ' ·) ▸ q.carries.some :).mono le
  have reg (j m) := (le_of_add_le_of_nonneg_left (q.reg j m) (kerLen_nonneg ..)).trans le
  have near (i) : (π.far i).D.Near Z.spaces.e Y (4 * C * e) := by
    rw [← π.far_eq i] at car reg
    exact ⟨car.fst, car.snd, has i, fun j m => reg j (Icc_subset_Ico_right far.1 m), car.row, car.sec, fun x m => car.frac x (Set.mem_iUnion_of_mem i m),
      ⟨by rw [len_cokernel]; exact sub_le_iff_le_add'.2 car.first, by rw [len_cokernel]; exact sub_le_iff_le_add'.2 car.second⟩, car.inj⟩
  have weighs : Weighs (pencilLiftConstant κ d' L a * (4 * C * e)) ((∑ j ∈ Ico 1 L, a j * π.ρ'.weight π.T j) * m) (π.ρ'.weight π.T 1 * m) π.far w Z := by
    simp only [sum_mul, mul_assoc (a _)]
    exact weighs_of w (x := (π.ρ'.weight π.T · * m)) π.far_eq (Set.subset_iUnion (π.far · |>.D.charts)) h.sum far.1 has car fun j m =>
      ⟨reg j m, by simpa only [Ray.weight, mul_assoc] using (q.len j (Ico_subset_Icc_self m)).trans le⟩
  have one := one_le_pencilLiftConstant (K := κ) (r := d') (L := L) a; have z := (mul_nonneg π.nonneg m0).trans small
  refine ⟨(weighs.abs_le w m0 (π.weight_le far)).trans ?_, weighs.ruleCondition.weaken (by positivity) (by positivity) le_rfl (by rw [← mul_assoc]; gcongr _ * ?_ * _; linarith only [pos]),
    Y, q, fun i => ⟨near i⟩⟩
  grw [mul_assoc _ ε, small]; exact le_of_eq (by ring)

end Pairing
end FormsAsCovers.Summit.Far.Line
