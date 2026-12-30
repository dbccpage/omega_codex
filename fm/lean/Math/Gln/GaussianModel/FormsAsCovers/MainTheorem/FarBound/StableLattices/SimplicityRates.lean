import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.ReferenceModules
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

variable {P P' ι K Φ κ B G V : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n N M : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  [Grand.Variety.Serves K Φ] {D : Degrees K Φ} {Q : Set GaussianFoundations.Site} [Fintype κ] {a : ℕ → ℝ} {c ε C : ℝ}

local notation "𝐀" => X'.self.all.rich H'

variable [Fintype V] {Λ : Degrees K Φ} {deg : V → Deg H} {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {L : Levels f.lines H H'} {z : Sizes d d' (Fintype.card ι)}
  (ρ : Ray N deg (L.fits.mid L.h) F) {parts : κ → Lift.Worlds.Part (X'.self.all.rich H')} (w : κ → B → ℤ)

theorem Levels.Late.abs_const_le (late : L.Late z n) (far : (numbers d').N < M ∧ M ≤ N) (wide : 3 * (N + 2) ≤ 16 * (z.M : ℕ)) (t : D.IsTame F.ring) :
    |factor κ d' M a ((ρ.level t n).weight (z.period n)) - ρ.const κ M z a| ≤ pencilLiftConstant κ d' M a * (Fintype.card ι * N / 2 ^ n) := by
  rw [show (ρ.const κ M z a : ℝ) = factor κ d' M a (ρ.limit z) from Real.coe_toNNReal _ (le_max_of_le_right (by have := Lift.C_pos (r := d'); unfold Ray.limit; positivity))]
  refine abs_factor_le far.1 fun j l => le_of_eq_of_le (congrArg _ (sub_mul ..).symm) ?_
  grw [abs_mul, abs_norm, GaussianFoundations.Laurent.rank_le_one, late.abs_share_le wide (l.trans far.2), mul_one]

theorem Weighs.abs_le {𝒱} {Z : Words.Ops _ 𝒱} {s : ℕ → ℝ} {e m} (h : Weighs e ((∑ j ∈ Ico 1 M, a j * s j) * m) (s 1 * m) parts w Z) (m0 : 0 ≤ m) (l : |factor κ d' M a s - c| ≤ ε) :
    |(ruleOf parts w).len Z - c * m| ≤ e + e + ε * m := by
  have := Lift.C_pos (r := d')
  refine (abs_sub_le _ (factor κ d' M a s * m) _).trans (add_le_add ((abs_sub_le ..).trans (add_le_add h.near ?_)) (by grw [← sub_mul, abs_mul, l, abs_of_nonneg m0]))
  rw [factor, max_mul_of_nonneg _ _ m0, abs_sub_comm, abs_of_nonneg (by simp), sub_le_iff_le_add', max_le_iff, div_mul_eq_mul_div, div_le_iff₀' (by positivity), mul_assoc _ (s 1)]
  exact ⟨le_add_of_nonneg_right ((abs_nonneg _).trans h.near), h.large⟩

set_option maxHeartbeats 800000 in
theorem HasPencils.simple_rate {E m η : ℝ} (p : HasPencils ι d d' M N E) (E0 : 0 ≤ E) (far : (numbers d').N < M ∧ M ≤ N) (late : L.Late z n) (wide : 3 * (N + 2) ≤ 16 * (z.M : ℕ))
    (tame : D.IsTame F.ring) {ξ 𝒰 𝒬} {𝒩 : Set Φ} (charts : AreLocal N f (L.pol n) (F.chart tame) 𝒰 ξ) (sums : Sums M (L.pol n) 𝒰 parts a 𝒬) (nil : ∀ q ∈ 𝒬, q.1 ∈ 𝒰 ∧ (ξ q).1 ∈ 𝒩)
    {C : ℝ≥0} (big : 3 * (Fintype.card κ * huge d') ≤ C) {Y : Words.Layout G _ B} (σ : Words.Setup D Y) (frame : σ.frame = F.ring) (arrow : σ.arrow = ρ.arrows z n ξ) (m0 : 0 < m)
    (lt : pencilLiftConstant κ d' M a * (4 * E + Fintype.card ι * N) / 2 ^ n * m < η) (k s) :
    ∀ᶠ W in Words.Lat.deep D {A | D.IsTame A} 𝒩 s, W.base.space.len ≤ m → σ.Simple (ruleOf parts w) η (ρ.const κ M z a) C k W := by
  obtain ⟨deep, bound⟩ := (Words.Lat.tendsto_deep fun _ => id).1 (Filter.tendsto_id (x := Words.Lat.deep D {A | D.IsTame A} 𝒩 s))
  have t1 := one_le_pencilLiftConstant (K := κ) (r := d') (L := M) a
  have pos : 0 < η := lt.trans_le' (by positivity)
  have weighs {A : Subring Φ} (t : D.IsTame A) (ψ le copy) := p.eventually_weighs (ρ.level tame n) far.1 (late.long wide) deep charts w sums
    (bound.mono fun W h q i => ⟨(nil q i).1, h.2 _ (nil q i).2⟩) t t ψ le copy (η := m / 2 ^ n) (by positivity)
  filter_upwards [weighs σ.tame (.id _) frame.ge fun x => ⟨1, (one_smul ..).symm⟩, (range k).powerset.eventually_all.2 fun s _ => (deep.tight (σ.rings s).tame pos).and <|
    s.eventually_all.2 fun i l => weighs (σ.rings s).tame (QuaternionForms.moveHom (σ.J i)) (fun x m => le_sup (f := σ.ring) l (σ.moved i x (frame.ge m))) (QuaternionForms.exists_move_eq _),
    deep.tight σ.tame pos] with W first each tight short
  have l0 := W.base.space.len_nonneg
  have upper : pencilLiftConstant κ d' M a * (E * (12 * 2 ^ n / (z.period n : ℕ) * W.base.space.len + m / 2 ^ n)) ≤ pencilLiftConstant κ d' M a * (2 * E) / 2 ^ n * m := by
    grw [short, show (12 : ℝ) ≤ 16 by norm_num, z.div_le]; exact le_of_eq (by ring)
  have near := abs_sub_le_iff.1 ((first.abs_le w l0 (late.abs_const_le ρ far wide tame)).trans (c := η) (by dsimp only [id]; grw [upper, short, ← lt]; exact le_of_eq (by ring)))
  refine ⟨fun s l => (each s (mem_powerset.2 l)).1, tight, arrow ▸ sub_le_iff_le_add'.1 near.1, arrow ▸ sub_le_comm.1 near.2, fun s l i o => ?_⟩
  simp only [σ.arr, arrow]
  exact ((each s (mem_powerset.2 l)).2 i o).ruleCondition.weaken (by positivity) (by positivity) (by rwa [Lift.Worlds.ruleOf_C])
    (upper.trans (le_trans (by gcongr _ * ?_ / _ * _; linarith only [E0, show (0 : ℝ) ≤ Fintype.card ι * N by positivity]) lt.le))

theorem _root_.FormsAsCovers.Summit.Far.Words.Rule.PreserveApproximateGraphs.related_mono {A : Type} {R R' : Words.Rule A B} {𝓐 a a' t t' η η'} {C C' : ℝ} (h : R.PreserveApproximateGraphs R' 𝓐 C η a a' t t') (x : C ≤ C') (y : η ≤ η') :
    R.PreserveApproximateGraphs R' 𝓐 C' η' a a' t t' := fun _ _ _ _ _ _ _ _ γ s v v' pos p q a b sub tie => by
  have γ0 : 0 ≤ γ := le_trans ENNReal.toReal_nonneg tie.1.1
  obtain ⟨V, U, U', Γ, a, b, c, d, tie⟩ := h v v' pos p q a b sub tie
  exact ⟨V, U, U', Γ, a, b, c, d, tie.mono le_rfl (by gcongr)⟩

end FormsAsCovers.Summit.Far.Line
