import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.HilbertPolynomials

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.SheafComparison

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Tests.Filtration Robustness.Ranks
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)

def Grows {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R]
    (W : GrMod 𝒜 (Spaces R)) (h : G) (s : ℝ → B) (D : G → ℝ) : Prop := ∀ x > (0 : ℝ), len (W.obj (x • h)) ≤ D (x • h) ∧
  ∀ θ > (0 : ℝ), len (W.obj (x • h + θ • h)) + D (x • h) ≤ rank (W.act (x • h) (x • h + θ • h) (s θ)) + D (x • h + θ • h)

def Rounded {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R] {r}
    (𝔸 : Axes 𝒜 r) (W : GrMod 𝒜 (Spaces R)) (h : G) (s : ℝ → B) (K : ℕ) (η : ℝ) : Prop := ∃ (Q : 𝔸.Mod R) (Z : _) (u : Z ⟶ W) (v : Z ⟶ coh 0 Q),
  Tendsto (fun θ : ℝ => loss h (θ • h) (s θ) Q) (𝓝[>] 0) (𝓝 0) ∧ ∀ n ∈ Icc 1 K, isoError (u.app (n • h)) ≤ 0 ∧ isoError (v.app (n • h)) ≤ η ∧ irreg Q (n • h) ≤ η

theorem Grows.thick {r K N} {l : Stage r} {𝔸 W Q s D} (grows : Grows W l.h s D) (q : IsBare l 𝔸 K N W Q) : Tendsto (fun θ : ℝ => loss l.h (θ • l.h) (s θ) Q) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨m, mono⟩ : ∃ m, ∀ x > (0 : ℝ), x ≤ N → D (x • l.h) ≤ m := ⟨D ((N + 1 : ℝ) • l.h), fun x z le => by
    simpa only [← add_smul, add_sub_cancel] using le_of_add_le_add_left (((grows x z).2 (N + 1 - x) (by linarith)).trans (add_le_add (rank_le_tgt _) le_rfl))⟩
  refine squeeze_zero' (g := fun θ => N * (0 + θ * m)) (.of_forall fun _ => loss_nonneg ..) (Eventually.mono (Ioc_mem_nhdsGT one_pos) fun θ ⟨z, one⟩ =>
    q.loss_ray _ (m - D ·) z.le one le_rfl (.of_abs l.ample.nef (abs_of_pos z).le) (fun n o => ?_) fun n k o => ?_)
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
  · have z := Nat.cast_pos (α := ℝ).2 (mem_Icc.1 o).1
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact (grows n z).1.trans (mono _ z (mod_cast (mem_Icc.1 o).2))
  have pos : (0 : ℝ) < n + 2 + k * θ := by positivity
  rw [show (n + 2) • l.h + k • θ • l.h = (n + 2 + k * θ) • l.h by module]
  refine ⟨fun le => ?_, fun _ => by linarith only [(grows _ pos).2 θ z]⟩
  have := mono _ pos (by rify at o; linarith only [o, le])
  constructor <;> linarith only [this, (grows _ pos).1]

theorem Grows.rounds {r K N} {l : Stage r} {𝔸 W Q s D η} (grows : Grows W l.h s D) (q : IsBare l 𝔸 K N W Q) (small : ∀ n, 1 ≤ n → n ≤ N + K → koszulHomologyLength₃ 𝔸 W (n • l.h) ≤ η) :
    Rounded l.𝔸 W l.h s K (N * η) := by
  obtain ⟨Z, u, v, near⟩ := q.near
  refine ⟨Q, Z, u, v, grows.thick q, fun n m => ?_⟩
  rw [mem_Icc] at m
  obtain ⟨_, near⟩ := near (n • l.h) (nsmul_mem l.ample.nef n) (by rw [sub_eq_add_neg, ← sub_nsmul _ m.2]; exact nsmul_mem l.ample.nef _)
  replace near := near η fun j _ => ⟨small _ j.succ_pos (by omega), add_smul n j l.h ▸ small _ (by omega) (by omega)⟩
  exact ⟨(isoError_of_isIso _).le, le_of_add_le_of_nonneg_left near (Frame.irreg_nonneg ..), le_of_add_le_of_nonneg_right near (isoError_nonneg _)⟩

variable {P R A : Type} [Divisors P] [Ring R] [BigLength R] [Ring A] {d : ℕ} {F : Tests.Filtration (convex P) d A} {X : Model P d} {Y : X.Over}
  {H : (convex P).Convex} {g : Deg H}

theorem Rounded.shape {W : GrMod (F.deg H) (Spaces R)} {K η} (z : 0 ≤ η) : Rounded (F.axes H) W g (fun θ => F.of (θ • g) 1) K η → ∃ q, Shape g K η W q
  | ⟨Q, _, u, v, thick, near⟩ => ⟨_, Q, thick, rfl, ((Close.hom u le_rfl (near · · |>.1)).symm.trans (.hom v z (near · · |>.2.1))).mono le_rfl (zero_add _).le, (near · · |>.2.2)⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_axes [F.IsWhole] {ρ : Y.Ring →+* A} {mem} (f : (⟨.id _, ρ, mem⟩ : Y.all.Map F H H).IsProper) (𝔸 : Axes (Y.all.deg H) d) [Same (Y.all.axes H) 𝔸] [NeZero d]
    (am : IsAmple (F.rich H) 𝔸.h) : ∃ 𝔹, Same (F.axes H) 𝔹 ∧ 𝔹.h = 𝔸.h ∧ ∀ i, 𝔹.x i = f.axes.ring (𝔸.x i) := by
  have comm {g x} (m : x ∈ Y.all.deg H g) (c : ∀ y, Commute x y) : ∀ y, Commute (f.axes.ring x) y := by
    rw [← of_value m]; exact f.commute (g := g) (x := ⟨Y.all.value x, Frame.value_central c⟩) (value_mem m)
  let 𝔹 := am.axesOf (f.axes.ring <| 𝔸.x ·) (fun i => f.axes.mem _ _ (𝔸.mem i)) fun i => comm (𝔸.mem i) (𝔸.central i)
  refine ⟨𝔹, IsAmple.same (𝔸' := 𝔹) am fun j => Model.pow_mem_trans f.axes.central ((F.axes H).central j) (f.axes.noZero j) fun i =>
    (Same.left (𝔸 := Y.all.axes H) (𝔸' := 𝔸) i).imp fun _ m => ?_, rfl, fun _ => rfl⟩
  have := Ideal.mem_map_of_mem f.axes.ring m
  rwa [Ideal.map_span, ← Set.range_comp, RingHom.map_pow] at this

theorem exists_shape (d K : ℕ) [NeZero d] : ∃ N : ℕ, ∀ {P R A : Type} [Divisors P] [Ring R] [Algebra ℚ R] [BigLength R] [Ring A] {F : Tests.Filtration (convex P) d A}
    {X : Model P d} {Y : X.Over} [F.IsWhole] {H} {W : GrMod (F.deg H) (Spaces R)} {ρ : Y.Ring →+* A} {mem h η p D},
      letI f : Y.all.Map F H H := ⟨.id _, ρ, mem⟩; f.IsProper → Rate.Moves (F.deg H) .univ → IsAmple (Y.all.rich H) h → Shape h N η (f.res W) p → Grows W h (fun θ => F.of (θ • h) 1) D →
        ∃ q, Shape h K (N * (2 * (2 ^ (d + 1) * (d + 2) * η))) W q := by
  obtain ⟨N, bare⟩ := (exists_bare d K).exists
  refine ⟨N + (K + d + 1), fun {P R A _ _ _ _ _ F X Y _ H W ρ mem g η p D} old moves am shape grows => ?_⟩
  have wide : IsAmple (F.rich H) g := am
  obtain ⟨𝔹, _, e, axes⟩ := exists_axes old am.axes wide
  obtain ⟨Q, q⟩ := bare ⟨⟨F.rich H, ⟨R⟩⟩, moves, g, wide, ∅, ∅, ∅⟩ 𝔹 e W
  have round : Rounded (F.axes H) W g (fun θ => F.of (θ • g) 1) K (N * (2 * (2 ^ (d + 1) * (d + 2) * η))) := Grows.rounds (q := q) grows fun n one le =>
    (Far.Line.flaw_eq_flaw_restrict (𝔸 := 𝔹) (𝔹 := am.axes) (M := W) _ (Map.alg_mem (F := Y.all) (F' := F) ⟨.id _, ρ, mem⟩) e axes).trans_le (shape.irregularity_le_of_same_axes am.axes rfl one (by omega))
  have := shape.nonneg
  exact (round.shape (by positivity)).imp fun _ s => s.mono le_rfl (by gcongr; simp)

end FormsAsCovers.Summit.Diagonal.SheafComparison
