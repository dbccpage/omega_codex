import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.RegularFreeModules

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Half

open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Model.Over Diagonal
open FormsAsCovers.Blur.True (Tower Polarised Close)
open Grand.Variety (emb Consts late ev od excess tens ideal)
open Submodule (span subset_span)
open QuaternionForms (Rk)
open scoped ENNReal Pointwise
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit Filter Topology Model.Over
open FormsAsCovers.Blur.True (Polarised)
open Grand.Variety (excess)
open scoped ENNReal
open Robustness.Bridge

variable {P P' K I : Type} [Divisors P] [Divisors P'] [OpField K] {d d' e : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {π : (P → ℝ) →ₗ[ℝ] P' → ℝ} {h : Half X X' π}
  {Y : Polarised K Unit e} {Q : ℕ → P → ℝ} {far : Bool} (H : h.AveragingModelData Y Q far) {ε : ℝ}

local notation "𝔽" => X'.self.Fn

variable (h) in
abbrev pad (b i : ℕ) : Set X'.F := h.B.pad b i

namespace AveragingModelData

def inside : Inside h.B Y :=
  have lift := open QuaternionForms Grand Grand.Variety Diagonal in exists_lift (emb h.B.Ω (moved X X' h.change).F) (H.hom.comp (emb K Y.F)) H.lower
  ⟨H.hom, lift.choose, H.small, (lift.choose_spec · |>.symm),
    fun c => (emb h.B.Ω (moved X X' h.change).F).injective ((lift.choose_spec _).trans ((H.const c).trans (h.B.tower c).symm)), H.hull⟩

theorem exists_trim {Q : ℕ → P' → ℝ} (mono : Monotone Q) : ∃ W : ℕ × ℕ → Finset 𝔽, ∀ ε > 0, ∀ᶠ a in Robustness.Bridge.wide,
    H.Z.Exact Q ε 0 (W a) ∧ Among ε (W a) (X'.self.embed '' h.pad (a.1 + 1) a.2) ∧ Among ε (X'.self.embed '' h.pad (a.1 + 1) a.2) (W a) := by
  have ex (b : ℕ) := exists_diagonal (l := late) (W := fun _ => Finset 𝔽) (ι := Set.Ioi (0 : ℚ)) (tendsto_id'.2 Nat.hyperfilter_le_atTop)
    (Q := fun ε i W => H.Z.Exact Q ε.1 0 W ∧ Among ε.1 W (X'.self.embed '' h.pad b i) ∧ Among ε.1 (X'.self.embed '' h.pad b i) W) fun s => by
    obtain ⟨η, p, le⟩ := (s.eventually_all.2 fun i _ => eventually_le_nhds (Rat.cast_pos (K := ℝ) |>.2 i.2)).exists_gt
    refine (H.pad (h.B.isPolytope_cube.natCast_smul b) (half_pos p)).mono fun i k => ?_
    replace k : H.Z.Gen (η / 2) (((0 : ℚ) : ℝ) • Q) (X'.self.embed '' h.pad b i) := by rw [Rat.cast_zero, zero_smul]; exact k.subset (Set.image_image ..).le
    obtain ⟨trim, y, n, exact, dvd⟩ := k.exists_exact le_rfl mono
    refine ⟨(k.1.image trim).toFinset, fun ε m => ?_⟩
    have := le ε m; rw [Set.Finite.coe_toFinset]
    exact ⟨exact.mono (by linarith), ⟨y, by linarith, Set.forall_mem_image.2 fun s m => ⟨s, .inr m, dvd_sub_comm.1 (dvd s m)⟩⟩, y, by linarith, fun s m => ⟨_, .inr ⟨s, m, rfl⟩, dvd s m⟩⟩
  choose W trims using ex
  refine ⟨fun a => W (a.1 + 1) a.2, fun ε p => ?_⟩
  obtain ⟨η, z, lt⟩ := exists_pos_rat_lt p
  exact eventually_curry_iff.2 (.of_forall fun b => (trims (b + 1) ⟨η, z⟩).mono fun _ k => ⟨k.1.mono lt.le, k.2.1.mono lt.le, k.2.2.mono lt.le⟩)

variable {c : LevelIndexing I} {𝒰 : Ultrafilter I} {m : ℝ} {S : I → Whole X'.self.C X'.self.Fn} {O : ∀ q, Set (S q).U}

set_option maxHeartbeats 800000 in
theorem sharp [NeZero e] {Γ} (seeds : H.Z.Seeds (π ∘ Q) c 𝒰 S O Γ e m)
    (size : ∀ t, ulim 𝒰 (fun q => Rk (c.row (π ∘ Q) Γ t q) ⊥) = .ofReal (m * max (t : ℝ) 0 ^ e))
    (hull : ∀ q, ∀ N : Set X'.F, N.Finite → ∀ Λ > 0, excess X'.k Λ N ∅ ≤ excess (S q).Φ Λ ((S q).x '' (X'.self.embed '' N)) ∅) :
    Sharp H.fn c 𝒰 (fun _ => Rk) (S · |>.act) (c.row (π ∘ Q) Γ) (m / Y.tower.v) := by
  let _ := H.consts
  obtain ⟨W, trim⟩ := H.exists_trim H.holds.mono
  refine Widths.IsAbsolute.sharp (B := fun q => ((S q).plain (O q) (H.Z.width c q)).bimodule) H.holds ⟨seeds.grows H.generates H.holds.le, fun _ => rfl, size, _, Robustness.Bridge.wide, inferInstance, _, _,
    H.inside.widens fun ε p => (trim ε p).mono fun _ => And.right, fun ε p => (trim ε p).mono fun _ => And.left, H.hull.mono fun i same t A ε Λ _ pΛ p near => ?_⟩
  filter_upwards [trim _ (half_pos p), H.inside.eventually_excess t i pΛ (half_pos p)] with a trim rich q
  replace rich : _ ≤ _ + excess X'.k _ (tens (od '' (H.hom '' _)) (h.pad (a.1 + 1) a.2)) ∅ := (same t Λ pΛ).trans rich
  have key := hull q (tens (od '' (H.hom '' Y.tower.pad t i)) (h.pad (a.1 + 1) a.2)) (((((Y.tower.finite t i).image _).image _).image _).mul ((h.B.finite_pad ..).image _)) _
    (mul_pos pΛ (h.B.count_pos (b := a.1 + 1) a.1.succ_pos a.2))
  rw [image_tens (F := X'.F), image_image_oddEmbedding (F := X'.F), Set.image_image X'.self.embed] at key
  replace key := key.trans ((S q).le_excess ((near.map od).tens trim.2.2))
  change _ ≤ excess (S q).Φ _ ((S q).x '' _) ∅
  linarith

theorem sharp_of_regular [NeZero e] (runs : c.Runs 𝒰) {S : I → Whole X'.self.C 𝔽} {Γ : (P' → ℝ) → ∀ q, Submodule (S q).Φᵐᵒᵖ (S q).U}
    (reg : ∀ q, (S q).IsRegular (Γ · q)) (pos : 0 < m) (vol : H.Z.Volumes (π ∘ Q) c 𝒰 (fun D q => Rk (Γ D q) ⊥) e (.ofReal m))
    (big : ∀ {a : ℚ} {r : ℝ}, 0 < a → 0 < r → r < m * a ^ e → ∃ j, ∀ᶠ q in 𝒰, .ofReal r < Rk (Γ ((a : ℝ) • (π ∘ Q) j) q) ⊥) :
    Sharp H.fn c 𝒰 (fun _ => Rk) (S · |>.act) (c.row (π ∘ Q) Γ) (m / Y.tower.v) := by
  obtain ⟨L, size⟩ := vol.lattices (act := (S · |>.act)) (by simp) H.holds.nonneg runs fun m => (reg _).maps (move_mem_sections_of_mem _ (move_mem_sections_of_mem _ m))
  refine H.sharp (O := fun q => {u ∈ Γ (H.Z.width c q) q | (S q).CommutesOff ∅ u}) ⟨pos, L, fun _ _ => And.right, fun ε p => ⟨_, half_pos p, ?_⟩, fun {a r} pa pr lt => ?_⟩
    (fun t => (size t).trans (ENNReal.ofReal_mul pos.le).symm) fun q _ => (reg q).hull
  · exact (runs.width_le (Z := H.Z) (half_pos p)).mono fun q l => Submodule.span_le.2 (Set.image2_subset_iff.2 fun s m u i =>
      L.mono ((add_le_add le_rfl l).trans (by rw [← add_smul, add_halves])) q ((reg q).maps m u i.1))
  refine (big pa pr lt).imp fun j k => (k.and (runs.later fun _ => j)).mono fun q ⟨k, l⟩ => k.trans_le ?_
  obtain ⟨n, small, z⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (d' * a : ℝ)).eventually_le_const (Nat.one_div_pos_of_nat (n := c.term q))).and (eventually_gt_atTop 0)).exists
  have key := (reg q).generates (Divisors.smul_mem (c := a / n) (by positivity) (h.pull (H.convex j))) n
  rw [← smul_assoc, ← smul_assoc, nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), ← mul_div_assoc] at key
  refine (Rk.triangle ..).trans (le_of_eq ((congrArg (· + _) (Rk.zero_trans (Rk.eq_zero (L.mono (le_add_of_nonneg_left (smul_nonneg (by positivity) (H.holds.nonneg j))) q))
    (Rk.zero_trans key (Whole.times_null (Rk.zero_trans (Rk.eq_zero (Submodule.span_le.2 (L.mono ?_ q))) ((reg q).odd (Divisors.smul_mem (by positivity) (H.Z.convex _)))) _)))).trans
      (zero_add _)))
  exact smul_le_smul small ((H.holds.le j).trans (H.Z.mono l)) (by positivity) (H.Z.nonneg _)

end AveragingModelData

end FormsAsCovers.Summit.Far.Halves.Half
