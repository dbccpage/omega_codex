import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.TranslatedRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SecondCover.TestHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SheetRelations.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.TestStabilisation

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Polytopes
open Covers (Cvx In cvx Turning)
open Summit.Transport (Dom IsAmple cost)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open Diagonal (IsLarge flatGroundFieldEmbedding)
open Robustness.Whole.Data (exists_G_turn large_mono)
open scoped Pointwise NNReal Grand.Volume

variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} (D : Data X c) {H : (convex P).Convex} {γ : Special n} {h : P → ℝ}

abbrev origin (t : ℚ) : X.self.Fn := D.hosts.fn (Far.Halves.Kept.letter (c := c.toSetup) t 1)

theorem polar_turn {g : c.𝔾} (e : resGL n γ.toGL = g.1⁻¹) (κ : ℚ) (j i) :
    ((1 - κ : ℝ) • D.π (c.Θ.Q D.χ j) + D.tilt κ i g) ∘ D.turn γ = D.π (c.Θ.polar D.χ (resGL n γ.toGL) j κ 0 i) := funext fun p => by
  obtain ⟨k, G⟩ := exists_G_turn (D.χ (D.pr p)) (resGL n γ.toGL)
  have χ : D.χ (D.pr (D.turn γ p)) = (resGL n γ.toGL)⁻¹ • D.χ (D.pr p) := by rw [D.pr_action, D.χ_smul, map_inv, map_inv]
  have low : sInf (((resGL n γ.toGL)⁻¹ • D.χ (D.pr p)).G '' c.Θ.Φ j) = sInf ((D.χ (D.pr p)).G '' (resGL n γ.toGL • c.Θ.Φ j)) + k := by
    refine .trans (congrArg _ ?_) ((OrderIso.addRight k).map_csInf' ((c.Θ.nonempty j).smul_set.image _) ((c.Θ.finite j).smul_set.image _).bddBelow).symm
    rw [← image_smul, image_image, image_image]; exact image_congr fun φ m => G φ (c.Θ.subset j m)
  have back := G _ (smul_mem_thetas (Blur.True.absDet_special _ (c.le g.2)) (c.Θ.mem 0))
  rw [show resGL n γ.toGL • g.1 • c.Θ.γ 0 = c.Θ.γ 0 by rw [e, inv_smul_smul]] at back
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, LinearMap.funLeft_apply, Thetas.polar, Thetas.Q, Thetas.div, Polytopes.hull, pole, χ, ← c.terms,
    map_sub, low, back, G _ (c.Θ.mem _)]
  ring

def turning (m : γ ∈ D.labels) (same : SameDegrees H H (D.turn γ)) : Turning X D.slow H (D.turn γ) := ⟨D.shift m, same, (Diagonal.Seeds.twice (D.label γ)).toRingHom, fun s =>
  (UltraPower.map_mk ..).trans (UltraPower.mk_congr Variety.late (Eventually.filter_mono Nat.hyperfilter_le_atTop ((D.shift_ring m).mono fun _ k => (k s).symm)))⟩

theorem isTurn (m : γ ∈ D.labels) : Values.IsTurn (D.shift m) := ⟨⟨_, D.shift_ring m⟩, D.shift_const m, D.shift_smul m⟩

theorem large_turn (m : γ ∈ D.labels) (large : IsLarge h) : IsLarge (h ∘ D.turn γ) :=
  let ⟨t, z, l⟩ := ((eventually_gt_atTop 0).and (large.eventually_le ((D.shift (inv_mem m)).isPull.convex Divisors.majorant_mem))).exists
  ⟨t, z, fun p => le_of_eq_of_le (congrArg majorant (congrFun ((D.turn_mul γ γ⁻¹).symm.trans (by rw [mul_inv_cancel, D.turn_one] : _ = id)) p).symm) (l (D.turn γ p))⟩

theorem origin_unit (t) : D.origin t ∈ X.self.secs 0 ∧ D.origin t * D.origin (-t) = 1 := by
  obtain ⟨m, φ, eq, val⟩ := D.scalar D.labels.one_mem (c.mem 0)
  have := Far.Halves.scalar_mem (X := X) (t • φ)
  rw [eq, D.label_one] at this
  refine ⟨Summit.Model.Over.IsCleared.sections_le_of_le (fun p => ?_) (mem_of_eq_of_mem (congrArg D.hosts.fn ?_) this), (Join.originUnit D.hosts.fn t).val_inv⟩
  · simp [map_rat_smul, val, c.terms]
  rw [Far.Halves.Kept.letter, map_one, mul_one]

theorem flat_tilt (κ i g) (t : ℝ) : IsConvex (t • D.tilt κ i g) :=
  have flat (φ) (t : ℝ) : IsConvex (t • D.pole φ) := D.toModel.isPull.convex (.of_unit (Submodule.smul_mem _ t (D.shtukas.units.unit (c.Θ.γ 0 - φ))))
  ((flat (c.γ i) (t * κ)).add (flat (g.1 • (c.γ 0).1) (-t))).congr fun _ => by dsimp [tilt]; ring

variable [NeZero d] {D} (p : PolarisationChoice D H)

theorem large_ray (large : IsLarge p.h.1) {M : ℝ} (z : 0 ≤ M) : IsLarge (fibre p + M • p.Z).1 ∧ IsLarge (p.Q + p.h + p.R + M • p.Z).1 :=
  have base := smul_nonneg z (nonneg p.base)
  ⟨large_mono (le_add_of_nonneg_right base) (large_fibre large),
    large_mono (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_left fun _ => c.Θ.Q_nonneg D.χ _ _) p.R0) base) large⟩

theorem deg_ray (e : Turning X D.slow H (D.turn γ)) (v) (M : ℝ) : e.deg (v + M • p.Z) = e.deg v + M • p.Z :=
  Subtype.ext (congrArg (v.1 ∘ D.turn γ + M • ·) (D.turn_base p.base γ))

theorem deg_rest (e : Turning X D.slow H (D.turn γ)) : e.deg p.R = p.R := Subtype.ext (show p.R.1 ∘ D.turn γ = _ by rw [p.rest, D.rest_turn])

variable (D) in
theorem exists_under : ∃ β ∈ D.small, ∀ l > (0 : ℝ), ∀ x > (0 : ℝ), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ ⦃U : P → ℝ⦄, IsConvex U → ∀ᶠ ξ : ℝ in 𝓝[>] 0,
    ∀ γ ∈ β, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C₀ C : ι → Inner.Cover X} {Z term}, D.Widens 𝒰 C₀ C Z term j l →
    Inner.Slight 𝒰 C (fun i => |D.π (c.Θ.polar D.χ (resGL n γ.toGL) j κ 0 (term i)) - D.π (c.Θ.Q D.χ j)| - x • (C i).e.1) ∧
      Inner.Slight 𝒰 C fun i => ξ • U ∘ D.turn γ - x • (C i).e.1 := by
  refine D.exists_slight.imp fun β => .imp_right fun close l l0 x x0 => ?_
  obtain ⟨w, w0, close⟩ := close l l0 x x0
  refine close.mono fun κ close => close.mono fun j close U cv => ?_
  obtain ⟨M, le⟩ := Divisors.exists_le cv
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_mul_const M).tendsto' 0 0 (zero_mul _)).eventually_le_const w0)] with ξ (ξ0 : 0 < ξ) (small : ξ * M ≤ w)
    γ mem ι 𝒰 C₀ C Z term wide
  have more (p) : w * majorant (D.turn γ p) ≤ w * (majorant p + majorant (D.turn γ p) + D.rest p) + Z p := by
    linarith only [mul_pos w0 (majorant_pos p), mul_nonneg w0.le (D.rest_nonneg p), show 0 ≤ Z p from nonneg wide.base p]
  refine ⟨close wide γ mem _ (.tail _ (.head _)) _ fun i p => le_trans ?_ (more p),
    (close wide γ mem _ (.head _) (fun _ => ξ • U ∘ D.turn γ) fun i p => le_trans ?_ (more p)).le fun _ _ => sub_le_sub_right (le_abs_self _) _⟩
  · simpa using (mul_pos w0 (majorant_pos (D.turn γ p))).le
  have := majorant_pos (D.turn γ p)
  simp only [sub_self, sub_zero, Pi.smul_apply, smul_eq_mul, Function.comp_apply, abs_mul, abs_of_pos ξ0]
  grw [le, ← mul_assoc, small]

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data
