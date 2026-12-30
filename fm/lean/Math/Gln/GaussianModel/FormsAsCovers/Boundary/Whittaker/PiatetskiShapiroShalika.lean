import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.ColumnFourierSeries
import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.WeightSums

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp Grand.Cusp.Bessel
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {f : GA (n + 1) E → ℂ} {k l : Fin (n + 1)} {C : Set (GA (n + 1) E)} {r ε : ℝ}

def Approx (f : GA (n + 1) E → ℂ) (k : ℕ) (r : ℝ) : Prop := ∀ C, IsCompact C → ∀ A : ℕ, ∀ ε > 0,
  ∃ w, IsWhittaker 1 w ∧ ∀ g, Lies k C r g → ‖stage k f g - per k w g‖ ≤ ε / height g ^ A

theorem Approx.everywhere (h : Approx f k r) (c : IsCompact C) (A : ℕ) (p : 0 < ε) : ∃ w, IsWhittaker 1 w ∧
    (∀ g, Lies k C r g → ‖stage k f g - per k w g‖ ≤ ε / height g ^ A) ∧
    ∀ g, |detPos g| ≤ r → ‖stage k f g - per k w g‖ ≤ 2 * ‖stage k f g‖ + ε / height g ^ A := by
  obtain ⟨θ, C', c', ct, inv, one, le, s⟩ := exists_cutoff k c
  obtain ⟨w, i, b⟩ := h C' c' A ε p
  refine ⟨θ * w, i.mul ct fun y => inv _ (upper_mem_pinned y), ?_⟩
  simp only [per_mul fun γ p => inv (global γ) (map_mem_pinned _ p)]
  refine ⟨fun g ⟨d, γ, q, x, m, e⟩ => ?_, fun g d => ?_⟩
  · have : θ g = 1 := by rw [e, inv γ q, one x m]
    simpa [this] using b g ⟨d, s g (by simp [this])⟩
  by_cases z : θ g = 0
  · rw [z, zero_mul, sub_zero]; linarith [norm_nonneg (stage k f g), div_pos p (pow_pos (height_pos g) A)]
  rw [show stage k f g - θ g * per k w g = (1 - θ g) * stage k f g + θ g * (stage k f g - per k w g) by ring]
  grw [norm_add_le, norm_mul, norm_mul, norm_sub_le 1, le, b g ⟨d, s g z⟩]
  norm_num

theorem div_pow_le {B h : ℝ} (p : 0 < ε) (q : 0 < h) (l : B / ε ≤ h) (A : ℕ) : B / h ^ (A + 1) ≤ ε / h ^ A := by
  rw [pow_succ', ← div_div]; gcongr; exact (div_le_comm₀ p q).1 l

theorem exists_multiplier (u : IsCusp f) (ne : f ≠ 0) (d : Decays f) {κ} (i : Integrable κ) (one : ∫ z, κ z = 1) (c : IsCompact C) (A : ℕ) (p : 0 < ε)
    (k : Fin (n + 1)) (r) : ∃ a : Idele E, ∀ R, ∃ C', IsCompact C' ∧ ∀ g, Lies k C r g → ∃ γ ∈ pinned _ E k,
      (height g ≤ R → global γ * g ∈ C') ∧ ‖stage k f (global γ * g) - partialSum κ k f a (global γ * g)‖ ≤ ε / height g ^ A := by
  have : column (R := Adele E) k 0 = 1 := by simpa using column_add (R := Adele E) (k := k) 0 0
  obtain ⟨B, b⟩ := stage_decay d c k r (A + 1)
  obtain ⟨C₀, c₀, h₀⟩ := exists_compact c k r ((1 + ∫ z, ‖κ z‖) * B / ε)
  obtain ⟨a, near⟩ := exists_idele <| c₀.eventually_forall_of_forall_eventually (x₀ := (0 : Adele E))
    (P := fun a g => ‖stage k f g - partialSum κ k f a g‖ * height g ^ A < ε) fun g _ =>
      (((continuous_stage u k).snd'.fun_sub (continuous_partialSum u ne i)).norm.fun_mul (continuous_height.snd'.fun_pow A)).continuousAt.eventually_lt
        continuousAt_const (by simpa [partialSum, this, integral_mul_const, one])
  refine ⟨a, fun R => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := exists_compact c k r R
  refine ⟨_, c₀.union c₁, fun g l => ?_⟩
  obtain q | q := le_total (height g) ((1 + ∫ z, ‖κ z‖) * B / ε)
  · obtain ⟨γ, x, m⟩ := h₀ g l q
    exact ⟨γ, x, fun _ => .inl m, (le_div_iff₀ (pow_pos (height_pos g) A)).2 (height_global_mul γ g ▸ (near _ m).le)⟩
  obtain ⟨γ, x, m⟩ : ∃ γ ∈ pinned _ E k, height g ≤ R → global γ * g ∈ C₁ :=
    (em _).elim (fun h => (h₁ g l h).imp fun _ x => ⟨x.1, fun _ => x.2⟩) fun h => ⟨1, one_mem _, h.elim⟩
  refine ⟨γ, x, fun h => .inr (m h), .trans ?_ (div_pow_le p (height_pos g) q A)⟩
  replace b := b _ (l.rational x)
  rw [height_global_mul] at b
  rw [mul_div_assoc, add_mul, one_mul, ← integral_mul_const]
  exact norm_sub_le_of_le (by simpa only [this, one_mul] using b 0)
    (norm_integral_le_of_norm_le (i.norm.mul_const _) (.of_forall fun _ => norm_mul_le_of_le le_rfl (b _)))

theorem wedge_unipotent (e : l.1 + 1 = k) {γ : GA (n + 1) E} (p : γ ∈ pinned _ _ l) (g) : wedge k (γ * g) l = wedge k g l := by
  rw [wedge_row ((mem_pinned_step e).1 p).1, ((mem_pinned_step e).1 p).2, single_one_vecMul]; rfl

theorem per_multiplier (e : l.1 + 1 = k) {w : GA (n + 1) E → ℂ} (c : HasCompactSupport w) (Φ : _ → ℂ) (g) :
    per k ((fun g => Φ (wedge k g l)) * w) g = ∑' ξ : Frequency₂ E k, Φ (rat ξ.1 ᵥ* wedge k g) * per l w (global (rep e ξ) * g) := by
  refine (per_step e c.mul_left g).trans (tsum_congr fun ξ => ?_)
  rw [per_mul fun γ p g => congrArg Φ (wedge_unipotent e (map_mem_pinned _ p) g), wedge_mul (γ := global _) (map_mem_pinned _ (block_le_pinned (rep_mem e ξ))),
    ← rep_row e ξ]
  rfl

theorem Approx.step (h : Approx f l r) (u : IsCusp f) (ne : f ≠ 0) (d : Decays f) (e : l.1 + 1 = k) : Approx f k r := fun C c A ε p => by
  obtain ⟨κ, i, cs, one⟩ := exists_kernel E (Fin (n + 1) × (Fin (n + 1) → Fin (n + 1)))
  obtain ⟨a, near⟩ := exists_multiplier u ne d i one c A (half_pos p) k r
  let Φ (y) := transform κ (a.1 • y)
  replace cs : HasCompactSupport Φ := cs.comp_homeomorph (.smul a)
  have cΦ : Continuous Φ := (continuous_transform i).comp (continuous_const_smul a.1)
  obtain ⟨M, bound⟩ := cΦ.bounded_above_of_compact_support cs
  obtain ⟨B, count⟩ := count_wedge c cs k r
  generalize Module.finrank ℚ E * (n + 1) = D at count
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt (half_pos p) (B * M * 3)
  obtain ⟨B', decay⟩ := stage_decay d c k r (A + D + 1)
  obtain ⟨C', c', move⟩ := near (B' / δ)
  obtain ⟨w, iw, inner, outer⟩ := h.everywhere ((finite_wedge c' cs k).isCompact_biUnion fun ξ _ => c'.image (continuous_const_mul (global (rep e ξ)))) (A + D) pos
  refine ⟨(fun g => Φ (wedge k g l)) * w, iw.mul (cΦ.comp' (continuous_pi (continuous_wedge.matrix_elem l)))
    fun y g => congrArg Φ (wedge_unipotent e (upper_mem_pinned y) g), fun g lies => ?_⟩
  obtain ⟨γ, q, mem, close⟩ := move g lies
  replace lies := lies.rational q
  rw [← stage_global u ne q, ← per_global q]
  rw [← height_global_mul γ] at mem close ⊢
  generalize global γ * g = g at mem close lies
  have hp := height_pos g
  let S := (finite_wedge (isCompact_singleton (x := g)) cs k).toFinset
  have s (ξ) : ξ ∈ S ↔ rat ξ.1 ᵥ* wedge k g ∈ tsupport Φ := by simp [S]
  have sum (F : Frequency₂ E k → ℂ) : ∑' ξ : Frequency₂ E k, Φ (rat ξ.1 ᵥ* wedge k g) * F ξ = ∑ ξ ∈ S, Φ (rat ξ.1 ᵥ* wedge k g) * F ξ :=
    tsum_eq_sum fun ξ h => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (mt (s ξ).2 h)) _
  have term (ξ) (m : ξ ∈ S) : ‖coeff (stage k f) k ξ g - per l w (global (rep e ξ) * g)‖ ≤ 3 * (δ / height g ^ (A + D)) := by
    have det := (lies.rational (block_le_pinned (rep_mem e ξ))).det
    obtain x | x := le_total (height g) (B' / δ)
    · have := inner _ ⟨det, 1, one_mem _, _, Set.mem_biUnion (x := ξ) ⟨g, mem x, (s ξ).1 m⟩ ⟨g, mem x, rfl⟩, (one_mul _).symm⟩
      rw [stage_rep u, height_global_mul] at this
      exact this.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    · have := outer _ det
      rw [stage_rep u, height_global_mul] at this
      have : ‖coeff (stage k f) k ξ g‖ ≤ δ / height g ^ (A + D) := (norm_integral_le_of_norm_le_const (C := δ / height g ^ (A + D))
        (.of_forall fun y => by simpa using (decay g lies y).trans (div_pow_le pos hp x _))).trans (by simp)
      linarith
  rw [← add_halves ε, add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add close ?_)
  rw [per_multiplier e iw.2, ← (hasSum_partialSum u ne (by omega) i cs g).tsum_eq, sum, sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun ξ m => (mul_sub (Φ _) ..) ▸ norm_mul_le_of_le (bound _) (term ξ m)).trans ?_
  have := (norm_nonneg _).trans (bound 0)
  grw [Finset.sum_const, nsmul_eq_mul, count g lies S (·.1) (fun x y h => Subtype.ext (x.2.2.symm.trans (h.trans y.2.2))) fun ξ => (s ξ).1, ← small]
  exact le_of_eq (by rw [pow_add]; field_simp)

theorem approx (u : IsCusp f) (ne : f ≠ 0) (d : Decays f) (r) (k : Fin (n + 1)) : Approx f k r := by
  induction k using Fin.induction with
  | succ k h => exact h.step u ne d rfl
  | zero =>
    refine fun C c A ε p => (exists_weight (continuous_whittaker u.1) (whittaker_upper (a := 1) u.left) c).imp fun w h => ⟨h.1, ?_⟩
    rintro _ ⟨-, γ, q, c, m, rfl⟩
    rw [Fin.val_zero, h.2 γ q c m, stage_zero, sub_self, norm_zero]
    exact (div_pos p (pow_pos (height_pos _) A)).le

end FormsAsCovers.Boundary.Whittaker
