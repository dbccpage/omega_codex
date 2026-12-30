import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.ClassFunction
import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.AmbientGeometry
import Gln.GaussianModel.FiniteCovers.Companions.AdicRelations

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Box
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Matrix MeasureTheory Set Real
open Integers (window)
open SlidingFunctions.Cells (Nearly onBand)
open GaussianFoundations.SlidingFunctions.Box

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]

section
variable (B : Box T ℓ)

theorem exists_moves : ∃ J : ℕ, ∀ e : ℕ, ∀ σ ∉ B.level (e + 1), ((ℓ : ℝ) ^ (e + J))⁻¹ ≤ ‖B.act σ *ᵥ B.y - B.y‖ := by
  have := Rigid.base_pos (ℓ := ℓ)
  refine B.exists_value.imp fun J value e σ n => ?_
  obtain ⟨i, j, big⟩ : ∃ i j, (ℓ : ℝ) ^ (-e : ℤ) ≤ ‖(B.act σ - 1) i j‖ := by
    simp only [mem_level_iff, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one] at n; simpa using n
  obtain ⟨g, basis⟩ := B.basis' j
  obtain ⟨x, le⟩ := value ((B.act σ - 1) *ᵥ Pi.single j 1)
  have same : B.val ((B.act σ - 1) *ᵥ Pi.single j 1) x = B.form ⬝ᵥ B.act (g * x) *ᵥ (B.act σ *ᵥ B.y - B.y) := by
    simpa [val, ← basis, sub_mul, sub_mulVec, mul_sub, mulVec_sub, mul_assoc] using congr($(B.val_conj g (x * σ * g)) - $(B.val_conj g (x * g))).symm
  have small (w : Fin B.s → ℤ_[ℓ]) : ‖B.form ⬝ᵥ w‖ ≤ 1 * ‖w‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => norm_mul_le_of_le (PadicInt.norm_le_one _) (norm_le_pi_norm w j)
  grw [same, small, norm_act, ← norm_le_pi_norm (_ *ᵥ Pi.single j 1) i, mulVec_single_one, col_apply, ← big] at le
  rw [_root_.zpow_neg, zpow_natCast] at le; rw [pow_add]; field_simp at le ⊢; exact le

theorem exists_finset (J : ℕ) : ∃ I > 0, ∀ (e) (Z' : Flow) (q : Onto Z Z'), (∀ u, Z.pos u = 0 ∧ B.M.ρ u = 1 ∧ T.galois u ∈ B.level (e + J) → q u = 1) →
    ∃ Δ : Finset Z', Δ.card ≤ I ∧ ∀ u, Z.pos u = 0 ∧ B.M.ρ u = 1 ∧ T.galois u ∈ B.level e → q u ∈ Δ := by
  classical
  refine ⟨Fintype.card (Fin B.s → Fin B.s → ZMod (ℓ ^ J)), Fintype.card_pos, fun e Z' q ker => ?_⟩
  obtain ⟨F, all⟩ := exists_residues (ℓ := ℓ) B.s J e
  let Q (x : Fin B.s → Fin B.s → ZMod (ℓ ^ J)) (u : Z) :=
    Z.pos u = 0 ∧ B.M.ρ u = 1 ∧ ∀ i, residue (e + J) ((B.act (T.galois u) - 1) i) = residue (e + J) (F (x i))
  refine ⟨Finset.univ.image fun x => q (Classical.epsilon (Q x)), Finset.card_image_le, fun u ⟨a, b, c⟩ => ?_⟩
  choose x hx using fun i => all _ ((pi_norm_le_iff_of_nonneg (by positivity)).2 (B.mem_level_iff.1 c i))
  refine Finset.mem_image.2 ⟨x, by simp, ?_⟩
  obtain ⟨a', b', c'⟩ := Classical.epsilon_spec (p := Q x) ⟨u, a, b, hx⟩
  generalize Classical.epsilon (Q x) = v at *
  have same : Arithmetic.reduce (e + J) (B.act (T.galois u) - 1) = Arithmetic.reduce (e + J) (B.act (T.galois v) - 1) := funext fun i => (hx i).trans (c' i).symm
  rw [map_sub, map_sub, sub_left_inj] at same
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  refine ker _ ⟨by simp [a, a'], by rw [map_mul, b.trans b'.symm, ← map_mul]; simp, (Arithmetic.mem_level _).2 ?_⟩
  rw [map_mul, map_mul, map_mul, same, ← map_mul, ← map_mul]; simp

theorem reduced_defect_le {N k n : ℕ} [NeZero N] {h δ ξ P : ℝ} (ph : 0 < h) (pδ : 0 < δ) (d : defect T (B.Y 1 N k n) h ξ P ≤ δ) :
    Cells.Crossing.defect D (B.Y 1 N k n) T.θ (window D 1 P) (4 * (δ * h / 16)) 0 ξ ≤ 2 * δ := by
  simp only [Cells.Crossing.defect, sub_zero]
  refine mean_le (fun z => ∫ ω, δ / 4 + rampDist ω.2 (D.thick h (Z.pos z) ω) (B.Y 1 N k n z) (B.Y 1 N k n (z * T.θ ω)) ∂window D 1 P)
    (.of_forall fun z => mean_mono (window_ae fun p => (ae_liesOver D p).mono fun v o => ?_)) ?_
  · have := Integers.log_prime_pos p; have := o.pos
    refine (reduced_le_rampDist₁ o.regular _ _ (thick_pos (ω := (p, v)) this ph (Z.pos z)) (thick_pos this (by positivity) _)).trans (add_le_add ?_ (rampDist₁_le ..))
    simp only [PrimeDivisors.thick]; field_simp; norm_num
  · unfold defect at d; linear; grw [mass_le, d]; linarith

end

theorem unramified_of {S : Stage L Z} [Values S.T] [HasLieCurves S.T] (B : Box S.T ℓ)
    (nd : ∀ (Z' : Flow) [Linear Z'] (q : Onto Z Z'), ∃ ι, HasNoDiffusionPart (S.curve q (Linear.lie Z')).energy ι) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ τ ∈ inertia p, B.act τ = 1 := by
  obtain ⟨c, pc, plain⟩ := B.exists_plain
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (show 0 < c / 8 by positivity) (4 ^ 4 * max 1 gauss4 / (c / 12) ^ 2)
  obtain ⟨δ, pδ, tiny⟩ := exists_pos_mul_lt (mul_pos pη pc) 106
  obtain ⟨N, pos, h, ph, J, plain⟩ := plain δ pδ
  obtain ⟨J', far⟩ := B.exists_moves
  obtain ⟨I, pI, few⟩ := B.exists_finset (J' + J + 1)
  have := NeZero.of_pos pos
  filter_upwards [Ramified.exists_settles S gauss4 zero_le_one (ε := 2 * δ) (h := 4 * (δ * h / 16)) (by positivity) (by positivity) pI, B.eventually_good]
    with p law good
  suffices all : ∀ e, inertia p ≤ B.level e from fun τ m => Matrix.ext fun i j =>
    PadicInt.ext_of_toZModPow.1 fun e => congr($((Arithmetic.mem_level _).1 (all e m)) i j)
  intro e
  induction e with
  | zero => exact fun _ _ => B.mem_level_iff.2 (by simp [PadicInt.norm_le_one])
  | succ e ih =>
  by_contra ramified
  obtain ⟨Z₀, _, q₀, ker₀, -⟩ := B.exists_fine e
  obtain ⟨Z', _, q, ker, fine⟩ := B.exists_fine (e + (J' + J + 1))
  obtain ⟨Δ, card, sub⟩ := few e Z' q fun u => (ker u).2
  obtain ⟨σ, s, moves, settles⟩ := law Z₀ Z' q₀ q (Linear.lie _) (nd Z' q) (fun u m => (ker₀ u).2 ⟨S.T.pos_inertia p u m, good u m, ih (S.T.galois_inertia p u m)⟩)
    Δ card (fun u k => sub u ((ker₀ u).1 k)) _ inferInstance (B.isOpen_level _) (fun u k => Arithmetic.level_anti _ (by simp) ((ker u).1 k).2.2) ramified
  obtain ⟨zero, one, -⟩ := (ker₀ σ).1 s
  have pl : (1 : ℝ) ≤ ℓ := mod_cast NeZero.one_le
  obtain ⟨n, defect, moves, moved, fine, lN, far, ⟨settles, j⟩, long⟩ := ((plain (e + (J' + J + 1))).1.and <|
    ((plain (e + (J' + J + 1))).2 _ ((far e _ moves).trans' (by simp only [pow_add]; field_simp; exact pl))).and <|
    (B.moved_le N (e + (J' + J + 1)) 1 0 (.range 2) ((-1) ^ ·) (div_pos pc four_pos)).and <| fine.and <| (eventually_ge_atTop N).and <| (eventually_far 2).and <|
    (eventually_pow (Eventually.and settles (eventually_cast_ge 1)) 2).and (tendsto_root.eventually_ge_atTop (log p + 1))).exists
  generalize e + (J' + J + 1) = k at defect moves moved fine
  have f := fine N lN _ 1 le_rfl j
  obtain ⟨ξ, mem, near⟩ := settles _ (Loads.Picks.isMarking (W := unitLoads Z 1) ⟨(f.measurable ()).indicator (band_measurableSet ..), fun ζ => by
    by_cases h : ζ ∈ unitBand Z 0 <;> simp [h]⟩ (B.constantMarks (N := N) (k := k) (n := n) (τ := 0)) fun _ _ _ m =>
    abs_pos_le (mem_of_indicator_ne_zero (f := fun _ => (1 : ℝ)) m))
    (B.fineOn f).steady 0 (√n) (by linarith [sqrt_nonneg n])
    fun ξ l => (eventually_ge_atTop √n).frequently.mono fun P m => funext (B.Y_one (N := N) (k := k) (n := n)) ▸ B.reduced_defect_le ph pδ (defect ξ l P m)
  simp only [← B.Y_one] at near
  refine moves ξ mem.1 ((Nearly.of_integral (ε := c) (BddReal.integrable (by fun_prop)) (.of_forall fun _ => dist_nonneg) pη (near.trans (by linarith))).mono_ae le_rfl
    (ae_restrict_of_forall_mem (band_measurableSet ..) fun z m d => ?_))
  have := moved (σ ^ ·) (by simp [zero]) (by simp [Finset.sum_range_succ, one]) z ⟨mem.1.trans m.1, by linarith [m.2, mem.2]⟩ _ isMetric_d2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, map_one, one_mulVec, one_smul, neg_smul, zero_add, mul_one, d2_self,
    ← sub_eq_add_neg, neg_sub] at this
  grw [this, Ramified.d2_le_dist (s := c / 12) (by linarith [le_max_left 1 gauss4]) (by positivity) (B.momentLE_Y N k n z) (B.momentLE_Y N k n (z * σ)), d]
  linarith

end FiniteCoverTheory.FrobeniusIntegralMatrices.Box
