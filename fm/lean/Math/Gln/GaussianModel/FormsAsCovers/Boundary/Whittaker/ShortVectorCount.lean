import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp Grand.Cusp.Bessel
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem finite_rat {K : Set (Fin n → Adele E)} (c : IsCompact K) : (rat ⁻¹' K).Finite :=
  (Set.Finite.pi fun i => finite_of_isCompact (c.image (continuous_apply i))).subset fun _ m _ _ => ⟨_, m, rfl⟩

theorem exists_coords {K : Set (Fin n → Adele E)} (c : IsCompact K) : ∃ Z, IsCompact Z ∧ ∀ v ∈ K, ∀ i, v i ∈ Z :=
  ⟨_, isCompact_iUnion fun i => c.image (continuous_apply i), fun v m i => Set.mem_iUnion.2 ⟨i, v, m, rfl⟩⟩

theorem exists_vecMul {K : Set (Fin n → Adele E)} {C : Set (GA n E)} (c : IsCompact K) (k : IsCompact C) :
    ∃ K', IsCompact K' ∧ ∀ v ∈ K, ∀ g ∈ C, v ᵥ* g.1 ∈ K' :=
  ⟨_, (c.prod k).image (continuous_fst.matrix_vecMul Units.continuous_val.snd'), fun v a g b => ⟨(v, g), ⟨a, b⟩, rfl⟩⟩

theorem count_line {Z : Set (Adele E)} (c : IsCompact Z) :
    ∃ B ≥ 0, ∀ (t : Idele E) (S : Finset E), (∀ a ∈ S, t.1 * algebraMap E _ a ∈ Z) → S.card ≤ B * (1 + (inorm t)⁻¹) := by
  classical
  obtain ⟨N, ne, i⟩ := exists_denominator_compact c
  obtain ⟨R, p, r⟩ := (c.image continuous_arch).isBounded.exists_pos_norm_le
  obtain ⟨B, q, b⟩ := sum_envelope_le (F := E) ne (Nat.lt_succ_self _)
  refine ⟨(1 + R) ^ (Module.finrank ℚ E + 1) * B, by positivity, fun t S h => ?_⟩
  rw [mul_assoc, ← inv_mul_le_iff₀ (by positivity), mul_comm, ← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ _ _ fun a m => ?_).trans (b t 0 S)
  rw [zero_add, envelope, ite_eq_left (i _ (h a m))]
  gcongr
  exact r _ ⟨_, h a m, rfl⟩

variable (n E) in
theorem exists_siegel (r : ℝ) : ∃ C : Set (GA n E), IsCompact C ∧ ∃ B, ∀ g, |detPos g| ≤ r →
    ∃ γ t, ∃ c ∈ C, g = global γ * torus E t * c ∧ ∀ i, |t i|.exp ≤ B * height g := by
  obtain ⟨C, k, h⟩ := reduction n E
  obtain ⟨B, b⟩ := height_siegel k
  obtain ⟨D, d⟩ := k.exists_bound_of_continuousOn continuous_detPos.continuousOn
  refine ⟨C, k, (r + D).exp * B, fun g l => ?_⟩
  obtain ⟨γ, t, -, c, m, rfl⟩ := h g
  refine ⟨γ, t, c, m, rfl, fun i => ?_⟩
  have e := log_detNorm (torus E t)
  rw [detNorm_torus, Real.log_exp] at e
  have o : (1 : ℝ) ≤ Module.finrank ℚ E := mod_cast Module.finrank_pos
  have s : |∑ j, t j| ≤ r + D := by
    refine (le_mul_of_one_le_left (abs_nonneg _) (o.trans (le_abs_self _))).trans ?_
    have := d c m
    rw [detPos_mul, detPos_mul, detPos_global] at l
    rw [← abs_mul, e]; rw [Real.norm_eq_abs] at this; grind
  have u : |∑ j, (t i - t j)| ≤ ∑ _ : Fin n, Bounded.spread t :=
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => Bounded.abs_le_spread t i j)
  have p : (1 : ℝ) ≤ n := mod_cast i.pos
  have : |t i| ≤ r + D + Bounded.spread t := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at u
    have z := (abs_nonneg _).trans s
    rw [abs_le] at s u ⊢
    constructor <;> nlinarith
  grw [this, Real.exp_add, (b t c m).1, mul_assoc (global γ), height_global_mul, mul_assoc]

variable (n E) in
theorem mahler (r R : ℝ) : ∃ C : Set (GA n E), IsCompact C ∧ ∀ g, |detPos g| ≤ r → height g ≤ R → ∃ γ, ∃ c ∈ C, g = global γ * c := by
  obtain ⟨C, k, B, h⟩ := exists_siegel E n r
  refine ⟨_, ((isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℝ) (|B| * R)).image (continuous_torus (E := E))).mul k, fun g d l => ?_⟩
  obtain ⟨γ, t, c, m, e, b⟩ := h g d
  refine ⟨γ, _, ⟨_, ⟨t, fun i _ => mem_closedBall_zero_iff.2 ?_, rfl⟩, c, m, rfl⟩, e.trans (mul_assoc ..)⟩
  have := mul_le_mul (le_abs_self B) l (height_pos g).le (abs_nonneg B)
  rw [Real.norm_eq_abs]; linarith [b i, Real.add_one_le_exp |t i|]

theorem count_le {K : Set (Fin n → Adele E)} (c : IsCompact K) (r : ℝ) : ∃ B, ∀ g : GA n E, |detPos g| ≤ r →
    ∀ S : Finset (Fin n → E), (∀ ξ ∈ S, rat ξ ᵥ* g.1 ∈ K) → S.card ≤ B * height g ^ (Module.finrank ℚ E * n) := by
  classical
  obtain ⟨C, k, B, h⟩ := exists_siegel E n r
  obtain ⟨K', c', v⟩ := exists_vecMul c k.inv
  obtain ⟨Z, cz, z⟩ := exists_coords c'
  obtain ⟨A, p, a⟩ := count_line cz
  refine ⟨(A * (2 * B ^ Module.finrank ℚ E)) ^ n, fun g d S s => ?_⟩
  obtain ⟨γ, t, c, m, e, b⟩ := h g d
  have l (i) : (S.image fun ξ => (ξ ᵥ* γ.1) i).card ≤ A * (2 * (B * height g) ^ Module.finrank ℚ E) := by
    refine (a (dilate E (t i)) _ (Finset.forall_mem_image.2 fun ξ x => ?_)).trans ?_
    · have := z _ (v _ (s ξ x) _ (Set.inv_mem_inv.2 m)) i
      rwa [vecMul_vecMul, ← Units.val_mul, e, mul_inv_cancel_right, Units.val_mul, ← vecMul_vecMul, vecMul_global, coe_torus, vecMul_diagonal, mul_comm] at this
    · grw [two_mul, ← b i, inorm_dilate, ← Real.exp_neg, ← Real.exp_nat_mul]
      gcongr
      · exact Real.one_le_exp (by positivity)
      · rw [← mul_neg]; gcongr; exact neg_le_abs _
  have : S.card ≤ (Fintype.piFinset fun i => S.image fun ξ => (ξ ᵥ* γ.1) i).card :=
    Finset.card_le_card_of_injOn (· ᵥ* γ.1) (fun ξ m => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ m)
      (vecMul_injective_of_isUnit γ.isUnit).injOn
  grw [this, Fintype.card_piFinset, Nat.cast_prod, Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => l i]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul, ← mul_pow]
  exact le_of_eq (by rw [mul_pow B, mul_assoc, mul_assoc])

variable (n E) in
theorem height_le_count [NeZero n] (r : ℝ) : ∃ B ≥ 0, ∀ (g : GA n E) (M : ℝ), |detPos g| ≤ r →
    (∀ ξ ≠ 0, ∀ m : ℕ, (∀ j < m, ∀ i, (rat (j • ξ) ᵥ* g.1) i ∈ cube E 1) → m ≤ M) → height g ≤ B * M ^ n := by
  classical
  refine ⟨max 1 (r.exp ^ (Module.finrank ℚ E : ℝ)⁻¹), by positivity, fun g M d h => ?_⟩
  have o : 1 ≤ M := by simpa using h 1 one_ne_zero 1 fun j l i => by simpa [Nat.lt_one_iff.1 l] using mem_of_mem_nhds (cube_mem_nhds one_pos)
  have p : 0 < M := by positivity
  have s : M⁻¹ ≤ shortest g := le_shortest fun ξ ρ ne m => not_lt.1 fun l => (Nat.lt_floor_add_one M).not_ge <| mod_cast
    h ξ ne (⌊M⌋₊ + 1) fun j q i => by
      have z := nonneg_of_cube (m i)
      rw [map_nsmul, smul_vecMul, Pi.smul_apply]
      refine ⟨?_, nsmul_mem (m i).2 j⟩
      grw [map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul, (m i).1, (Nat.le_floor_iff p.le).1 (Nat.le_of_lt_succ q), l, mul_inv_cancel₀ p.ne']
  refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left ..) (one_le_pow₀ o)) ?_
  have := detRoot_pos g
  grw [← s, inv_pow, div_inv_eq_mul, ← le_max_right, detRoot_apply, detNorm_eq_exp, neg_le_abs, d]

end FormsAsCovers.Boundary.Whittaker
