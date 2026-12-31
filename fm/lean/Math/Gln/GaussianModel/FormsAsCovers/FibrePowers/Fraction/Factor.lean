import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Basic

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology
open Grand.Volume (Exact IsUnits Rep Apt vol counter)
open Grand.Variety (late)
open scoped Pointwise Grand.Volume

theorem exists_errors {p : ℝ → ℕ → Prop} (h : ∀ δ > 0, ∀ᶠ n in late, p δ n) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ ∀ ε > 0, ∀ᶠ n in late, δ n ≤ ε ∧ p (δ n) n := by
  obtain ⟨m, lim, all⟩ := (slow_tendsto.and (slow_of_eventually (l := (late : Filter ℕ)) (.of_forall fun m : ℕ => h (1 / (m + 1)) (by positivity)))).exists
  exact ⟨fun n => 1 / (m n + 1), fun _ => by positivity, fun ε e => ((tendsto_one_div_add_atTop_nhds_zero_nat.comp lim).eventually_le_const e).and all⟩

namespace Factor
variable (𝓕 : Factor) {P P' : Val 𝓕.E → ℝ} {N W Z : ℕ → Finset (Op 𝓕.F)} {ε : ℝ}

variable {𝓕} in
theorem IsBase.copy (g : ℕ → Laurent.Sym) : 𝓕.IsBase Z → 𝓕.IsBase (g • Z) | ⟨Y, r, o, z⟩ => ⟨Y, fun n => (r n).copy _, Volume.one_le_copy o g, z⟩

theorem exists_precision (e : 0 < ε) : ∃ θ > 0, ∀ N V W v w, (counter 𝓕.stable).HasMult W v → (counter 𝓕.stable).HasMult V w → 0 < w → 1 ≤ V →
    Apt N V → Apt N W → (v + w) * (counter 𝓕.stable).tail (N * V ⊔ W) (v + w) < v + θ * w →
      ∀ R, ∃ Z, 𝓕.IsBase Z ∧ Apt R Z ∧ ∀ᶠ n in late, Frac (Op 𝓕.k.lin) ε (N n) (W n * Z n) := by
  refine (Volume.exists_move (K := Op 𝓕.k.lin) (F := Op 𝓕.F) (𝒰 := late) e).imp fun θ => .imp_right fun move N V W v w hw hv p one a b near R => ?_
  obtain ⟨Y, κ, Z, r, o, neg, reads⟩ := Volume.exists_base 𝓕.stable ![V, W, N * V ⊔ W, N, R]
  have c : Apt N Z := (reads 3).apart
  refine ⟨Z, ⟨Y, r, o, neg⟩, (reads 4).apart, ?_⟩
  filter_upwards [move _ N V W Z κ v w hw hv p (one.trans (Volume.le_mul_of_one o V)) ((a.symm.sup b.symm).sup c.symm).symm (reads 0) (reads 1) (reads 2) near]
  rintro n ⟨σ, -, unit, sep, y, small, le⟩
  refine ⟨1, σ, y, by simpa using (b.symm.mul c.symm).symm.1 n, small, unit, sep, fun s m => ?_⟩
  obtain ⟨x, i, t, d, e⟩ := Submodule.mem_sup.1 (le (Submodule.subset_span (Finset.mul_mem_mul m (Finset.mem_singleton_self σ))))
  exact ⟨x, by rwa [one_smul], by rwa [← e, add_sub_cancel_left]⟩

theorem exists_frac (p : IsPolytope P) (p' : IsPolytope P') (le : P ≤ P') (same : ∀ Q, IsPolytope Q → vol 𝓕.numbers (P' + Q) ≤ vol 𝓕.numbers (P + Q))
    (b : (𝓕.isUnits.monos 𝓕.stable).Below N (Toric.points P')) (w : (𝓕.isUnits.monos 𝓕.stable).Fills W (Toric.points P)) :
    ∃ Z, 𝓕.IsBase Z ∧ Apt W Z ∧ ∀ ε > 0, ∀ᶠ n in late, Frac (Op 𝓕.k.lin) ε (N n) (W n * Z n) := by
  suffices ∀ δ > 0, ∃ (Y : ℕ → Sys 𝓕.F) (Z : ℕ → Finset (Op 𝓕.F)), (∀ n, Rep 𝓕.k (Y n) (Z n)) ∧ 1 ≤ Z ∧ Apt W Z ∧ 𝓕.H.Within late Y 1 δ ∧
      ∀ᶠ n in late, Frac (Op 𝓕.k.lin) δ (N n) (W n * Z n) by
    choose! Y Z r o a small f using this
    obtain ⟨δ, pos, h⟩ := exists_errors fun δ z => Eventually.and (small δ z) (f δ z)
    exact ⟨fun n => Z (δ n) n, ⟨_, fun n => r _ (pos n) n, fun n => o _ (pos n) n, fun ε e => (h ε e).mono fun _ h => ⟨h.2.1.1, h.2.1.2.trans h.1⟩⟩,
      ⟨fun n => (a _ (pos n)).1 n⟩, fun ε e => (h ε e).mono fun _ h => h.2.2.mono h.1⟩
  intro δ z
  obtain ⟨R⟩ : Nonempty 𝓕.Ruler := inferInstance
  obtain ⟨θ, t, move⟩ := 𝓕.exists_precision z
  obtain ⟨a, low⟩ := (tendsto_two_zpow.eventually (R.bounded.eventually_flow 𝓕.stable.scales one_pos (half_pos z))).exists
  have q : IsPolytope (((2 ^ a : ℚ) : ℝ) • R.Q) := R.polytope.smul (by positivity)
  obtain ⟨V, s, one, fill, c⟩ : ∃ V, (∀ n, Rep 𝓕.k (𝓕.φ.dyadic R.X a n) (V n)) ∧ 1 ≤ V ∧
      (𝓕.isUnits.monos 𝓕.stable).Fills V (Toric.points (((2 ^ a : ℚ) : ℝ) • R.Q)) ∧ Apt V W :=
    have ⟨V, r, o, f⟩ := R.fills (2 ^ a) (by positivity)
    have ⟨g, c⟩ := Volume.exists_separatedFamilies_smul V W
    ⟨g • V, fun n => by simpa [Scaling.dyadic] using (r n).copy _, Volume.one_le_copy o g, by rw [Volume.points_smul (by positivity)]; exact f.copy g, c⟩
  generalize ((2 ^ a : ℚ) : ℝ) • R.Q = Q at q fill
  have pos : 0 < (2 ^ a) ^ 𝓕.d * vol 𝓕.numbers R.Q := mul_pos (by positivity) R.big
  have mult : (counter 𝓕.stable).HasMult V ((2 ^ a) ^ 𝓕.d * vol 𝓕.numbers R.Q) := fun Λ l =>
    (Volume.tail_eq 𝓕.stable s one l).trans (𝓕.stable.hull_dyadic_min R.fills.systems (fun _ => R.fills.hull_eq R.polytope) a l.le)
  obtain ⟨g, off⟩ := Volume.exists_separatedFamilies_smul N (W ⊔ V)
  rw [Volume.separatedFamilies_sup_right] at off
  have both := Toric.points_add p q ▸ w.mul fill c.symm
  have whole := 𝓕.isUnits.hasMult 𝓕.stable (p.add q) both
  obtain ⟨Z, ⟨Y, r, o, neg⟩, apart, f⟩ := move (g • N) V (W * V) _ _ whole mult pos one off.2 (off.1.symm.mul off.2.symm).symm (by
    obtain ⟨U, u, -⟩ := (𝓕.isUnits.filled 𝓕.stable).fill (p'.add q)
    have z := add_pos_of_nonneg_of_pos whole.nonneg pos
    have below := Toric.points_add p' q ▸ (b.copy g).mul fill.1 off.2
    have := mul_le_mul_of_nonneg_left (((below.sup (both.1.mono (Toric.points_mono (by gcongr)))).sub u.2).le.tail_le z) z.le
    rw [𝓕.isUnits.hasMult 𝓕.stable (p'.add q) u _ z] at this
    exact (this.trans ((min_le_left ..).trans (same Q q))).trans_lt (lt_add_of_pos_right _ (mul_pos t pos))) (W ⊔ V)
  rw [Volume.separatedFamilies_sup_left] at apart
  exact ⟨_, V * Z, fun n => (s n).mul (r n) (apart.2.1 n), one.trans (Volume.le_mul_of_one o V), (c.mul apart.1.symm).symm,
    (low.mul (neg (δ / 4) (by positivity)) zero_le_one).mono (by linarith), f.mono fun n h => by simpa [mul_assoc] using h.copy_left (g n)⁻¹⟩

theorem exists_frac_of_tiny (p : IsPolytope P) (big : 0 < vol 𝓕.numbers P) (w : (𝓕.isUnits.monos 𝓕.stable).Fills W (Toric.points P)) (one : 1 ≤ W) (e : 0 < ε) :
    ∃ δ > 0, ∀ N : ℕ → Finset (Op 𝓕.F), (∀ᶠ n in late, Variety.Cover.Tiny 𝓕.H δ (N n)) →
      ∃ Z, 𝓕.IsBase Z ∧ Apt W Z ∧ ∀ᶠ n in late, Frac (Op 𝓕.k.lin) ε (N n) (W n * Z n) := by
  obtain ⟨θ, t, move⟩ := 𝓕.exists_precision e
  have z := add_pos big big
  refine (Variety.Cover.exists_tiny 𝓕.stable W (ε := θ / 4) z (by positivity)).imp fun δ => .imp_right fun small N tiny => ?_
  replace small := ((counter 𝓕.stable).tail_le_of_le z le_sup_right).trans <| small (N ⊔ 1) <| tiny.mono fun n ⟨X, S, r, s, h⟩ =>
    ⟨X, S, r, fun x m => (Finset.mem_union.1 m).elim (s ·) fun m => Finset.mem_one.1 m ▸ r.one_mem, h⟩
  obtain ⟨g, h, a, eq⟩ := Variety.exists_familyProduct (N ⊔ 1) W
  have mult := 𝓕.isUnits.hasMult 𝓕.stable p (w.copy h)
  obtain ⟨Z, b, c, f⟩ := move _ _ _ _ _ mult mult big (Volume.one_le_copy one h) a a (by
    rw [sup_eq_left.2 ((Volume.le_mul_of_one (Volume.one_le_copy le_sup_right g) (h • W)).trans a.commute.eq.ge), ← eq]
    nlinarith [(𝓕.isUnits.hasMult 𝓕.stable p w _ z).trans_le (min_le_left ..), mul_le_mul_of_nonneg_left small z.le, mul_pos t big]) (h • W)
  exact ⟨_, b.copy h⁻¹, by simpa using c.copy h⁻¹, f.mono fun n f =>
    Frac.subset (N := N n ∪ 1) (by simpa [Volume.copy_mul, -Volume.copy_sup] using (f.copy_left (g n)⁻¹).copy_right (h n)⁻¹) (by simp)⟩

end Factor
end FormsAsCovers.Powers
