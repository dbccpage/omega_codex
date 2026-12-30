import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.CocycleLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Matrix NormedSpace ProPGrothendieck.SenTheoryCharts
open scoped Topology
section
variable {p : ℕ} [Fact p.Prime] {δ : ℝ} {l : ℕ}
theorem norm_pow_sub_one_le_of_root_of_unity (d0 : 0 ≤ δ) (d : δ ^ p ^ l = (p : ℝ)⁻¹) {z : ℂ_[p]} (n : ‖z‖ = 1) (h : z ^ p ^ l = 1) (k : ℕ) : ‖z ^ k - 1‖ ≤ δ := by
  have a : ‖z - 1‖ ≤ δ := by
    have := frobenius_norm_add_one_pow_prime_pow_sub_le (p := p) (Y := ⊤) (f := Module.toAddMonoidEnd ℂ_[p] ℂ_[p] (z - 1)) (fun x _ => ⟨trivial, norm_mul_le_of_le_of_mul_le₂ (norm_sub_le_of_le_of_le n.le norm_one.le) le_rfl (one_mul _).le⟩) l (one_mem _)
    rw [← map_one (Module.toAddMonoidEnd ℂ_[p] ℂ_[p]), ← map_add, ← map_pow, ← map_pow, sub_add_cancel, h, norm_one, mul_one, ← d] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) d0 (pow_ne_zero l (Fact.out : p.Prime).ne_zero)).1 (by
      change ‖(1 : ℂ_[p]) * 1 - 1 - (z - 1) ^ p ^ l * 1‖ ≤ _ at this
      simpa using this)
  induction k with
  | zero => simpa using d0
  | succ k ih => rw [show z ^ (k + 1) - 1 = (z ^ k - 1) * z + (z - 1) by ring]; exact norm_add_le_of_le_of_le₂ (norm_mul_le_of_le_of_mul_le₂ ih n.le (mul_one _).le) a
theorem exists_approximate_trivialisation {Γ ι : Type} [Group Γ] [MulSemiringAction Γ ℂ_[p]] [Fintype ι] [DecidableEq ι] (iso : ∀ (s : Γ) (x : ℂ_[p]), ‖s • x‖ = ‖x‖) (d0 : 0 < δ) (d1 : δ ≤ 1) (d : δ ^ p ^ l = (p : ℝ)⁻¹)
    (ρ : Γ → Matrix ι ι ℚ_[p]) (k : ι → ℕ) (hk : ∀ i, k i < p ^ l) (h : ∀ s i j, ‖ρ s i j‖ ≤ 1 ∧ (¬ k i < k j → ‖(ρ s - 1) i j‖ < 1)) (u : Γ → Mx ι ℂ_[p]) (hu : ∀ s, u s = bc (ρ s)) :
    ∃ D : (Mx ι ℂ_[p])ˣ, ‖D.1‖ ≤ 1 ∧ ‖D⁻¹.1‖ ≤ p ∧ ∀ s, ‖D⁻¹.1 * (u s * s • D.1) - 1‖ ≤ δ := by
  have q0 := pow_pos (Fact.out : p.Prime).pos l
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) q0
  have n : ‖π‖ = δ := (pow_left_inj₀ (norm_nonneg _) d0.le q0.ne').1 (by rw [← norm_pow, hπ, d, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p])
  have π0 : π ≠ 0 := norm_pos_iff.1 (n ▸ d0)
  have dg : ∀ (v : ι → ℂ_[p]) (M : ℝ), 0 ≤ M → (∀ i, ‖v i‖ ≤ M) → ∀ i j, ‖diagonal v i j‖ ≤ M := fun v M a b i j => by rw [diagonal_apply]; split_ifs <;> simp [a, b]
  have lp : ∀ {a : ℚ_[p]} (i : ι), ‖a‖ < 1 → ‖a‖ ≤ δ ^ (k i + 1) := fun {a} i ha => (norm_coe_le_inv_prime_of_norm_lt_one (x := ⟨a, ha.le⟩) ha).trans (d ▸ pow_le_pow_of_le_one d0.le d1 (hk i))
  refine ⟨⟨diagonal fun i => π ^ k i, diagonal fun i => (π ^ k i)⁻¹, (diagonal_mul_diagonal _ _).trans (by simp [π0]; rfl), (diagonal_mul_diagonal _ _).trans (by simp [π0]; rfl)⟩,
    (Mx.le_iff _ zero_le_one).2 (dg _ _ zero_le_one fun i => by rw [norm_pow, n]; exact pow_le_one₀ d0.le d1), (Mx.le_iff _ (by positivity)).2 (dg _ _ (by positivity) fun i => ?_),
    fun s => (Mx.le_iff _ d0.le).2 fun i j => ?_⟩
  · rw [norm_inv, norm_pow, n, ← inv_inv (p : ℝ), ← d]
    exact inv_anti₀ (by positivity) (pow_le_pow_of_le_one d0.le d1 (hk i).le)
  rw [hu]
  show ‖(diagonal (fun i => (π ^ k i)⁻¹) * (bc (ρ s) * (diagonal fun i => π ^ k i).map (s • ·))) i j - (1 : Matrix ι ι ℂ_[p]) i j‖ ≤ δ
  rw [diagonal_map (smul_zero s), diagonal_mul, mul_diagonal, smul_pow', show bc (ρ s) i j = algebraMap ℚ_[p] ℂ_[p] (ρ s i j) from rfl]
  obtain rfl | ij := eq_or_ne i j
  · have z1 : ‖s • π / π‖ = 1 := by rw [norm_div, iso, div_self (norm_ne_zero_iff.2 π0)]
    have z2 := norm_pow_sub_one_le_of_root_of_unity d0.le d z1 (by rw [div_pow, ← smul_pow', hπ, show s • (p : ℂ_[p]) = p from map_natCast (MulSemiringAction.toRingHom Γ ℂ_[p] s) p, div_self (hπ ▸ pow_ne_zero _ π0)]) (k i)
    have := norm_add_le_of_le_of_le₂ (norm_mul_le_of_le_of_mul_le₂ (((norm_algebraMap' ℂ_[p] _).trans_le (lp i ((h s i i).2 (lt_irrefl _)))).trans (pow_le_of_le_one d0.le d1 (by omega))) (y := (s • π / π) ^ k i) (B := 1) (by rw [norm_pow, z1, one_pow]) (mul_one _).le) z2
    refine (congrArg norm ?_).trans_le this
    rw [Matrix.sub_apply, one_apply_eq, one_apply_eq, map_sub, map_one, div_pow]; ring
  · rw [one_apply_ne ij, sub_zero, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, iso, n, norm_algebraMap', inv_mul_le_iff₀ (by positivity), ← pow_succ]
    by_cases c : k i < k j
    · exact (mul_le_of_le_one_left (by positivity) (h s i j).1).trans (pow_le_pow_of_le_one d0.le d1 c)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ d0.le d1)).trans (lp i (by simpa [one_apply_ne ij] using (h s i j).2 c))
def unitsOneModPow (p : ℕ) [Fact p.Prime] (m : ℕ) : Subgroup ℤ_[p]ˣ where
  carrier := {u | (p : ℤ_[p]) ^ m ∣ u - 1}
  mul_mem' {a b} x y := show _ ∣ a.1 * b.1 - 1 by rw [show a.1 * b.1 - 1 = a.1 * (b.1 - 1) + (a.1 - 1) by ring]; exact (Dvd.dvd.mul_left y _).add x
  one_mem' := by simp
  inv_mem' {a} x := show _ ∣ a⁻¹.1 - 1 by rw [show a⁻¹.1 - 1 = -a⁻¹.1 * (a.1 - 1) by rw [neg_mul, mul_sub, a.inv_mul, mul_one, neg_sub]]; exact Dvd.dvd.mul_left x _
end
theorem rpow_exponent_inequalities {p : ℕ} (hp : 1 < p) (b j l : ℕ) (h : 3 * b + 4 ≤ j) : ((p : ℝ) ^ (-1 / (p : ℝ) ^ l)) ^ p ^ l = (p : ℝ)⁻¹ ∧ (p : ℝ) ^ (-1 / (p : ℝ) ^ l) < 1 ∧
    ((p : ℝ) ^ (((b : ℝ) + 1) / (p : ℝ) ^ (j + l))) ^ 3 * (p : ℝ) ^ (-1 / (p : ℝ) ^ l) ≤ (p : ℝ) ^ (-1 / (p : ℝ) ^ (j + l)) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp
  refine ⟨by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_pow, div_mul_cancel₀ _ (by positivity), Real.rpow_neg_one],
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos (by norm_num) (by positivity)), ?_⟩
  have : 3 * (b : ℝ) + 4 ≤ (p : ℝ) ^ j := by exact_mod_cast h.trans (Nat.lt_pow_self hp).le
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le p1.le ?_
  rw [show -1 / (p : ℝ) ^ l = -(p : ℝ) ^ j / (p : ℝ) ^ (j + l) by rw [pow_add]; field_simp, div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
theorem lc_of : L1 → LC := by
  intro l1 p _ T hT
  have hp := (Fact.out : p.Prime).one_lt
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp
  have : CompactSpace T := isCompact_iff_compactSpace.1 (T.isClosed_of_isOpen hT.2.1).isCompact
  obtain ⟨γ, B, hγ, ev⟩ := l1 p T hT
  obtain ⟨m0, hm⟩ := eventually_atTop.1 ev
  obtain ⟨b, hb⟩ := exists_nat_ge B
  obtain ⟨j, j1, j2⟩ : ∃ j, m0 ≤ j ∧ 3 * b + 4 ≤ j := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨p ^ (j + 2), 1, fun ι _ _ ρ N k cρ h => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log p N + 1 := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3⟩ := rpow_exponent_inequalities hp b j l j2
  obtain ⟨n4, n5, -⟩ := rpow_exponent_inequalities hp b j (j + l) j2
  obtain ⟨s1, s2⟩ := hm (j + l) (j1.trans (Nat.le_add_right _ _))
  have o := Od_inertiaCyclotomicChar_of_isOpen hT.1 T hT.2.1
  have o' := Od_matrix (n := ι) o
  let u : T → Mx ι ℂ_[p] := fun s => bc (ρ s)
  obtain ⟨D, d1, d2, d3⟩ := exists_approximate_trivialisation o.iso (by positivity) n2.le n1 ρ (fun i => k i) (fun i => (k i).2.trans (hl ▸ Nat.lt_pow_succ_log_self hp N)) h u fun _ => rfl
  obtain ⟨g1, g2⟩ := cocycle_twist_by_coboundary o' (u := u) (fun s t => by
    rw [show s • u t = u t from Matrix.ext fun i j => padicAbsGalois_smul_algebraMap s.1.1 _]
    exact (congrArg bc (map_mul ρ s t)).trans Matrix.map_mul) (cρ.matrix_map (continuous_algebraMap _ _)) D
  have e0 : 0 < ((b : ℝ) + 1) / (p : ℝ) ^ (j + l) := by positivity
  have e1 : (p : ℝ) ^ (B / (p : ℝ) ^ (j + l)) ≤ (p : ℝ) ^ (((b : ℝ) + 1) / (p : ℝ) ^ (j + l)) :=
    Real.rpow_le_rpow_of_exponent_le p1.le (div_le_div_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨P, A, a0, a1, a2, a3⟩ := exists_odG_norm_le hT.1 o' g2 g1 d3 (Real.one_le_rpow p1.le e0.le) n3 n5 n4.le (fun N => by
      obtain ⟨x, ⟨h1, h2⟩, h3⟩ := top_inf_eq ((inertiaCyclotomicChar p).comp T.subtype).ker ▸ exists_traceOne_norm_le (inertiaCyclotomicChar p) T hT.2.1 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p (by have := hT.1; omega) _ e0) ⟨⊤, inferInstanceAs (⊤ : Subgroup T).Normal⟩ N
      let f : ℂ_[p] →+* Mx ι ℂ_[p] := Matrix.scalar ι
      have e : ∀ s : T, s • f x = f (s • x) := fun s => Matrix.diagonal_map (smul_zero s)
      have := Subgroup.finiteIndex_of_finite_quotient (H := N.toSubgroup)
      refine ⟨f x, ⟨fun s hs => (e s).trans (congrArg f (h1 s hs)), ?_⟩, (Mx.le_iff _ (by positivity)).2 fun i j => ?_⟩
      · simp only [e]
        rw [← map_finsum f (Set.toFinite _)]; exact (congrArg f h2).trans (map_one f)
      · show ‖Matrix.diagonal (fun _ => x) i j‖ ≤ _
        rw [Matrix.diagonal_apply]; split_ifs
        exacts [h3, norm_zero.trans_le (by positivity)]) (g := γ) hγ ((unitsOneModPow p (j + l)).comap ((inertiaCyclotomicChar p).comp T.subtype)) (fun s hs => hs)
    (fun x hx => (Mx.le_iff _ (by positivity)).2 fun i i' => (s1 (x i i') fun s hs => congrFun (congrFun (hx.2 s hs) i) i').trans (mul_le_mul_of_nonneg_left (Mx.ent x i i') (by positivity)))
    fun f hf M hM => by
      choose a ha y hy h1 h2 h3 using fun i i' => s2 (f i i') fun s hs => congrFun (congrFun (hf.2 s hs) i) i'
      have M0 := (norm_nonneg f).trans hM
      have w := fun i i' => mul_le_mul e1 ((Mx.ent f i i').trans hM) (norm_nonneg _) (by positivity)
      exact ⟨a, ⟨trivial, fun s hs => Matrix.ext fun i i' => ha i i' s hs⟩, y, ⟨trivial, fun s hs => Matrix.ext fun i i' => hy i i' s hs⟩, Matrix.ext h1,
        (Mx.le_iff _ (by positivity)).2 fun i i' => (h2 i i').trans (w i i'), (Mx.le_iff _ (by positivity)).2 fun i i' => (h3 i i').trans (w i i')⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Mx ι ℂ_[p], Θ = (D * P).1 * A * (D * P)⁻¹.1 := ⟨_, rfl⟩
  refine ⟨Θ, ⟨D * P, a0.mono fun s hs r r1 r2 => ?_⟩, fun i i' => (Mx.ent Θ i i').trans ?_⟩
  · have e := exp_smul_mul_unit_eq_unit_mul_exp_smul (D * P) (x := Θ) (y := A) (by rw [hΘ, Units.inv_mul_cancel_right]) (r : ℚ_[p])
    have e' := hs r ⟨r1, (exp_zC_eq_zC_iff ex_holds₂ hT.1 r1).1 r2⟩
    have e2 : u s * s • (D * P).1 = exp ((r : ℚ_[p]) • Θ) * (D * P).1 := by rw [e, Units.val_mul, smul_mul', mul_assoc, ← e', ← mul_assoc D.1, Units.mul_inv_cancel_left, mul_assoc]
    rw [show (r : ℚ_[p]) • Θ = zC p r • Θ from Matrix.ext fun i j => Algebra.smul_def (r : ℚ_[p]) (Θ i j)] at e2
    exact e2
  · have : (p : ℝ) ^ Nat.log p N ≤ N := by exact_mod_cast Nat.pow_log_le_self p (k i).pos.ne'
    rw [hΘ, _root_.mul_inv_rev]
    refine norm_mul_le_of_le_of_mul_le₂ (norm_mul_le_of_le_of_mul_le₂ (norm_mul_le_of_le_of_mul_le₂ d1 a1 (one_mul _).le) a3 (one_mul _).le) (norm_mul_le_of_le_of_mul_le₂ a2 d2 (one_mul _).le) ?_
    rw [hl, pow_one, show (p : ℝ) ^ (j + (Nat.log p N + 1)) * p = p ^ (j + 2) * p ^ Nat.log p N by ring]
    exact mul_le_mul_of_nonneg_left this (by positivity)
end ProPGrothendieck.SurfaceGroupOuterActions.C
