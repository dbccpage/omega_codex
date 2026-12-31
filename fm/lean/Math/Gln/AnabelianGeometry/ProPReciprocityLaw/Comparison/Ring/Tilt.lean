import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.BMax
open Filter Topology

section ultrametric
variable {R : Type} [SeminormedCommRing R] [IsUltrametricDist R] {x y z : R} {r : ℝ} {q : ℕ}

theorem norm_add_le_of (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sub_le_of (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r :=
  sub_eq_add_neg x y ▸ norm_add_le_of hx (by rwa [norm_neg])

theorem norm_sub_le_trans (hx : ‖x - y‖ ≤ r) (hy : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r :=
  sub_add_sub_cancel x y z ▸ norm_add_le_of hx hy

theorem norm_le_of_sub (h : ‖x - y‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x‖ ≤ r :=
  sub_add_cancel x y ▸ norm_add_le_of h hy

omit [IsUltrametricDist R] in
theorem norm_mul_le_of (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ r :=
  (norm_mul_le_of_le hx hy).trans (mul_one r).le

variable [NormOneClass R]

variable (R) in
def unitBall : Subring R where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' := norm_add_le_of
  mul_mem' := norm_mul_le_of

theorem norm_pow_sub_pow_le (hq : ‖(q : R)‖ ≤ r) (hr : r ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ ≤ r) :
    ‖x ^ q - y ^ q‖ ≤ ‖x - y‖ * r := by
  obtain ⟨s, hs⟩ := sq_dvd_add_pow_sub_sub (R := unitBall R) ⟨x - y, h.trans hr⟩ ⟨y, hy⟩ q
  replace hs : (y + (x - y)) ^ q - y ^ (q - 1) * (x - y) * q - y ^ q = (x - y) ^ 2 * s :=
    congrArg Subtype.val hs
  rw [add_sub_cancel] at hs
  rw [show x ^ q - y ^ q = (x - y) * (q * y ^ (q - 1) + (x - y) * s) by linear_combination hs]
  exact norm_mul_le_of_le le_rfl
    (norm_add_le_of (norm_mul_le_of hq ((unitBall R).pow_mem hy _)) (norm_mul_le_of h s.2))

theorem norm_pow_pow_sub_le (hq : ‖(q : R)‖ ≤ r) (hr : r ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ ≤ r)
    (n : ℕ) : ‖x ^ q ^ n - y ^ q ^ n‖ ≤ r * r ^ n := by
  have h0 := (norm_nonneg _).trans h
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_succ, ← mul_assoc]
    exact (norm_pow_sub_pow_le hq hr ((unitBall R).pow_mem hy _)
      (ih.trans (mul_le_of_le_one_right h0 (pow_le_one₀ h0 hr)))).trans (by gcongr)

end ultrametric

variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}

theorem norm_prime_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem norm_smul_complex (c : K) (z : ℂ_[p]) : ‖c • z‖ = ‖c‖ * ‖z‖ := norm_mul (c : ℂ_[p]) z

variable (K) in
structure LocalData where
  π : K
  f : ℕ
  ne_zero : π ≠ 0
  norm_lt_one : ‖π‖ < 1
  norm_le : ∀ c : K, ‖c‖ < 1 → ‖c‖ ≤ ‖π‖
  f_ne_zero : f ≠ 0
  frobenius : ∀ c : K, ‖c‖ ≤ 1 → ‖c - c ^ p ^ f‖ < 1

open scoped NormedField Valued in
theorem exists_uniformiser (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
    [ProperSpace L] (h : ‖(p : L)‖ < 1) :
    ∃ (π : L) (f : ℕ), π ≠ 0 ∧ ‖π‖ < 1 ∧ (∀ c : L, ‖c‖ < 1 → ‖c‖ ≤ ‖π‖) ∧ f ≠ 0 ∧
      ∀ c : L, ‖c‖ ≤ 1 → ‖c - c ^ p ^ f‖ < 1 := by
  have : CompactSpace 𝒪[L] := isCompact_iff_compactSpace.1 <| by
    convert isCompact_closedBall (0 : L) 1
    exact Set.ext fun y => Valued.integer.mem_iff.trans mem_closedBall_zero_iff.symm
  let _ : (Valued.v (R := L)).RankOne := inferInstanceAs (NormedField.valuation (K := L)).RankOne
  have := Valued.integer.isDiscreteValuationRing_of_compactSpace (K := L)
  have := (Valued.integer.totallyBounded_iff_finite_residueField (K := L)).1
    isCompact_univ.totallyBounded
  have := Fintype.ofFinite 𝓀[L]
  have hres (c : 𝒪[L]) : IsLocalRing.residue _ c = 0 ↔ ‖c‖ < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valued.integer.isUnit_iff_norm_eq_one, (Valued.integer.norm_le_one c).lt_iff_ne]
  have : CharP 𝓀[L] p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((hres p).2 h)
  obtain ⟨f, -, hf⟩ := FiniteField.card 𝓀[L] p
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  refine ⟨π, f, mod_cast hπ.ne_zero, Valued.integer.norm_irreducible_lt_one hπ, fun c hc => ?_,
    f.ne_zero, fun c hc => ?_⟩
  · lift c to 𝒪[L] using Valued.integer.mem_iff.2 hc.le
    have := (hres c).2 hc
    rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at this
    obtain ⟨b, rfl⟩ := this
    exact norm_mul_le_of (R := L) le_rfl (Valued.integer.norm_le_one b)
  · lift c to 𝒪[L] using Valued.integer.mem_iff.2 hc
    exact (hres (c - c ^ p ^ (f : ℕ))).1 (by rw [map_sub, map_pow, ← hf, FiniteField.pow_card, sub_self])

variable (K) in
theorem nonempty_localData [FiniteDimensional ℚ_[p] K] : Nonempty (LocalData K) := by
  have := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨π, f, h₁, h₂, h₃, h₄, h₅⟩ := exists_uniformiser (p := p) K norm_prime_lt_one
  exact ⟨⟨π, f, h₁, h₂, h₃, h₄, h₅⟩⟩

namespace LocalData
variable (S : LocalData K)

def q : ℕ := p ^ S.f

theorem one_lt_q : 1 < S.q := Nat.one_lt_pow S.f_ne_zero hp.out.one_lt

theorem q_ne_zero : S.q ≠ 0 := S.one_lt_q.ne_bot

theorem norm_pos : 0 < ‖S.π‖ := norm_pos_iff.2 S.ne_zero

theorem norm_q : ‖(S.q : K)‖ ≤ ‖S.π‖ := S.norm_le _ <| by
  rw [q, Nat.cast_pow, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) norm_prime_lt_one S.f_ne_zero

theorem exists_eq_mul {c : K} (hc : ‖c‖ < 1) : ∃ b : K, ‖b‖ ≤ 1 ∧ c = S.π * b :=
  ⟨c / S.π, by rw [norm_div]; exact (div_le_one S.norm_pos).2 (S.norm_le c hc),
    (mul_div_cancel₀ c S.ne_zero).symm⟩

theorem scalar_induction {P : K → Prop} (integral : ∀ c, ‖c‖ ≤ 1 → P c)
    (step : ∀ c, 1 < ‖c‖ → P (S.π * c) → P c) (c : K) : P c := by
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one S.norm_lt_one).mul_const
    c).norm.eventually_le_const (u := 1) (by simp)).exists
  induction n generalizing c with
  | zero => exact integral c (by rwa [pow_zero, one_mul] at hn)
  | succ n ih =>
    exact (le_or_gt ‖c‖ 1).elim (integral c) fun h => step c h (ih _ (by rwa [← mul_assoc, ← pow_succ]))

def tilt : Submonoid (ℕ → ℂ_[p]) where
  carrier := {x | ∀ n, ‖x n‖ ≤ 1 ∧ x (n + 1) ^ S.q = x n}
  one_mem' := by simp
  mul_mem' hx hy n := ⟨norm_mul_le_of (hx n).1 (hy n).1, by simp [mul_pow, hx n, hy n]⟩

variable {S} in
theorem pow_pow {x : ℕ → ℂ_[p]} (hx : ∀ n, x (n + 1) ^ S.q = x n) (n : ℕ) : x n ^ S.q ^ n = x 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, hx, ih]

theorem tilt_pow (x : S.tilt) (n : ℕ) : x.1 n ^ S.q ^ n = x.1 0 := pow_pow (fun n => (x.2 n).2) n

theorem tilt_eq_zero (x : S.tilt) (n : ℕ) : x.1 n = 0 ↔ x.1 0 = 0 := by
  rw [← S.tilt_pow x n, pow_eq_zero_iff (pow_ne_zero n S.q_ne_zero)]

theorem mem_tilt {x : ℕ → ℂ_[p]} (h0 : ‖x 0‖ ≤ 1) (hx : ∀ n, x (n + 1) ^ S.q = x n) : x ∈ S.tilt :=
  fun n => ⟨by rwa [← pow_pow hx n, norm_pow,
    pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n S.q_ne_zero)] at h0, hx n⟩

theorem exists_tilt {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) : ∃ x : S.tilt, x.1 0 = z := by
  choose r hr using fun w : ℂ_[p] => IsAlgClosed.exists_pow_nat_eq w S.q_ne_zero.bot_lt
  exact ⟨⟨fun n => r^[n] z, S.mem_tilt hz fun n => by rw [Function.iterate_succ_apply', hr]⟩, rfl⟩

def piFlat : S.tilt := (S.exists_tilt (z := S.π) S.norm_lt_one.le).choose

@[simp] theorem piFlat_zero : S.piFlat.1 0 = S.π := (S.exists_tilt (z := S.π) S.norm_lt_one.le).choose_spec

theorem piFlat_ne_zero (n : ℕ) : S.piFlat.1 n ≠ 0 := by
  rw [Ne, tilt_eq_zero, piFlat_zero]
  exact mod_cast S.ne_zero

theorem piFlat_dvd {x : S.tilt} (hx : ‖x.1 0‖ ≤ ‖S.π‖) : S.piFlat ∣ x := by
  refine ⟨⟨fun n => x.1 n / S.piFlat.1 n, S.mem_tilt ?_ fun n => ?_⟩,
    Subtype.ext (funext fun n => (mul_div_cancel₀ _ (S.piFlat_ne_zero n)).symm)⟩
  · rw [norm_div, piFlat_zero]
    exact (div_le_one S.norm_pos).2 hx
  · rw [div_pow, (x.2 n).2, (S.piFlat.2 n).2]

def root (m : ℕ) : S.tilt →* S.tilt where
  toFun x := ⟨fun n => x.1 (n + m), fun n => by simpa [add_right_comm] using x.2 (n + m)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem root_apply (m n : ℕ) (x : S.tilt) : (S.root m x).1 n = x.1 (n + m) := rfl

theorem root_pow (m : ℕ) (x : S.tilt) : S.root m x ^ S.q ^ m = x :=
  Subtype.ext (funext fun n => pow_pow (x := fun k => x.1 (n + k)) (fun k => (x.2 (n + k)).2) m)

theorem exists_tilt_near {y : ℕ → ℂ_[p]} (h1 : ∀ n, ‖y n‖ ≤ 1)
    (hy : ∀ n, ‖y n - y (n + 1) ^ S.q‖ ≤ ‖S.π‖) : ∃ x : S.tilt, ∀ n, ‖y n - x.1 n‖ ≤ ‖S.π‖ := by
  have hr := S.norm_lt_one.le
  have step (n m) : ‖y (n + m) ^ S.q ^ m - y (n + (m + 1)) ^ S.q ^ (m + 1)‖ ≤ ‖S.π‖ * ‖S.π‖ ^ m := by
    rw [pow_succ', pow_mul]
    exact norm_pow_pow_sub_le (R := ℂ_[p]) S.norm_q hr ((unitBall _).pow_mem (h1 _) _) (hy _) m
  choose x hx using fun n => cauchySeq_tendsto_of_complete <|
    SeminormedAddCommGroup.cauchySeq_of_le_geometric (u := fun m => y (n + m) ^ S.q ^ m)
      S.norm_lt_one (step n)
  refine ⟨⟨x, fun n => ⟨le_of_tendsto' (hx n).norm fun m => (unitBall _).pow_mem (h1 _) _, ?_⟩⟩,
    fun n => le_of_tendsto' ((hx n).const_sub _).norm fun m => ?_⟩
  · refine tendsto_nhds_unique ((hx (n + 1)).pow _) (((tendsto_add_atTop_iff_nat 1).2 (hx n)).congr
      fun m => by rw [pow_succ, pow_mul, add_right_comm, add_assoc])
  induction m with
  | zero => simp
  | succ m ih => exact norm_sub_le_trans ih <|
    (step n m).trans (mul_le_of_le_one_right S.norm_pos.le (pow_le_one₀ S.norm_pos.le hr))

end LocalData
end MainClauses.AnabelianReciprocity.ProP.Comparison.BMax
