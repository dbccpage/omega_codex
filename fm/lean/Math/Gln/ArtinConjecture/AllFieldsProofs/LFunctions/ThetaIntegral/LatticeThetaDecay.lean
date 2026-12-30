import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle.SummationByParts
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.DeformedThetaSumEntire

variable {K : Type} [Field K] [NumberField K] {Φ : Finset (K →+* ℂ)} {I : Type} [Fintype I]

def hh (c : I → Φ → ℝ) (t : I → ℝ) (j : Φ) : ℝ := ∑ i, t i * c i j

def qf (c : I → Φ → ℝ) (t : I → ℝ) (x : K) : ℝ := ∑ j, hh c t j * ‖j.1 x‖ ^ 2

def rt (c : I → Φ → ℝ) (t : I → ℝ) : K →+ EuclideanSpace ℂ Φ :=
  AddMonoidHom.mk' (fun x => WithLp.toLp 2 fun j => (√(hh c t j) : ℂ) * j.1 x) fun x y => by
    ext j; simp [mul_add]

variable {c : I → Φ → ℝ} (hc : ∀ i j, 0 < c i j)
include hc

theorem metricCoefficient_nonneg {t : I → ℝ} (ht : ∀ i, 0 < t i) (j : Φ) : 0 ≤ hh c t j :=
  Finset.sum_nonneg fun i _ => (mul_pos (ht i) (hc i j)).le

theorem norm_sq_eq_quadraticForm {t : I → ℝ} (ht : ∀ i, 0 < t i) (x : K) : ‖rt c t x‖ ^ 2 = qf c t x := by
  rw [EuclideanSpace.norm_sq_eq, qf]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [rt, mul_pow, Real.sq_sqrt (metricCoefficient_nonneg hc ht j)]

theorem exists_between : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ (t : I → ℝ), (∀ i, 0 < t i) → ∀ j, a * ∑ i, t i ≤ hh c t j ∧ hh c t j ≤ b * ∑ i, t i := by
  obtain ⟨a, a0, ha⟩ := Pi.exists_forall_pos_add_lt (x := (0 : I × Φ → ℝ)) (y := fun q => c q.1 q.2) fun q => hc q.1 q.2
  obtain ⟨b, hb⟩ := Finite.exists_le fun q : I × Φ => c q.1 q.2
  refine ⟨a, max b 1, a0, zero_lt_one.trans_le (le_max_right _ _), fun t ht j => ⟨?_, ?_⟩⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have := ha (i, j); simp only [Pi.zero_apply, zero_add] at this
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left this.le (ht i).le
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm _ (t i)]; exact mul_le_mul_of_nonneg_left ((hb (i, j)).trans (le_max_left _ _)) (ht i).le

omit hc in
def fv : K →+ ((K →+* ℂ) → ℂ) := AddMonoidHom.mk' (fun x σ => σ x) fun x y => by ext σ; simp

variable (φ : K → ℂ) {M : ℕ} (M0 : M ≠ 0) (den : ∀ x, φ x ≠ 0 → ∃ a : 𝓞 K, (a : K) = M * x)
include M0

omit hc in
theorem gap_lat {x : K} (hx : ∃ a : 𝓞 K, (a : K) = M * x) (x0 : x ≠ 0) : 1 ≤ M * ‖fv x‖ := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨τ, hτ⟩ := exists_conjugate_one_le_norm (K := K) (α := a) (fun e => by
    rw [e] at ha; simp [M0, x0] at ha)
  rw [ha, map_mul, map_natCast, norm_mul, Complex.norm_natCast] at hτ
  exact hτ.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fv x) τ) (Nat.cast_nonneg _))

include den

omit hc in
theorem exists_summable {B : ℝ} (bd : ∀ x, ‖φ x‖ ≤ B) :
    ∃ d : ℕ, Summable fun x : K => ‖φ x‖ * ‖fv x‖⁻¹ ^ d := by
  let L0 : AddSubgroup K := ((integralClosure ℤ K).toSubring.toAddSubgroup).comap (AddMonoidHom.mulLeft (M : K))
  have mem : ∀ x, φ x ≠ 0 → x ∈ L0 := fun x hx => by
    obtain ⟨a, ha⟩ := den x hx
    show (M : K) * x ∈ integralClosure ℤ K
    exact ha ▸ a.2
  let L : Submodule ℤ ((K →+* ℂ) → ℂ) := (L0.map fv).toIntSubmodule
  have Mp : 0 < (M : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero M0)
  have : DiscreteTopology L := .of_forall_le_norm (r := (M : ℝ)⁻¹) (inv_pos.2 Mp) (by
    rintro ⟨_, l, hl, rfl⟩ n
    have l0 : l ≠ 0 := fun e => n (Subtype.ext (by simp [e]))
    exact (inv_le_iff_one_le_mul₀' Mp).2 (gap_lat M0 ⟨⟨_, hl⟩, rfl⟩ l0))
  have inj : Function.Injective (fv (K := K)) := fun a b e => (Classical.arbitrary (K →+* ℂ)).injective (congrFun e _)
  have s := ((ZLattice.summable_norm_pow_inv L _ (Nat.lt_succ_self _)).comp_injective (i := fun l : {l // φ l ≠ 0} => ⟨fv l.1, l.1, mem l l.2, rfl⟩)
    fun a b h => Subtype.ext (inj (congrArg Subtype.val h))).mul_left B
  refine ⟨Module.finrank ℤ L + 1, ((Subtype.val_injective (p := fun l => φ l ≠ 0)).summable_iff (by simp +contextual)).1 ?_⟩
  exact s.of_nonneg_of_le (fun l => by dsimp; positivity) fun l => mul_le_mul_of_nonneg_right (bd _) (by positivity)

theorem theta [Nonempty I] (full : ∀ σ : K →+* ℂ, σ ∈ Φ ∨ ComplexEmbedding.conjugate σ ∈ Φ)
    (zero : φ 0 = 0) {B : ℝ} (bd : ∀ x, ‖φ x‖ ≤ B)
    (kill : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (u : ι → K), ∀ x, ∑ i, φ (x + u i) = 0)
    (R : MvPolynomial (K →+* ℂ) ℂ) (N : ℕ) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ t : I → ℝ, (∀ i, 0 < t i) →
      ∃ x, HasSum (fun l : K => φ l * R.eval (fun σ => σ l) * (Real.exp (-qf c t l) : ℂ)) x ∧
        ‖x‖ ≤ C * (∑ i, t i) ^ N * Real.exp (-ε * ∑ i, t i) := by
  obtain ⟨a, b, a0, b0, hab⟩ := exists_between hc
  obtain ⟨d, sw⟩ := exists_summable φ M0 den bd
  have Mp : 0 < (M : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero M0)
  have one : ∀ t : I → ℝ, (∀ i, 0 < t i) → ∀ (l : K) (σ : K →+* ℂ), √(a * ∑ i, t i) * ‖σ l‖ ≤ ‖rt c t l‖ := by
    intro t ht l σ
    obtain ⟨j, hj⟩ : ∃ j : Φ, ‖σ l‖ = ‖j.1 l‖ := (full σ).elim (fun m => ⟨⟨σ, m⟩, rfl⟩) fun m => ⟨⟨_, m⟩, (RCLike.norm_conj _).symm⟩
    refine le_trans ?_ (PiLp.norm_apply_le (rt c t l) j)
    simp only [rt, AddMonoidHom.mk'_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hj]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hab t ht j).1) (norm_nonneg _)
  have all : ∀ t : I → ℝ, (∀ i, 0 < t i) → ∀ l : K, √(a * ∑ i, t i) * ‖fv l‖ ≤ ‖rt c t l‖ := by
    intro t ht l
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (a * ∑ i, t i)) with e | e
    · rw [← e, zero_mul]; exact norm_nonneg _
    · rw [← le_div_iff₀' e]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => (le_div_iff₀' e).2 (one t ht l σ)
  have pos : ∀ t : I → ℝ, (∀ i, 0 < t i) → 0 < ∑ i, t i := fun t ht => Finset.sum_pos (fun i _ => ht i) Finset.univ_nonempty
  set ε : ℝ := a / (M : ℝ) ^ 2 / 2
  have e0 : 0 < ε := by positivity
  let w : K → ℝ := fun l => ‖φ l‖ * ‖fv l‖⁻¹ ^ d * (√a)⁻¹ ^ d
  have w0 : ∀ l, 0 ≤ w l := fun l => by positivity
  have key : ∀ t : I → ℝ, (∀ i, 0 < t i) → ∀ s : ℝ, 0 ≤ s → s ^ 2 ≤ ∑ i, t i → ∀ l, φ l ≠ 0 →
      ‖φ l‖ * s ^ d ≤ w l * ‖rt c t l‖ ^ d ∧ 2 * (ε * ∑ i, t i) ≤ ‖rt c t l‖ ^ 2 := by
    intro t ht s s0 hs l hl
    have g := gap_lat M0 (den l hl) fun e => hl (e ▸ zero)
    have f0 : 0 < ‖fv l‖ := pos_of_mul_pos_right (zero_lt_one.trans_le g) Mp.le
    have al := all t ht l
    have sl : s ≤ ‖fv l‖⁻¹ * (√a)⁻¹ * ‖rt c t l‖ := by
      rw [← mul_inv, inv_mul_eq_div, le_div_iff₀ (mul_pos f0 (Real.sqrt_pos.2 a0))]
      refine le_trans ?_ al
      rw [Real.sqrt_mul a0.le, ← mul_assoc, mul_right_comm, mul_comm (√a)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hs) (Real.sqrt_nonneg _)) f0.le
    refine ⟨?_, ?_⟩
    · calc ‖φ l‖ * s ^ d ≤ ‖φ l‖ * (‖fv l‖⁻¹ * (√a)⁻¹ * ‖rt c t l‖) ^ d := by gcongr
        _ = _ := by simp only [w, mul_pow]; ring
    · have h2 := pow_le_pow_left₀ (by positivity) al 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg a0.le (pos t ht).le)] at h2
      refine le_trans ?_ h2
      have m2 : 1 ≤ (M : ℝ) ^ 2 * ‖fv l‖ ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ g
      calc 2 * (ε * ∑ i, t i) = a * (∑ i, t i) * (((M : ℝ) ^ 2)⁻¹ * 1) := by simp only [ε]; ring
        _ ≤ _ := by
          gcongr
          · exact mul_nonneg a0.le (pos t ht).le
          · rw [inv_mul_le_iff₀ (by positivity)]; exact m2
  have pe : ∀ σ : K →+* ℂ, ∀ t : I → ℝ, (∀ i, 0 < t i) → ∀ s : ℝ, 0 ≤ s → s ^ 2 ≤ ∑ i, t i →
      ∀ l, s * ‖σ l‖ ≤ (√a)⁻¹ * ‖rt c t l‖ := by
    intro σ t ht s s0 hs l
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 a0)]
    refine le_trans ?_ (one t ht l σ)
    rw [Real.sqrt_mul a0.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hs) (Real.sqrt_nonneg _)) (norm_nonneg _)
  let T1 := {t : I → ℝ // (∀ i, 0 < t i) ∧ 1 ≤ ∑ i, t i}
  let T2 := {t : I → ℝ // (∀ i, 0 < t i) ∧ ∑ i, t i ≤ 1}
  have sd : Summable w := sw.mul_right _
  obtain ⟨C1, h1⟩ := ArtinSoluble.L.Op.Th.decay (T := T1) (A := fun t => rt c t.1) (s := fun _ => (1 : ℝ)) (fun _ => zero_lt_one) (fun _ => le_rfl)
    (m := fun t => ε * ∑ i, t.1 i) sd w0 (fun t l hl => key t.1 t.2.1 1 zero_le_one (by rw [one_pow]; exact t.2.2) l hl)
    (.inl fun _ => rfl) (fun σ : K →+* ℂ => σ.toAddMonoidHom)
    (fun σ => ⟨_, fun t l => pe σ t.1 t.2.1 1 zero_le_one (by rw [one_pow]; exact t.2.2) l⟩) R 0
  have sq : ∀ t : T2, √(∑ i, t.1 i) ^ 2 = ∑ i, t.1 i := fun t => Real.sq_sqrt (pos t.1 t.2.1).le
  obtain ⟨ι, i1, i2, u, hu⟩ := kill
  have short : ∀ v : K, ArtinSoluble.L.Op.Th.Short (fun t : T2 => rt c t.1) (fun t => √(∑ i, t.1 i)) v := fun v => by
    refine ⟨√(b * ∑ j : Φ, ‖j.1 v‖ ^ 2), Real.sqrt_nonneg _, fun t => ?_⟩
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_sq_eq_quadraticForm hc t.2.1, qf, mul_right_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hab t.1 t.2.1 j).2 (sq_nonneg _)
  obtain ⟨C2, h2⟩ := ArtinSoluble.L.Op.Th.decay (T := T2) (A := fun t => rt c t.1) (s := fun t => √(∑ i, t.1 i))
    (fun t => Real.sqrt_pos.2 (pos t.1 t.2.1)) (fun t => Real.sqrt_le_one.2 t.2.2)
    (m := fun t => ε * ∑ i, t.1 i) sd w0 (fun t l hl => key t.1 t.2.1 _ (Real.sqrt_nonneg _) (sq t).le l hl)
    (.inr ⟨ι, i1, i2, u, fun i => short _, hu⟩) (fun σ : K →+* ℂ => σ.toAddMonoidHom)
    (fun σ => ⟨_, fun t l => pe σ t.1 t.2.1 _ (Real.sqrt_nonneg _) (sq t).le l⟩) R (2 * N)
  refine ⟨max (max C1 C2) 0, ε, e0, fun t ht => ?_⟩
  rcases le_total (∑ i, t i) 1 with le | le
  · obtain ⟨x, hx, hb⟩ := h2 ⟨t, ht, le⟩
    refine ⟨x, by simpa [norm_sq_eq_quadraticForm hc ht] using hx, hb.trans (le_of_le_of_eq ?_ (by rw [neg_mul]))⟩
    rw [pow_mul, Real.sq_sqrt (pos t ht).le]
    have := (pos t ht).le
    gcongr
    exact (le_max_right _ _).trans (le_max_left _ _)
  · obtain ⟨x, hx, hb⟩ := h1 ⟨t, ht, le⟩
    refine ⟨x, by simpa [norm_sq_eq_quadraticForm hc ht] using hx, hb.trans (le_of_le_of_eq ?_ (by rw [neg_mul]))⟩
    gcongr ?_ * _
    rw [one_pow, mul_one]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_mul_of_one_le_right (le_max_right _ _) (one_le_pow₀ le))

end ArtinAllFieldsLemmas.DeformedThetaSumEntire
