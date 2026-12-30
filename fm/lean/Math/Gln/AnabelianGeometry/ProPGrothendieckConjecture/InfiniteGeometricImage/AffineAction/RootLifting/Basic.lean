import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.ExponentialLogarithm

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.IR Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem norm_prime_padicComplex : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem norm_sub_le_max_padicComplex (a b : ℂ_[p]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_pow_sub_one_le₂ {w : ℂ_[p]} (h : ‖w‖ ≤ 1) (n : ℕ) : ‖w ^ n - 1‖ ≤ ‖w - 1‖ := by
  induction n with
  | zero => simp
  | succ n i =>
    rw [show w ^ (n + 1) - 1 = w * (w ^ n - 1) + (w - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans i

theorem norm_geom_sum_sub_le {w : ℂ_[p]} (h : ‖w‖ ≤ 1) (n : ℕ) : ‖∑ i ∈ Finset.range n, w ^ i - n‖ ≤ ‖w - 1‖ := by
  induction n with
  | zero => simp
  | succ n i =>
    rw [Finset.sum_range_succ, Nat.cast_succ, show ∑ i ∈ Finset.range n, w ^ i + w ^ n - (n + 1) = (∑ i ∈ Finset.range n, w ^ i - n) + (w ^ n - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le i (norm_pow_sub_one_le₂ h n))

theorem norm_pow_prime_sub_one_le₂ {w : ℂ_[p]} (h : ‖w‖ ≤ 1) : ‖w ^ p - 1‖ ≤ ‖w - 1‖ * max (p : ℝ)⁻¹ ‖w - 1‖ := by
  rw [← geom_sum_mul, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have e : ∑ i ∈ Finset.range p, w ^ i = (p : ℂ_[p]) + (∑ i ∈ Finset.range p, w ^ i - p) := by ring
  rw [e, ← norm_prime_padicComplex]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl (norm_geom_sum_sub_le h p))

theorem norm_eq_one_of_pow_eq_one_padicComplex {w : ℂ_[p]} {n : ℕ} (n0 : n ≠ 0) (h : w ^ n = 1) : ‖w‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 this

theorem inv_prime_le_norm_root_of_unity_sub_one {z : ℂ_[p]} (h : z ^ p = 1) (n : z ≠ 1) : (p : ℝ)⁻¹ ≤ ‖z - 1‖ := by
  have hp := (Fact.out : p.Prime)
  have s : ∑ i ∈ Finset.range p, z ^ i = 0 := (mul_eq_zero.1 ((geom_sum_mul z p).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 n)
  have := norm_geom_sum_sub_le (norm_eq_one_of_pow_eq_one_padicComplex hp.ne_zero h).le p
  rwa [s, zero_sub, norm_neg, norm_prime_padicComplex] at this

theorem root_of_unity_high_order_far_from_one {τ : ℝ} (τ1 : τ < 1) : ∃ J : ℕ, ∀ w : ℂ_[p], (∃ n, w ^ p ^ n = 1) → w ^ p ^ J ≠ 1 → τ < ‖w - 1‖ := by
  have hp := (Fact.out : p.Prime)
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.pos)
  obtain ⟨q, hq⟩ : ∃ q, q = max (p : ℝ)⁻¹ τ := ⟨_, rfl⟩
  have q0 : 0 ≤ q := hq ▸ p0.le.trans (le_max_left _ _)
  have q1 : q < 1 := hq ▸ max_lt p1 τ1
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one p0 q1
  refine ⟨J, fun w ⟨n, e⟩ ne => lt_of_not_ge fun le => ?_⟩
  have w1 : ‖w‖ ≤ 1 := (norm_eq_one_of_pow_eq_one_padicComplex (pow_ne_zero _ hp.ne_zero) e).le
  have b : ∀ j, ‖w ^ p ^ j - 1‖ ≤ q ^ j := fun j => by
    induction j with
    | zero => simpa using le.trans τ1.le
    | succ j i =>
      rw [pow_succ p j, pow_mul, pow_succ q j]
      refine (norm_pow_prime_sub_one_le₂ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) w1)).trans (mul_le_mul i ?_ (le_max_of_le_left p0.le) (pow_nonneg q0 _))
      rw [hq]
      exact max_le_max le_rfl ((norm_pow_sub_one_le₂ w1 _).trans le)
  classical
  have ex : ∃ n, w ^ p ^ n = 1 := ⟨n, e⟩
  have f1 := Nat.find_spec ex
  have f2 : J < Nat.find ex := lt_of_not_ge fun g => ne (by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le g
    rw [hd, pow_add, pow_mul, f1, one_pow])
  obtain ⟨m, hm⟩ : ∃ m, Nat.find ex = m + 1 := ⟨Nat.find ex - 1, by omega⟩
  have f3 : w ^ p ^ m ≠ 1 := Nat.find_min ex (by omega)
  have := inv_prime_le_norm_root_of_unity_sub_one (z := w ^ p ^ m) (by rw [← pow_mul, ← pow_succ, ← hm]; exact f1) f3
  have c : q ^ m ≤ q ^ J := pow_le_pow_of_le_one q0 q1.le (by omega)
  linarith [b m]

theorem exists_norm_root_of_unity_sub_one_le (e : ℕ) : ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ z : ℂ_[p], z ^ p ^ e = 1 → ‖z - 1‖ ≤ δ := by
  have h0 : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨z, m, h⟩ := Finset.exists_max_image (nthRootsFinset (p ^ e) (1 : ℂ_[p])) (fun z => ‖z - 1‖) ⟨1, (mem_nthRootsFinset h0 1).2 (one_pow _)⟩
  exact ⟨_, norm_nonneg _, HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := e) (by rw [(mem_nthRootsFinset h0 1).1 m]; simp), fun y o => h y ((mem_nthRootsFinset h0 1).2 o)⟩

variable {V : Type} [Group V] [TopologicalSpace V]
def isCohomologyEigenvalue (θ : V →* ℂ_[p]) (κ : V → V) (t : ℂ_[p]) : Prop := ∃ c ∈ ContinuousTwistedCocycles θ, c ∉ TwistedCoboundaries θ ∧ (fun u => c (κ u) - t * c u) ∈ TwistedCoboundaries θ
def isNearCoboundaryMultiple (ψ : V →* ℂ_[p]) (a : ℂ_[p]) (ε : ℝ) (f : V → ℂ_[p]) : Prop := ∃ β : ℂ_[p], ‖β‖ ≤ 1 ∧ ∀ u, ‖f u - β * ((ψ u - 1) / a)‖ ≤ ε
omit [TopologicalSpace V]
variable {ψ θ : V →* ℂ_[p]} {a : ℂ_[p]} {ε : ℝ} {f g : V → ℂ_[p]} {κ : V → V}

theorem isNearCoboundaryMultiple_add (hf : isNearCoboundaryMultiple ψ a ε f) (hg : isNearCoboundaryMultiple ψ a ε g) : isNearCoboundaryMultiple ψ a ε (f + g) := by
  obtain ⟨β, b1, b2⟩ := hf
  obtain ⟨γ, c1, c2⟩ := hg
  refine ⟨β + γ, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le b1 c1), fun u => ?_⟩
  rw [show (f + g) u - (β + γ) * ((ψ u - 1) / a) = (f u - β * ((ψ u - 1) / a)) + (g u - γ * ((ψ u - 1) / a)) by simp only [Pi.add_apply]; ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b2 u) (c2 u))

theorem isNearCoboundaryMultiple_smul (hf : isNearCoboundaryMultiple ψ a ε f) {s : ℂ_[p]} (s1 : ‖s‖ ≤ 1) : isNearCoboundaryMultiple ψ a ε (s • f) := by
  obtain ⟨β, b1, b2⟩ := hf
  refine ⟨s * β, by rw [norm_mul]; exact mul_le_one₀ s1 (norm_nonneg _) b1, fun u => ?_⟩
  rw [show (s • f) u - s * β * ((ψ u - 1) / a) = s * (f u - β * ((ψ u - 1) / a)) by simp only [Pi.smul_apply, smul_eq_mul]; ring, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) s1).trans (b2 u)

theorem nr_comp (hf : isNearCoboundaryMultiple ψ a ε f) (k : ∀ u, ψ (κ u) = ψ u) : isNearCoboundaryMultiple ψ a ε (f ∘ κ) := by
  obtain ⟨β, b1, b2⟩ := hf
  exact ⟨β, b1, fun u => by simpa [k] using b2 (κ u)⟩

theorem aeval_prod_eq_smul_add (ε0 : 0 ≤ ε) (k : ∀ u, ψ (κ u) = ψ u) {t : ℂ_[p]} (t1 : ‖t‖ ≤ 1) {c : V → ℂ_[p]}
    (g : isNearCoboundaryMultiple ψ a ε (fun u => c (κ u) - t * c u)) (s : Multiset ℂ_[p]) (s1 : ∀ μ ∈ s, ‖μ‖ ≤ 1) :
    ∃ (P : ℂ_[p]) (f : V → ℂ_[p]), ‖P‖ = (s.map fun μ => ‖t - μ‖).prod ∧ ‖P‖ ≤ 1 ∧ isNearCoboundaryMultiple ψ a ε f ∧
      aeval (LinearMap.funLeft ℂ_[p] ℂ_[p] κ) (s.map fun μ => X - C μ).prod c = P • c + f := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, 0, by simp, by simp, ⟨0, by simp, fun u => by simpa using ε0⟩, by simp⟩
  | cons μ s ih =>
    obtain ⟨P, f, e, P1, hf, h⟩ := ih fun ν m => s1 ν (Multiset.mem_cons_of_mem m)
    have μ1 := s1 μ (Multiset.mem_cons_self μ s)
    have d1 : ‖t - μ‖ ≤ 1 := (norm_sub_le_max_padicComplex _ _).trans (max_le t1 μ1)
    refine ⟨(t - μ) * P, P • (fun u => c (κ u) - t * c u) + (f ∘ κ + (-μ) • f), by rw [norm_mul, e, Multiset.map_cons, Multiset.prod_cons],
      by rw [norm_mul]; exact mul_le_one₀ d1 (norm_nonneg _) P1, isNearCoboundaryMultiple_add (isNearCoboundaryMultiple_smul g P1) (isNearCoboundaryMultiple_add (nr_comp hf k) (isNearCoboundaryMultiple_smul hf (by rwa [norm_neg]))), ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply, h]
    ext u
    simp [LinearMap.funLeft_apply]
    ring

theorem prod_norm_sub_le_of_aeval_mem_coboundaries {δ ρ : ℝ} {u₀ u₁ : V} (hρ : ∀ u, ‖ψ u - 1‖ ≤ ρ) (h0 : ‖ψ u₀ - 1‖ = ρ) (hδ : ∀ u, ‖ψ u - θ u‖ ≤ δ) (dr : δ < ρ)
    (kψ : ∀ u, ψ (κ u) = ψ u) {c c' : V → ℂ_[p]} (c1 : ∀ u, ‖c u‖ ≤ 1) (cu0 : c u₀ = 0) (cu1 : c u₁ = 1) {t b : ℂ_[p]} (ce : ∀ u, c (κ u) - t * c u = b * (θ u - 1))
    (cc : ∀ u, ‖c' u - c u‖ ≤ δ / ρ) (s : Multiset ℂ_[p]) (s1 : ∀ μ ∈ s, ‖μ‖ ≤ 1) (an : aeval (LinearMap.funLeft ℂ_[p] ℂ_[p] κ) (s.map fun μ => X - C μ).prod c' ∈ TwistedCoboundaries ψ) :
    (s.map fun μ => ‖t - μ‖).prod ≤ δ / ρ := by
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 1)
  have ρ0 : 0 < ρ := δ0.trans_lt dr
  have ε0 : 0 ≤ δ / ρ := div_nonneg δ0 ρ0.le
  have ε1 : δ / ρ < 1 := (div_lt_one ρ0).2 dr
  have a0 : ψ u₀ - 1 ≠ 0 := norm_pos_iff.1 (h0.symm ▸ ρ0)
  have q : ∀ u, (ψ u₀ - 1) * ((ψ u - 1) / (ψ u₀ - 1)) = ψ u - 1 := fun u => by field_simp
  have hθ : ∀ u, ‖θ u - 1‖ ≤ ρ := fun u => by
    rw [show θ u - 1 = (ψ u - 1) - (ψ u - θ u) by ring]
    exact (norm_sub_le_max_padicComplex _ _).trans (max_le (hρ u) ((hδ u).trans dr.le))
  have a1 : ρ ≤ ‖θ u₀ - 1‖ := by
    have := IsUltrametricDist.norm_add_le_max (θ u₀ - 1) (ψ u₀ - θ u₀)
    rw [show θ u₀ - 1 + (ψ u₀ - θ u₀) = ψ u₀ - 1 by ring, h0] at this
    exact (le_max_iff.1 this).resolve_right (not_le.2 ((hδ u₀).trans_lt dr))
  have bρ : ‖b‖ * ρ ≤ 1 := by
    have := ce u₀
    rw [cu0, mul_zero, sub_zero] at this
    calc ‖b‖ * ρ ≤ ‖b‖ * ‖θ u₀ - 1‖ := mul_le_mul_of_nonneg_left a1 (norm_nonneg _)
    _ = ‖c (κ u₀)‖ := by rw [this, norm_mul]
    _ ≤ 1 := c1 _
  have bθ : ∀ u, ‖b * (θ u - 1)‖ ≤ 1 := fun u => by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hθ u) (norm_nonneg _)).trans bρ
  have t1 : ‖t‖ ≤ 1 := by
    have := ce u₁
    rw [cu1, mul_one] at this
    rw [show t = c (κ u₁) - b * (θ u₁ - 1) by rw [← this]; ring]
    exact (norm_sub_le_max_padicComplex _ _).trans (max_le (c1 _) (bθ _))
  have g : isNearCoboundaryMultiple ψ (ψ u₀ - 1) (δ / ρ) (fun u => c' (κ u) - t * c' u) := ⟨b * (ψ u₀ - 1), by rw [norm_mul, h0]; exact bρ, fun u => by
    rw [show c' (κ u) - t * c' u - b * (ψ u₀ - 1) * ((ψ u - 1) / (ψ u₀ - 1)) = (c' (κ u) - c (κ u)) + ((-t) * (c' u - c u) + (-b) * (ψ u - θ u)) by
      rw [mul_assoc, q]; linear_combination ce u]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (cc _) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)))
    · rw [norm_mul, norm_neg]; exact (mul_le_of_le_one_left (norm_nonneg _) t1).trans (cc u)
    · rw [norm_mul, norm_neg, le_div_iff₀ ρ0, mul_right_comm]
      exact (mul_le_of_le_one_left (norm_nonneg _) bρ).trans (hδ u)⟩
  obtain ⟨P, f, e, P1, ⟨β, β1, hf⟩, h⟩ := aeval_prod_eq_smul_add ε0 kψ t1 g s s1
  obtain ⟨T₀, hT⟩ := Submodule.mem_span_singleton.1 an
  rw [← e]
  have key : ∀ u, ‖P * c' u - (T₀ * (ψ u₀ - 1) - β) * ((ψ u - 1) / (ψ u₀ - 1))‖ ≤ δ / ρ := fun u => by
    have := congrFun (hT.trans h) u
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this
    rw [show P * c' u - (T₀ * (ψ u₀ - 1) - β) * ((ψ u - 1) / (ψ u₀ - 1)) = -(f u - β * ((ψ u - 1) / (ψ u₀ - 1))) by linear_combination (-1 : ℂ_[p]) * this - T₀ * q u, norm_neg]
    exact hf u
  have T1 : ‖T₀ * (ψ u₀ - 1) - β‖ ≤ δ / ρ := by
    have k0 := key u₀
    rw [div_self a0, mul_one] at k0
    rw [show T₀ * (ψ u₀ - 1) - β = P * c' u₀ - (P * c' u₀ - (T₀ * (ψ u₀ - 1) - β)) by ring]
    refine (norm_sub_le_max_padicComplex _ _).trans (max_le ?_ k0)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) P1).trans ?_
    simpa [cu0] using cc u₀
  have k1 : ‖P * c' u₁‖ ≤ δ / ρ := by
    rw [show P * c' u₁ = (P * c' u₁ - (T₀ * (ψ u₀ - 1) - β) * ((ψ u₁ - 1) / (ψ u₀ - 1))) + (T₀ * (ψ u₀ - 1) - β) * ((ψ u₁ - 1) / (ψ u₀ - 1)) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (key u₁) ?_)
    rw [norm_mul, norm_div, h0]
    exact (mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ (hρ u₁) ρ0.le)).trans T1
  by_contra! lt
  have : ‖P‖ ≤ max (δ / ρ) (‖P‖ * (δ / ρ)) := by
    conv_lhs => rw [show P = P * c' u₁ - P * (c' u₁ - c u₁) by rw [cu1]; ring]
    refine (norm_sub_le_max_padicComplex _ _).trans (max_le_max k1 ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (cc u₁) (norm_nonneg _)
  rcases le_max_iff.1 this with h | h
  · exact absurd h (not_le.2 lt)
  · nlinarith [mul_pos (ε0.trans_lt lt) (sub_pos.2 ε1)]

variable [TopologicalSpace V]
theorem exists_normalised_eigencocycle [CompactSpace V] (cθ : Continuous θ) (kθ : ∀ u, θ (κ u) = θ u) {u₀ : V} (a1 : θ u₀ - 1 ≠ 0) {t : ℂ_[p]} {c : V → ℂ_[p]} (cz : c ∈ ContinuousTwistedCocycles θ) (cb : c ∉ TwistedCoboundaries θ)
    (ce : (fun u => c (κ u) - t * c u) ∈ TwistedCoboundaries θ) : ∃ (c' : V → ℂ_[p]) (u₁ : V) (b : ℂ_[p]), c' ∈ ContinuousTwistedCocycles θ ∧ (∀ u, ‖c' u‖ ≤ 1) ∧ c' u₀ = 0 ∧ c' u₁ = 1 ∧ ∀ u, c' (κ u) - t * c' u = b * (θ u - 1) := by
  obtain ⟨b₀, hb⟩ := Submodule.mem_span_singleton.1 ce
  replace hb : ∀ u, b₀ * (θ u - 1) = c (κ u) - t * c u := fun u => congrFun hb u
  obtain ⟨d, hd⟩ : ∃ d : V → ℂ_[p], d = c - (c u₀ / (θ u₀ - 1)) • fun u => θ u - 1 := ⟨_, rfl⟩
  have bm : (fun u => θ u - 1) ∈ TwistedCoboundaries θ := Submodule.subset_span rfl
  have dz : d ∈ ContinuousTwistedCocycles θ := hd ▸ sub_mem cz (Submodule.smul_mem _ _ (character_sub_one_mem_Zc cθ))
  have dn : d ≠ 0 := fun z => cb (by
    rw [sub_eq_zero.1 (hd.symm.trans z)]
    exact Submodule.smul_mem _ _ bm)
  have de : ∀ u, d (κ u) - t * d u = (b₀ - c u₀ / (θ u₀ - 1) * (1 - t)) * (θ u - 1) := fun u => by
    simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kθ]
    linear_combination (-1 : ℂ_[p]) * hb u
  obtain ⟨u₁, -, hu⟩ := isCompact_univ.exists_isMaxOn ⟨1, Set.mem_univ _⟩ (mem_Zc_iff_continuous_cocycle.1 dz).1.norm.continuousOn
  replace hu : ∀ u, ‖d u‖ ≤ ‖d u₁‖ := fun u => hu (Set.mem_univ u)
  have m0 : d u₁ ≠ 0 := fun z => dn (funext fun u => norm_le_zero_iff.1 ((hu u).trans (by rw [z, norm_zero])))
  refine ⟨(d u₁)⁻¹ • d, u₁, (d u₁)⁻¹ * (b₀ - c u₀ / (θ u₀ - 1) * (1 - t)), Submodule.smul_mem _ _ dz, fun u => ?_, ?_, ?_, fun u => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 m0), mul_one]; exact hu u
  · rw [Pi.smul_apply, hd]; simp [div_mul_cancel₀ _ a1]
  · simp [inv_mul_cancel₀ m0]
  · simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (d u₁)⁻¹ * de u

theorem prod_norm_sub_eigenvalue_le [CompactSpace V] (cθ : Continuous θ) {δ ρ : ℝ} {u₀ : V} (hρ : ∀ u, ‖ψ u - 1‖ ≤ ρ) (h0 : ‖ψ u₀ - 1‖ = ρ) (hδ : ∀ u, ‖ψ u - θ u‖ ≤ δ) (dr : δ < ρ)
    (kψ : ∀ u, ψ (κ u) = ψ u) (kθ : ∀ u, θ (κ u) = θ u) (al : ∀ c ∈ ContinuousTwistedCocycles θ, (∀ u, ‖c u‖ ≤ 1) → ∃ c' ∈ ContinuousTwistedCocycles ψ, ∀ u, ‖c' u - c u‖ ≤ δ / ρ)
    (s : Multiset ℂ_[p]) (s1 : ∀ μ ∈ s, ‖μ‖ ≤ 1) (an : ∀ c ∈ ContinuousTwistedCocycles ψ, aeval (LinearMap.funLeft ℂ_[p] ℂ_[p] κ) (s.map fun μ => X - C μ).prod c ∈ TwistedCoboundaries ψ) {t : ℂ_[p]} (ev : isCohomologyEigenvalue θ κ t) :
    (s.map fun μ => ‖t - μ‖).prod ≤ δ / ρ := by
  obtain ⟨c, cz, cb, ce⟩ := ev
  obtain ⟨c, u₁, b, cz, c1, cu0, cu1, ce⟩ := exists_normalised_eigencocycle cθ kθ (u₀ := u₀) (fun z => by
    have := hδ u₀
    rw [sub_eq_zero.1 z, h0] at this
    exact absurd this (not_le.2 dr)) cz cb ce
  obtain ⟨c', z', cc⟩ := al c cz c1
  exact prod_norm_sub_le_of_aeval_mem_coboundaries hρ h0 hδ dr kψ c1 cu0 cu1 ce cc s s1 (an c' z')
end ProPGrothendieck.SO.A
