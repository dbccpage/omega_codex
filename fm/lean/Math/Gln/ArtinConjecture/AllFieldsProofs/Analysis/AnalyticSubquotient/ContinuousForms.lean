import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WeakTopology
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology IsLocalRing

section cts
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  [CommRing Λ] [IsLocalRing Λ] [PComplete p Λ]

theorem exists_nbd_map_mem_maximalIdeal_pow {ℓ : E.𝔸 Λ →ₗ[Λ] Λ} (hℓ : ArtinAllFields.EF.An.IsCts ℓ) (e : ℕ) :
    ∃ k j : ℕ, ∀ x ∈ ArtinAllFields.EF.Op.Weak.weakNeighbourhood (E.I Λ) (E.T Λ) k j, ℓ x ∈ maximalIdeal Λ ^ e := by
  obtain ⟨⟨k, hk⟩, hU⟩ := hℓ e
  obtain ⟨U, hU⟩ := hU 1
  obtain ⟨n, hn⟩ := IsFiniteZpModule.pow_mem U E.γ
  have hpI : ((p : ℕ) : Iwasawa Λ G) ∈ E.I Λ := by
    have : ((p : ℕ) : Iwasawa Λ G) = algebraMap Λ (Iwasawa Λ G) (p : Λ) := (map_natCast _ _).symm
    rw [this]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (PComplete.mem_maximalIdeal p Λ))
  have odd : Odd (p ^ n) := (Nat.Prime.odd_of_ne_two (Fact.out : p.Prime)
    (by have := (Fact.out : 7 ≤ p); omega)).pow
  have hT : E.T Λ ^ p ^ n ∈ Iwasawa.augIdeal Λ (U : Set G) ⊔ E.I Λ := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (Iwasawa.of Λ E.γ) (-1) n
    have hT' : E.T Λ ^ p ^ n = (Iwasawa.of Λ (E.γ ^ p ^ n) - 1) + (p : Iwasawa Λ G) * (Iwasawa.of Λ E.γ * (-1) * r) := by
      rw [show E.T Λ = Iwasawa.of Λ E.γ + -1 from sub_eq_add_neg _ _, hr, map_pow, odd.neg_one_pow]; ring
    rw [hT']
    exact add_mem (Ideal.mem_sup_left (Ideal.subset_span ⟨_, hn, rfl⟩)) (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hpI))
  obtain ⟨a, ha, i, hi, hai⟩ := Submodule.mem_sup.1 hT
  refine ⟨k, p ^ n * k, fun x hx => ?_⟩
  obtain ⟨r, hx⟩ := ArtinAllFields.EF.Op.Weak.mem_nbd_iff_exists_sub_mem_pow.1 hx
  have hTk : E.T Λ ^ (p ^ n * k) * r - i ^ k * r ∈ Iwasawa.augIdeal Λ (U : Set G) := by
    rw [pow_mul, ← hai, ← sub_mul]
    apply Ideal.mul_mem_right
    have : Ideal.Quotient.mk (Iwasawa.augIdeal Λ (U : Set G)) ((a + i) ^ k - i ^ k) = 0 := by
      rw [map_sub, map_pow, map_pow, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  have h1 : ℓ (algebraMap _ (E.𝔸 Λ) (E.T Λ ^ (p ^ n * k) * r - i ^ k * r)) ∈ maximalIdeal Λ ^ e := by
    have := hU _ hTk; rwa [mul_one] at this
  have h2 : ℓ (algebraMap _ (E.𝔸 Λ) (i ^ k * r)) ∈ maximalIdeal Λ ^ e :=
    hk _ (by rw [map_mul, map_pow]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hi) k))
  have h3 := hk _ hx
  have : x = (x - algebraMap _ (E.𝔸 Λ) (E.T Λ ^ (p ^ n * k) * r)) +
      algebraMap _ (E.𝔸 Λ) (E.T Λ ^ (p ^ n * k) * r - i ^ k * r) + algebraMap _ (E.𝔸 Λ) (i ^ k * r) := by
    rw [map_sub]; abel
  rw [this, map_add, map_add]
  exact add_mem (add_mem h3 h1) h2

theorem univ_eq (c : G) : (E.univ Λ c : E.𝔸 Λ) = algebraMap (Iwasawa Λ G) (E.𝔸 Λ) (Iwasawa.of Λ c) := rfl

theorem alg_mul_mem {k j : ℕ} (a : Iwasawa Λ G) {x : E.𝔸 Λ} (hx : x ∈ ArtinAllFields.EF.Op.Weak.weakNeighbourhood (E.I Λ) (E.T Λ) k j) :
    algebraMap (Iwasawa Λ G) (E.𝔸 Λ) a * x ∈ ArtinAllFields.EF.Op.Weak.weakNeighbourhood (E.I Λ) (E.T Λ) k j := by
  rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hx

theorem eventually_cofinite_mem_nbd_of_null {ι : Type} {c : ℕ} {u : ι → E.𝔸 Λ} (h : Bdry.Null c u) (k j : ℕ) :
    ∀ᶠ i in cofinite, u i ∈ ArtinAllFields.EF.Op.Weak.weakNeighbourhood (E.I Λ) (E.T Λ) k j :=
  (h.null (j + c * k)).mono fun _ hi => ArtinAllFields.EF.Op.Weak.mem_nbd_of_over hi

theorem eventually_sub_sum_mem_nbd_of_sums {ι : Type} {c : ℕ} {u : ι → E.𝔸 Λ} {y : E.𝔸 Λ} (h : Vec.Sums c u y) (k j : ℕ) :
    ∀ᶠ s in atTop, y - ∑ i ∈ s, u i ∈ ArtinAllFields.EF.Op.Weak.weakNeighbourhood (E.I Λ) (E.T Λ) k j :=
  (h (j + c * k)).mono fun _ hi => ArtinAllFields.EF.Op.Weak.mem_nbd_of_over hi

end cts

section z2
variable {p : ℕ} [Fact p.Prime]

theorem Z2_p_dvd {z : Z2 p} (hz : z ∈ maximalIdeal (Z2 p)) : (p : Z2 p) ∣ z := by
  rw [Vec.CoefficientExtension₂.dvd_iff]
  have hnu : ¬ IsUnit z := (IsLocalRing.mem_maximalIdeal z).1 hz
  have lt : ‖(z : PadicAlgCl p)‖ < 1 := by
    by_contra k
    push Not at k
    exact hnu (isUnit_iff_dvd_one.2 (Vec.CoefficientExtension₂.dvd_iff.2 (by rw [OneMemClass.coe_one, norm_one]; exact k)))
  have np : ‖((p : Z2 p) : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [show ((p : Z2 p) : PadicAlgCl p) = (p : PadicAlgCl p) from by simp]
    exact Pow.norm_p p (PadicAlgCl p)
  rw [np]
  by_cases z0 : (z : PadicAlgCl p) = 0
  · rw [z0, norm_zero]; positivity
  have zq : (z : PadicAlgCl p) ∈ Q2 p := (show (z : PadicAlgCl p) ∈ Q2 p ∧ ‖(z : PadicAlgCl p)‖ ≤ 1 from z.2).1
  let zz : Q2 p := ⟨z, zq⟩
  have zz0 : zz ≠ 0 := fun h => z0 (by have := congrArg Subtype.val h; exact this)
  obtain ⟨n, hn⟩ := Q2.exists_norm zz0
  have hn' : ‖(z : PadicAlgCl p)‖ = (p : ℝ) ^ n := hn
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [hn'] at lt ⊢
  have : n < 0 := by
    by_contra k
    push Not at k
    exact absurd lt (not_lt.2 (one_le_zpow₀ p1.le k))
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ p1.le (by omega)

theorem Z2_dvd {e : ℕ} {z : Z2 p} (hz : z ∈ maximalIdeal (Z2 p) ^ e) : (p : Z2 p) ^ e ∣ z := by
  have le : maximalIdeal (Z2 p) ≤ Ideal.span {(p : Z2 p)} := fun z hz => Ideal.mem_span_singleton.2 (Z2_p_dvd hz)
  have := Ideal.pow_right_mono le e hz
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this

end z2
end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas
