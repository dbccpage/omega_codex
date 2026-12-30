import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.GlobalIntegrals
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.AdelicFourierUniqueness
variable {K : Type} [Field K] [NumberField K]

theorem no_small {z : ℂ} (hz : ‖z‖ = 1) (h : ∀ k : ℕ, ‖z ^ k - 1‖ < 1) : z = 1 := by
  have key : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖z - 1‖ ≤ ‖z ^ (2 ^ k) - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := h (2 ^ k)
      have h2 : ‖z ^ (2 ^ k)‖ = 1 := by rw [norm_pow, hz, one_pow]
      rw [pow_succ 2 k, pow_mul]
      generalize z ^ (2 ^ k) = u at h1 h2 ih
      have h3 := parallelogram_law_with_norm ℂ u 1
      rw [h2, norm_one] at h3
      have h4 : 3 / 2 ≤ ‖u + 1‖ := by
        have := norm_nonneg (u + 1); have := norm_nonneg (u - 1); nlinarith
      rw [show u ^ 2 - 1 = (u + 1) * (u - 1) by ring, norm_mul, pow_succ]
      have := norm_nonneg (u - 1)
      nlinarith
  by_contra hne
  have hp : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖z - 1‖⁻¹) (show (1 : ℝ) < 3 / 2 by norm_num)
  have := (key k).trans_lt (h _)
  rw [inv_lt_iff_one_lt_mul₀ hp] at hk
  linarith

def chi (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) : AddChar (RamanujanSelberg.Ad K) ℂ := Circle.coeHom.compAddChar Ψ
theorem chi_apply (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (x : RamanujanSelberg.Ad K) : chi Ψ x = (Ψ x : ℂ) := rfl

structure IsNondegenerateAdeleClassChar (χ : AddChar (RamanujanSelberg.Ad K) ℂ) : Prop where
  cont : Continuous χ
  nrm : ∀ x, ‖χ x‖ = 1
  rat : ∀ q : K, χ (algebraMap K (RamanujanSelberg.Ad K) q) = 1
  nd : ∀ x, (∀ y, χ (y * x) = 1) → x = 0

theorem ps_of (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (h1 : ArtinGalois.F3G.IsAdeleClassAddChar Ψ)
    (h2 : ∀ x : RamanujanSelberg.Ad K, (∀ y, Ψ (y * x) = 1) → x = 0) : IsNondegenerateAdeleClassChar (chi Ψ) where
  cont := continuous_subtype_val.comp h1.1
  nrm x := Circle.norm_coe _
  rat q := by rw [chi_apply, h1.2 q, Circle.coe_one]
  nd x hx := h2 x fun y => Circle.ext (by rw [← chi_apply, hx y, Circle.coe_one])

theorem cocpt : ∃ C : Set (RamanujanSelberg.Ad K), IsCompact C ∧ ∀ x : RamanujanSelberg.Ad K, ∃ q : K, x + algebraMap K (RamanujanSelberg.Ad K) q ∈ C := by
  obtain ⟨C, hC, hs⟩ := GT.San.D0_compact (K := K)
  refine ⟨C, hC, fun x => ?_⟩
  obtain ⟨c, hc⟩ := GT.San.exists_rep x
  exact ⟨c, hs (by rw [add_comm]; exact hc)⟩

variable {χ : AddChar (RamanujanSelberg.Ad K) ℂ}
theorem IsNondegenerateAdeleClassChar.ne (h : IsNondegenerateAdeleClassChar χ) (x : RamanujanSelberg.Ad K) : χ x ≠ 0 := fun e => by simpa [e] using h.nrm x
theorem IsNondegenerateAdeleClassChar.neg (h : IsNondegenerateAdeleClassChar χ) (x : RamanujanSelberg.Ad K) : χ (-x) = conj (χ x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (h.nrm x)]

theorem IsNondegenerateAdeleClassChar.perp (h : IsNondegenerateAdeleClassChar χ) {x : RamanujanSelberg.Ad K} (hx : ∀ q : K, χ (algebraMap K (RamanujanSelberg.Ad K) q * x) = 1) :
    ∃ q : K, x = algebraMap K (RamanujanSelberg.Ad K) q := by
  obtain ⟨C, c1, c3⟩ := cocpt (K := K)
  let P : Set (RamanujanSelberg.Ad K) := {x | ∀ q : K, χ (algebraMap K (RamanujanSelberg.Ad K) q * x) = 1}
  have Pc : IsClosed P := by
    simp only [P, Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_eq (h.cont.comp (continuous_const_mul _)) continuous_const
  have U : ∀ᶠ x in 𝓝 (0 : RamanujanSelberg.Ad K), ∀ y ∈ C, ‖χ (y * x) - 1‖ < 1 :=
    c1.eventually_forall_of_forall_eventually fun y _ =>
      (show Continuous fun p : RamanujanSelberg.Ad K × RamanujanSelberg.Ad K => ‖χ (p.2 * p.1) - 1‖ from
        ((h.cont.comp (continuous_snd.mul continuous_fst)).sub continuous_const).norm).continuousAt.eventually_lt
        continuousAt_const (by simp)
  have iso : ∀ᶠ x in 𝓝 (0 : RamanujanSelberg.Ad K), x ∈ P → x = 0 := U.mono fun x hx hP => h.nd x fun y =>
    no_small (h.nrm _) fun k => by
      obtain ⟨q, hq⟩ := c3 (k • y)
      have := hx _ hq
      rwa [add_mul, AddChar.map_add_eq_mul, hP q, mul_one, smul_mul_assoc, AddChar.map_nsmul_eq_pow] at this
  have sub : ∀ x ∈ P, ∀ y ∈ P, x - y ∈ P := fun x a y b q => by
    rw [mul_sub, AddChar.map_sub_eq_div, a q, b q, div_one]
  obtain ⟨t, t1, t2⟩ := (c1.inter_right Pc).elim_nhds_subcover (fun x => {y | y - x ∈ P → y - x = 0}) fun x _ =>
    ((continuous_sub_right x).tendsto' x 0 (sub_self x)).eventually iso
  have fin : (C ∩ P).Finite := t.finite_toSet.subset fun y hy => by
    obtain ⟨z, a, b⟩ := Set.mem_iUnion₂.1 (t2 hy)
    rwa [sub_eq_zero.1 (b (sub _ hy.2 _ (t1 z a).2))]
  choose r hr using c3
  have := fin.to_subtype
  obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite fun a : K =>
    (⟨algebraMap K (RamanujanSelberg.Ad K) a * x + algebraMap K (RamanujanSelberg.Ad K) (r (algebraMap K (RamanujanSelberg.Ad K) a * x)), hr _, fun q => by
      rw [mul_add, AddChar.map_add_eq_mul, ← mul_assoc, ← map_mul (algebraMap K (RamanujanSelberg.Ad K)),
        ← map_mul (algebraMap K (RamanujanSelberg.Ad K)), hx, h.rat, one_mul]⟩ : ↥(C ∩ P))
  have e' := congrArg Subtype.val e
  refine ⟨(a - b)⁻¹ * (r (algebraMap K (RamanujanSelberg.Ad K) b * x) - r (algebraMap K (RamanujanSelberg.Ad K) a * x)), ?_⟩
  have : algebraMap K (RamanujanSelberg.Ad K) (a - b)⁻¹ * algebraMap K (RamanujanSelberg.Ad K) (a - b) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hab), map_one]
  rw [map_sub] at this
  simp only at e'
  rw [map_mul, map_sub]
  linear_combination algebraMap K (RamanujanSelberg.Ad K) (a - b)⁻¹ * e' - x * this

variable {ι : Type} [Fintype ι]
def ch (χ : AddChar (RamanujanSelberg.Ad K) ℂ) (ξ : ι → K) (x : ι → RamanujanSelberg.Ad K) : ℂ :=
  χ (∑ i, algebraMap K (RamanujanSelberg.Ad K) (ξ i) * x i)
theorem ch_add_right₂ (ξ : ι → K) (x y : ι → RamanujanSelberg.Ad K) : ch χ ξ (x + y) = ch χ ξ x * ch χ ξ y := by
  simp only [ch, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
theorem ch_add_left₂ (ξ η : ι → K) (x : ι → RamanujanSelberg.Ad K) : ch χ (ξ + η) x = ch χ ξ x * ch χ η x := by
  simp only [ch, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
theorem ch_zero_left₂ (x : ι → RamanujanSelberg.Ad K) : ch χ 0 x = 1 := by simp [ch]
theorem IsNondegenerateAdeleClassChar.ch_neg_eq_conj₂ (h : IsNondegenerateAdeleClassChar χ) (ξ : ι → K) (x : ι → RamanujanSelberg.Ad K) : ch χ (-ξ) x = conj (ch χ ξ x) := by
  simp only [ch, ← h.neg, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
theorem IsNondegenerateAdeleClassChar.ch_algebraMap_eq_one (h : IsNondegenerateAdeleClassChar χ) (ξ q : ι → K) : ch χ ξ (fun i => algebraMap K (RamanujanSelberg.Ad K) (q i)) = 1 := by
  simp only [ch, ← map_mul, ← map_sum, h.rat]
theorem IsNondegenerateAdeleClassChar.continuous_ch₅ (h : IsNondegenerateAdeleClassChar χ) (ξ : ι → K) : Continuous (ch χ ξ) := h.cont.comp (by fun_prop)
end ArtinGaloisProofs.AdelicFourierUniqueness
