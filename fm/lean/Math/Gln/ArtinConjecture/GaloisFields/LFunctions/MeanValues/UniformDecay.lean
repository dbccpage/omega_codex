import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.RingTheory.PrincipalIdealDomain
set_option autoImplicit false
open Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Unif
open ArtinGalois.HankelTransformContinuation (pmul)

def Dec (g : ℝ) (F : ℕ → ℂ) : Prop := ∀ r < g, ∃ K, ∀ j : ℕ, ‖F j‖ ≤ K * Real.exp (-r * j)

lemma dec_add {g : ℝ} {F G : ℕ → ℂ} (hF : Dec g F) (hG : Dec g G) : Dec g (fun j => F j + G j) := by
  intro r hr
  obtain ⟨K, hK⟩ := hF r hr
  obtain ⟨L, hL⟩ := hG r hr
  exact ⟨K + L, fun j => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hK j) (hL j))⟩

lemma dec_mul {g : ℝ} {F : ℕ → ℂ} (hF : Dec g F) (c : ℂ) : Dec g (fun j => c * F j) := by
  intro r hr
  obtain ⟨K, hK⟩ := hF r hr
  refine ⟨‖c‖ * K, fun j => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK j) (norm_nonneg c)

lemma dec_shift {g : ℝ} {F G : ℕ → ℂ} (hF : Dec g F) (h0 : G 0 = 0)
    (h1 : ∀ j, G (j + 1) = F j) : Dec g G := by
  intro r hr
  obtain ⟨K, hK⟩ := hF r hr
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg (F 0)).trans (hK 0)
  refine ⟨K * Real.exp r, fun j => ?_⟩
  cases j with
  | zero => simp only [h0, norm_zero]; positivity
  | succ n =>
      rw [h1, mul_assoc, ← Real.exp_add]
      convert hK n using 3
      push_cast; ring

lemma pmul_add (p q : ℂ[X]) (F : ℕ → ℂ) : pmul (p + q) F = fun j => pmul p F j + pmul q F j := by
  funext j; simp [pmul, add_mul, Finset.sum_add_distrib]

lemma pmul_C (p : ℂ[X]) (c : ℂ) (F : ℕ → ℂ) : pmul (C c * p) F = fun j => c * pmul p F j := by
  funext j; simp [pmul, Finset.mul_sum, mul_assoc]

lemma pmul_lin (p : ℂ[X]) (F G : ℕ → ℂ) (a b : ℂ) :
    pmul p (fun j => a * F j + b * G j) = fun j => a * pmul p F j + b * pmul p G j := by
  funext j
  simp only [pmul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

def clr (g : ℝ) (F : ℕ → ℂ) : Ideal ℂ[X] where
  carrier := {p | Dec g (pmul p F)}
  add_mem' {p q} hp hq := by
    show Dec g _
    rw [pmul_add]; exact dec_add hp hq
  zero_mem' := by
    intro r _
    exact ⟨0, fun j => by simp [pmul]⟩
  smul_mem' q p hp := by
    show Dec g (pmul (q * p) F)
    induction q using Polynomial.induction_on with
    | C c => rw [pmul_C]; exact dec_mul hp c
    | add a b ha hb => rw [add_mul, pmul_add]; exact dec_add ha hb
    | monomial n a ih =>
        refine dec_shift ih ?_ ?_
        · rw [show C a * X ^ (n + 1) * p = X * (C a * X ^ n * p) by ring]
          simp [pmul]
        · intro j
          rw [show C a * X ^ (n + 1) * p = X * (C a * X ^ n * p) by ring, pmul, Finset.sum_range_succ']
          simp [pmul, coeff_X_mul]

lemma mem_clr_iff_dec_pmul {g : ℝ} {F : ℕ → ℂ} {p : ℂ[X]} : p ∈ clr g F ↔ Dec g (pmul p F) := Iff.rfl

lemma mem_clr_linear_combination {g : ℝ} {F G : ℕ → ℂ} {p : ℂ[X]} (hF : p ∈ clr g F) (hG : p ∈ clr g G) (a b : ℂ) :
    p ∈ clr g (fun j => a * F j + b * G j) := by
  rw [mem_clr_iff_dec_pmul, pmul_lin]; exact dec_add (dec_mul hF a) (dec_mul hG b)

theorem common {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (l : ℕ → E →L[ℂ] ℂ)
    (h : ℕ) (g : ℝ)
    (hd : ∀ x, ∃ p : ℂ[X], p.coeff 0 = 1 ∧ p.natDegree < h ∧ p ∈ clr g (fun j => l j x)) :
    ∃ p : ℂ[X], p.coeff 0 = 1 ∧ p.natDegree < h ∧ ∀ x, p ∈ clr g (fun j => l j x) := by
  let I : E → Ideal ℂ[X] := fun x => clr g (fun j => l j x)
  let q : E → ℂ[X] := fun x => Submodule.IsPrincipal.generator (I x)
  have mem : ∀ x, q x ∈ I x := fun x => Submodule.IsPrincipal.generator_mem _
  have dvd : ∀ {x p}, p ∈ I x → q x ∣ p := fun {x p} hp =>
    (Submodule.IsPrincipal.mem_iff_generator_dvd _).1 hp
  have q0 : ∀ x, (q x).coeff 0 ≠ 0 := by
    intro x h0
    obtain ⟨p, hp, -, hm⟩ := hd x
    obtain ⟨u, rfl⟩ := dvd hm
    rw [mul_coeff_zero, h0, zero_mul] at hp
    exact zero_ne_one hp
  have qn : ∀ x, q x ≠ 0 := fun x e => q0 x (by simp [e])
  have qd : ∀ x, (q x).natDegree < h := by
    intro x
    obtain ⟨p, hp, hpd, hm⟩ := hd x
    exact lt_of_le_of_lt (natDegree_le_of_dvd (dvd hm) (fun e => by simp [e] at hp)) hpd
  have hfin : (Set.range fun x => (q x).natDegree).Finite :=
    (Set.finite_Iio h).subset (by rintro _ ⟨x, rfl⟩; exact qd x)
  obtain ⟨n, ⟨x₀, hx₀⟩, hmax⟩ := hfin.exists_maximal (Set.range_nonempty _)
  have hle : ∀ x, (q x).natDegree ≤ (q x₀).natDegree := by
    intro x
    by_contra hx
    have := hmax ⟨x, rfl⟩ (by simp only at hx₀ ⊢; omega)
    simp only at hx₀ this; omega
  refine ⟨C ((q x₀).coeff 0)⁻¹ * q x₀, by simp [q0 x₀], ?_, ?_⟩
  · rw [natDegree_C_mul (inv_ne_zero (q0 x₀))]; exact qd x₀
  intro x
  refine Ideal.mul_mem_left (I x) _ ?_
  have hl : ∀ (y z : E) (a b : ℂ) (p : ℂ[X]), p ∈ I y → p ∈ I z → p ∈ I (a • y + b • z) := by
    intro y z a b p hy hz
    simpa [I, map_add, map_smul] using mem_clr_linear_combination hy hz a b
  let P := q x₀ * q x
  have hP : ∀ t : ℂ, q (x₀ + t • x) ∣ P := by
    intro t
    have := hl x₀ x 1 t P (Ideal.mul_mem_right _ _ (mem x₀)) (Ideal.mul_mem_left _ _ (mem x))
    rw [one_smul] at this
    exact dvd this
  let f : ℂ → {s // s ∈ P.roots.powerset.toFinset} := fun t =>
    ⟨(q (x₀ + t • x)).roots, by
      rw [Multiset.mem_toFinset, Multiset.mem_powerset]
      exact roots.le_of_dvd (mul_ne_zero (qn _) (qn _)) (hP t)⟩
  obtain ⟨s, t, hst, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he' : (q (x₀ + s • x)).roots = (q (x₀ + t • x)).roots := congrArg Subtype.val he
  have hs : q (x₀ + s • x) ∈ I (x₀ + t • x) := by
    have e1 := (IsAlgClosed.splits (q (x₀ + s • x))).eq_prod_roots
    have e2 := (IsAlgClosed.splits (q (x₀ + t • x))).eq_prod_roots
    apply (Submodule.IsPrincipal.mem_iff_generator_dvd _).2
    show q (x₀ + t • x) ∣ q (x₀ + s • x)
    rw [e1, e2, he']
    exact mul_dvd_mul_right ((isUnit_C.2 (IsUnit.mk0 _ (leadingCoeff_ne_zero.2 (qn _)))).dvd) _
  set Q := q (x₀ + s • x) with hQ
  have hsub : (s - t)⁻¹ * (s - t) = 1 := inv_mul_cancel₀ (sub_ne_zero.2 hst)
  have hx : Q ∈ I x := by
    have := hl _ _ (s - t)⁻¹ (-(s - t)⁻¹) Q (mem (x₀ + s • x)) hs
    convert this using 2
    linear_combination (norm := module) -hsub • x
  have hx0 : Q ∈ I x₀ := by
    have := hl _ _ 1 (-s) Q (mem (x₀ + s • x)) hx
    convert this using 2
    module
  exact Ideal.mem_of_dvd _ ((associated_of_dvd_of_natDegree_le (dvd hx0) (qn _) (hle _)).symm.dvd) hx

end ArtinGaloisProofs.A6Unif

namespace ArtinGalois.MeanValueTheory
open ArtinGaloisProofs.A6Unif ArtinGalois.HankelTransformContinuation

theorem uniform_holds : ArtinGalois.MeanValueTheory.Uniform := by
  intro had E _ _ _ l h γ hh hγ hsub hdet
  have h5 : (0 : ℝ) < γ / 5 ^ h := by positivity
  obtain ⟨p, hp0, hpd, hp⟩ := common l h (γ / 5 ^ h) (fun x => by
    obtain ⟨p, h0, hd, K, hK⟩ := had h γ _ hh hγ (hsub x) (hdet x)
    refine ⟨p, h0, hd, fun r hr => ⟨K, fun j => (hK j).trans ?_⟩⟩
    have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0)
    gcongr)
  let g := γ / (2 * 5 ^ h)
  let L : ℕ → E →L[ℂ] ℂ := fun j =>
    (Real.exp (g * j) : ℂ) • ∑ k ∈ Finset.range (j + 1), p.coeff k • l (j - k)
  have hL : ∀ j x, ‖L j x‖ = Real.exp (g * j) * ‖pmul p (fun i => l i x) j‖ := by
    intro j x
    simp [L, pmul, Complex.norm_exp]
  obtain ⟨K, hK⟩ := banach_steinhaus (g := L) (fun x => by
    obtain ⟨K, hK⟩ := hp x g (by
      have : g = γ / 5 ^ h / 2 := by simp only [g]; ring
      linarith)
    refine ⟨K, fun j => ?_⟩
    rw [hL]
    refine (mul_le_mul_of_nonneg_left (hK j) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]; simp)
  refine ⟨p, hp0, hpd, K, fun x j => ?_⟩
  have hx := ((L j).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hK j) (norm_nonneg x))
  rw [hL] at hx
  calc ‖pmul p (fun i => l i x) j‖
      = Real.exp (-g * j) * (Real.exp (g * j) * ‖pmul p (fun i => l i x) j‖) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-g * j) * (K * ‖x‖) := mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
    _ = _ := by simp only [g]; ring

end ArtinGalois.MeanValueTheory
