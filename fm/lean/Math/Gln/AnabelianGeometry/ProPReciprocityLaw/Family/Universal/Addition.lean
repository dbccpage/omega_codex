import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Universal.Standard
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Universal.Connection

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Universal
open Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing MumfordTateTateForms.LG.LevelRing.J MumfordTateTateForms.LG.LevelRing.D

variable {K₀ : IntermediateField ℚ ℂ} {b g : ℕ} (C : Chart g (IntegersAwayFrom₂ K₀ b)) (Z : Lin (siegelDim g) g)
  (hζ : zeta32 ∈ IntegersAwayFrom₂ K₀ b) (h2 : (2⁻¹ : ℂ) ∈ IntegersAwayFrom₂ K₀ b)

theorem thetas_origin (i τ) : thetas C Z i τ 0 = (scale C Z τ)⁻¹ * nul (Z τ) i := by
  simp [thetas, H.nu, AH.hth, nul, thetaConstantWithChar]

include hζ

theorem thetas_regular (i : Quarter g) : (thetas C Z i · 0) ∈ RegularFunctionSubring (family C Z) :=
  regularOnBase_congr (regular_sum fun a => mul_mem
    (regular_const (Φ := family C Z) (quarterMatrix_mem hζ i a)) (point_regular a))
    fun _ h => congrFun (thetas_zero h.1) i

def origin [NeZero b] (i : Quarter g) : functions C Z := ⟨_, restrict_mem (thetas_regular C Z hζ i)⟩

include h2

theorem coefficient_regular {κ : ℂ} (h : LevelRing.C.IsEighthRootOfUnity κ) :
    (fun _ => (2 ^ g)⁻¹ * κ) ∈ RegularFunctionSubring (family C Z) := by
  obtain ⟨k, rfl⟩ := h
  have e : ee (1 / 8) = zeta32 ^ 4 := by
    rw [ee, zeta32, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e, ← inv_pow]
  exact regular_const (Φ := family C Z) (mul_mem (pow_mem h2 _) (pow_mem (pow_mem hζ _) _))

theorem duplication {i j k m : Quarter g} (even : ∃ δ, i + j + k + m = δ + δ) :
    IsCombination (family C Z) (fun s y z => thetas C Z s y (z + z)) fun y z =>
      thetas C Z i y z * thetas C Z j y z * (thetas C Z k y z * thetas C Z m y z) := by
  obtain ⟨κ, μ, root, e⟩ := LevelRing.C.rieMu (stk.facts g).toFacts rieRow_of ![i, j, k, m] even
  have reg := thetas_regular C Z hζ
  refine (IsCombination.sum (fun a => mul_mem (coefficient_regular C Z hζ h2 (root a))
    (mul_mem (mul_mem (reg (μ a 1)) (reg (μ a 2))) (reg (μ a 3)))) fun a => .self _ (μ a 0)).congr
    fun y hy z => ?_
  have eq := congrArg ((scale C Z y)⁻¹ ^ 4 * ·) (LevelRing.I.nuQ hy.1 (e _ hy.1) z)
  simp only [cons_val, Finset.mul_sum] at eq
  simp only [Pi.mul_apply, thetas_origin]
  simp only [thetas]
  exact Eq.trans (by ring) (eq.trans (Finset.sum_congr rfl fun _ _ => by ring))

theorem addition {i j k m : Quarter g} (even : ∃ δ, i + j + k + m = δ + δ) :
    IsCombination (family C Z) (X := (Fin g → ℂ) × (Fin g → ℂ))
      (fun (s : Quarter g × Quarter g × Quarter g × Quarter g) y x => thetas C Z s.1 y x.1 *
        thetas C Z s.2.1 y x.1 * (thetas C Z s.2.2.1 y x.2 * thetas C Z s.2.2.2 y x.2))
      fun y x => thetas C Z i y (x.1 + x.2) * thetas C Z k y 0 *
        (thetas C Z j y (x.1 - x.2) * thetas C Z m y 0) := by
  obtain ⟨κ, μ, root, e⟩ := LevelRing.C.rieMu (stk.facts g).toFacts rieRow_of ![i, j, k, m] even
  refine (IsCombination.sum (fun a => coefficient_regular C Z hζ h2 (root a))
    fun a => .self _ (μ a 0, μ a 1, μ a 2, μ a 3)).congr fun y hy x => ?_
  have eq := congrArg ((scale C Z y)⁻¹ ^ 4 * ·) (LevelRing.I.nuA hy.1 (e _ hy.1) x.1 x.2)
  simp only [cons_val, Finset.mul_sum] at eq
  simp only [thetas_origin]
  simp only [thetas]
  exact Eq.trans (by ring) (eq.trans (Finset.sum_congr rfl fun _ _ => by ring))

variable [NeZero b]

theorem unimodular (β : Quarter g) : ∃ Q : Quarter g → (family C Z).Reg,
    ∀ y ∈ (family C Z).T, ∑ δ, (Q δ).1 y * thetas C Z (β + δ + δ) y 0 = 1 := by
  have image {k : Type} [CommRing k] (f : functions C Z →+* k) (c χ a) :
      f (classPart (universal C Z) c χ a) = classPart (f ∘ universal C Z) c χ a := by
    simp [classPart, apply_ite f]
  have top : Ideal.span (Set.range fun δ => origin C Z hζ (β + δ + δ)) = ⊤ := by
    by_contra ne
    obtain ⟨m, _, le⟩ := Ideal.exists_le_maximal _ ne
    let := Ideal.Quotient.field m
    obtain ⟨a, ha⟩ := isNondegenerate_iff.1
      (isUnramifiedAt_universal (Ideal.Quotient.mk m)).nondegenerate (quarterClass β).1
      (quarterClass β).2
    obtain ⟨r, hr⟩ := classPart_eq_sum_quarter hζ h2 β a
    refine ha ((image ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (le
      (Ideal.mem_span_range_iff_exists_fun.2 ⟨constants C Z ∘ r, functions_ext fun τ => ?_⟩))))
    rw [image, hr, map_sum]
    exact Finset.sum_congr rfl fun δ _ => congrArg ((r δ : ℂ) * ·) (congrFun (thetas_zero τ.2.1) _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 top)
  choose Q hQ using fun δ => exists_regular (c δ)
  refine ⟨Q, fun y hy => ?_⟩
  rw [← map_one (evalAt ⟨y, hy⟩), ← hc, map_sum]
  exact Finset.sum_congr rfl fun δ _ => congrArg (· * _) (hQ δ y hy)

theorem rel : LevelRing.Rel (family C Z) (family C Z).Reg := by
  choose Q hQ using unimodular C Z hζ h2
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · choose c hc using thetas_regular C Z hζ
    obtain ⟨r, hr⟩ := IsCombination.sum (fun δ => mem_regularOnBase_of_regular (Q 0 δ).2)
      fun δ => .self (thetas C Z) (0 + δ + δ)
    refine ⟨c, r, fun y hy => ⟨fun i => hc i y hy, Eq.trans ?_ ((hr y hy 0).symm.trans (hQ 0 y hy))⟩⟩
    exact Finset.sum_congr rfl fun i _ => congrArg _ (hc i y hy).symm
  · exact (duplication C Z hζ h2 ⟨i + i, add_assoc ..⟩).congr
      (F' := fun y z => thetas C Z i y z ^ 4) fun _ _ _ => by ring
  · have spread (i) (F : (Fin (siegelDim g) → ℂ) → (Fin g → ℂ) × (Fin g → ℂ) → ℂ) :
        IsCombination (family C Z) (fun δ y x => F y x * thetas C Z (i + δ + δ) y 0) F :=
      ⟨Q i, fun y hy x => by
        simp only [mul_left_comm _ (F y x), ← Finset.mul_sum, hQ i y hy, mul_one]⟩
    obtain ⟨c, hc⟩ := (spread i fun y x => thetas C Z i y (x.1 + x.2)).mul
      (spread j fun y x => thetas C Z j y (x.1 - x.2))
      fun δ ε => addition C Z hζ h2 ⟨i + j + δ + ε, by abel⟩
    exact ⟨c, fun y hy z w => hc y hy (z, w)⟩

theorem hasDuplication (h : Pre (family C Z)) : HasDuplication (family C Z) := by
  choose Q hQ using unimodular C Z hζ h2
  let u (i y) : Fn g := fun z => ∑ δ, (Q i δ).1 y * thetas C Z (i + δ + δ) y z
  let v (i y) : Fn g := fun z => thetas C Z i y z + -(2⁻¹ * thetas C Z i y 0) * u i y z
  have hu (i) : IsCombination (family C Z) (fun δ => thetas C Z (i + δ + δ)) (u i) :=
    ⟨Q i, fun _ _ _ => rfl⟩
  have hv (i) : IsCombination (family C Z) (fun δ => thetas C Z (i + δ + δ)) (v i) :=
    .add_mul ((IsCombination.self _ 0).congr (by simp))
      (neg_mem (mul_mem (regular_const (Φ := family C Z) h2) (thetas_regular C Z hζ i))) (hu i)
  have product (i) := (hv i).mul (hu i) fun δ ε => .self (fun (s : Quarter g × Quarter g) y z =>
    thetas C Z (i + s.1 + s.1) y z * thetas C Z (i + s.2 + s.2) y z) (δ, ε)
  refine ⟨fun i y z => v i y z * u i y z, fun y hy i => ?_, fun i j => (product i).mul (product j)
    fun s t => duplication C Z hζ h2 ⟨i + j + s.1 + s.2 + t.1 + t.2, by abel⟩⟩
  have an : ∀ i, AnalyticEverywhere (thetas C Z i y) := function_is_analytic h hy
  have au : AnalyticEverywhere (u i y) := analyticEverywhere_sum_mul (fun _ => an _) _
  have av : AnalyticEverywhere (v i y) := fun z => (an i z).add (analyticAt_const.mul (au z))
  have one : u i y 0 = 1 := hQ i y hy
  refine ⟨analytic_mul av au, by simp only [v, one]; ring, funext fun k => ?_⟩
  rw [gradient_mul av au]
  simp only [gr, v, one]
  rw [partialDeriv_add (an i 0).differentiableAt ((au 0).differentiableAt.const_mul _),
    partialDeriv_const_mul₂ (au 0).differentiableAt]
  ring

end MainClauses.AnabelianReciprocity.ProP.Family.Universal
