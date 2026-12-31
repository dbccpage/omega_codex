import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

section
variable {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]

theorem GrdNineCGlue_A_alg (z : L) (c : k₁) : algebraMap k₁ L c ∈ adjoinIntegralClosure (k₁ := k₁) z := by
  show IsIntegral (Algebra.adjoin k₁ {z}) (algebraMap k₁ L c)
  exact isIntegral_algebraMap (x := algebraMap k₁ (Algebra.adjoin k₁ {z}) c)

theorem GrdNineCGlue_A_sub (z : L) {x y : L} (hx : x ∈ adjoinIntegralClosure (k₁ := k₁) z)
    (hy : y ∈ adjoinIntegralClosure (k₁ := k₁) z) : x - y ∈ adjoinIntegralClosure (k₁ := k₁) z :=
  IsIntegral.sub hx hy

theorem GrdNineCGlue_A_add (z : L) {x y : L} (hx : x ∈ adjoinIntegralClosure (k₁ := k₁) z)
    (hy : y ∈ adjoinIntegralClosure (k₁ := k₁) z) : x + y ∈ adjoinIntegralClosure (k₁ := k₁) z :=
  IsIntegral.add hx hy

theorem GrdNineCGlue_A_mul (z : L) {x y : L} (hx : x ∈ adjoinIntegralClosure (k₁ := k₁) z)
    (hy : y ∈ adjoinIntegralClosure (k₁ := k₁) z) : x * y ∈ adjoinIntegralClosure (k₁ := k₁) z :=
  IsIntegral.mul hx hy

theorem GrdNineCGlue_A_neg (z : L) {x : L} (hx : x ∈ adjoinIntegralClosure (k₁ := k₁) z) :
    -x ∈ adjoinIntegralClosure (k₁ := k₁) z :=
  IsIntegral.neg hx

theorem GrdNineCGlue_A_pow (z : L) {x : L} (hx : x ∈ adjoinIntegralClosure (k₁ := k₁) z) (n : ℕ) :
    x ^ n ∈ adjoinIntegralClosure (k₁ := k₁) z :=
  IsIntegral.pow hx n

end

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B Classical

theorem GrdNineC_of (hI : ExistsIndicatorReduction) (hI' : ExistsIndicatorReductionAtInfinity) (hD : ZeroReductionDivisible)
    (hL : GaussLatticeCommonDenominator) (hC : IntegralAtBothChartsConstant) : ReductionGraphConnected := by
  intro k₁ L _ _ _ p O z hS hR ι _ Wv Fb _ _ res hD0 I hIn hIc
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨i₀, hi₀⟩ := hIn
  obtain ⟨j₀, hj₀⟩ := hIc
  have hW : ∀ i, GrdGauss O z (Wv i) := hD0.2.1
  obtain ⟨b, hbB, hb⟩ := hI k₁ L p O z hS ι Wv Fb res hD0 I hno
  obtain ⟨b', hbB', hb'⟩ := hI' k₁ L p O z hS ι Wv Fb res hD0 I hno
  have hxLa : b - b' ∈ gaussIntegralFunctions O z := fun W hWW => W.sub_mem (hbB.2 W hWW) (hbB'.2 W hWW)
  have hx0 : ∀ i (h : b - b' ∈ Wv i), res i ⟨b - b', h⟩ = 0 := by
    intro i h
    have h1 := hb i (hbB.2 _ (hW i))
    have h2 := hb' i (hbB'.2 _ (hW i))
    have : (⟨b - b', h⟩ : Wv i) = ⟨b, hbB.2 _ (hW i)⟩ - ⟨b', hbB'.2 _ (hW i)⟩ := rfl
    rw [this, map_sub, h1, h2, sub_self]
  obtain ⟨π, hπm, hπ0, c, hcLa, hxc⟩ := hD k₁ L p O z hS hR ι Wv Fb res hD0 (b - b') hxLa hx0
  obtain ⟨a, ha0, ha⟩ := hL k₁ L p O z hS
  obtain ⟨n, hn⟩ := hR.2 a ha0 π hπm
  rw [Ideal.mem_span_singleton'] at hn
  obtain ⟨r, hr⟩ := hn
  have hp : p.Prime := hS.2.1
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP k₁ p := hS.2.2.1
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k₁ L).injective p
  have hqn : n < p ^ n := Nat.lt_pow_self hp.one_lt
  set q := p ^ n with hq
  set μ : O := r * π ^ (q - n) with hμ
  have hμm : μ ∈ IsLocalRing.maximalIdeal O :=
    Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hπm _ (by omega))
  have hπq : π ^ q = a * μ := by
    have : q = n + (q - n) := by omega
    rw [hμ, this, pow_add, ← hr]
    simp only [Nat.add_sub_cancel_left]
    ring
  set πL := algebraMap k₁ L (π : k₁) with hπL
  set aL := algebraMap k₁ L (a : k₁) with haL
  set μL := algebraMap k₁ L (μ : k₁) with hμL
  have hπL0 : πL ≠ 0 := by
    rw [hπL, map_ne_zero]
    exact fun h => hπ0 (Subtype.ext h)
  have hc : c = πL⁻¹ * b - πL⁻¹ * b' := by
    rw [← mul_sub, hxc, ← mul_assoc, inv_mul_cancel₀ hπL0, one_mul]
  have huA : πL⁻¹ * b ∈ adjoinIntegralClosure (k₁ := k₁) z := by
    have : πL⁻¹ = algebraMap k₁ L ((π : k₁)⁻¹) := by rw [map_inv₀]
    rw [this]; exact GrdNineCGlue_A_mul z (GrdNineCGlue_A_alg z _) hbB.1
  have hu'A : -(πL⁻¹ * b') ^ q ∈ adjoinIntegralClosure (k₁ := k₁) z⁻¹ := by
    have : πL⁻¹ = algebraMap k₁ L ((π : k₁)⁻¹) := by rw [map_inv₀]
    rw [this]
    exact GrdNineCGlue_A_neg _ (GrdNineCGlue_A_pow _ (GrdNineCGlue_A_mul _ (GrdNineCGlue_A_alg _ _) hbB'.1) _)
  have hcq : c ^ q = (πL⁻¹ * b) ^ q + -(πL⁻¹ * b') ^ q := by
    rw [hc, hq, sub_pow_char_pow]; ring
  have hcqLa : c ^ q ∈ gaussIntegralFunctions O z := fun W hWW => W.pow_mem (hcLa W hWW) _
  obtain ⟨b₁, hb₁, b₁', hb₁', hab⟩ :=
    ha (c ^ q) hcqLa ⟨_, GrdNineCGlue_A_pow z huA q, _, hu'A, hcq⟩
  have hkey : b ^ q - μL * b₁ = b' ^ q + μL * b₁' := by
    have E1 : (b - b') ^ q = b ^ q - b' ^ q := by rw [hq, sub_pow_char_pow]
    have E3 : πL ^ q = aL * μL := by
      rw [hπL, haL, hμL, ← map_pow, ← map_mul]
      congr 1
      rw [← Subring.coe_pow, ← Subring.coe_mul]
      exact congrArg Subtype.val hπq
    have E2 : (b - b') ^ q = aL * μL * c ^ q := by rw [hxc, mul_pow, E3]
    have E4 : b ^ q - b' ^ q = μL * (b₁ + b₁') := by
      rw [← E1, E2, ← hab]; ring
    linear_combination E4
  have hκA : b ^ q - μL * b₁ ∈ adjoinIntegralClosure (k₁ := k₁) z :=
    GrdNineCGlue_A_sub z (GrdNineCGlue_A_pow z hbB.1 q) (GrdNineCGlue_A_mul z (GrdNineCGlue_A_alg z _) hb₁.1)
  have hκA' : b ^ q - μL * b₁ ∈ adjoinIntegralClosure (k₁ := k₁) z⁻¹ := by
    rw [hkey]
    exact GrdNineCGlue_A_add _ (GrdNineCGlue_A_pow _ hbB'.1 q) (GrdNineCGlue_A_mul _ (GrdNineCGlue_A_alg _ _) hb₁'.1)
  obtain ⟨κ₀, hκ₀⟩ := hC k₁ L p z hS _ hκA hκA'
  have hμW : ∀ i, μL ∈ Wv i := fun i => by
    have : (μ : k₁) ∈ (Wv i).comap (algebraMap k₁ L) := by rw [(hW i).1]; exact μ.2
    exact this
  have hκW : ∀ i, b ^ q - μL * b₁ ∈ Wv i := fun i =>
    (Wv i).sub_mem ((Wv i).pow_mem (hbB.2 _ (hW i)) _) ((Wv i).mul_mem _ _ (hμW i) (hb₁.2 _ (hW i)))
  have hκ₀O : κ₀ ∈ O := by
    have : κ₀ ∈ (Wv i₀).comap (algebraMap k₁ L) := by
      show algebraMap k₁ L κ₀ ∈ Wv i₀
      rw [hκ₀]; exact hκW i₀
    rwa [(hW i₀).1] at this
  have hval : ∀ i, algebraMap _ (Fb i) (IsLocalRing.residue O ⟨κ₀, hκ₀O⟩) = if i ∈ I then 1 else 0 := by
    intro i
    have hh : algebraMap k₁ L κ₀ ∈ Wv i := by rw [hκ₀]; exact hκW i
    rw [← ((hD0.2.2.2 i).2.2.1 κ₀ hκ₀O hh)]
    have e : (⟨algebraMap k₁ L κ₀, hh⟩ : Wv i) =
        ⟨b, hbB.2 _ (hW i)⟩ ^ q - ⟨μL, hμW i⟩ * ⟨b₁, hb₁.2 _ (hW i)⟩ := Subtype.ext hκ₀
    rw [e, map_sub, map_pow, map_mul, hb i]
    have hμr : res i ⟨μL, hμW i⟩ = 0 := by
      rw [(hD0.2.2.2 i).2.2.1 (μ : k₁) μ.2 (hμW i)]
      have : IsLocalRing.residue O ⟨(μ : k₁), μ.2⟩ = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).2 (by simpa using hμm)
      rw [this, map_zero]
    rw [hμr, zero_mul, sub_zero]
    split_ifs <;> simp [hq, zero_pow (pow_ne_zero n hp.ne_zero)]
  have h1 := hval i₀
  have h2 := hval j₀
  rw [if_pos hi₀] at h1
  rw [if_neg hj₀] at h2
  have : (1 : Fb i₀) ≠ 0 := one_ne_zero
  have e0 : IsLocalRing.residue O ⟨κ₀, hκ₀O⟩ = 0 := (algebraMap _ (Fb j₀)).injective (by rw [h2, map_zero])
  rw [e0, map_zero] at h1
  exact this h1.symm

end G
end PadicSections
