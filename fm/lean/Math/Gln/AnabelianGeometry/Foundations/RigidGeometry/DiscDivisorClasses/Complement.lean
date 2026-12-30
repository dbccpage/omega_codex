import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.PositiveProduct
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem positiveComplementExists_isAwayFromConstantTerms : N1 → W1 → PositiveComplementExists := by
  intro hN hW1 l _ Ω κ F _ _ _ _ b M k τ hA hG
  refine ⟨k, fun k' _ r X Q hQ D fn hD K _ C hC ex hex n => ?_⟩
  obtain ⟨k'', hk'', hs⟩ := CoefficientFieldDescent.exists_field_ge_of_isAlgebraic k' (n.support.image fun p => b.j p.1.2) (by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    exact (b.ok.2.2.2 _).1 ⟨_, rfl⟩)
  have hT := isClosed_baseFieldSubring k''
  have hι : ∀ o, C.ι o ∈ BaseFieldSubring k'' := fun o => by rw [hC]; exact CoefficientFieldDescent.integerSubring_mem_baseFieldSubring_of_le k' k'' hk'' o
  have hptT : ∀ p ∈ n.support, C.pt p.1.1 (b.j p.1.2) ∈ CoeffSubringSeries C _ hT := fun p hp =>
    CoefficientFieldDescent.ptT C _ hT _ _ (hs _ (Finset.mem_image_of_mem _ hp))
  have hwT : (n.prod fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) ∈ CoeffSubringSeries C _ hT :=
    Subring.prod_mem _ fun p hp => Subring.pow_mem _ (hptT p hp) _
  have hw1 : U1 (n.prod fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) :=
    PoleOrderProducts.oneUnit_prod_pow C.toCe _ _ _ fun p _ => OneUnitPointFactor.isOneUnit_discPoint C p.1.1 (b.j p.1.2) p.2
  let CT := CoeffSubringSplitting C _ hT hι
  obtain ⟨vT, hvT1, hwv, -, -⟩ := (hN _ CT).1 ⟨_, hwT⟩ hw1
  have hvU : U1 vT.1 := lt_of_le_of_lt hvT1 hw1
  have hwvK : (n.prod fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) * vT.1 = 1 := congrArg Subtype.val hwv
  obtain ⟨z, x, y, hzT, hzh, hz1, hxA, hyB, hx1, hy1, hue⟩ := CoefficientFieldDescent.KTz C _ hT hι hN vT.1 vT.2 hvU
  have hΩ := LtL_algClosed b
  have hF' : IsAlgClosed b.j.fieldRange := IsAlgClosed.of_ringEquiv Ω _ b.j.rangeRestrictFieldEquiv
  have hzF : ∀ j i, C.co z j i ∈ b.j.fieldRange := by
    intro j i
    have hin : C.co z j i ∈ k''.1 := hzT j i
    have : FiniteDimensional ℚ_[l] k''.1 := k''.2
    have hi := IsIntegral.of_finite ℚ_[l] (⟨_, hin⟩ : k''.1)
    have hi' := IsIntegral.map (IsScalarTower.toAlgHom ℚ_[l] k''.1 ℂ_[l]) hi
    obtain ⟨c, hc⟩ := RingHom.mem_range.1 ((b.ok.2.2.2 _).2 hi'.isAlgebraic)
    exact RingHom.mem_fieldRange.2 ⟨c, hc⟩
  obtain ⟨N, hN0, hW⟩ := hW1 r (IntegerSubring₃ k') D
  obtain ⟨yv, hyv, hprod⟩ := hW ℂ_[l] K C b.j.fieldRange z hF' hzh hz1 hzF
  have hpt : ∀ j i, ∃ c : Ω, b.j c = yv j i ∧ ‖b.j c‖ < 1 := by
    intro j i
    obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.1 (hyv j i).1
    refine ⟨c, hc, ?_⟩
    rw [hc]
    have h1 : ‖yv j i‖ ^ N < 1 := lt_of_le_of_lt (hyv j i).2 hz1
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.pos_iff_ne_zero.1 hN0)).1 h1
  choose c hc hc1 using hpt
  let n' : DiscPoint b r →₀ ℕ := ∑ j, ∑ i, Finsupp.single (⟨(j, c j i), hc1 j i⟩ : DiscPoint b r) 1
  have hn' : (n'.prod fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) = ∏ j, ∏ i, C.pt j (yv j i) := by
    simp only [n']
    rw [← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finsupp.prod_single_index (by simp)]
    simp only [pow_one]
    rw [hc]
  obtain ⟨vx, hvx1, hvx, hvxA, -⟩ := (hN K C.toCe).1 x hx1
  obtain ⟨vy, hvy1, hvy, -, hvyB⟩ := (hN K C.toCe).1 y hy1
  refine ⟨n', vx, vy, hvxA hxA, hvyB hyB, lt_of_le_of_lt ?_ hx1, lt_of_le_of_lt ?_ hy1, ?_⟩
  ·
    have h := OneUnitCoefficients.isOneUnit_inv C.toCe (OneUnitPointFactor.u1unit C.toCe _ hx1).unit (by rw [IsUnit.unit_spec]; exact hx1)
    rw [Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact hvx)] at h
    exact hvx1
  · exact hvy1
  · rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), hn', ← hprod]
    calc (n.prod fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) * (1 + z)
        = (n.prod fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) * (1 + z) * (x * vx) * (y * vy) := by rw [hvx, hvy]; ring
      _ = ((n.prod fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) * ((1 + z) * x * y)) * vx * vy := by ring
      _ = vx * vy := by rw [← hue, hwvK, one_mul]
end PadicSections.G.LocalCurveModels
