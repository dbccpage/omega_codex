import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.ContinuumStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.LargeConstantField

noncomputable section

open Polynomial

namespace PadicSections
namespace K

section Prime

variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F]
  [Algebra (RatFunc K) F] [FiniteDimensional (RatFunc K) F] [Algebra K F]
  [IsScalarTower K (RatFunc K) F]

theorem place_deg_eq_one₂ (V : B.HPlace K F) : V.deg = 1 := by
  unfold B.HPlace.deg
  set M := (V.max).comap V.ring.subtype
  have h1 : (1 : F) ∈ V.ring := V.1.one_mem
  have hv : (Submodule.Quotient.mk (⟨1, h1⟩ : V.ring) : V.ring ⧸ M) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    change ¬ V.1.valuation 1 < 1
    rw [map_one]
    exact lt_irrefl 1
  refine (finrank_eq_one_iff_of_nonzero' _ hv).2 fun w => ?_
  induction w using Submodule.Quotient.induction_on with
  | H a =>
    obtain ⟨c, hc⟩ := AbsoluteGrothendieck.ResiduesAndForms.C.Res.exists_value_thm (show AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place K F from V)
      (g := (a : F)) a.2
    refine ⟨c, ?_⟩
    rw [← Submodule.Quotient.mk_smul, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    change V.1.valuation ((a : F) - c • (1 : F)) < 1
    rw [Algebra.smul_def, mul_one]
    exact hc

theorem divisor_deg_eq_functionField_deg (D : B.HDiv K F) : B.HDiv.deg D = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg (show AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv K F from D) := by
  unfold B.HDiv.deg AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [place_deg_eq_one₂ V]
  simp

def DivisorOfOrders (f : F) : B.HDiv K F :=
  Finsupp.ofSupportFinite (fun V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place K F => AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f)
    ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.w63_Ord K F).2.1 f).1

theorem divisorOfOrders_apply (f : F) (V : B.HPlace K F) :
    DivisorOfOrders (K := K) f V = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f := rfl

theorem isDivOf_divisorOfOrders {f : F} (hf : f ≠ 0) : B.IsDivOf K F f (DivisorOfOrders (K := K) f) := by
  intro V t ht
  rw [divisorOfOrders_apply]
  exact ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.w63_Ord K F).1 V t f 
    ⟨fun h => B.Voc_unif_ne_zero V ht (by rw [h, map_zero]), ht.1, ht.2⟩ hf).1

theorem divisorOfOrders_deg {f : F} (hf : f ≠ 0) : B.HDiv.deg (DivisorOfOrders (K := K) f) = 0 := by
  rw [divisor_deg_eq_functionField_deg]
  have h0 := ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.riemannRochTheorem_holds K F (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv K F)).2.2.2 f hf).1
  have h1 : (∑ᶠ V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place K F, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f) =
      ∑ V ∈ (DivisorOfOrders (K := K) f).support, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro V hV
    exact Finsupp.mem_support_iff.2 hV
  unfold AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg
  rw [Finsupp.sum, ← h0, h1]
  refine Finset.sum_congr rfl fun V _ => ?_
  exact divisorOfOrders_apply f V

theorem exists_prime_smul_eq_pic0 (p : ℕ) (hp : p.Prime) (a : B.PicardZero K F) : ∃ b, p • b = a := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective a
  have hD0 : B.HDiv.deg (D : B.HDiv K F) = 0 := D.2
  have hdeg : (p : ℤ) ^ 1 ∣ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg (show AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv K F from (D : B.HDiv K F)) := by
    rw [← divisor_deg_eq_functionField_deg, hD0]; exact dvd_zero _
  obtain ⟨f, hf0, hdvd⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.degree_zero_divisible_of_large_constants p AbsoluteGrothendieck.CurveSurfaceGroup.large_constant_extension_holds K F 1 _ hdeg
  set Df : B.HDiv K F := DivisorOfOrders (K := K) f with hDf
  have hdv : ∀ V : B.HPlace K F, (p : ℤ) ∣ (D : B.HDiv K F) V - Df V := by
    intro V
    have h := hdvd V
    rw [pow_one] at h
    rw [hDf, divisorOfOrders_apply, ← neg_sub]
    exact (dvd_neg).2 h
  let E : B.HDiv K F := Finsupp.mapRange (fun z : ℤ => z / (p : ℤ)) (Int.zero_ediv _)
    ((D : B.HDiv K F) - Df)
  have hE : p • E = (D : B.HDiv K F) - Df := by
    ext V
    simp only [E, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
    exact Int.mul_ediv_cancel' (hdv V)
  have hEdeg : B.degHom K F E = 0 := by
    have h1 : B.degHom K F (p • E) = 0 := by
      rw [hE, map_sub]
      change B.HDiv.deg (D : B.HDiv K F) - B.HDiv.deg Df = 0
      rw [hD0, hDf, divisorOfOrders_deg hf0, sub_zero]
    rw [map_nsmul, nsmul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hp.ne_zero)
  refine ⟨QuotientAddGroup.mk (⟨E, hEdeg⟩ : B.DegreeZeroDivisors K F), ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have h2 : ((-(p • (⟨E, hEdeg⟩ : B.DegreeZeroDivisors K F)) + D : B.DegreeZeroDivisors K F) : B.HDiv K F) = Df := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul]
    change -(p • E) + (D : B.HDiv K F) = Df
    rw [hE]; abel
  rw [h2]
  exact ⟨f, hf0, isDivOf_divisorOfOrders hf0⟩

end Prime

theorem divisible_of_divisible_prime {A : Type} [AddCommGroup A] (hp : ∀ p : ℕ, p.Prime → ∀ a : A, ∃ b, p • b = a) :
    ∀ n : ℕ, 1 ≤ n → ∀ a : A, ∃ b, n • b = a := by
  intro n
  refine Nat.recOnMul (motive := fun n => 1 ≤ n → ∀ a : A, ∃ b, n • b = a) ?_ ?_ ?_ ?_ n
  · intro h; omega
  · intro _ a; exact ⟨a, one_nsmul a⟩
  · intro p hp' _; exact hp p hp'
  · intro a b iha ihb h x
    have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr fun h0 => by simp [h0] at h
    have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun h0 => by simp [h0] at h
    obtain ⟨y, hy⟩ := iha ha x
    obtain ⟨z, hz⟩ := ihb hb y
    exact ⟨z, by rw [← smul_smul, hz, hy]⟩

theorem finiteDimensional_ratFunc_hyperelliptic {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra (RatFunc K) F]
    [IsScalarTower K (RatFunc K) F] {f : K[X]} (C : PadicSections.K.KCurve K F f)
    (hψ : ∀ q : K[X], algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) q) =
      Polynomial.aeval C.x q) : FiniteDimensional (RatFunc K) F := by
  have hy : IsIntegral (RatFunc K) C.y := by
    refine IsIntegral.of_pow two_pos ?_
    rw [C.eq, ← hψ f]
    exact isIntegral_algebraMap
  have hx : C.x = algebraMap (RatFunc K) F RatFunc.X := by
    rw [← RatFunc.algebraMap_X, hψ, Polynomial.aeval_X]
  let L : IntermediateField (RatFunc K) F := IntermediateField.adjoin (RatFunc K) ({C.y} : Set F)
  have hxL : C.x ∈ L := by rw [hx]; exact L.algebraMap_mem RatFunc.X
  have hyL : C.y ∈ L := IntermediateField.mem_adjoin_simple_self (RatFunc K) C.y
  have htop : L = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin K ({C.x, C.y} : Set F) ≤ L.restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with hw | hw
      · rw [hw]; exact (IntermediateField.mem_restrictScalars K).2 hxL
      · rw [Set.mem_singleton_iff.1 hw]; exact (IntermediateField.mem_restrictScalars K).2 hyL
    have hz : z ∈ IntermediateField.adjoin K ({C.x, C.y} : Set F) := by
      rw [C.gen]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars K).1 (hle hz)
  have hfd := IntermediateField.adjoin.finiteDimensional hy
  have htf : FiniteDimensional (RatFunc K) (⊤ : IntermediateField (RatFunc K) F) := htop ▸ hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem hyperellipticPicZeroDivisible_clean : PadicSections.K.HyperellipticPicZeroDivisible := by
  intro K F _ _ _ _ _ f g C _ _ _ n hn
  have hinj : Function.Injective (Polynomial.aeval C.x : K[X] →ₐ[K] F) :=
    transcendental_iff_injective.mp C.tr
  have hnz := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj
  obtain ⟨ψ, hψ0⟩ : ∃ ψ : RatFunc K →ₐ[K] F, ∀ q : K[X],
      ψ (algebraMap K[X] (RatFunc K) q) = Polynomial.aeval C.x q := by
    refine ⟨RatFunc.liftAlgHom (Polynomial.aeval C.x) hnz, fun q => ?_⟩
    have h1 := RatFunc.liftAlgHom_apply_div (Polynomial.aeval C.x) hnz q 1
    rwa [map_one, div_one, map_one, div_one] at h1
  letI : Algebra (RatFunc K) F := ψ.toRingHom.toAlgebra
  have hT : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := RatFunc K) (A := F)
      fun c => (ψ.commutes c).symm
  have hfd : FiniteDimensional (RatFunc K) F := finiteDimensional_ratFunc_hyperelliptic C hψ0
  exact divisible_of_divisible_prime (fun p hp a => exists_prime_smul_eq_pic0 p hp a) n hn

end K
end PadicSections

end
