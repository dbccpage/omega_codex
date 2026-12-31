import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaCharacteristic.EvenDifferential
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch

noncomputable section
open Classical

namespace PadicSections.G
open B K

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def PerfectSqrtCharTwo [CharP k 2] [PerfectRing k 2] : k ≃+* k := (frobeniusEquiv k 2).symm

theorem perfectSqrtCharTwo_sq [CharP k 2] [PerfectRing k 2] (c : k) : PerfectSqrtCharTwo (c ^ 2) = c := by
  have h : c ^ 2 = frobeniusEquiv k 2 c := by rw [frobeniusEquiv_apply, frobenius_def]
  rw [h]; exact (frobeniusEquiv k 2).symm_apply_apply c

theorem repartitionSquare_add [CharP k 2] (hb : FunctionFieldBasicFacts k F) (a b : RepartitionSpace k F) :
    RepartitionSquare hb (a + b) = RepartitionSquare hb a + RepartitionSquare hb b := by
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap k F).injective 2
  apply Subtype.ext; funext U
  show ((a : HPlace k F → F) U + (b : HPlace k F → F) U) ^ 2 =
    (a : HPlace k F → F) U ^ 2 + (b : HPlace k F → F) U ^ 2
  exact CharTwo.add_sq _ _

theorem repartitionSquare_smul (hb : FunctionFieldBasicFacts k F) (c : k) (a : RepartitionSpace k F) :
    RepartitionSquare hb (c • a) = (c ^ 2) • RepartitionSquare hb a := by
  apply Subtype.ext; funext U
  show (c • (a : HPlace k F → F) U) ^ 2 = c ^ 2 • ((a : HPlace k F → F) U ^ 2)
  exact smul_pow c _ 2

def CartierDualFunctional [CharP k 2] [PerfectRing k 2] (hb : FunctionFieldBasicFacts k F) (ω : Module.Dual k (RepartitionSpace k F)) :
    Module.Dual k (RepartitionSpace k F) where
  toFun a := PerfectSqrtCharTwo (ω (RepartitionSquare hb a))
  map_add' a b := by rw [repartitionSquare_add, map_add, map_add]
  map_smul' c a := by
    rw [repartitionSquare_smul, map_smul, smul_eq_mul, map_mul, perfectSqrtCharTwo_sq]
    simp only [RingHom.id_apply, smul_eq_mul]

theorem cartierDualFunctional_apply [CharP k 2] [PerfectRing k 2] (hb : FunctionFieldBasicFacts k F)
    (ω : Module.Dual k (RepartitionSpace k F)) (a : RepartitionSpace k F) :
    CartierDualFunctional hb ω a = PerfectSqrtCharTwo (ω (RepartitionSquare hb a)) := rfl

theorem cartierDualFunctional_add [CharP k 2] [PerfectRing k 2] (hb : FunctionFieldBasicFacts k F)
    (ω ω' : Module.Dual k (RepartitionSpace k F)) :
    CartierDualFunctional hb (ω + ω') = CartierDualFunctional hb ω + CartierDualFunctional hb ω' := by
  ext a; simp only [LinearMap.add_apply, cartierDualFunctional_apply, map_add]

theorem cartierDualFunctional_smul [CharP k 2] [PerfectRing k 2] (hb : FunctionFieldBasicFacts k F) (c : k)
    (ω : Module.Dual k (RepartitionSpace k F)) :
    CartierDualFunctional hb ((c ^ 2) • ω) = c • CartierDualFunctional hb ω := by
  ext a
  simp only [LinearMap.smul_apply, cartierDualFunctional_apply, smul_eq_mul, map_mul, perfectSqrtCharTwo_sq]

theorem finrank_le_of_semilinear_ker_eq_zero {V U : Type} [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    [FiniteDimensional k V] (φ : V →+ U) (hs : ∀ (c : k) v, φ (c ^ 2 • v) = c • φ v)
    (hi : ∀ v, φ v = 0 → v = 0) [FiniteDimensional k U] :
    Module.finrank k V ≤ Module.finrank k U := by
  let b := Module.finBasis k V
  have hli : LinearIndependent k (fun i => φ (b i)) := by
    rw [linearIndependent_iff']
    intro s c hc i hi'
    have h1 : φ (∑ j ∈ s, c j ^ 2 • b j) = 0 := by
      rw [map_sum]; simp only [hs]; exact hc
    have h3 := (linearIndependent_iff'.1 b.linearIndependent) s (fun j => c j ^ 2) (hi _ h1) i hi'
    exact (pow_eq_zero_iff two_ne_zero).1 h3
  have := hli.fintype_card_le_finrank
  simpa using this

end PadicSections.G
