import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumFunctionField.FrobeniusFixedFinite
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumFunctionField.ClosureFinite
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumFunctionField.FiniteGeneration

noncomputable section

namespace PadicSections
namespace G
namespace GaloisClosureConstants

open HE KummerReductionSourceData Polynomial FrobeniusFixedAlgebraic GaloisClosureFinite FiniteGenerationAscent

theorem pow_pow_mul_eq_self_field {L : Type*} [Field L] (p : ℕ) (a : L) (e m : ℕ)
    (h : a ^ (p ^ e) = a) : a ^ (p ^ (e * m)) = a := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem exists_isFunField_galoisClosureOverAdjoin (p : ℕ) {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) (hb : separatingFunFieldHyp p K2 k y) :
    ∃ k0 : Subfield (galoisClosureOverAdjoin K2 k y), Finite k0 ∧
      B.IsFunField k0 (galoisClosureOverAdjoin K2 k y) := by
  classical
  obtain ⟨hp, hk, hch, hfun, hfd, hy, hsep⟩ := hb
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := hk
  haveI := hfd
  haveI := hsep
  have hle := le_galoisClosureOverAdjoin K2 k y
  haveI : FiniteDimensional K' (galoisClosureOverAdjoin K2 k y) := finiteDimensional_galoisClosureOverAdjoin K2 k y hfun.1 hsep
  letI : Algebra K2 (galoisClosureOverAdjoin K2 k y) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  letI : Algebra k (galoisClosureOverAdjoin K2 k y) :=
    ((algebraMap K2 (galoisClosureOverAdjoin K2 k y)).comp (algebraMap k K2)).toAlgebra
  haveI : IsScalarTower k K2 (galoisClosureOverAdjoin K2 k y) := .of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower K' K2 (galoisClosureOverAdjoin K2 k y) := .of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional K2 (galoisClosureOverAdjoin K2 k y) :=
    Module.Finite.right K' K2 (galoisClosureOverAdjoin K2 k y)
  haveI : CharP K2 p := (RingHom.charP_iff_charP (algebraMap k K2) p).mp hch
  haveI : CharP (galoisClosureOverAdjoin K2 k y) p :=
    (RingHom.charP_iff_charP (algebraMap K2 (galoisClosureOverAdjoin K2 k y)) p).mp inferInstance
  set C : Set (galoisClosureOverAdjoin K2 k y) := {a : (galoisClosureOverAdjoin K2 k y) | ∃ e : ℕ, 1 ≤ e ∧ a ^ (p ^ e) = a} with hCdef
  have hC : C.Finite := finite_frobenius_pow_fixed_elements (k := k) (M := K2) p hfun.2.2
  let ef : (galoisClosureOverAdjoin K2 k y) → ℕ := fun a =>
    if h : ∃ e : ℕ, 1 ≤ e ∧ a ^ (p ^ e) = a then Classical.choose h else 1
  have hef : ∀ a ∈ C, 1 ≤ ef a ∧ a ^ (p ^ ef a) = a := by
    intro a ha
    have h1 : ef a = Classical.choose ha := dif_pos ha
    rw [h1]
    exact Classical.choose_spec ha
  set N := ∏ a ∈ hC.toFinset, ef a with hN
  have hN1 : 1 ≤ N := by
    apply Nat.one_le_iff_ne_zero.mpr
    rw [hN, Finset.prod_ne_zero_iff]
    intro a ha
    have := (hef a (hC.mem_toFinset.mp ha)).1
    omega
  have hCN : ∀ a ∈ C, a ^ (p ^ N) = a := by
    intro a ha
    obtain ⟨m, hm⟩ : ef a ∣ N := Finset.dvd_prod_of_mem ef (hC.mem_toFinset.mpr ha)
    rw [hm]
    exact pow_pow_mul_eq_self_field p a _ m (hef a ha).2
  set k0 := RingHom.eqLocusField (iterateFrobenius (galoisClosureOverAdjoin K2 k y) p N) (RingHom.id (galoisClosureOverAdjoin K2 k y)) with hk0
  have hk0C : ∀ a : (galoisClosureOverAdjoin K2 k y), a ∈ k0 ↔ a ∈ C :=
    fun a => ⟨fun h => ⟨N, hN1, h⟩, fun h => hCN a h⟩
  haveI : Finite k0 := (hC.subset fun a ha => (hk0C a).mp ha).to_subtype
  have hkk0 : ∀ t : k, algebraMap k (galoisClosureOverAdjoin K2 k y) t ∈ k0 := by
    intro t
    rw [hk0C]
    haveI : Fintype k := Fintype.ofFinite k
    obtain ⟨n, -, hn⟩ := FiniteField.card k p
    refine ⟨n, n.2, ?_⟩
    rw [← map_pow, ← hn, FiniteField.pow_card]
  refine ⟨k0, inferInstance, ?_, ?_, ?_⟩
  · apply fg_top_of_larger_constants (k := k) (fun t => ⟨⟨_, hkk0 t⟩, rfl⟩)
    exact fg_top_of_finite_extension (M := K2) hfun.1
  · refine ⟨algebraMap K2 (galoisClosureOverAdjoin K2 k y) y, ?_, ?_⟩
    · intro halg
      obtain ⟨e, he, hye⟩ := exists_frobenius_pow_fixed_of_isAlgebraic (k := k0) p halg
      have h2 : y ^ (p ^ e) = y := (algebraMap K2 (galoisClosureOverAdjoin K2 k y)).injective (by rw [map_pow]; exact hye)
      exact hy (isAlgebraic_of_frobenius_pow_fixed k p he h2)
    · haveI : Algebra.IsAlgebraic K2 (galoisClosureOverAdjoin K2 k y) := Algebra.IsAlgebraic.of_finite K2 (galoisClosureOverAdjoin K2 k y)
      exact isAlgebraic_adjoin_algebraMap_simple (F := IntermediateField.adjoin k {y}) y (fun c => c.2)
        (fun t => ⟨⟨_, hkk0 t⟩, rfl⟩)
  · intro a ha
    obtain ⟨e, he, hae⟩ := exists_frobenius_pow_fixed_of_isAlgebraic (k := k0) p ha
    exact ⟨⟨a, (hk0C a).mpr ⟨e, he, hae⟩⟩, rfl⟩

end GaloisClosureConstants
end G
end PadicSections
