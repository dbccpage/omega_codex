import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.HeckeCharacters
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.InertiaFrobenius
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.ConjugacyOfPlaces
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusLimit.FinitelyManyZeros

noncomputable section

namespace PadicSections
namespace G
namespace CapGL1AConvA

theorem top_of_comap_top {F L : Type} [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (A : ValuationSubring L) (h : A.comap (algebraMap F L) = ⊤) : A = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hF : ∀ c : F, algebraMap F L c ∈ A := fun c => by
    have : c ∈ A.comap (algebraMap F L) := by rw [h]; exact ValuationSubring.mem_top _
    exact this
  have hx : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let _ : Algebra F A := ((algebraMap F L).codRestrict A.toSubring hF).toAlgebra
  have : IsScalarTower F A L := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  have hxA : IsIntegral A x := hx.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := L)).1 hxA
  rw [← hy]
  exact y.2

theorem frob_mul_inert {C : Type} [Field C] {F i : HE.GK C} {w : ValuationSubring (HE.Cl C)}
    (hF : HE.FrobAt F w) (hi : HE.InertAt i w) : HE.FrobAt (F * i) w := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hF.1, hi.1]
  · have hia : i a ∈ w := (hi.1 a).2 ha
    have h1 := hF.2 (i a) hia
    have h2 : w.valuation (F (i a - a)) < 1 := by
      have hc : w.comap (F.toRingEquiv.toRingHom) = w := by
        ext b; exact hF.1 b
      have := GaloisActionValuationRings.vlt_comap w F.toRingEquiv (i a - a)
      rw [hc] at this
      exact this.1 (hi.2 a ha)
    have he : (F * i) a - a ^ Nat.card (IsLocalRing.ResidueField (HE.below w)) =
        F (i a - a) + (F a - a ^ Nat.card (IsLocalRing.ResidueField (HE.below w))) := by
      rw [AlgEquiv.mul_apply, map_sub]; ring
    rw [he]
    exact lt_of_le_of_lt (w.valuation.map_add _ _) (max_lt h2 (hF.2 a ha))

theorem below_ne_top {C : Type} [Field C] (w : ValuationSubring (HE.Cl C)) (hw : w ≠ ⊤) :
    HE.below w ≠ ⊤ := fun h => hw (top_of_comap_top w h)

theorem const_mem {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (s : ValuationSubring K) (c : ka) : algebraMap ka K c ∈ s := by
  let _ : Fintype ka := Fintype.ofFinite ka
  set x := algebraMap ka K c
  have hx : x ^ Fintype.card ka = x := by
    simp only [x, ← map_pow, FiniteField.pow_card]
  by_cases h0 : x = 0
  · rw [h0]; exact s.zero_mem
  have hn : 1 ≤ Fintype.card ka - 1 := by
    have := Fintype.one_lt_card (α := ka); omega
  have hx1 : x ^ (Fintype.card ka - 1) = 1 := by
    have hc : Fintype.card ka = (Fintype.card ka - 1) + 1 := by omega
    rw [hc, pow_succ] at hx
    exact (mul_eq_right₀ h0).1 hx
  rcases s.mem_or_inv_mem x with h | h
  · exact h
  · have : x = (x⁻¹) ^ (Fintype.card ka - 1 - 1) := by
      have hc : Fintype.card ka - 1 = (Fintype.card ka - 1 - 1) + 1 := by omega
      rw [inv_pow]
      have : x ^ (Fintype.card ka - 1 - 1) * x = 1 := by rw [← pow_succ, ← hc, hx1]
      field_simp
      linear_combination this
    rw [this]; exact s.pow_mem h _

theorem exists_frob {p : ℕ} (hp : p.Prime) {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K] (hK : B.IsFunField ka K) (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) :
    ∃ F : HE.GK K, HE.FrobAt F w := by
  let x : B.HPlace ka K := ⟨HE.below w, fun c => const_mem _ c, below_ne_top w hw⟩
  obtain ⟨w0, hb0, hF0⟩ := FunctionFieldLFunctionRoots.isFrobeniusOverPlace_chosenFrobenius (ka := ka) hp hK x
  obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj w0 w hb0
  exact ⟨g * FunctionFieldLFunctionRoots.frX x * g⁻¹, hg ▸ PuncturedLineFrobeniusOrbits.frobAt_conj₂ g hF0⟩

theorem qw_eq_pow_mul_deg {p n : ℕ} {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (hc : Nat.card ka = p ^ n) (x : B.HPlace ka K)
    (w : ValuationSubring (HE.Cl K)) (hb : HE.below w = x.1) :
    FunctionFieldLFunctionRoots.qw w = p ^ (n * x.deg) := by
  rw [PuncturedLineFrobeniusOrbits.residueFieldCardOverPlace_holds ka K hK x w hb, hc, pow_mul]

theorem deg_pos {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (x : B.HPlace ka K)
    (w : ValuationSubring (HE.Cl K)) (hb : HE.below w = x.1) : 1 ≤ x.deg := by
  by_contra h0
  have h0' : x.deg = 0 := by omega
  have hq := PuncturedLineFrobeniusOrbits.residueFieldCardOverPlace_holds ka K hK x w hb
  rw [h0', pow_zero] at hq
  unfold FunctionFieldLFunctionRoots.qw at hq
  have := (Nat.card_eq_one_iff_unique.1 hq).1
  exact zero_ne_one (α := IsLocalRing.ResidueField (HE.below w)) (Subsingleton.elim _ _)

theorem fin_over {ka K K' : Type} [Field ka] [Finite ka] [Field K] [Field K'] [Algebra ka K']
    [Algebra K K'] [Algebra.IsAlgebraic K K'] (hK' : B.IsFunField ka K')
    (S : Set (ValuationSubring K)) (hS : S.Finite) :
    {v : B.HPlace ka K' | v.1.comap (algebraMap K K') ∈ S}.Finite := by
  have key : ∀ P ∈ S, {v : B.HPlace ka K' | v.1.comap (algebraMap K K') = P}.Finite := by
    intro P _
    by_cases hP : P = ⊤
    · convert Set.finite_empty
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hv
      exact v.2.2 (top_of_comap_top v.1 (hv.trans hP))
    · obtain ⟨t, ht⟩ : ∃ t, t ∉ P := by
        by_contra h
        push Not at h
        exact hP (eq_top_iff.2 fun x _ => h x)
      refine (ClosureZerosFinite.pole_fin hK' (algebraMap K K' t)).subset ?_
      intro v hv hmem
      apply ht
      have hv' : v.1.comap (algebraMap K K') = P := hv
      rw [← hv']
      exact hmem
  have : {v : B.HPlace ka K' | v.1.comap (algebraMap K K') ∈ S} =
      ⋃ P ∈ S, {v : B.HPlace ka K' | v.1.comap (algebraMap K K') = P} := by
    ext v; simp
  rw [this]
  exact hS.biUnion key

end CapGL1AConvA
end G
end PadicSections
