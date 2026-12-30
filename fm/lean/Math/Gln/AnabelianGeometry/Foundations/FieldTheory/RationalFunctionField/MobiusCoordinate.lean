import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.MobiusCoordinateStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem transcendental_X_of_subset_kSet (p : ℕ) [Fact p.Prime] (F : Subfield (HE.Cl (RatFunc (ZMod p))))
    (hF : ∀ x ∈ F, x ∈ HE.kSet (K := RatFunc (ZMod p)) p) :
    Transcendental F (HE.ratFuncVariableInClosure (F := ZMod p)) := by
  have halg : ∀ y : HE.Cl (RatFunc (ZMod p)), y ∈ HE.kSet (K := RatFunc (ZMod p)) p →
      IsAlgebraic (ZMod p) y := by
    rintro y ⟨n, hn, hy⟩
    refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X, ?_, by simp [hy]⟩
    apply Polynomial.Monic.ne_zero
    apply Polynomial.monic_X_pow_sub
    refine Polynomial.degree_X_le.trans_lt ?_
    exact_mod_cast Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hprime : ∀ c : ZMod p, algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p))) c ∈ F := by
    intro c
    rw [← ZMod.natCast_zmod_val c, map_natCast]
    exact natCast_mem F _
  let E : IntermediateField (ZMod p) (HE.Cl (RatFunc (ZMod p))) := F.toIntermediateField hprime
  haveI : Algebra.IsAlgebraic (ZMod p) E :=
    ⟨fun x => (isAlgebraic_algebraMap_iff (algebraMap E (HE.Cl (RatFunc (ZMod p)))).injective).mp
      (halg x.1 (hF x.1 x.2))⟩
  have h0 : Transcendental (ZMod p) (HE.ratFuncVariableInClosure (F := ZMod p)) := by
    unfold HE.ratFuncVariableInClosure
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective]
    exact RatFunc.transcendental_X
  have h1 : Transcendental E (HE.ratFuncVariableInClosure (F := ZMod p)) :=
    (Algebra.IsAlgebraic.transcendental_iff (ZMod p) E).mp h0
  let i : F →+* E := ⟨⟨⟨fun x => ⟨x.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  letI : Algebra F E := i.toAlgebra
  haveI : IsScalarTower F E (HE.Cl (RatFunc (ZMod p))) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro h
  exact h1 (h.extendScalars (algebraMap F E).injective)

end G
end PadicSections

namespace PadicSections
namespace G
open IntermediateField

theorem transcendental_moebius_and_mem_adjoin {L : Type} [Field L] (F : Subfield L) (t : L) (ht : Transcendental F t)
    (a b c d : F) (h : a * d ≠ b * c) :
    (c : L) * t + d ≠ 0 ∧ (a : L) * d - b * c ≠ 0 ∧
    Transcendental F (((a : L) * t + b) / ((c : L) * t + d)) ∧
    t ∈ F⟮((a : L) * t + b) / ((c : L) * t + d)⟯ := by
  have hD : (c : L) * t + d ≠ 0 := by
    intro h0
    apply ht
    refine ⟨Polynomial.C c * Polynomial.X + Polynomial.C d, ?_, ?_⟩
    · intro hp
      have h1 := congrArg (fun q => Polynomial.coeff q 1) hp
      have h2 := congrArg (fun q => Polynomial.coeff q 0) hp
      simp at h1 h2
      apply h
      simp [h1, h2]
    · simp
      exact h0
  have hN : (a : L) * d - b * c ≠ 0 := by
    intro h0
    apply h
    apply Subtype.val_injective
    simpa [sub_eq_zero] using h0
  set z := ((a : L) * t + b) / ((c : L) * t + d) with hzdef
  have hzD : z * ((c : L) * t + d) = (a : L) * t + b := div_mul_cancel₀ _ hD
  have hA : (a : L) - c * z ≠ 0 := by
    have : (a : L) - c * z = ((a : L) * d - b * c) / ((c : L) * t + d) := by
      rw [eq_div_iff hD]; linear_combination (-(c : L)) * hzD
    rw [this]; exact div_ne_zero hN hD
  have ht' : t = ((d : L) * z - b) / ((a : L) - c * z) := by
    rw [eq_div_iff hA]; linear_combination -hzD
  have hmem : t ∈ F⟮z⟯ := by
    rw [ht']
    have hz : z ∈ F⟮z⟯ := mem_adjoin_simple_self F z
    have hs : ∀ s : F, (s : L) ∈ F⟮z⟯ := fun s => IntermediateField.algebraMap_mem F⟮z⟯ s
    exact div_mem (sub_mem (mul_mem (hs d) hz) (hs b)) (sub_mem (hs a) (mul_mem (hs c) hz))
  refine ⟨hD, hN, ?_, hmem⟩
  intro hz
  have : Algebra.IsAlgebraic F F⟮z⟯ := isAlgebraic_adjoin_simple hz.isIntegral
  exact ht ((isAlgebraic_algebraMap_iff (algebraMap F⟮z⟯ L).injective).mpr
    (Algebra.IsAlgebraic.isAlgebraic (⟨t, hmem⟩ : F⟮z⟯)))

end G
end PadicSections

namespace PadicSections
namespace G
open IntermediateField

theorem algebraMap_zmod_mem_subfield (p : ℕ) [Fact p.Prime] (F : Subfield (HE.Cl (RatFunc (ZMod p))))
    (c : ZMod p) : algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p))) c ∈ F := by
  rw [← ZMod.natCast_zmod_val c, map_natCast]
  exact natCast_mem F _

theorem moebiusCoordinate_field (p : ℕ) [Fact p.Prime] (F : Subfield (HE.Cl (RatFunc (ZMod p))))
    (a b c d : F) (z : HE.Cl (RatFunc (ZMod p)))
    (hz : z = ((a : HE.Cl (RatFunc (ZMod p))) * HE.ratFuncVariableInClosure (F := ZMod p) + b) /
      ((c : HE.Cl (RatFunc (ZMod p))) * HE.ratFuncVariableInClosure (F := ZMod p) + d))
    (ht : HE.ratFuncVariableInClosure (F := ZMod p) ∈ F⟮z⟯) :
    (F⟮z⟯).toSubfield =
      (adjoin (RatFunc (ZMod p)) (F : Set (HE.Cl (RatFunc (ZMod p))))).toSubfield := by
  apply le_antisymm
  · rw [adjoin_toSubfield, adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    rintro y (⟨x, rfl⟩ | hy)
    · exact Subfield.subset_closure (Or.inr x.2)
    · rw [Set.mem_singleton_iff] at hy
      rw [hy, hz]
      have hs : ∀ s : F, (s : HE.Cl (RatFunc (ZMod p))) ∈ Subfield.closure
          (Set.range (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))) ∪
            (F : Set (HE.Cl (RatFunc (ZMod p))))) :=
        fun s => Subfield.subset_closure (Or.inr s.2)
      have htm : HE.ratFuncVariableInClosure (F := ZMod p) ∈ Subfield.closure
          (Set.range (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))) ∪
            (F : Set (HE.Cl (RatFunc (ZMod p))))) :=
        Subfield.subset_closure (Or.inl ⟨RatFunc.X, rfl⟩)
      exact Subfield.div_mem _ (add_mem (mul_mem (hs a) htm) (hs b))
        (add_mem (mul_mem (hs c) htm) (hs d))
  · rw [adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    rintro y (⟨k, rfl⟩ | hy)
    · have hk : k ∈ IntermediateField.adjoin (ZMod p) {(RatFunc.X : RatFunc (ZMod p))} := by
        rw [RatFunc.adjoin_X]; trivial
      have h2 : algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) k ∈
          (IntermediateField.adjoin (ZMod p) {(RatFunc.X : RatFunc (ZMod p))}).map
            (IsScalarTower.toAlgHom (ZMod p) (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))) :=
        ⟨k, hk, rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
      have h3 : (IntermediateField.adjoin (ZMod p)
          {IsScalarTower.toAlgHom (ZMod p) (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))
            RatFunc.X}).toSubfield ≤ (F⟮z⟯).toSubfield := by
        rw [adjoin_toSubfield]
        apply Subfield.closure_le.mpr
        rintro w (⟨e, rfl⟩ | hw)
        · exact IntermediateField.algebraMap_mem F⟮z⟯ ⟨_, algebraMap_zmod_mem_subfield p F e⟩
        · rw [Set.mem_singleton_iff] at hw
          rw [hw]
          exact ht
      exact h3 h2
    · exact IntermediateField.algebraMap_mem F⟮z⟯ ⟨y, hy⟩

end G
end PadicSections

namespace PadicSections
namespace G
open IntermediateField

theorem moebius_coordinate_closure : PadicSections.G.MoebiusCoordinateClosure := by
  intro p _ F hF a b c d habcd
  have htr := transcendental_X_of_subset_kSet p F hF
  obtain ⟨hD, -, hz, ht⟩ := transcendental_moebius_and_mem_adjoin F _ htr a b c d habcd
  set z : HE.Cl (RatFunc (ZMod p)) := ((a : HE.Cl (RatFunc (ZMod p))) * HE.ratFuncVariableInClosure (F := ZMod p) + b) /
      ((c : HE.Cl (RatFunc (ZMod p))) * HE.ratFuncVariableInClosure (F := ZMod p) + d) with hzdef
  have hS := moebiusCoordinate_field p F a b c d z hzdef ht
  have hmem : ∀ y, y ∈ F⟮z⟯ ↔
      y ∈ adjoin (RatFunc (ZMod p)) (F : Set (HE.Cl (RatFunc (ZMod p)))) := fun y => by
    rw [← IntermediateField.mem_toSubfield, hS, IntermediateField.mem_toSubfield]
  have key : ∀ (L K : Type) [Field L] [Field K] [Algebra K L] (F : Subfield L)
      (M : IntermediateField K L) (z : L), Transcendental F z → (∀ y, y ∈ F⟮z⟯ ↔ y ∈ M) →
      ∃ e : RatFunc F ≃+* M, (∀ x : F, (e (algebraMap F (RatFunc F) x) : L) = x) ∧
        (e RatFunc.X : L) = z := by
    intro L K _ _ _ F M z hz hmem
    obtain ⟨g, hg⟩ : ∃ g : F⟮z⟯ ≃+* M, ∀ x, (g x : L) = x :=
      ⟨{ toFun := fun x => ⟨x.1, (hmem x.1).1 x.2⟩
         invFun := fun y => ⟨y.1, (hmem y.1).2 y.2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl
         map_mul' := fun _ _ => rfl
         map_add' := fun _ _ => rfl }, fun _ => rfl⟩
    obtain ⟨e0, he0⟩ : ∃ e0 : RatFunc F ≃ₐ[F] F⟮z⟯, (e0 RatFunc.X : L) = z :=
      ⟨_, RatFunc.algEquivOfTranscendental_X z hz⟩
    refine ⟨e0.toRingEquiv.trans g, fun x => (hg _).trans ?_, (hg _).trans he0⟩
    exact congrArg Subtype.val (e0.commutes x)
  obtain ⟨e, he1, he2⟩ := key _ _ F _ z hz hmem
  obtain ⟨φ, hφ, Φ, h1, h2, h3⟩ := galois_group_transport (RatFunc (ZMod p)) (RatFunc F) _ e
  refine ⟨φ, ?_, ?_, Φ, h1, h2, h3⟩
  · intro x
    rw [IsScalarTower.algebraMap_apply F (RatFunc F) (HE.Cl (RatFunc F)), hφ]
    exact he1 x
  · exact (hφ RatFunc.X).trans he2

end G
end PadicSections
