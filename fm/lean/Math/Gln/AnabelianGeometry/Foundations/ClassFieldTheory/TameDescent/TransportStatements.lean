import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportReduction
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def ExistsDegreeCharacter : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (f : ℕ), 0 < f → ∀ ze : (PadicAlgCl l)ˣ, orderOf ze = f →
    ∃ et0 : HE.GK K →* (PadicAlgCl l)ˣ,
      (∀ g, et0 g = 1 ↔ ∀ c : HE.Cl K, c ^ (Nat.card ka ^ f) = c → g c = c) ∧
      IsOpen ((et0.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
      (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → et0 i = 1) ∧
      ∀ x : B.HPlace ka K, ∀ g, IsFrobeniusOverPlace x g → et0 g = ze ^ x.deg

def GaloisCharacterTransportFinite : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (K1 : IntermediateField K (HE.Cl K)), FiniteDimensional K K1 →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
  ∀ pi1 : B.HPlace ka1 K1 → K1ˣ, (∀ V, B.IsUnif V (pi1 V : K1)) →
  ∀ (M : Finset (B.HPlace ka K)) (M1 : Finset (B.HPlace ka1 K1)),
    (∀ w ∈ M1, ∃ v ∈ M, PlaceLiesOver₄ w v) →
  ∀ (ch1 : Ide ka1 K1 →* (PadicAlgCl l)ˣ) (et1 : HE.GK K1 →* (PadicAlgCl l)ˣ),
    GalOf pi1 M1 ch1 et1 →
    ∃ et1' : K1.fixingSubgroup →* (PadicAlgCl l)ˣ,
      IsOpen ((et1'.ker : Subgroup K1.fixingSubgroup) : Set K1.fixingSubgroup) ∧
      (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ M, HE.below w ≠ x.1) →
        ∀ i : K1.fixingSubgroup, HE.InertAt (i : HE.GK K) w → et1' i = 1) ∧
      (∀ h, ∃ g, et1' h = et1 g) ∧
      ∀ x : B.HPlace ka K, x ∉ M → ∀ F, IsFrobeniusOverPlace x F → ∀ (r : ℕ) (hr : F ^ r ∈ K1.fixingSubgroup),
        ∃ w1 : B.HPlace ka1 K1, PlaceLiesOver₄ w1 x ∧ ∃ k : ℕ,
          Nat.card ka1 ^ (w1.deg * k) = Nat.card ka ^ (x.deg * r) ∧
          et1' ⟨F ^ r, hr⟩ = ch1 (piE pi1 (Finsupp.single w1 1)) ^ k

theorem place_deg_pos_of_isFunField {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {p : ℕ}
    (hp : p.Prime) [CharP ka p] (hK : B.IsFunField ka K) (x : B.HPlace ka K) : 0 < x.deg := by
  obtain ⟨w, hw, -⟩ := isFrobeniusOverPlace_chosenFrobenius hp hK x
  have hwt : w ≠ ⊤ := by
    rintro rfl
    apply x.2.2
    rw [← hw]
    ext a
    simp [HE.below]
  have hfin := finite_residueField_below hK w hwt
  rw [hw] at hfin
  let _ := PlaceResidueAlgebra x
  rw [finrank_place_residueField_eq_deg x]
  have : Module.Finite ka (IsLocalRing.ResidueField x.1) := Module.Finite.of_finite
  exact Module.finrank_pos

theorem exists_padicAlgCl_unit_orderOf_eq (l : ℕ) [Fact l.Prime] (f : ℕ) (hf : 0 < f) :
    ∃ ze : (PadicAlgCl l)ˣ, orderOf ze = f := by
  have : NeZero (f : PadicAlgCl l) := ⟨by exact_mod_cast hf.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic f (PadicAlgCl l))
    (Polynomial.degree_cyclotomic_pos f (PadicAlgCl l) hf).ne'
  have hpr : IsPrimitiveRoot z f := (Polynomial.isRoot_cyclotomic_iff).1 hz
  refine ⟨(hpr.isUnit hf.ne').unit, ?_⟩
  rw [← orderOf_units, IsUnit.unit_spec]
  exact hpr.eq_orderOf.symm

theorem descentTransportFixingGroup_of_degreeCharacter (hC : ExistsDegreeCharacter) (hA : GaloisCharacterTransportFinite) : DescentTransportFixingGroup := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi M n hn hpn ch hch f K1 hCE hfd ka1 _ _ _ _ hK1 hcard
    pi1 hpi1 M1 hM1 ch1 hrel et1 het1 hG1
  have := hfd
  obtain ⟨ze, hze⟩ := exists_padicAlgCl_unit_orderOf_eq l f hCE.1
  obtain ⟨et0, hker0, -, hin0, -⟩ := hC l p hp ka K hK f hCE.1 ze hze
  refine ⟨et0, Subgroup.ext fun g => by rw [MonoidHom.mem_ker, hker0 g, hCE.2 g],
    IntermediateField.fixingSubgroup_isOpen K1, hin0, ?_⟩
  obtain ⟨et1', ho, hu, hval, hrelA⟩ := hA l p hp hlp ka K hK K1 hfd ka1 hK1 pi1 hpi1 M M1
    (fun w hw => (hM1 w).1 hw) ch1 et1 hG1
  refine ⟨et1', ho, hu, fun h => ?_, fun x hx F hF r hr => ?_⟩
  · obtain ⟨g, hg⟩ := hval h
    rw [hg]
    exact het1.2.2 g
  · obtain ⟨w1, hw1x, k, hck, hv⟩ := hrelA x hx F hF r hr
    have hw1 : w1 ∉ M1 := by
      intro hm
      obtain ⟨v, hvM, hov⟩ := (hM1 w1).1 hm
      have hvx : v = x := Subtype.ext (hov.symm.trans hw1x)
      exact hx (hvx ▸ hvM)
    obtain ⟨r0, hr0c, hr0⟩ := hrel w1 hw1 x hw1x
    have hr0' : ch1 (piE pi1 (Finsupp.single w1 1)) = ch (piE pi (Finsupp.single x 1)) ^ r0 := hr0
    have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
    have hdeg : 0 < x.deg := place_deg_pos_of_isFunField hp hK x
    have e1 : Nat.card ka ^ (x.deg * r) = Nat.card ka ^ (x.deg * (r0 * k)) := by
      rw [← hck, pow_mul, hr0c, ← pow_mul, mul_assoc]
    have e2 := Nat.pow_right_injective hq e1
    have e3 : r = r0 * k := Nat.eq_of_mul_eq_mul_left hdeg e2
    rw [hv, hr0', ← pow_mul, e3]

theorem tameExistenceDescent_of3 (hG : TameCharacterPullbackConstExt) (hC : ExistsDegreeCharacter) (hA : GaloisCharacterTransportFinite) (hD : GaloisCharacterDescentSubgroup) :
    TameExistenceDescent :=
  tameExistenceDescent_of2 hG (descentTransportFixingGroup_of_degreeCharacter hC hA) hD

end FunctionFieldLFunctionRoots
end G
end PadicSections
