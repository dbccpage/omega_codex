import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.FourPuncturedLineExample
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.FourPuncturedCurve

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums RationalSubfieldSection SecGcInstI0.P HR.RatFuncPlaceTransport

def KummerRootsInTower : Prop := ∀ (K : Type) [Field K] (l : ℕ) [Fact l.Prime] (S : Fin 4 → HPlace (HE.Cl K) (Lr K))
    (y : HE.Cl K) (N : ℕ), (∀ i, OverPt (a4 y i) (S i)) → IsHyperbolicCurveData (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) 0 S →
    y ≠ 0 → y ≠ 1 → (N : HE.Cl K) ≠ 0 → (∃ b : ℕ, N = l ^ b) →
    ∃ α β : R1T l S, α ^ N = R1z l ∧
      β ^ N = algebraMap (Lr K) (R1T l S) ((RatFunc.X - 1) / (RatFunc.X - RatFunc.C y)) ∧
      ∀ ζ ξ : HE.Cl K, ζ ^ N = 1 → ξ ^ N = 1 →
        ∃ d : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range S), d α = R1c l ζ * α ∧ d β = R1c l ξ * β

def LiftsLocallyAgreeWithTowerGroup : Prop := ∀ (K : Type) [Field K] (l : ℕ) [Fact l.Prime] (S : Fin 4 → HPlace (HE.Cl K) (Lr K)),
    IsHyperbolicCurveData (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) 0 S → ∀ (H : Subgroup (HE.GK K)) (s : H → (R1T l S ≃+* R1T l S)),
    (∀ (g : H) (x : Lr K), s g (algebraMap (Lr K) (R1T l S) x) = algebraMap (Lr K) (R1T l S) (coefficientGaloisAction g.1 x)) →
    ∀ T : Finset (R1T l S), ∃ U : Set H, IsOpen U ∧ (1 : H) ∈ U ∧ ∀ g ∈ U,
      ∃ d : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range S), ∀ t ∈ T, s g t = d t


theorem exists_lift_coefficientGaloisAction {K : Type} [Field K] (l : ℕ) [Fact l.Prime] (S : Fin 4 → HPlace (HE.Cl K) (Lr K))
    (hC : IsHyperbolicCurveData (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) 0 S) (g : HE.GK K)
    (hS : ∀ i, (S i).1.comap (coefficientGaloisAction g).symm.toRingHom = (S i).1) :
    ∃ gh : R1T l S ≃+* R1T l S, ∀ y : Lr K,
      gh (algebraMap (Lr K) (R1T l S) y) = algebraMap (Lr K) (R1T l S) (coefficientGaloisAction g y) := by
  have : IsAlgClosure (Lr K) (RationalFunctionFieldClosure K) := ⟨hC.2.2.2.2.1, hC.2.2.2.2.2⟩
  let s : Lr K ≃+* Lr K := coefficientGaloisAction g
  let τ : RationalFunctionFieldClosure K ≃+* RationalFunctionFieldClosure K := IsAlgClosure.equivOfEquiv (RationalFunctionFieldClosure K) (RationalFunctionFieldClosure K) s
  have hτ : ∀ x, τ (algebraMap (Lr K) (RationalFunctionFieldClosure K) x) = algebraMap (Lr K) (RationalFunctionFieldClosure K) (s x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap (RationalFunctionFieldClosure K) (RationalFunctionFieldClosure K) s x
  have hτ' : ∀ x, τ.symm (algebraMap (Lr K) (RationalFunctionFieldClosure K) x) = algebraMap (Lr K) (RationalFunctionFieldClosure K) (s.symm x) := fun x =>
    IsAlgClosure.equivOfEquiv_symm_algebraMap (RationalFunctionFieldClosure K) (RationalFunctionFieldClosure K) s x
  have hk : ∀ c : HE.Cl K, s (algebraMap (HE.Cl K) (Lr K) c) = algebraMap (HE.Cl K) (Lr K) (g c) :=
    fun c => tT_C _ c
  have hk' : ∀ c : HE.Cl K, s.symm (algebraMap (HE.Cl K) (Lr K) c) =
      algebraMap (HE.Cl K) (Lr K) (g.symm c) := by
    intro c
    rw [RingEquiv.symm_apply_eq, hk, AlgEquiv.apply_symm_apply]
  have hS' : ∀ i, (S i).1.comap s.toRingHom = (S i).1 := by
    intro i
    ext x
    rw [ValuationSubring.mem_comap]
    conv_lhs => rw [← hS i]
    rw [ValuationSubring.mem_comap]
    show s.symm (s x) ∈ (S i).1 ↔ x ∈ (S i).1
    rw [RingEquiv.symm_apply_apply]
  have m1 := HR.map_mem_tower_of_lies_over l (Set.range S) τ s hτ (fun c => ⟨_, hk c⟩)
    (by rintro V ⟨i, rfl⟩; exact ⟨S i, ⟨i, rfl⟩, (hS i).symm⟩)
  have m2 := HR.map_mem_tower_of_lies_over l (Set.range S) τ.symm s.symm hτ' (fun c => ⟨_, hk' c⟩)
    (by rintro V ⟨i, rfl⟩; exact ⟨S i, ⟨i, rfl⟩, by rw [RingEquiv.symm_symm]; exact (hS' i).symm⟩)
  refine ⟨{ toFun := fun x => ⟨τ x, m1 x x.2⟩
            invFun := fun y => ⟨τ.symm y, m2 y y.2⟩
            left_inv := fun x => by ext; simp
            right_inv := fun y => by ext; simp
            map_mul' := fun x y => by ext; simp
            map_add' := fun x y => by ext; simp }, fun y => ?_⟩
  apply Subtype.ext
  change τ (algebraMap (Lr K) (RationalFunctionFieldClosure K) y) = algebraMap (Lr K) (RationalFunctionFieldClosure K) (coefficientGaloisAction g y)
  exact hτ y


theorem exists_constant_rootOfUnity_eq {K : Type} [Field K] (l : ℕ) [Fact l.Prime] {S : Fin 4 → HPlace (HE.Cl K) (Lr K)}
    (N : ℕ) (hN : (N : HE.Cl K) ≠ 0) (t : R1T l S) (ht : t ^ N = 1) :
    ∃ ζ : HE.Cl K, ζ ^ N = 1 ∧ t = R1c l ζ := by
  have : NeZero (N : HE.Cl K) := ⟨hN⟩
  have : NeZero N := .of_neZero_natCast (HE.Cl K)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl K) N
  let f : HE.Cl K →+* R1T l S := (algebraMap (Lr K) (R1T l S)).comp RatFunc.C
  have hf : Function.Injective f := f.injective
  have h2 := hζ.map_of_injective hf
  obtain ⟨i, -, hi⟩ := h2.eq_pow_of_pow_eq_one ht
  refine ⟨ζ ^ i, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · rw [← hi, ← map_pow]
    rfl
end AffineCurveCorrespondences
end G
end PadicSections
