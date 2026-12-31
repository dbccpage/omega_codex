import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKernel.PerfectClosureRestriction

noncomputable section

namespace PadicSections
namespace G
namespace TowerKernelAdmissible

open B HR AffineCurveCorrespondences ConstantCompositumTower TowerPreservesConstants IntermediateField

def FixedSeparableMemTower : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite →
  ∀ U : Subgroup (HE.GK K), IsAdmissibleSubgroup p l X U → ∀ x : HE.Cl K, (∀ u ∈ U, u x = x) →
    IsSeparable (CompositumWithConstants₂ p X.F) x → x ∈ ProLTowerField p l X

theorem towerFixerMemAdmissible_of_fixedSeparableMemTower (hB1 : FixedSeparableMemTower) : TowerFixerMemAdmissible := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX hS U hU g hgX hg
  have hp : p.Prime := Fact.out
  haveI : CharP (HE.Cl K) p := CompositumOrbitFinite.charCl (p := p)
  haveI : CharP (CompositumWithConstants₂ p X.F) p := (RingHom.charP_iff_charP (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)) p).2 inferInstance
  haveI : ExpChar (CompositumWithConstants₂ p X.F) p := ExpChar.prime hp
  haveI : Algebra.IsAlgebraic (CompositumWithConstants₂ p X.F) (HE.Cl K) := CompositumPlaceCompat.alg p X.F
  let P : IntermediateField K (HE.Cl K) := perfectClosure K (HE.Cl K)
  haveI : Algebra.IsAlgebraic P (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) P
  haveI : Algebra.IsSeparable P (HE.Cl K) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Normal P (HE.Cl K) := normal_iff.2 fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  haveI : IsGalois P (HE.Cl K) := ⟨⟩
  let f := RestrictFromPerfectClosure K
  let lift : HE.GK K → (HE.Cl K ≃ₐ[P] HE.Cl K) := fun τ =>
    { τ with commutes' := fun r => galois_fixes_perfectClosure K τ _ r.2 }
  have hlift : ∀ τ, f (lift τ) = τ := fun τ => AlgEquiv.ext fun _ => rfl
  have hcont : Continuous f := continuous_restrictFromPerfectClosure K
  have hUc : IsClosed (U : Set (HE.GK K)) := Subgroup.isClosed_of_isOpen U hU.1
  let U' : Subgroup (HE.Cl K ≃ₐ[P] HE.Cl K) := U.comap f
  have hU'c : IsClosed (U' : Set (HE.Cl K ≃ₐ[P] HE.Cl K)) := hUc.preimage hcont
  have key := InfiniteGalois.fixingSubgroup_fixedField (k := P) (K := HE.Cl K) ⟨U', hU'c⟩
  have hg' : lift g ∈ U' := by
    have e : (U' : Subgroup (HE.Cl K ≃ₐ[P] HE.Cl K)) = (fixedField U').fixingSubgroup := key.symm
    rw [e, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hxU : ∀ u ∈ U, u x = x := by
      intro u hu
      have hu' : lift u ∈ U' := by show f (lift u) ∈ U; rw [hlift]; exact hu
      exact (IntermediateField.mem_fixedField_iff _ _).1 hx (lift u) hu'
    obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem (separableClosure (CompositumWithConstants₂ p X.F) (HE.Cl K)) p x
    obtain ⟨y, hy⟩ := hn
    have hsep : IsSeparable (CompositumWithConstants₂ p X.F) (x ^ p ^ n) := by
      rw [← hy]; exact (mem_separableClosure_iff).1 y.2
    have hfix : ∀ u ∈ U, u (x ^ p ^ n) = x ^ p ^ n := fun u hu => by rw [map_pow, hxU u hu]
    have hT := hB1 p l hpl ka K hK X hX hS U hU (x ^ p ^ n) hfix hsep
    have h1 := hg _ hT
    show g x = x
    rw [map_pow] at h1
    have h2 : (g x - x) ^ p ^ n = 0 := by rw [sub_pow_char_pow, h1, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.1 h2)
  have := hg'
  show g ∈ U
  rw [← hlift g]
  exact this

theorem pKer_of_B1 (hB1 : FixedSeparableMemTower) : TowerRestrictionKernel₃ := pKer_of_B (towerFixerMemAdmissible_of_fixedSeparableMemTower hB1)

end TowerKernelAdmissible
end G
end PadicSections
