import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.PlaceExists
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.ReductionHomomorphism

noncomputable section

namespace PadicSections
namespace G

open B

theorem cuspReduction_of_cuspLabelled (hLab : CuspGroupsReductionLabelling) : ReducedSurjectionCuspGroups := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hS
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro Sb hCb hin ρ hρc hρs hcomp
  have hkc : IsAlgClosed (IsLocalRing.ResidueField O) := GrdNineADropBasic_res_algClosed O
  have hlk : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h
    have hp0 : (p : IsLocalRing.ResidueField O) = 0 := by
      have h1 : (p : k₁) = 0 := CharP.cast_eq_zero k₁ p
      have h2 : (p : O) = 0 := by
        apply Subtype.ext
        simpa using h1
      rw [← map_natCast (IsLocalRing.residue O), h2, map_zero]
    have hcop : Nat.Coprime p l := (Nat.coprime_primes hp hl).mpr hpl
    have key := Nat.gcd_eq_gcd_ab p l
    rw [hcop.gcd_eq_one] at key
    have key2 := congrArg (Int.cast : ℤ → IsLocalRing.ResidueField O) key
    push_cast at key2
    rw [hp0, h] at key2
    simp at key2
  have hbase : twBase (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) l :=
    ⟨hkc, hCb.1, hCb.2.2.2.2.1, hCb.2.2.2.2.2, hl, hlk⟩
  have hL := hLab hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS Sb hCb hin ρ hρc hρs hcomp
  choose f hf using hL
  have hrange : ∀ (i : Fin n) (Wp : towerPlace k₁ L A l (Set.range S)), twOverSet k₁ L {S i} _ Wp.1 →
      twOverSet k₁ L (Set.range S) _ Wp.1 := by
    rintro i Wp ⟨V, hV, e⟩
    rw [Set.mem_singleton_iff] at hV
    exact ⟨V, ⟨i, hV.symm⟩, e⟩
  have hinj : Function.Injective f := by
    intro i i' hii'
    by_contra hne
    obtain ⟨Wp, hWp⟩ := towerPlaceOverExists_holds k₁ L A l (Set.range S) (S i)
    obtain ⟨Wp', hWp'⟩ := towerPlaceOverExists_holds k₁ L A l (Set.range S) (S i')
    have oWp : twOverSet k₁ L {S i} _ Wp.1 := ⟨S i, rfl, hWp⟩
    have oWp' : twOverSet k₁ L {S i'} _ Wp'.1 := ⟨S i', rfl, hWp'⟩
    obtain ⟨Wq, ⟨V, hV, eV⟩, hmq⟩ := hf i Wp oWp
    obtain ⟨Wq', ⟨V', hV', eV'⟩, hmq'⟩ := hf i' Wp' oWp'
    rw [Set.mem_singleton_iff] at hV hV'
    obtain ⟨g0, hg0⟩ := towerTransitiveOnPlaces_holds _ _ _ l (Set.range Sb) hbase Wq Wq' (by rw [eV, eV', hV, hV', hii'])
    set τ := g0⁻¹ with hτdef
    have hτ : Wq' = ConjugatePlaceStabilizer.placeComap τ Wq := by
      apply Subtype.ext
      ext a
      rw [hg0 a]
      rfl
    set Wpp := ConjugatePlaceStabilizer.placeComap (ρ τ) Wp with hWpp
    have oWpp : twOverSet k₁ L {S i} _ Wpp.1 := ConjugatePlaceStabilizer.placeComap_over (ρ τ) Wp {S i} oWp
    have hle : twStab Wp' ≤ twStab Wpp := by
      intro y hy
      rw [← hmq'] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hτ] at hx
      have hx2 : τ * x * τ⁻¹ ∈ twStab Wq := (mem_twStab_placeComap_iff τ x Wq).mp hx
      have h1 : ρ (τ * x * τ⁻¹) ∈ twStab Wp := by rw [← hmq]; exact ⟨_, hx2, rfl⟩
      rw [hWpp]
      apply (mem_twStab_placeComap_iff (ρ τ) (ρ x) Wp).mpr
      simpa [map_mul, map_inv] using h1
    have hne2 : Wp' ≠ Wpp := by
      intro he
      apply hne
      apply hC.2.2.1
      apply Subtype.ext
      rw [← hWp, ← hWp']
      have : Wpp.1.comap (algebraMap L (twT k₁ L A l (Set.range S))) = (S i).1 := by
        obtain ⟨V2, hV2, e2⟩ := oWpp
        rw [Set.mem_singleton_iff] at hV2
        rw [e2, hV2]
      rw [← hWp] at this
      rw [← this, he]
    have hbot := hG.2.2 Wp' Wpp (hrange i' Wp' oWp') (hrange i Wpp oWpp) hne2
    have hinf := hG.2.1 Wp' (hrange i' Wp' oWp')
    apply hinf
    have : twStab Wp' = ⊥ := by rw [← hbot]; exact (inf_eq_left.mpr hle).symm
    rw [this]
    exact Set.finite_singleton 1
  refine ⟨Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩, ?_⟩
  intro i Wp hWp
  exact hf i Wp hWp

end G
end PadicSections
