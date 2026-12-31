import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.FiniteLevelDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ConjugateByCompactness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClosedStabilizers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.PlaceExists
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

noncomputable section

namespace PadicSections
namespace G

open B

theorem cuspLabelled_of_cuspFiniteLevel (hFix : CuspGroupReductionFiniteLevel) : CuspGroupsReductionLabelling := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hS
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro Sb hCb hin ρ hρc hρs hcomp
  have hF := hFix hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS Sb hCb hin ρ hρc hρs hcomp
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
  have hbase : twBase (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l :=
    ⟨hkc, hCb.1, hCb.2.2.2.2.1, hCb.2.2.2.2.2, hl, hlk⟩
  have hlk1 : (l : k₁) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k₁ p]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hbase1 : twBase k₁ L A l := ⟨inferInstance, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlk1⟩
  obtain ⟨hGal1, hComp1, hTD1, -⟩ := galois_towerGroup_isProL k₁ L A l (Set.range S) hbase1
  obtain ⟨hGaloisCompatibilityAwayFromEll, hComp2, -, -⟩ := galois_towerGroup_isProL _ _ _ l (Set.range Sb) hbase
  haveI := hGal1
  haveI := hComp1
  haveI := hTD1
  haveI := hGaloisCompatibilityAwayFromEll
  haveI := hComp2
  haveI : T2Space (towerGaloisGroup₂ k₁ L A l (Set.range S)) := krullTopology_t2
  intro i
  obtain ⟨j, hj⟩ : ∃ j : Fin n, ∀ H : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)),
      IsOpen (H : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) → H.Normal →
      ∀ Wp : towerPlace k₁ L A l (Set.range S), twOverSet k₁ L {S i} _ Wp.1 →
        ∃ Wq : towerPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb),
          twOverSet (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) {Sb j} _ Wq.1 ∧ (twStab Wq).map ρ ⊔ H = twStab Wp ⊔ H := by
    by_contra hcon
    simp only [not_exists, not_forall, not_and] at hcon
    choose Hj hHo hHn Wpj hWpj hno using hcon
    have hH0o : IsOpen ((⨅ j, Hj j : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))) : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) := by
      rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite hHo
    have hH0n : (⨅ j, Hj j).Normal := Subgroup.normal_iInf_normal hHn
    obtain ⟨j, hj⟩ := hF (⨅ j, Hj j) hH0o hH0n i
    obtain ⟨Wq, hWq, he⟩ := hj (Wpj j) (hWpj j)
    apply hno j Wq hWq
    have hle : (⨅ j, Hj j) ≤ Hj j := iInf_le Hj j
    calc (twStab Wq).map ρ ⊔ Hj j = (twStab Wq).map ρ ⊔ (⨅ j, Hj j) ⊔ Hj j := by
          rw [sup_assoc, sup_eq_right.mpr hle]
      _ = twStab (Wpj j) ⊔ (⨅ j, Hj j) ⊔ Hj j := by rw [he]
      _ = twStab (Wpj j) ⊔ Hj j := by rw [sup_assoc, sup_eq_right.mpr hle]
  refine ⟨j, fun Wp hWp => ?_⟩
  obtain ⟨q0, hq0⟩ := towerPlaceOverExists_holds _ _ (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb) (Sb j)
  have hYc : IsClosed (((twStab q0).map ρ : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))) : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) := by
    rw [Subgroup.coe_map]
    exact ((isClosed_twStab q0).isCompact.image hρc).isClosed
  have hcj : ∀ H : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)), IsOpen (H : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) → H.Normal →
      ∃ σ, ((twStab q0).map ρ).comap (MulAut.conj σ).toMonoidHom ⊔ H = twStab Wp ⊔ H := by
    intro H hHo hHn
    obtain ⟨Wq, ⟨V, hV, eV⟩, he⟩ := hj H hHo hHn Wp hWp
    rw [Set.mem_singleton_iff] at hV
    obtain ⟨g0, hg0⟩ := towerTransitiveOnPlaces_holds _ _ _ l (Set.range Sb) hbase q0 Wq (by rw [hq0, eV, hV])
    have hτ : Wq = ConjugatePlaceStabilizer.placeComap g0⁻¹ q0 := by
      apply Subtype.ext
      ext a
      rw [hg0 a]
      rfl
    refine ⟨ρ g0⁻¹, ?_⟩
    rw [← map_twStab_placeComap, ← hτ]
    exact he
  obtain ⟨σ, hσ⟩ := exists_comap_conj_eq_of_forall_openNormal _ _ hYc (isClosed_twStab Wp) hcj
  obtain ⟨τ, rfl⟩ := hρs σ
  refine ⟨ConjugatePlaceStabilizer.placeComap τ q0, ConjugatePlaceStabilizer.placeComap_over τ q0 {Sb j} ⟨Sb j, rfl, hq0⟩, ?_⟩
  rw [map_twStab_placeComap]
  exact hσ

end G
end PadicSections
