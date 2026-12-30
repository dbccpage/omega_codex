import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClassOrbits
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.OrbitPairing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.Cyclic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.Finiteness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ResidueSide
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.GenusExists
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

noncomputable section

namespace PadicSections
namespace G

open B

theorem comap_closure_singleton_sup {G₁ G₂ : Type} [Group G₁] [Group G₂] (ρ : G₁ →* G₂)
    (hρ : Function.Surjective ρ) (H : Subgroup G₂) (x : G₁) :
    (Subgroup.closure {ρ x} ⊔ H).comap ρ = Subgroup.closure {x} ⊔ H.comap ρ := by
  have hmap : (Subgroup.closure {x} ⊔ H.comap ρ).map ρ = Subgroup.closure {ρ x} ⊔ H := by
    rw [Subgroup.map_sup, MonoidHom.map_closure, Set.image_singleton,
      Subgroup.map_comap_eq_self_of_surjective hρ]
  rw [← hmap, Subgroup.comap_map_eq]
  apply sup_eq_left.2
  exact (MonoidHom.ker_le_comap ρ H).trans le_sup_right

theorem twOverSet_singleton_of_cuspIndex_eq {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l n : ℕ} {Sb : Fin n → HPlace k L} (Wq : CuspPlace k L A l (Set.range Sb)) (j : Fin n)
    (h : cuspIndex Wq = j) : twOverSet k L {Sb j} _ Wq.1.1 :=
  ⟨Sb j, Set.mem_singleton _, h ▸ cuspIndex_spec Wq⟩

theorem map_sup_eq_of_sup_comap_eq {G₁ G₂ : Type} [Group G₁] [Group G₂] (ρ : G₁ →* G₂)
    (hρ : Function.Surjective ρ) (H : Subgroup G₂) (A : Subgroup G₁) (B : Subgroup G₂)
    (h : A ⊔ H.comap ρ = B.comap ρ) : A.map ρ ⊔ H = B := by
  have := congrArg (Subgroup.map ρ) h
  rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hρ,
    Subgroup.map_comap_eq_self_of_surjective hρ] at this
  exact this

theorem fixedCuspClassCount_eq_of_hurwitz {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l n g : ℕ}
    (hkc : IsAlgClosed k) (hkc' : IsAlgClosed k') (hl : l.Prime) (hlk : (l : k) ≠ 0)
    (hlk' : (l : k') ≠ 0) (S : Fin n → HPlace k L) (Sb : Fin n → HPlace k' L')
    (hC : HR.IsHyperbolicCurveData k L A g S) (hCb : HR.IsHyperbolicCurveData k' L' A' g Sb)
    (ρ : towerGaloisGroup₂ k' L' A' l (Set.range Sb) →* towerGaloisGroup₂ k L A l (Set.range S)) (hρs : Function.Surjective ρ)
    (hurwitzStatement : HurwitzCyclicLayerStep)
    (hGEq : ∀ X : Subgroup (towerGaloisGroup₂ k L A l (Set.range S)), IsOpen (X : Set (towerGaloisGroup₂ k L A l (Set.range S))) →
      ∀ gX : ℤ, grdOneGen (k₁ := k) (IntermediateField.fixedField X) gX →
        grdOneGen (k₁ := k') (IntermediateField.fixedField (X.comap ρ)) gX)
    (H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S))) (hHo : IsOpen (H : Set (towerGaloisGroup₂ k L A l (Set.range S))))
    (hHn : H.Normal) (hHbo : IsOpen ((H.comap ρ : Subgroup (towerGaloisGroup₂ k' L' A' l (Set.range Sb))) :
      Set (towerGaloisGroup₂ k' L' A' l (Set.range Sb))))
    (x : towerGaloisGroup₂ k' L' A' l (Set.range Sb)) (hx : x ∉ H.comap ρ) :
    fixedCuspClassCount H (Subgroup.closure {ρ x} ⊔ H) = fixedCuspClassCount (H.comap ρ) (Subgroup.closure {x} ⊔ H.comap ρ) := by
  have hx' : ρ x ∉ H := hx
  have hX1o : IsOpen ((Subgroup.closure {ρ x} ⊔ H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S))) :
      Set (towerGaloisGroup₂ k L A l (Set.range S))) := Subgroup.isOpen_mono le_sup_right hHo
  have hX2o : IsOpen ((Subgroup.closure {ρ x ^ l} ⊔ H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S))) :
      Set (towerGaloisGroup₂ k L A l (Set.range S))) := Subgroup.isOpen_mono le_sup_right hHo
  obtain ⟨g1, hg1⟩ := openSubgroupLayerHasGenus_holds k L A l n g hkc hl hlk S hC _ hX1o
  obtain ⟨g2, hg2⟩ := openSubgroupLayerHasGenus_holds k L A l n g hkc hl hlk S hC _ hX2o
  have e1 := hurwitzStatement k L A l n g hkc hl hlk S hC H hHo hHn (ρ x) hx' g1 g2 hg1 hg2
  have hb1 := hGEq _ hX1o g1 hg1
  have hb2 := hGEq _ hX2o g2 hg2
  rw [comap_closure_singleton_sup ρ hρs H x] at hb1
  rw [← map_pow, comap_closure_singleton_sup ρ hρs H (x ^ l)] at hb2
  have e2 := hurwitzStatement k' L' A' l n g hkc' hl hlk' Sb hCb (H.comap ρ) hHbo (hHn.comap ρ) x hx g1 g2 hb1 hb2
  have hl2 : ((l : ℤ) - 1) ≠ 0 := by have := hl.two_le; omega
  have e3 : ((l : ℤ) - 1) * (fixedCuspClassCount H (Subgroup.closure {ρ x} ⊔ H) : ℤ) =
      ((l : ℤ) - 1) * (fixedCuspClassCount (H.comap ρ) (Subgroup.closure {x} ⊔ H.comap ρ) : ℤ) := by
    linarith
  exact_mod_cast mul_left_cancel₀ hl2 e3

theorem cuspGroups_match_at_finite_level {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l n g : ℕ}
    (hkc : IsAlgClosed k) (hkc' : IsAlgClosed k') (hl : l.Prime) (hlk : (l : k) ≠ 0)
    (hlk' : (l : k') ≠ 0) (S : Fin n → HPlace k L) (Sb : Fin n → HPlace k' L')
    (hC : HR.IsHyperbolicCurveData k L A g S) (hCb : HR.IsHyperbolicCurveData k' L' A' g Sb)
    (hbase1 : twBase k L A l) (hbase : twBase k' L' A' l)
    [CompactSpace (towerGaloisGroup₂ k' L' A' l (Set.range Sb))]
    (ρ : towerGaloisGroup₂ k' L' A' l (Set.range Sb) →* towerGaloisGroup₂ k L A l (Set.range S)) (hρc : Continuous ρ)
    (hρs : Function.Surjective ρ)
    (hurwitzStatement : HurwitzCyclicLayerStep)
    (hGEq : ∀ X : Subgroup (towerGaloisGroup₂ k L A l (Set.range S)), IsOpen (X : Set (towerGaloisGroup₂ k L A l (Set.range S))) →
      ∀ gX : ℤ, grdOneGen (k₁ := k) (IntermediateField.fixedField X) gX →
        grdOneGen (k₁ := k') (IntermediateField.fixedField (X.comap ρ)) gX)
    (H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S))) (hHo : IsOpen (H : Set (towerGaloisGroup₂ k L A l (Set.range S))))
    (hHn : H.Normal) (i : Fin n) :
    ∃ j : Fin n, ∀ Wp : towerPlace k L A l (Set.range S), twOverSet k L {S i} _ Wp.1 →
      ∃ Wq : towerPlace k' L' A' l (Set.range Sb), twOverSet k' L' {Sb j} _ Wq.1 ∧
        (twStab Wq).map ρ ⊔ H = twStab Wp ⊔ H := by
  have hSinj : Function.Injective S := hC.2.2.1
  have hSbinj : Function.Injective Sb := hCb.2.2.1
  have hHbn : (H.comap ρ).Normal := hHn.comap ρ
  have hHbo : IsOpen ((H.comap ρ : Subgroup (towerGaloisGroup₂ k' L' A' l (Set.range Sb))) :
      Set (towerGaloisGroup₂ k' L' A' l (Set.range Sb))) := hHo.preimage hρc
  haveI : Finite (towerGaloisGroup₂ k' L' A' l (Set.range Sb) ⧸ H.comap ρ) := Subgroup.quotient_finite_of_isOpen _ hHbo
  haveI : (H.comap ρ).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  letI actQ := cuspClassMulAction ρ hHn
  letI actQ' := cuspClassMulAction (MonoidHom.id _) hHbn
  haveI hQf := finiteCuspClasses_holds k L A l n g hkc hl hlk S hC H hHo hHn
  haveI hQf' := finiteCuspClasses_holds k' L' A' l n g hkc' hl hlk' Sb hCb (H.comap ρ) hHbo hHbn
  have hK : ∀ q : Quot (cuspPlaceConjugate H), H.comap ρ ≤ MulAction.stabilizer _ q := by
    intro q
    induction q using Quot.ind with
    | mk Wc =>
      rw [stabilizer_cuspClass ρ hHn Wc]
      exact Subgroup.comap_mono le_sup_right
  have hK' : ∀ q : Quot (cuspPlaceConjugate (H.comap ρ)), H.comap ρ ≤ MulAction.stabilizer _ q := by
    intro q
    induction q using Quot.ind with
    | mk Wc =>
      rw [stabilizer_cuspClass (MonoidHom.id _) hHbn Wc, Subgroup.comap_id]
      exact le_sup_right
  have hcy : ∀ q : Quot (cuspPlaceConjugate H), ∃ x, MulAction.stabilizer _ q = Subgroup.closure {x} ⊔ H.comap ρ := by
    intro q
    induction q using Quot.ind with
    | mk Wc =>
      rw [stabilizer_cuspClass ρ hHn Wc]
      obtain ⟨y, hy⟩ := cuspGroupCyclicModOpen_holds k L A l n g hkc hl hlk S hC H hHo hHn Wc.1 Wc.2
      obtain ⟨x, rfl⟩ := hρs y
      exact ⟨x, by rw [hy, comap_closure_singleton_sup ρ hρs H x]⟩
  have hcy' : ∀ q : Quot (cuspPlaceConjugate (H.comap ρ)),
      ∃ x, MulAction.stabilizer _ q = Subgroup.closure {x} ⊔ H.comap ρ := by
    intro q
    induction q using Quot.ind with
    | mk Wc =>
      rw [stabilizer_cuspClass (MonoidHom.id _) hHbn Wc, Subgroup.comap_id]
      exact cuspGroupCyclicModOpen_holds k' L' A' l n g hkc' hl hlk' Sb hCb (H.comap ρ) hHbo hHbn Wc.1 Wc.2
  have hN : ∀ x, x ∉ H.comap ρ →
      Nat.card {q : Quot (cuspPlaceConjugate H) // Subgroup.closure {x} ⊔ H.comap ρ ≤ MulAction.stabilizer _ q} =
      Nat.card {q : Quot (cuspPlaceConjugate (H.comap ρ)) //
        Subgroup.closure {x} ⊔ H.comap ρ ≤ MulAction.stabilizer _ q} := by
    intro x hx
    rw [cuspClassStabilizer_ram ρ hHn (Subgroup.closure {x} ⊔ H.comap ρ) (Subgroup.closure {ρ x} ⊔ H)
      (fun Wc => by
        rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_sup, MonoidHom.map_closure,
          Set.image_singleton, Subgroup.map_comap_eq_self_of_surjective hρs])]
    rw [cuspClassStabilizer_ram (MonoidHom.id _) hHbn (Subgroup.closure {x} ⊔ H.comap ρ)
      (Subgroup.closure {x} ⊔ H.comap ρ) (fun Wc => by rw [Subgroup.comap_id])]
    exact fixedCuspClassCount_eq_of_hurwitz hkc hkc' hl hlk hlk' S Sb hC hCb ρ hρs hurwitzStatement hGEq H hHo hHn hHbo x hx
  obtain ⟨j, hj⟩ := orbitsMatchByStabilizers_holds _ (H.comap ρ) inferInstance hHbn
    (Quot (cuspPlaceConjugate H)) (Quot (cuspPlaceConjugate (H.comap ρ))) n (cuspOfClass hSinj H) (cuspOfClass hSbinj (H.comap ρ))
    (cuspOfClass_surjective hSinj H) (cuspOfClass_surjective hSbinj (H.comap ρ))
    (cuspOfClass_fiber_orbit hbase1 hSinj ρ hρs hHn)
    (cuspOfClass_fiber_orbit hbase hSbinj (MonoidHom.id _) Function.surjective_id hHbn)
    hK hK' hcy hcy' hN i
  refine ⟨j, fun Wp hWp => ?_⟩
  have hWpS : twOverSet k L (Set.range S) _ Wp.1 := by
    obtain ⟨V, hV, e⟩ := hWp
    rw [Set.mem_singleton_iff] at hV
    exact ⟨V, ⟨i, hV.symm⟩, e⟩
  let Wc : CuspPlace k L A l (Set.range S) := ⟨Wp, hWpS⟩
  have hci : cuspOfClass hSinj H (Quot.mk _ Wc) = i := by
    obtain ⟨V, hV, e⟩ := hWp
    rw [Set.mem_singleton_iff] at hV
    exact cuspIndex_eq_of_comap_eq hSinj Wc i (by rw [← hV]; exact e)
  obtain ⟨q₁, hq₁c, hq₁s⟩ := hj (Quot.mk _ Wc) hci
  induction q₁ using Quot.ind with
  | mk Wq =>
    refine ⟨Wq.1, twOverSet_singleton_of_cuspIndex_eq Wq j hq₁c, ?_⟩
    have s1 := stabilizer_cuspClass (MonoidHom.id _) hHbn Wq
    have s2 := stabilizer_cuspClass ρ hHn Wc
    have s3 := s1.symm.trans (hq₁s.trans s2)
    rw [Subgroup.comap_id] at s3
    exact map_sup_eq_of_sup_comap_eq ρ hρs H _ _ s3

end G
end PadicSections
