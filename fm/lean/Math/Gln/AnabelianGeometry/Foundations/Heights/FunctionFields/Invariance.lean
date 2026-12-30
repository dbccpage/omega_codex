import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.PlaceReduction
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.AutomorphismDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.FunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField

namespace PadicSections
namespace G

open B HR AffineCurveCorrespondences Sa Classical AdjoinRelativeDegree

theorem hq1_holds : PadicSections.G.MarkedLineValuations.HeightGaloisInvariance := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX
  have hc : CharP (HE.Cl K) p := CompositumOrbitFinite.charCl (K := K) (p := p)
  have : IsAlgClosed (kF (K := K) p) :=
    HR.FrobeniusFixedConstants.isAlgClosed_constantField (K := K) (p := p) (Fact.out) hc
  have hmem0 : ∀ y : HE.Cl K, y ∈ ConstantCompositumTower.CompositumWithConstants₂ p X.F ↔ y ∈ MarkedLineValuations.AdjoinOverConstants p X ∅ := by
    intro y
    constructor
    · intro hy
      have h : ConstantCompositumTower.CompositumWithConstants₂ p X.F ≤ (MarkedLineValuations.AdjoinOverConstants p X ∅).toSubfield := by
        refine Subfield.closure_le.2 ?_
        rintro u (hu | hu)
        · exact IntermediateField.subset_adjoin _ _ (Or.inr hu)
        · exact (MarkedLineValuations.AdjoinOverConstants p X ∅).algebraMap_mem ⟨u, Subfield.subset_closure hu⟩
      exact h hy
    · intro hy
      have h : (MarkedLineValuations.AdjoinOverConstants p X ∅).toSubfield ≤ ConstantCompositumTower.CompositumWithConstants₂ p X.F := by
        rw [IntermediateField.adjoin_toSubfield]
        refine Subfield.closure_le.2 ?_
        rintro u (⟨c, rfl⟩ | (hu | hu))
        · exact ConstantCompositumTower.constantField_le_compositum p X.F c.2
        · exact absurd hu (Set.notMem_empty _)
        · exact Subfield.subset_closure (Or.inl hu)
      exact h hy
  let e0 : (ConstantCompositumTower.CompositumWithConstants₂ p X.F) ≃ₐ[kF (K := K) p] (MarkedLineValuations.AdjoinOverConstants p X ∅) :=
    { toFun := fun y => ⟨y.1, (hmem0 y.1).1 y.2⟩
      invFun := fun z => ⟨z.1, (hmem0 z.1).2 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hF0 : IsFunField (kF (K := K) p) (MarkedLineValuations.AdjoinOverConstants p X ∅) :=
    isFunField_of_algEquiv e0 (CompositumFunctionField.pFun p l hpl ka K hK X hX)
  have hsub : ∀ a ∈ X.F, a ∈ MarkedLineValuations.AdjoinOverConstants p X ∅ := fun a ha =>
    IntermediateField.subset_adjoin _ _ (Or.inr ha)
  have hle0 : ∀ x : HE.Cl K, MarkedLineValuations.AdjoinOverConstants p X ∅ ≤ MarkedLineValuations.AdjoinOverConstants p X {x} := fun x =>
    IntermediateField.adjoin.mono _ _ _ (Set.union_subset_union_left _ (Set.empty_subset _))
  have hfin : ∀ x : HE.Cl K, (MarkedLineValuations.AdjoinOverConstants p X ∅).relfinrank (MarkedLineValuations.AdjoinOverConstants p X {x}) ≠ 0 := by
    intro x
    have hiK : IsIntegral X.F x := Algebra.IsIntegral.isIntegral x
    let ψ : X.F →+* MarkedLineValuations.AdjoinOverConstants p X ∅ :=
      { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hi : IsIntegral (MarkedLineValuations.AdjoinOverConstants p X ∅) x := by
      refine ⟨(minpoly X.F x).map ψ, (minpoly.monic hiK).map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      exact minpoly.aeval X.F x
    have := IntermediateField.adjoin.finiteDimensional hi
    have heq : IntermediateField.extendScalars (hle0 x) =
        IntermediateField.adjoin (MarkedLineValuations.AdjoinOverConstants p X ∅) ({x} : Set (HE.Cl K)) := by
      rw [IntermediateField.extendScalars_adjoin]
      refine le_antisymm ?_ (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left)
      refine IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_)
      · exact Set.singleton_subset_iff.2 (IntermediateField.mem_adjoin_simple_self _ x)
      · intro a ha
        exact (IntermediateField.adjoin (MarkedLineValuations.AdjoinOverConstants p X ∅) ({x} : Set (HE.Cl K))).algebraMap_mem
          ⟨a, hsub a ha⟩
    rw [IntermediateField.relfinrank_eq_finrank_of_le (hle0 x), heq]
    exact Module.finrank_pos.ne'
  have hxF1 : ∀ x : HE.Cl K, x ∈ MarkedLineValuations.AdjoinOverConstants p X {x} := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inl rfl)
  have hF1 : ∀ x : HE.Cl K, IsFunField (kF (K := K) p) (MarkedLineValuations.AdjoinOverConstants p X {x}) := fun x =>
    fun_le hF0 (hle0 x) (hfin x)
  have hqe : ∀ x : HE.Cl K, MarkedLineValuations.hq p X x =
      (if Transcendental (kF (K := K) p) x then
        ((IntermediateField.adjoin (kF (K := K) p) ({x} : Set (HE.Cl K))).relfinrank
          (MarkedLineValuations.AdjoinOverConstants p X {x}) : ℚ) else 0) /
        ((MarkedLineValuations.AdjoinOverConstants p X ∅).relfinrank (MarkedLineValuations.AdjoinOverConstants p X {x}) : ℚ) := by
    intro x
    unfold MarkedLineValuations.hq
    split_ifs with htr
    · rw [ht_tr_in (hF1 x) (hxF1 x) htr]; push_cast; rfl
    · rw [ht_alg_in (hF1 x) (hxF1 x) htr]; simp
  refine ⟨?_, ?_⟩
  · intro g hg x
    let σ : HE.Cl K ≃+* HE.Cl K := (g : HE.Cl K ≃ₐ[K] HE.Cl K).toRingEquiv
    have hσ : ∀ y, σ y = g y := fun _ => rfl
    have hσs : ∀ y, σ.symm y = g.symm y := fun _ => rfl
    have hkS : ∀ h : HE.GK K, ∀ c ∈ kF (K := K) p, h c ∈ kF (K := K) p := by
      intro h c hc'
      have hle : kF (K := K) p ≤ (kF (K := K) p).comap (h : HE.Cl K ≃ₐ[K] HE.Cl K).toRingEquiv.toRingHom := by
        refine Subfield.closure_le.2 ?_
        rintro u ⟨n, hn, hu⟩
        refine Subfield.subset_closure ⟨n, hn, ?_⟩
        show (h u) ^ p ^ n = h u
        rw [← map_pow, hu]
      exact hle hc'
    have hk : ∀ c, c ∈ kF (K := K) p ↔ σ c ∈ kF (K := K) p := by
      intro c
      refine ⟨fun h => hkS g c h, fun h => ?_⟩
      have h2 : σ.symm (σ c) ∈ kF (K := K) p := hkS g⁻¹ _ h
      rwa [σ.symm_apply_apply] at h2
    have hk1 : ∀ c ∈ kF (K := K) p, σ c ∈ kF (K := K) p := fun c h => (hk c).1 h
    have hk2 : ∀ c ∈ kF (K := K) p, σ.symm c ∈ kF (K := K) p := by
      intro c h; rw [hk]; simpa using h
    have hfix : ∀ a ∈ X.F, σ a = a := fun a ha =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg a ha
    have hfix' : ∀ a ∈ X.F, σ.symm a = a := fun a ha => by
      rw [RingEquiv.symm_apply_eq]; exact (hfix a ha).symm
    have mA : ∀ y, y ∈ MarkedLineValuations.AdjoinOverConstants p X ∅ ↔ σ y ∈ MarkedLineValuations.AdjoinOverConstants p X ∅ := by
      intro y
      constructor
      · intro hy
        refine mem_map _ σ hk1 ?_ hy
        rintro s (hs | hs)
        · exact absurd hs (Set.notMem_empty _)
        · rw [hfix s hs]; exact Or.inr hs
      · intro hy
        have := mem_map _ σ.symm hk2 (S := ∅ ∪ (X.F : Set (HE.Cl K))) (T := ∅ ∪ (X.F : Set (HE.Cl K))) ?_ hy
        · rw [σ.symm_apply_apply] at this; exact this
        rintro s (hs | hs)
        · exact absurd hs (Set.notMem_empty _)
        · rw [hfix' s hs]; exact Or.inr hs
    have mB : ∀ y, y ∈ MarkedLineValuations.AdjoinOverConstants p X {x} ↔ σ y ∈ MarkedLineValuations.AdjoinOverConstants p X {σ x} := by
      intro y
      constructor
      · intro hy
        refine mem_map _ σ hk1 ?_ hy
        rintro s (hs | hs)
        · rw [Set.mem_singleton_iff.1 hs]; exact Or.inl rfl
        · rw [hfix s hs]; exact Or.inr hs
      · intro hy
        have := mem_map _ σ.symm hk2 (S := {σ x} ∪ (X.F : Set (HE.Cl K))) (T := {x} ∪ (X.F : Set (HE.Cl K))) ?_ hy
        · rw [σ.symm_apply_apply] at this; exact this
        rintro s (hs | hs)
        · rw [Set.mem_singleton_iff.1 hs]; left; simp
        · rw [hfix' s hs]; exact Or.inr hs
    have mC : ∀ y, y ∈ IntermediateField.adjoin (kF (K := K) p) ({x} : Set (HE.Cl K)) ↔
        σ y ∈ IntermediateField.adjoin (kF (K := K) p) ({σ x} : Set (HE.Cl K)) := by
      intro y
      constructor
      · intro hy
        refine mem_map _ σ hk1 ?_ hy
        rintro s hs
        rw [Set.mem_singleton_iff.1 hs]; rfl
      · intro hy
        have := mem_map _ σ.symm hk2 (S := ({σ x} : Set (HE.Cl K))) (T := ({x} : Set (HE.Cl K))) ?_ hy
        · rw [σ.symm_apply_apply] at this; exact this
        rintro s hs
        rw [Set.mem_singleton_iff.1 hs]; simp
    have hgx : g x = σ x := rfl
    rw [hgx, hqe, hqe]
    have hden := rel_eq _ σ (hle0 x) (hle0 (σ x)) mA mB
    have hkx : ∀ z : HE.Cl K, IntermediateField.adjoin (kF (K := K) p) ({z} : Set (HE.Cl K)) ≤
        MarkedLineValuations.AdjoinOverConstants p X {z} := fun z => IntermediateField.adjoin_simple_le_iff.2 (hxF1 z)
    have hnum := rel_eq _ σ (hkx x) (hkx (σ x)) mC mB
    rw [← tr_iff _ σ hk x, hden, hnum]
  · intro E hE hr
    have hEf : IsFunField (kF (K := K) p) E := fun_le hF0 hE hr
    refine ⟨hEf, fun x => ?_⟩
    have h1E : MarkedLineValuations.AdjoinOverConstants p X {(x : HE.Cl K)} ≤ E := by
      refine IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_)
      · exact Set.singleton_subset_iff.2 x.2
      · intro a ha; exact hE (hsub a ha)
    have htow := IntermediateField.relfinrank_mul_relfinrank (hle0 (x : HE.Cl K)) h1E
    have hb : ((MarkedLineValuations.AdjoinOverConstants p X ∅).relfinrank (MarkedLineValuations.AdjoinOverConstants p X {(x : HE.Cl K)}) : ℚ) ≠ 0 := by
      exact_mod_cast hfin (x : HE.Cl K)
    rw [hqe, ← htow]
    split_ifs with htr
    · have hkx : IntermediateField.adjoin (kF (K := K) p) ({(x : HE.Cl K)} : Set (HE.Cl K)) ≤
          MarkedLineValuations.AdjoinOverConstants p X {(x : HE.Cl K)} := IntermediateField.adjoin_simple_le_iff.2 (hxF1 _)
      have htow2 := IntermediateField.relfinrank_mul_relfinrank hkx h1E
      have h := ht_tr_in hEf x.2 htr
      rw [show (⟨(x : HE.Cl K), x.2⟩ : E) = x from rfl] at h
      rw [h, ← htow2]
      push_cast
      field_simp
    · have h := ht_alg_in hEf x.2 htr
      rw [show (⟨(x : HE.Cl K), x.2⟩ : E) = x from rfl] at h
      rw [h]; simp

end G
end PadicSections
