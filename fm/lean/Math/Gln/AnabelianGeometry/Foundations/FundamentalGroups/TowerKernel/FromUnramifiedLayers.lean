import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKernel.UnramifiedLayerStatement

noncomputable section

namespace PadicSections
namespace G
namespace TowerKernelAdmissible

open B HR AffineCurveCorrespondences ConstantCompositumTower TowerPreservesConstants

theorem fixedSeparableMemTower_of_admissibleLayerUnramified (hUn : AdmissibleLayerUnramified) : FixedSeparableMemTower := by
  classical
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX hS U hU x hxU hsep
  have hl : l.Prime := Fact.out
  haveI : Algebra.IsAlgebraic (CompositumWithConstants₂ p X.F) (HE.Cl K) := CompositumPlaceCompat.alg p X.F
  haveI : Normal (CompositumWithConstants₂ p X.F) (HE.Cl K) := normal_iff.2 fun y =>
    ⟨Algebra.IsIntegral.isIntegral y, IsAlgClosed.splits _⟩
  set R := (minpoly (CompositumWithConstants₂ p X.F) x).rootSet (HE.Cl K) with hRdef
  haveI : Finite R := (Polynomial.rootSet_finite _ (HE.Cl K)).to_subtype
  set E := IntermediateField.adjoin (CompositumWithConstants₂ p X.F) R with hEdef
  have hxi : IsIntegral (CompositumWithConstants₂ p X.F) x := Algebra.IsIntegral.isIntegral x
  haveI hfd : FiniteDimensional (CompositumWithConstants₂ p X.F) E :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => Algebra.IsIntegral.isIntegral y)
  haveI : Polynomial.IsSplittingField (CompositumWithConstants₂ p X.F) E (minpoly (CompositumWithConstants₂ p X.F) x) :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI hgal : IsGalois (CompositumWithConstants₂ p X.F) E := IsGalois.of_separable_splitting_field hsep
  have hxE : x ∈ E := IntermediateField.subset_adjoin _ R
    (by rw [hRdef, Polynomial.mem_rootSet]; exact ⟨minpoly.ne_zero hxi, minpoly.aeval _ x⟩)
  have hconj : ∀ r ∈ R, ∃ k : HE.Cl K ≃ₐ[CompositumWithConstants₂ p X.F] HE.Cl K, k x = r := by
    intro r hr
    rw [hRdef, Polynomial.mem_rootSet] at hr
    have heq : minpoly (CompositumWithConstants₂ p X.F) x = minpoly (CompositumWithConstants₂ p X.F) r :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hxi) hr.2 (minpoly.monic hxi)
    obtain ⟨k, hk⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := CompositumWithConstants₂ p X.F) (E := HE.Cl K)).1 heq.symm
    exact ⟨k, hk⟩
  let toG : (HE.Cl K ≃ₐ[CompositumWithConstants₂ p X.F] HE.Cl K) → HE.GK K := fun k => AlgEquiv.ofRingEquiv (f := k.toRingEquiv)
    (fun a => k.commutes ⟨algebraMap K (HE.Cl K) a, Subfield.subset_closure (Or.inl (X.F.algebraMap_mem a))⟩)
  have hkX : ∀ k : HE.Cl K ≃ₐ[CompositumWithConstants₂ p X.F] HE.Cl K, toG k ∈ X.G := fun k =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy =>
      k.commutes ⟨y, Subfield.subset_closure (Or.inl hy)⟩
  have hkc : ∀ k : HE.Cl K ≃ₐ[CompositumWithConstants₂ p X.F] HE.Cl K, ∀ c ∈ HE.kSet (K := K) p, k c = c := fun k c hc =>
    k.commutes ⟨c, Subfield.subset_closure (Or.inr hc)⟩
  have hU0 : ∀ u ∈ U, (∀ c ∈ HE.kSet (K := K) p, u c = c) → ∀ y ∈ E, u y = y := by
    intro u hu huc y hy
    have hL := fixes_compositum_of_fixes_constants u (hU.2.1 hu) huc
    set u' := AlgEquivOverCompositum (X := X) u hL
    have hle : E ≤ FixedFieldOfAlgEquiv (X := X) u' := by
      rw [hEdef, IntermediateField.adjoin_le_iff]
      intro r hr
      obtain ⟨k, rfl⟩ := hconj r hr
      rw [SetLike.mem_coe, mem_fixedFieldOfAlgEquiv_iff]
      have hk' := hkX k
      have hm : (toG k)⁻¹ * u * (toG k) ∈ U := by
        have h0 := hU.2.2.1 ((toG k)⁻¹) (X.G.inv_mem hk') u hu
        simpa using h0
      have h1 : ((toG k)⁻¹ * u * (toG k)) x = x := hxU _ hm
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h1
      show u (k x) = k x
      calc u (k x) = (toG k) ((toG k)⁻¹ (u (k x))) := by
            rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
        _ = k x := by rw [show (toG k) x = k x from rfl] at h1; rw [h1]; rfl
    exact (mem_fixedFieldOfAlgEquiv_iff u' y).1 (hle hy)
  have hpow : ∃ a : ℕ, Module.finrank (CompositumWithConstants₂ p X.F) E = l ^ a := by
    have hP : IsPGroup l (E ≃ₐ[CompositumWithConstants₂ p X.F] E) := by
      intro σ
      set h := σ.liftNormal (HE.Cl K)
      set hK' := toG h
      have hbar : hK' ∈ HE.barPart (K := K) p X.G := ⟨hkX h, fun c hc => hkc h c hc⟩
      obtain ⟨e, he⟩ := hU.2.2.2.2 hK' hbar
      refine ⟨e, AlgEquiv.ext fun y => ?_⟩
      have hfc : ∀ c ∈ HE.kSet (K := K) p, (hK' ^ l ^ e) c = c := fun c hc =>
        algEquiv_pow_apply_of_fixed hK' c (hkc h c hc) _
      have h1 := hU0 _ he hfc y y.2
      have hrel : ∀ (n : ℕ) (z : E), ((σ ^ n) z : HE.Cl K) = (hK' ^ n) (z : HE.Cl K) := by
        intro n
        induction n with
        | zero => intro z; rfl
        | succ n ih =>
          intro z
          rw [pow_succ', AlgEquiv.mul_apply, pow_succ', AlgEquiv.mul_apply, ← ih]
          exact (AlgEquiv.liftNormal_commutes σ (HE.Cl K) ((σ ^ n) z)).symm
      rw [AlgEquiv.one_apply]
      apply Subtype.ext
      rw [hrel]
      exact h1
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hP
    exact ⟨a, by rw [← IsGalois.card_aut_eq_finrank, ha]⟩
  have hun := hUn p l hpl ka K hK X hX hS U hU E hfd hgal hU0
  have hmem : E ≤ ProLTowerField p l X :=
    le_iSup (fun E : {E : IntermediateField (CompositumWithConstants₂ p X.F) (HE.Cl K) // FiniteDimensional (CompositumWithConstants₂ p X.F) E ∧
      IsGalois (CompositumWithConstants₂ p X.F) E ∧ (∃ a : ℕ, Module.finrank (CompositumWithConstants₂ p X.F) E = l ^ a) ∧
      twUnramOff (kF (K := K) p) (CompositumWithConstants₂ p X.F) (HE.Cl K) (PlacesOverExcludedSet p X) E} => E.1) ⟨E, hfd, hgal, hpow, hun⟩
  exact hmem hxE

theorem towerRestrictionKernel_of_admissibleLayerUnramified (hUn : AdmissibleLayerUnramified) : TowerRestrictionKernel₃ := pKer_of_B1 (fixedSeparableMemTower_of_admissibleLayerUnramified hUn)

end TowerKernelAdmissible
end G
end PadicSections
