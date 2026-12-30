import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.TotallyComplexComposite
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
set_option autoImplicit false
open NumberField
open scoped Classical Pointwise
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Ine Fld)
open ArtinGalois.Data (LieOverSamePlace)

theorem ArtinGalois.Fam.InertiaFiniteIndex.n_join_holds : ArtinGalois.Fam.InertiaFiniteIndex.N_join := by
  unfold ArtinGalois.Fam.InertiaFiniteIndex.N_join
  intro h1 h2 h3
  unfold ArtinGalois.Fam.AxisClassFieldTheory.FiniteIndexOfLocalLanglands ArtinGalois.Fam.AxisClassFieldTheory.UnitImageFiniteIndex
  intro hL B D A ar ε r hIs
  show (Subgroup.closure (ArtinGalois.Fam.InertiaFiniteIndex.S A ar)).FiniteIndex
  refine ArtinGaloisProofs.InertiaFiniteIndex.finiteIndex_of_closed _ (h3 B D A hL ar ε r hIs) ?_
  intro ℓ hℓ
  have := ArtinGaloisProofs.InertiaFiniteIndex.nf_G A
  have := ArtinGaloisProofs.InertiaFiniteIndex.isTotallyComplex_sup A
  have hW := A.isW
  have key := h1 B.p (D.kF ⊔ A.M) (fun g => ℓ (A.a g))
    (fun x hx y hy => by simp only [hW.hom x hx y hy, map_add])
    ((LinearMap.continuous_on_pi ℓ).comp_continuousOn hW.cont)
    (by
      intro P hP h hh
      by_cases hs : LieOverSamePlace A.Gv P A.Pv ∨ LieOverSamePlace A.Gv P (A.c0 • A.Pv)
      · exact hℓ _ (h2 B D A hL ar ε r hIs P hP hs h hh)
      · push Not at hs
        simp only [hW.ram P hP hs.1 hs.2 h hh, map_zero])
  apply LinearMap.ext
  intro z
  obtain ⟨h, hh, rfl⟩ := hW.onto z
  exact key h hh

theorem ArtinGalois.Fam.InertiaFiniteIndex.n_ClosedS_holds : ArtinGalois.Fam.InertiaFiniteIndex.N_ClosedS := by
  unfold ArtinGalois.Fam.InertiaFiniteIndex.N_ClosedS ArtinGalois.Fam.InertiaFiniteIndex.ClosedS
  intro hWd hTot B D A hL ar ε r hIs
  obtain ⟨hfin, htot⟩ := hTot B D A hL
  choose f hfc hfr using hWd B D A hL
  have : Fintype D.P := hfin.fintype
  have _hc0 : ∀ v : D.P, CompactSpace (v.1.adicCompletionIntegers D.F) := fun v =>
    isCompact_iff_compactSpace.1 (ArtinGaloisProofs.LevelSubgroupCompactOpen.int_compact v.1)
  let Φ : (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) →* A.Wax :=
    { toFun := fun x => ∏ v, f v (x v)
      map_one' := by simp
      map_mul' := fun x y => by simp [Finset.prod_mul_distrib] }
  have hΦ : ∀ x, Φ x = ∏ v, f v (x v) := fun x => rfl
  have heq : Subgroup.closure (ArtinGalois.Fam.InertiaFiniteIndex.S A ar) = Φ.range := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro y ⟨v, x, hrel⟩
      refine ⟨Pi.mulSingle v x, ?_⟩
      rw [hΦ, Finset.prod_eq_single v (fun w _ hw => by rw [Pi.mulSingle_eq_of_ne hw, map_one])
        (fun h => absurd (Finset.mem_univ v) h), Pi.mulSingle_eq_same]
      exact hfr v ar ε r hIs x y hrel
    · rintro _ ⟨x, rfl⟩
      rw [hΦ]
      refine Subgroup.prod_mem _ fun v _ => Subgroup.subset_closure ?_
      obtain ⟨y, hy⟩ := htot ar ε r hIs v (x v)
      rw [hfr v ar ε r hIs (x v) y hy]
      exact ⟨v, x v, hy⟩
  rw [heq, MonoidHom.coe_range]
  have hc : Continuous Φ := continuous_finsetProd _ fun v _ => (hfc v).comp (continuous_apply v)
  exact (isCompact_range hc).isClosed
