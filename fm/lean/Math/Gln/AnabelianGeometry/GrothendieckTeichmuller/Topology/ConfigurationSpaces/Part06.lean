import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart02

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set

theorem configurationSpace_lemma_of_freeness (hFrF : FreenessFact1) (hFrP : FrP) (hFrV : FrV) (hKerCl : KerCl) (hPiHat : PiHat) (hUBas : UBas) (hREX : P1.RightExactCompletion) :
    FillingPointsSurjective := by
  intro I J _ j a x y
  have : Finite J := Finite.of_injective j j.injective
  set κ : FreeGroup I →* FreeGroup J := FreeGroup.lift (Function.extend j FreeGroup.of 1) with hκ
  have k1 : ∀ i, κ (FreeGroup.of (j i)) = FreeGroup.of i := fun i => by
    rw [hκ, FreeGroup.lift_apply_of, j.injective.extend_apply]
  have k0 : ∀ i ∉ range j, κ (FreeGroup.of i) = 1 := fun i h => by
    rw [hκ, FreeGroup.lift_apply_of, Function.extend_apply' _ _ _ h]; rfl
  have k2 : κ.comp (FreeGroup.map j) = MonoidHom.id _ := by ext1 i; simp [k1]
  obtain ⟨su, ke⟩ := hREX _ _ κ fun w => ⟨_, DFunLike.congr_fun k2 w⟩
  have sq : ∀ g, Hat.map (fw (forgetConfiguration j a)) (profinitePathMap (fill j a) g) = Hat.map κ (Hat.map (fw a) g) :=
    fun g => by rw [completionMap_comp, hκ, ← hFrF I J j a, ← completionMap_comp]; rfl
  refine ⟨fun h hh => ?_, fun g hg => ⟨fun e => ?_, fun h => ?_⟩⟩
  · obtain ⟨w, hw⟩ := su (Hat.map (fw (forgetConfiguration j a)) h)
    obtain ⟨g, hg, rfl⟩ := (hFrP I a x y).surjOn (mem_univ w)
    exact ⟨g, hg, (hFrP J _ _ _).injOn (P.map _ hg) hh (by rw [sq, hw])⟩
  · set N := (Subgroup.closure {c | ∃ i, i ∉ range j ∧ IsCuspLoop a i x c}).topologicalClosure
    have NP : N ≤ ProfiniteFundamentalGroup x := Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).2 fun c ⟨i, _, h⟩ => mem_Pi.2 ((isCuspLoop_iff_isConj_generator hFrP hFrV a i x c).1 h).1)
      (Subgroup.isClosed_topologicalClosure _)
    let K := Subgroup.normalClosure (FreeGroup.of '' (range j)ᶜ)
    have q : QuotientGroup.mk' K = (QuotientGroup.mk' K).comp ((FreeGroup.map j).comp κ) := by
      ext1 i
      by_cases h : i ∈ range j
      · obtain ⟨i, rfl⟩ := h
        simp [k1]
      · simp only [MonoidHom.comp_apply, k0 i h, map_one]
        exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨i, h, rfl⟩)
    have KN : K ≤ (N.map (Hat.map (fw a)).toMonoidHom).comap Hat.of := by
      refine (Subgroup.closure_le _).2 fun w hw => ?_
      obtain ⟨_, ⟨i, hi, rfl⟩, c⟩ := Group.mem_conjugatesOfSet_iff.1 hw
      obtain ⟨t, ht, et⟩ := (hFrP I a x x).surjOn (mem_univ (Hat.of w))
      exact ⟨t, Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, hi,
        (isCuspLoop_iff_isConj_generator hFrP hFrV a i x t).2 ⟨ht, et ▸ MonoidHom.map_isConj _ c⟩⟩), et⟩
    have le : (Hat.map κ).toMonoidHom.ker ≤ N.map (Hat.map (fw a)).toMonoidHom := by
      rw [ke]
      refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
        ((Subgroup.isClosed_topologicalClosure _).isCompact.image
          (Hat.map (fw a)).continuous).isClosed
      rintro _ ⟨w, hw, rfl⟩
      refine KN ((QuotientGroup.eq_one_iff _).1 ((DFunLike.congr_fun q w).trans ?_))
      simp only [MonoidHom.comp_apply, show κ w = 1 from hw, map_one]
    obtain ⟨t, ht, et⟩ := le (show Hat.map κ (Hat.map (fw a) g) = 1 by rw [← sq, e, map_one])
    exact (hFrP I a x x).injOn (mem_Pi.1 (NP ht)) (mem_Pi.1 hg) et ▸ ht
  · change g ∈ (profinitePathMap (fill j a)).toMonoidHom.ker
    refine Subgroup.topologicalClosure_minimal (Subgroup.closure _) (t := (profinitePathMap (fill j a)).toMonoidHom.ker)
      ((Subgroup.closure_le _).2 ?_)
      (isClosed_eq (profinitePathMap (fill j a)).continuous continuous_const) h
    rintro c ⟨i, hi, h⟩
    change profinitePathMap (fill j a) c = 1
    obtain ⟨hc, h⟩ := (isCuspLoop_iff_isConj_generator hFrP hFrV a i x c).1 h
    obtain ⟨s, e⟩ := isConj_iff.1 h
    refine (hFrP J _ _ _).injOn (P.map _ hc) (P.one _) ?_
    rw [sq, ← e, map_mul, map_mul, completionMap_of, k0 i hi, map_one, map_one, mul_one, ← map_mul,
      mul_inv_cancel, map_one]

end PadicSections.GrothendieckTeichmullerTheory.T
