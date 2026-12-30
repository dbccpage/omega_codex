import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.PointDifferenceStatement
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.PushforwardAdditive
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.DivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PullbackExistence
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PushforwardExistence
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.CorrespondenceOnPoints PadicSections.G.DivisorPullbackPushforward

theorem co_of (hP : CoP) : JacobianMapsAreCorrespondences := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' _ _ _ _
    j e j' e' hC hC' hJ hJ' hF hF' hL hL' u hu
  obtain ⟨n, r, E, _, _, hE, a, b, c, hcomap, hPt⟩ :=
    hP p K k Ω hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' j e j' e' hC hC' hJ hJ'
      hF hF' hL hL' u hu
  refine ⟨n, r, E, inferInstance, inferInstance, hE, a, b, c, ?_⟩
  haveI : IsAlgClosed k := hU.2.1.isAlgClosed
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have bF := PadicSections.V.CBaseT_base k Fk hF
  have bF' := PadicSections.V.CBaseT_base k Fk' hF'
  have bE := fun i => PadicSections.V.CBaseT_base k (E i) (hE i)
  have bC := PadicSections.V.CBaseT_base Ω C.F hC.1.1
  have bC' := PadicSections.V.CBaseT_base Ω C'.F hC'.1.1
  have hdegF : ∀ D : HDiv k Fk, D.deg = degHom k Fk D := fun D => rfl
  have hde : ∀ D : HDiv k Fk, HDiv.deg (Finsupp.mapDomain e D) = D.deg := by
    intro D; unfold HDiv.deg
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
    simp [bF.2.2.2.2.2.1, bC.2.2.2.2.2.1]
  have hde' : ∀ D : HDiv k Fk', HDiv.deg (Finsupp.mapDomain e' D) = D.deg := by
    intro D; unfold HDiv.deg
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
    simp [bF'.2.2.2.2.2.1, bC'.2.2.2.2.2.1]
  have hsg : ∀ v : HPlace k Fk, HDiv.deg (Finsupp.single v (1 : ℤ)) = 1 := by
    intro v; unfold HDiv.deg; rw [Finsupp.sum_single_index (by simp), bF.2.2.2.2.2.1 v]; simp
  haveI : Nonempty (HPlace k Fk) := by haveI := bF.2.2.2.2.1; exact Infinite.nonempty _
  let q₀ : HPlace k Fk := Classical.arbitrary _
  have hPuE := fun i (D : HDiv k Fk) => exists_divisor_pullback k Fk (E i) hF (hE i) (a i) D
  have hPhE := fun i (D : HDiv k (E i)) => exists_divisor_pushforward k Fk' (E i) hF' (hE i) (b i) D
  choose pu0 hpu0 using hPuE
  choose ph0 hph0 using hPhE
  have hpuU : ∀ i {D : HDiv k Fk} {D' : HDiv k (E i)}, IsDivisorPullback₂ (a i) D D' → D' = pu0 i D := fun i _ _ hD =>
    eq_of_Pu_of_Pu (a i) (hcomap i) bF.2.1 (bE i).2.1 hD (hpu0 i _)
  let pu : ∀ i, HDiv k Fk →+ HDiv k (E i) := fun i => AddMonoidHom.mk' (pu0 i) (fun D₁ D₂ =>
    ((hpuU i (isDivisorPullback_add (a i) (hpu0 i D₁) (hpu0 i D₂))).symm))
  let ph : ∀ i, HDiv k (E i) →+ HDiv k Fk' := fun i => AddMonoidHom.mk' (ph0 i) (fun D₁ D₂ =>
    eq_of_Ph_of_Ph (b i) (hph0 i _) (isDivisorPushforward_add (b i) (hph0 i D₁) (hph0 i D₂)))
  let Γ : HDiv k Fk →+ HDiv k Fk' := ∑ i, c i • ((ph i).comp (pu i))
  have hΓ : ∀ D, Γ D = ∑ i, c i • ph0 i (pu0 i D) := by
    intro D
    simp only [Γ, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, AddMonoidHom.comp_apply]
    rfl
  have hΓdeg : ∀ D : HDiv k Fk, D.deg = 0 → (Γ D).deg = 0 := by
    intro D hD
    show degHom k Fk' (Γ D) = 0
    rw [hΓ, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_zsmul]
    have := cg_of k Fk (E i) Fk' (hF) (hE i) hF' (a i) (b i) D (pu0 i D) (ph0 i (pu0 i D))
      (hpu0 i D) (hph0 i _) hD
    rw [show (degHom k Fk') (ph0 i (pu0 i D)) = HDiv.deg (ph0 i (pu0 i D)) from rfl, this, smul_zero]
  let ρ : HDiv k Fk →+ HDiv k Fk :=
    AddMonoidHom.id _ - (zmultiplesHom _ (Finsupp.single q₀ (1 : ℤ))).comp (degHom k Fk)
  have hρ : ∀ D, ρ D = D - D.deg • Finsupp.single q₀ (1 : ℤ) := fun D => rfl
  have hρdeg : ∀ D, (ρ D).deg = 0 := by
    intro D
    rw [hρ, hdegF, map_sub, map_zsmul, ← hdegF, ← hdegF, hsg, smul_eq_mul, mul_one, sub_self]
  have h1 : ∀ D, (Finsupp.mapDomain.addMonoidHom e).comp ρ D ∈ B.DegreeZeroDivisors Ω C.F := by
    intro D
    show HDiv.deg (Finsupp.mapDomain e (ρ D)) = 0
    rw [hde, hρdeg]
  have h2 : ∀ D, (Finsupp.mapDomain.addMonoidHom e').comp (Γ.comp ρ) D ∈ B.DegreeZeroDivisors Ω C'.F := by
    intro D
    show HDiv.deg (Finsupp.mapDomain e' (Γ (ρ D))) = 0
    rw [hde', hΓdeg _ (hρdeg D)]
  let ψ₁ := ((Finsupp.mapDomain.addMonoidHom e).comp ρ).codRestrict (B.DegreeZeroDivisors Ω C.F) h1
  let ψ₂ := ((Finsupp.mapDomain.addMonoidHom e').comp (Γ.comp ρ)).codRestrict (B.DegreeZeroDivisors Ω C'.F) h2
  let φ₁ : HDiv k Fk →+ ThetaQuotientGroup T' :=
    (p ^ n • u).comp ((QuotientAddGroup.mk' T.Λ).comp (iJ.symm.toAddMonoidHom.comp ψ₁))
  let φ₂ : HDiv k Fk →+ ThetaQuotientGroup T' := (QuotientAddGroup.mk' T'.Λ).comp (iJ'.symm.toAddMonoidHom.comp ψ₂)
  have hφ : φ₁ = φ₂ := by
    apply Finsupp.addHom_ext
    intro v m
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul]
    congr 1
    have hs : ρ (Finsupp.single v 1) = Finsupp.single v 1 - Finsupp.single q₀ 1 := by
      rw [hρ, hsg, one_smul]
    show p ^ n • u (cl T (iJ.symm (ψ₁ (Finsupp.single v 1)))) =
      cl T' (iJ'.symm (ψ₂ (Finsupp.single v 1)))
    refine hPt v q₀ (fun i => pu0 i (ρ (Finsupp.single v 1)))
      (fun i => ph0 i (pu0 i (ρ (Finsupp.single v 1)))) (iJ.symm (ψ₁ (Finsupp.single v 1)))
      (iJ'.symm (ψ₂ (Finsupp.single v 1))) ?_ ?_ ?_
    · rw [AddEquiv.apply_symm_apply, ← hs]; rfl
    · intro i; rw [← hs]; exact ⟨hpu0 i _, hph0 i _⟩
    · rw [AddEquiv.apply_symm_apply, ← hΓ]; rfl
  intro D D' D'' X X' hX hPP hX'
  have hD0 : D.deg = 0 := by
    rw [← hde, ← hX]; exact (iJ X).2
  have hρD : ρ D = D := by rw [hρ, hD0, zero_smul, sub_zero]
  have hD' : ∀ i, D' i = pu0 i D := fun i => hpuU i (hPP i).1
  have hD'' : ∀ i, D'' i = ph0 i (pu0 i D) := fun i =>
    eq_of_Ph_of_Ph (b i) (hPP i).2 (by rw [← hD' i]; exact hph0 i _)
  have hXe : X = iJ.symm (ψ₁ D) := by
    rw [AddEquiv.eq_symm_apply]
    apply Subtype.ext
    rw [hX]; show _ = Finsupp.mapDomain e (ρ D); rw [hρD]
  have hXe' : X' = iJ'.symm (ψ₂ D) := by
    rw [AddEquiv.eq_symm_apply]
    apply Subtype.ext
    rw [hX']; show _ = Finsupp.mapDomain e' (Γ (ρ D)); rw [hρD, hΓ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hD'' i]
  have := DFunLike.congr_fun hφ D
  rw [hXe, hXe']
  exact this

end PadicSections.G.ZarhinThetaJacobians
