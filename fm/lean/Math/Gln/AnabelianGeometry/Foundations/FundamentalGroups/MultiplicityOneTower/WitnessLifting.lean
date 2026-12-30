import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.PowerActsTrivially
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Restriction

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace NextLevelWitnessLift
open B FrattiniFrame MultiplicityOne₂ KernelFrattiniClosed

section gen
variable {A₁ B₁ : Type} [Group A₁] [TopologicalSpace A₁] [IsTopologicalGroup A₁]
  [Group B₁] [TopologicalSpace B₁] [IsTopologicalGroup B₁]

theorem map_topologicalClosure_zpowers₃ (φ : A₁ ≃ₜ* B₁) (a : A₁) :
    (Subgroup.zpowers a).topologicalClosure.map φ.toMulEquiv.toMonoidHom =
      (Subgroup.zpowers (φ a)).topologicalClosure := by
  rw [closure_map, MonoidHom.map_zpowers]
  rfl

theorem map_conj (φ : A₁ ≃ₜ* B₁) (H : Subgroup A₁) (w : A₁) :
    (H.map (MulAut.conj w).toMonoidHom).map φ.toMulEquiv.toMonoidHom =
      (H.map φ.toMulEquiv.toMonoidHom).map (MulAut.conj (φ w)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [map_mul, map_inv]
  rfl
end gen

section fld
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem alg_coe (S : Set (HPlace k L)) (a : L) :
    ((algebraMap L (twT k L A l S) a : twT k L A l S) : A) = algebraMap L A a := rfl

theorem phFix_of {S S' : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S)
    (ph' : twT k L A l S' ≃+* twT k L A l S')
    (h : ∀ a : L, (ph' (algebraMap L _ a) : A) = (ph (algebraMap L _ a) : A)) (x : HPlace k L)
    (hx : CurveTraceFormula.phFix ph x) : CurveTraceFormula.phFix ph' x := by
  intro a b hab
  apply hx
  apply Subtype.ext
  rw [← h a, hab, alg_coe, alg_coe]

theorem phL_of {S S' : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S)
    (ph' : twT k L A l S' ≃+* twT k L A l S')
    (h : ∀ a : L, (ph' (algebraMap L _ a) : A) = (ph (algebraMap L _ a) : A)) (a b : L)
    (hab : ph (algebraMap L _ a) = algebraMap L _ b) : ph' (algebraMap L _ a) = algebraMap L _ b := by
  apply Subtype.ext
  rw [h a, hab, alg_coe, alg_coe]

theorem phFix_keeps {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S) (y : HPlace k L)
    (W : towerPlace k L A l S) (hl : CurveTraceFormula.lies W y) (hk : CurveTraceFormula.keeps ph 1 W) : CurveTraceFormula.phFix ph y := by
  intro a b hab
  have h1 : ∀ c : L, c ∈ y.1 ↔ algebraMap L _ c ∈ W.1 := by
    intro c; rw [← hl]; rfl
  rw [h1, h1, ← hab, ← hk (algebraMap L _ a)]
  rfl

theorem hyp_insert {S : Set (HPlace k L)} (y : HPlace k L) (hy : y ∉ S) (h : twHypS S) :
    twHypS (insert y S) := by
  refine ⟨h.1.insert y, fun g hg => ?_⟩
  have h1 := h.2 g hg
  rw [Set.ncard_insert_of_notMem hy h.1]
  push_cast
  omega
end fld


section lift
variable {l n : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {Qm G : Type} [Group Qm] [Group G]
  [TopologicalSpace G] {V : FramedCuspidalLevel C n Qm G} {X : VirtualCurveGroupData l} {e0 : X.DD}
variable (J : NextLevelData.In V X e0)


theorem map_al₁ {i : I} {S' : Set (HPlace (C i).k (C i).L)} (d : X.DD)
    (ed : (X.full d).D.E ≃ₜ* towerGaloisGroup₂ (C i).k (C i).L (C i).A l S') (alp : (X.full d).D.E ≃ₜ* (X.full e0).D.E)
    (H : Subgroup (towerGaloisGroup₂ (C i).k (C i).L (C i).A l S')) :
    H.map (ed.symm.trans (alp.trans J.groupEquivNextLevelKernel)).toMulEquiv.toMonoidHom =
      ((H.map ed.symm.toMulEquiv.toMonoidHom).map alp.toMulEquiv.toMonoidHom).map J.groupEquivNextLevelKernel.toMulEquiv.toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]; rfl

theorem cusp_last {i : I} {S' : Set (HPlace (C i).k (C i).L)} (d : X.DD)
    (ed : (X.full d).D.E ≃ₜ* towerGaloisGroup₂ (C i).k (C i).L (C i).A l S') (alp : (X.full d).D.E ≃ₜ* (X.full e0).D.E)
    (W : towerPlace (C i).k (C i).L (C i).A l S')
    (hst : twStab W = (Subgroup.zpowers (ed (X.full d).D.de)).topologicalClosure)
    (hnone : (generatorClosedSubgroup (X.full d).D none).map alp.toMulEquiv.toMonoidHom = generatorClosedSubgroup (X.full e0).D none) :
    (twStab W).map (ed.symm.trans (alp.trans J.groupEquivNextLevelKernel)).toMulEquiv.toMonoidHom =
      MulAut.conj (1 : J.π₁.ker) • GenusZeroNumberField.KernelMarkedClosure J.π₁.ker J.c₁ (Fin.last n) := by
  rw [map_al₁ J d ed alp, hst, map_topologicalClosure_zpowers₃, ContinuousMulEquiv.symm_apply_apply]
  have h1 : (Subgroup.zpowers (X.full d).D.de).topologicalClosure = generatorClosedSubgroup (X.full d).D none := rfl
  rw [h1, hnone, map_one, one_smul, GenusZeroNumberField.KernelMarkedClosure, ← NextLevelData.In.closure_zpowers_eq_map_generatorClosedSubgroup]
  congr 2
  simp [NextLevelData.In.c₁, sdGen]

theorem cusp_cast {i : I} {S' : Set (HPlace (C i).k (C i).L)} (d : X.DD)
    (ed : (X.full d).D.E ≃ₜ* towerGaloisGroup₂ (C i).k (C i).L (C i).A l S') (alp : (X.full d).D.E ≃ₜ* (X.full e0).D.E)
    (hover : vcOver X e0 d alp) (hr : (X.full d).D.r = n) (j : Fin n)
    (Wc : towerPlace (C i).k (C i).L (C i).A l S')
    (hst : twStab Wc = (Subgroup.zpowers (ed ((X.full d).D.c (Fin.cast hr.symm j)))).topologicalClosure) :
    ∃ f : J.π₁.ker, (twStab Wc).map (ed.symm.trans (alp.trans J.groupEquivNextLevelKernel)).toMulEquiv.toMonoidHom =
      MulAut.conj f • GenusZeroNumberField.KernelMarkedClosure J.π₁.ker J.c₁ j.castSucc := by
  obtain ⟨w, hw⟩ := hover.2 (Fin.cast J.hn.symm j)
  refine ⟨J.groupEquivNextLevelKernel w, ?_⟩
  rw [map_al₁ J d ed alp, hst, map_topologicalClosure_zpowers₃, ContinuousMulEquiv.symm_apply_apply]
  have h1 : (Subgroup.zpowers ((X.full d).D.c (Fin.cast hr.symm j))).topologicalClosure =
      generatorClosedSubgroup (X.full d).D (some (Fin.cast (X.hr d).symm (Fin.cast J.hn.symm j))) := by
    rw [generatorClosedSubgroup]; rfl
  rw [h1, hw, map_conj, Subgroup.pointwise_smul_def, GenusZeroNumberField.KernelMarkedClosure]
  congr 1
  have hc : J.c₁ j.castSucc = J.groupEquivNextLevelKernel (sdGen (X.full e0).D (some (Fin.cast (X.hr e0).symm (Fin.cast J.hn.symm j)))) := by
    simp [NextLevelData.In.c₁, sdGen]
  rw [hc, NextLevelData.In.closure_zpowers_eq_map_generatorClosedSubgroup]

theorem conj_cl {i : I} {S' : Set (HPlace (C i).k (C i).L)} (d : X.DD)
    (ed : (X.full d).D.E ≃ₜ* towerGaloisGroup₂ (C i).k (C i).L (C i).A l S') (alp : (X.full d).D.E ≃ₜ* (X.full e0).D.E)
    (e' : J.E') (he3 : ∀ x : (X.full e0).D.E,
        (J.iF (alp ((X.full d).rho 1 1 (alp.symm x))) : J.E') = e' * (J.iF x : J.E') * e'⁻¹)
    (php : twT (C i).k (C i).L (C i).A l S' ≃+* twT (C i).k (C i).L (C i).A l S')
    (hconj : ∀ g g', twIsConj php (ed g) (ed g') → (X.full d).rho 1 1 g = g') :
    ∀ σ σ', twIsConj php σ σ' → (((ed.symm.trans (alp.trans J.groupEquivNextLevelKernel)) σ' : J.π₁.ker) : J.E') =
      e' * ((ed.symm.trans (alp.trans J.groupEquivNextLevelKernel)) σ : J.E') * e'⁻¹ := by
  intro σ σ' h
  have h2 := hconj (ed.symm σ) (ed.symm σ') (by
    rw [ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]; exact h)
  have h3 := he3 (alp (ed.symm σ))
  rw [ContinuousMulEquiv.symm_apply_apply, h2] at h3
  show (J.groupEquivNextLevelKernel (alp (ed.symm σ')) : J.E') = e' * (J.groupEquivNextLevelKernel (alp (ed.symm σ)) : J.E') * e'⁻¹
  rw [NextLevelData.In.coe_kernel_equiv_apply, NextLevelData.In.coe_kernel_equiv_apply]
  exact h3

theorem nu_cl {i : I} {S : Set (HPlace (C i).k (C i).L)} (y : HPlace (C i).k (C i).L) (d : X.DD)
    (ed : (X.full d).D.E ≃ₜ* towerGaloisGroup₂ (C i).k (C i).L (C i).A l (insert y S))
    (alp : (X.full d).D.E ≃ₜ* (X.full e0).D.E) (hover : vcOver X e0 d alp)
    (eb : DatumQuotientGroup (X.full d).D ≃ₜ* towerGaloisGroup₂ (C i).k (C i).L (C i).A l S)
    (al : towerGaloisGroup₂ (C i).k (C i).L (C i).A l S ≃ₜ* V.π.ker)
    (hmark : ∀ g, J.ι (X.mark d g : X.E) = (al (eb g) : V.E))
    (hD1 : ∀ (g : (X.full d).D.E) (t : twT (C i).k (C i).L (C i).A l S)
      (t' : twT (C i).k (C i).L (C i).A l (insert y S)), (t' : (C i).A) = (t : (C i).A) →
      ((eb (g : DatumQuotientGroup (X.full d).D) t : twT (C i).k (C i).L (C i).A l S) : (C i).A) =
        ((ed g t' : twT (C i).k (C i).L (C i).A l (insert y S)) : (C i).A)) :
    ∀ σ₁ σ, FrattiniFrame.IsRes l σ₁ σ → J.nu₁ ((ed.symm.trans (alp.trans J.groupEquivNextLevelKernel)) σ₁) = V.nu (al σ) := by
  intro σ₁ σ hres
  have heb : eb (sdPi _ (ed.symm σ₁)) = σ := by
    apply AlgEquiv.ext
    intro t
    apply Subtype.ext
    let t' : twT (C i).k (C i).L (C i).A l (insert y S) :=
      ⟨t.1, RestrictionTransport.unramifiedTower_mono_of_subset l (Set.subset_insert y S) t.2⟩
    rw [hD1 (ed.symm σ₁) t t' rfl, ContinuousMulEquiv.apply_symm_apply]
    exact (hres t t' rfl).symm
  have h1 : J.groupEquivNextLevelKernel.symm ((ed.symm.trans (alp.trans J.groupEquivNextLevelKernel)) σ₁) = alp (ed.symm σ₁) := by
    show J.groupEquivNextLevelKernel.symm (J.groupEquivNextLevelKernel (alp (ed.symm σ₁))) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  rw [NextLevelData.In.nu₁_apply, h1, hover.1 (ed.symm σ₁)]
  congr 1
  apply Subtype.ext
  rw [NextLevelData.In.ιF_val]
  simp only [markingTransitionEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply]
  rw [hmark, heb]

theorem lift (i : I) (S : Set (HPlace (C i).k (C i).L)) (lab : Fin n → HPlace (C i).k (C i).L) (Q : ℕ)
    (al : towerGaloisGroup₂ (C i).k (C i).L (C i).A l S ≃ₜ* V.π.ker)
    (ph : twT (C i).k (C i).L (C i).A l S ≃+* twT (C i).k (C i).L (C i).A l S) (e : V.E)
    (hW : FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e) (y : HPlace (C i).k (C i).L) (hy : y ∉ S)
    (hk : ∃ W, CurveTraceFormula.lies W y ∧ CurveTraceFormula.keeps ph 1 W) :
    ∃ al₁ ph₁ e₁, FrobeniusMarkingWitness J.π₁ J.c₁ (C i) (insert y S) (Fin.snoc lab y) Q al₁ ph₁ e₁ ∧ J.π₁ e₁ = e ∧
      (∀ σ₁ σ, FrattiniFrame.IsRes l σ₁ σ → J.nu₁ (al₁ σ₁) = V.nu (al σ)) ∧
      ∀ a b : (C i).L, ph (algebraMap _ _ a) = algebraMap _ _ b → ph₁ (algebraMap _ _ a) = algebraMap _ _ b := by
  obtain ⟨d, eb, hde, hPk, hmark⟩ := J.hD i S lab Q al ph e hW y hy hk
  obtain ⟨z, W, Wc, ed, php, hr, hHyp, hDat, hlies, hFrob, -, hagree, hconj, -, -⟩ := hPk
  obtain ⟨alp, hover, hnone, e', he1, -, he3⟩ := J.h9 d
  obtain ⟨Wy, hWy, hWk⟩ := hk
  have hA : ∀ a : (C i).L, (php (algebraMap _ _ a) : (C i).A) = (ph (algebraMap _ _ a) : (C i).A) :=
    fun a => hagree _ _ ((alg_coe _ a).trans (alg_coe _ a).symm)
  let al₁ : towerGaloisGroup₂ (C i).k (C i).L (C i).A l (insert y S) ≃ₜ* J.π₁.ker := ed.symm.trans (alp.trans J.groupEquivNextLevelKernel)
  have hal₁ : ∀ σ, al₁ σ = J.groupEquivNextLevelKernel (alp (ed.symm σ)) := fun σ => rfl
  refine ⟨al₁, php, e', ⟨?_, ?_, hyp_insert y hy hW.2.2.1, hFrob, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd (hW.2.1 ▸ ⟨b, hab.symm⟩ : y ∈ S) hy
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd (hW.2.1 ▸ ⟨a, hab⟩ : y ∈ S) hy
      | cast b =>
        simp only [Fin.snoc_castSucc] at hab
        rw [hW.1 hab]
  · rw [Fin.range_snoc, hW.2.1]
  · intro j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact phFix_of ph php hA y (phFix_keeps ph y Wy hWy hWk)
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact phFix_of ph php hA _ (hW.2.2.2.2.1 j)
  · intro j
    induction j using Fin.lastCases with
    | last =>
      refine ⟨W, ?_, 1, cusp_last J d ed alp W hDat.2.2.2.1 hnone⟩
      rw [Fin.snoc_last]; exact hHyp.2.2.2.1
    | cast j =>
      refine ⟨Wc (Fin.cast hr.symm j), ?_, cusp_cast J d ed alp hover hr j _ (hDat.2.2.2.2.1 _)⟩
      rw [Fin.snoc_castSucc]
      have := hlies (Fin.cast hr.symm j)
      simpa using this
  · exact conj_cl J d ed alp e' he3 php hconj
  · rw [NextLevelData.In.π₁_apply, he1, hde]
  · exact nu_cl J y d ed alp hover eb al hmark hDat.1
  · intro a b hab
    exact phL_of ph php hA a b hab

end lift

end NextLevelWitnessLift
end G
end PadicSections
