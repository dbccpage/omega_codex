import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem swH_of (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf) (hKtg : Ktg) : SwH := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C' hC' T' Φ d η i' hJd _hT' π hπ
  have hD : ∀ a : T.M, ∃ D : C'.Dv, HasThetaPullbackDatum C' T π a D := fun a => by
    obtain ⟨D, -, e, he, -⟩ := hKta p K k Ω hp hU C' hC' h T hT π hπ a
    exact ⟨D, e, he⟩
  choose D hD using hD
  have hD0 : ∀ a, D a ∈ B.DegreeZeroDivisors Ω C'.F := fun a =>
    (AddMonoidHom.mem_ker).mpr (hKtb p K k Ω hp hU C' hC' h T hT π hπ a (D a) (hD a)).1
  let f : T.M → ZarhinThetaJacobians.ThetaQuotientGroup T' := fun a => ZarhinThetaJacobians.cl T' (i'.symm ⟨D a, hD0 a⟩)
  have hspec : ∀ a X', f a = ZarhinThetaJacobians.cl T' X' ↔ HasThetaPullbackDatum C' T π a (i' X' : C'.Dv) := by
    intro a X'
    rw [(hKtb p K k Ω hp hU C' hC' h T hT π hπ a (D a) (hD a)).2]
    show ZarhinThetaJacobians.cl T' (i'.symm ⟨D a, hD0 a⟩) = ZarhinThetaJacobians.cl T' X' ↔ _
    rw [QuotientAddGroup.eq, hJd.2.2.2.2.1, map_add, map_neg, AddEquiv.apply_symm_apply]
    have e : ((-⟨D a, hD0 a⟩ + i' X' : B.DegreeZeroDivisors Ω C'.F) : C'.Dv) = -(D a - (i' X' : C'.Dv)) := by
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]; abel
    rw [e, neg_mem_iff]
  have hker : ∀ a ∈ T.Λ, f a = 0 := fun a ha => by
    have h1 := (hspec a 0).mpr (by simpa using hKtf p K k Ω hp hU C' hC' h T hT π hπ a (Or.inl ha))
    simpa using h1
  have hadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    obtain ⟨e1, c1, h1⟩ := hD a
    obtain ⟨e2, c2, h2⟩ := hD b
    obtain ⟨e3, h3⟩ := hKtc p K k Ω hp hU C' hC' h T hT π hπ a b (D a) (D b) e1 e2 c1 c2 h1 h2
    have hk : HasThetaPullbackDatum C' T π (a + b) (D a + D b) := ⟨e3, _, h3⟩
    have e : f a + f b = ZarhinThetaJacobians.cl T' (i'.symm ⟨D a, hD0 a⟩ + i'.symm ⟨D b, hD0 b⟩) := rfl
    rw [e, hspec, map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact hk
  let F : T.M →+ ZarhinThetaJacobians.ThetaQuotientGroup T' :=
    { toFun := f, map_zero' := hker 0 T.Λ.zero_mem, map_add' := hadd }
  let v : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T' := QuotientAddGroup.lift T.Λ F (fun a ha => hker a ha)
  have hv : ∀ a, v (ZarhinThetaJacobians.cl T a) = f a := fun a => rfl
  refine ⟨v, ?_, fun a X' => by rw [hv]; exact hspec a X'⟩
  simp only [ZarhinThetaJacobians.Hom, Set.mem_ofPred_eq]
  intro X X' hXX
  rw [hv, hspec] at hXX
  have hg := hKtg p K k Ω hp hU C' hC' h T hT π hπ X _ hXX
  refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
  · rw [hv, hspec, hJd.2.2.2.2.2.1]
    exact hg.1 σ hσ
  · obtain ⟨u, rd, rp, hRj, hred⟩ := hJd.2.2.2.2.2.2.2 s hs
    rw [hv, hspec, hred]
    exact hg.2 s u rd rp hs hRj

end PadicSections.G.Mv
