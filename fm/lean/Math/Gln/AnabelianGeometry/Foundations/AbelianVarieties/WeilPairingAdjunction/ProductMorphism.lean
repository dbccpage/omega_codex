import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section P

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem jInl_add_jInr_class_eq_class_prod (T T' : ThetaVarietyData K Ω) (y : T.M) (y' : T'.M) :
    ZarhinThetaJacobians.jInl T T' (ZarhinThetaJacobians.cl T y) + ZarhinThetaJacobians.jInr T T' (ZarhinThetaJacobians.cl T' y') =
      ZarhinThetaJacobians.cl (T.prod T') (show (T.prod T').M from (y, y')) := by
  have l1 : ZarhinThetaJacobians.jInl T T' (ZarhinThetaJacobians.cl T y) = ZarhinThetaJacobians.cl (T.prod T') (show (T.prod T').M from (y, 0)) := rfl
  have l2 : ZarhinThetaJacobians.jInr T T' (ZarhinThetaJacobians.cl T' y') = ZarhinThetaJacobians.cl (T.prod T') (show (T.prod T').M from (0, y')) := rfl
  rw [l1, l2, ← QuotientAddGroup.mk_add]
  congr 1
  exact Prod.ext (add_zero y) (zero_add y')

theorem class_eq_of_prod_class_eq (T T' : ThetaVarietyData K Ω)
    (x : ZarhinThetaJacobians.ThetaQuotientGroup T) (x' : ZarhinThetaJacobians.ThetaQuotientGroup T') (y : T.M) (y' : T'.M)
    (h : ZarhinThetaJacobians.jInl T T' x + ZarhinThetaJacobians.jInr T T' x' = ZarhinThetaJacobians.cl (T.prod T') (show (T.prod T').M from (y, y'))) :
    x = ZarhinThetaJacobians.cl T y ∧ x' = ZarhinThetaJacobians.cl T' y' := by
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y₀', rfl⟩ := QuotientAddGroup.mk_surjective x'
  have e := jInl_add_jInr_class_eq_class_prod T T' y₀ y₀'
  rw [e] at h
  have hm := (QuotientAddGroup.eq).1 h
  have hm' := AddSubgroup.mem_prod.1 hm
  exact ⟨(QuotientAddGroup.eq).2 hm'.1, (QuotientAddGroup.eq).2 hm'.2⟩

theorem latticePairing_prod (T T' : ThetaVarietyData K Ω) (y : (T.prod T').M) (X : (T.prod T').M)
    (h1 : y.1 ∈ T.Λ) (h2 : y.2 ∈ T'.Λ) :
    (T.prod T').χx y X = T.χx y.1 X.1 * T'.χx y.2 X.2 := by
  have hy : y ∈ (T.prod T').Λ := AddSubgroup.mem_prod.2 ⟨h1, h2⟩
  unfold ThetaVarietyData.χx
  rw [dif_pos hy, dif_pos h1, dif_pos h2]
  rfl

theorem prod_mem_tn_iff (T T' : ThetaVarietyData K Ω) (n : ℕ) (A : T.M) (A' : T'.M) :
    (show (T.prod T').M from (A, A')) ∈ (T.prod T').TorsionPreimageSubgroup n ↔ A ∈ T.TorsionPreimageSubgroup n ∧ A' ∈ T'.TorsionPreimageSubgroup n := by
  show (n • (A, A') : T.M × T'.M) ∈ T.Λ.prod T'.Λ ↔ n • A ∈ T.Λ ∧ n • A' ∈ T'.Λ
  rw [Prod.smul_mk]
  exact AddSubgroup.mem_prod

theorem weilPairing_prod (T T' : ThetaVarietyData K Ω) (n : ℕ) (A B : T.M) (A' B' : T'.M)
    (hA : A ∈ T.TorsionPreimageSubgroup n) (hB : B ∈ T.TorsionPreimageSubgroup n) (hA' : A' ∈ T'.TorsionPreimageSubgroup n) (hB' : B' ∈ T'.TorsionPreimageSubgroup n) :
    (T.prod T').ee n (show (T.prod T').M from (A, A')) (show (T.prod T').M from (B, B')) =
      T.ee n A B * T'.ee n A' B' := by
  have e1 : (T.prod T').χx (n • (show (T.prod T').M from (A, A'))) (show (T.prod T').M from (B, B')) =
      T.χx (n • A) B * T'.χx (n • A') B' :=
    latticePairing_prod T T' (n • (show (T.prod T').M from (A, A'))) (show (T.prod T').M from (B, B')) hA hA'
  have e2 : (T.prod T').χx (n • (show (T.prod T').M from (B, B'))) (show (T.prod T').M from (A, A')) =
      T.χx (n • B) A * T'.χx (n • B') A' :=
    latticePairing_prod T T' (n • (show (T.prod T').M from (B, B'))) (show (T.prod T').M from (A, A')) hB hB'
  unfold ThetaVarietyData.ee
  rw [e1, e2]
  exact mul_div_mul_comm _ _ _ _

end P

section M

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem morphism_prod (C : Cv K Ω) (T T' : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T')
    (hπ : Mor k C T π) (hπ' : Mor k C T' π') :
    Mor k C (T.prod T') (fun V => ZarhinThetaJacobians.jInl T T' (π V) + ZarhinThetaJacobians.jInr T T' (π' V)) := by
  rintro V ⟨y, y'⟩ h
  obtain ⟨h1, h2⟩ := class_eq_of_prod_class_eq T T' _ _ y y' h
  obtain ⟨a1, b1, c1⟩ := hπ V y h1
  obtain ⟨a2, b2, c2⟩ := hπ' V y' h2
  refine ⟨sup_le a1 a2, fun σ hσ => ?_, fun s u rd rp hs hR => ?_⟩
  · show ZarhinThetaJacobians.jInl T T' (π (C.gp σ V)) + ZarhinThetaJacobians.jInr T T' (π' (C.gp σ V)) = _
    rw [b1 σ hσ, b2 σ hσ, jInl_add_jInr_class_eq_class_prod]
    rfl
  · show ZarhinThetaJacobians.jInl T T' (π (rp V)) + ZarhinThetaJacobians.jInr T T' (π' (rp V)) = _
    rw [c1 s u rd rp hs hR, c2 s u rd rp hs hR, jInl_add_jInr_class_eq_class_prod]
    rfl

end M

end PadicSections.G.Mv
