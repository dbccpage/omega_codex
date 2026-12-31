import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalLevelHeckeOperator
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} (D : Datum B)

theorem pPart_one : pPart D 1 = 1 := funext fun _ => map_one _
theorem pPart_mul (a b : FiniteAdelicGL₁₁ D) : pPart D (a * b) = pPart D a * pPart D b := funext fun _ => map_mul _ _ _

section sc
variable {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A]
  [Algebra O A]

theorem scaledAction_baseChange_apply (r : Ql B.p) (a b : PadicGeneralLinearProduct D) (ha : ∀ y ∈ Lt, (r • WeylModulePadicRepresentation W a) y ∈ Lt) (hb : ∀ y ∈ Lt, WeylModulePadicRepresentation W b y ∈ Lt)
    (m : TensorProduct O A Lt) :
    scAct D Lt A r a (LinearMap.baseChange A (((WeylModulePadicRepresentation W b).restrictScalars O).restrict hb) m) = scAct D Lt A r (a * b) m := by
  have hab : ∀ y ∈ Lt, (r • WeylModulePadicRepresentation W (a * b)) y ∈ Lt := fun y hy => by
    have := ha _ (hb y hy)
    rw [map_mul]
    simpa [LinearMap.smul_apply, Module.End.mul_apply] using this
  unfold scAct
  rw [dif_pos ha, dif_pos hab, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  congr 2
  ext x
  show r • WeylModulePadicRepresentation W a (WeylModulePadicRepresentation W b x) = r • WeylModulePadicRepresentation W (a * b) x
  rw [map_mul]
  rfl

theorem baseChange_scaledAction_apply (r : Ql B.p) (a b : PadicGeneralLinearProduct D) (ha : ∀ y ∈ Lt, (r • WeylModulePadicRepresentation W a) y ∈ Lt) (hb : ∀ y ∈ Lt, WeylModulePadicRepresentation W b y ∈ Lt)
    (m : TensorProduct O A Lt) :
    LinearMap.baseChange A (((WeylModulePadicRepresentation W b).restrictScalars O).restrict hb) (scAct D Lt A r a m) = scAct D Lt A r (b * a) m := by
  have hba : ∀ y ∈ Lt, (r • WeylModulePadicRepresentation W (b * a)) y ∈ Lt := fun y hy => by
    have := hb _ (ha y hy)
    rw [map_mul]
    simpa [LinearMap.smul_apply, Module.End.mul_apply, map_smul] using this
  unfold scAct
  rw [dif_pos ha, dif_pos hba, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  congr 2
  ext x
  show WeylModulePadicRepresentation W b (r • WeylModulePadicRepresentation W a x) = r • WeylModulePadicRepresentation W (b * a) x
  rw [map_mul, map_smul]
  rfl

theorem twAct_eq {U : Type} (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) (u : U) (hu : ∀ y ∈ Lt, WeylModulePadicRepresentation W (act u) y ∈ Lt) :
    twAct Lt A act ε u = (ε u : A) • LinearMap.baseChange A (((WeylModulePadicRepresentation W (act u)).restrictScalars O).restrict hu) := by
  unfold twAct
  rw [dif_pos hu]

theorem twRep_eq {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) (H : TwIsAct Lt A act ε) (u : U) :
    twRep Lt A act ε u = (ε u : A) • LinearMap.baseChange A (((WeylModulePadicRepresentation W (act u)).restrictScalars O).restrict (H.1 u)) := by
  unfold twRep
  rw [dif_pos ⟨H.2.1, H.2.2⟩]
  exact twAct_eq D Lt A act ε u (H.1 u)

theorem eps_one_gen {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) (H : TwIsAct Lt A act ε) (h1 : act 1 = 1)
    (m : TensorProduct O A Lt) : (ε 1 : A) • m = m := by
  have h := LinearMap.congr_fun H.2.1 m
  rw [twAct_eq D Lt A act ε 1 (H.1 1)] at h
  have hid : ((WeylModulePadicRepresentation W (act 1)).restrictScalars O).restrict (H.1 1) = LinearMap.id := by
    ext x
    simp [h1]
  rw [hid, LinearMap.baseChange_id] at h
  simpa using h
end sc

section rep
variable (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)

theorem coefficientModuleRep_eq (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1))
    (u : LevelSubgroup D n cc) : coefficientModuleRep D c W0 n 𝔞 cc u = ((inverseNebentypus D c n 𝔞 u.1 : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) •
      LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (H.1 u)) := by
  exact twRep_eq D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) _ _ H u

theorem inverseNebentypus_congr {u u' : FiniteAdelicGL₁₁ D} (h : ∀ w, (D.LiesAbovePlaceSet₂ D.P w ∨ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) → atW D w u = atW D w u') :
    inverseNebentypus D c n 𝔞 u = inverseNebentypus D c n 𝔞 u' := by
  have h1 : normDetCharacter D u = normDetCharacter D u' := by
    unfold normDetCharacter
    refine finprod_congr fun w => finprod_congr fun hw => ?_
    rw [h w (Or.inl hw)]
  have h2 : logLowerBlockDet D n u = logLowerBlockDet D n u' := by
    unfold logLowerBlockDet
    refine finprod_congr fun w => finprod_congr fun hw => ?_
    rw [h w (Or.inr hw)]
  simp only [inverseNebentypus, h1, h2]

theorem eps_one (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1))
    (m : LatticeCoefficientModule D c W0 n 𝔞) : ((inverseNebentypus D c n 𝔞 1 : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • m = m := by
  exact eps_one_gen D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) _ _ H (pPart_one D) m
end rep

section reindex
variable {c : Coef B} {W0 : BasicWeightData D}

def Valid (hh : RamifiedHeckeFunction D c W0) (Rs : Finset (FiniteAdelicGL₁₁ D)) : Prop :=
  (∀ x ∈ Rs, hh.h x ≠ 0) ∧ ∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D

theorem h_left (hh : RamifiedHeckeFunction D c W0) {s : FiniteAdelicGL₁₁ D} (hs : s ∈ LocalLevelProductSet D) (x : FiniteAdelicGL₁₁ D) : hh.h (s * x) = hh.h x := by
  have := hh.binv x s 1 hs (TameLocalLevelSubgroup D).one_mem
  rwa [mul_one] at this

theorem sum_reindex {M : Type} [AddCommMonoid M] (hh : RamifiedHeckeFunction D c W0) {Rs Rs' : Finset (FiniteAdelicGL₁₁ D)} (hRs : Valid D hh Rs)
    (hRs' : Valid D hh Rs') {s : FiniteAdelicGL₁₁ D} (hs : s ∈ LocalLevelProductSet D) (F G : FiniteAdelicGL₁₁ D → M)
    (hFG : ∀ x ∈ Rs, ∀ x' ∈ Rs', x'⁻¹ * (s * x) ∈ LocalLevelProductSet D → F x = G x') : ∑ x ∈ Rs, F x = ∑ x ∈ Rs', G x := by
  have hex : ∀ x ∈ Rs, ∃ x', x' ∈ Rs' ∧ x'⁻¹ * (s * x) ∈ LocalLevelProductSet D := fun x hx =>
    (hRs'.2 (s * x) (by rw [h_left D hh hs]; exact hRs.1 x hx)).exists
  choose! σ hσ using hex
  refine Finset.sum_bij (fun x _ => σ x) (fun x hx => (hσ x hx).1) ?_ ?_
    (fun x hx => hFG x hx (σ x) (hσ x hx).1 (hσ x hx).2)
  · intro x1 h1 x2 h2 he
    have a1 := (hσ x1 h1).2
    have a2 := (hσ x2 h2).2
    rw [he] at a1
    have hm : x1⁻¹ * x2 ∈ LocalLevelProductSet D := by
      have := (TameLocalLevelSubgroup D).mul_mem ((TameLocalLevelSubgroup D).inv_mem a1) a2
      have e : ((σ x2)⁻¹ * (s * x1))⁻¹ * ((σ x2)⁻¹ * (s * x2)) = x1⁻¹ * x2 := by group
      rw [e] at this
      exact this
    obtain ⟨z, -, hz⟩ := hRs.2 x2 (hRs.1 x2 h2)
    have e1 := hz x2 ⟨h2, by rw [inv_mul_cancel]; exact (TameLocalLevelSubgroup D).one_mem⟩
    have e2 := hz x1 ⟨h1, hm⟩
    rw [e1, e2]
  · intro x' hx'
    obtain ⟨x, ⟨hx, hxm⟩, -⟩ := hRs.2 (s⁻¹ * x') (by rw [h_left D hh ((TameLocalLevelSubgroup D).inv_mem hs)]; exact hRs'.1 x' hx')
    refine ⟨x, hx, ?_⟩
    obtain ⟨z, -, hz⟩ := hRs'.2 (s * x) (by rw [h_left D hh hs]; exact hRs.1 x hx)
    have e1 := hz (σ x) (hσ x hx)
    have e2 : x' = z := by
      refine hz x' ⟨hx', ?_⟩
      have := (TameLocalLevelSubgroup D).inv_mem hxm
      have e : (x⁻¹ * (s⁻¹ * x'))⁻¹ = x'⁻¹ * (s * x) := by group
      rw [e] at this
      exact this
    rw [e1, e2]
end reindex

end ArtinGaloisProofs.LocalLevelHeckeOperator
