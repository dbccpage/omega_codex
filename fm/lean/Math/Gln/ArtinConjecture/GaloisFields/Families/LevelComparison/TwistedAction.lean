import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.CoefficientBaseChange
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.DiagonalConjugation
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalElements
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenspaceEmbedding
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}

abbrev IsNebentypusTwistedAction (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ) : Prop :=
  TwIsAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1)

theorem pPart_mul (x y : FiniteAdelicGL₁₁ D) : pPart D (x * y) = pPart D x * pPart D y := funext fun _ => map_mul _ _ _

theorem pPart_one : pPart D (1 : FiniteAdelicGL₁₁ D) = 1 := funext fun _ => map_one _

theorem pPart_inv (x : FiniteAdelicGL₁₁ D) : pPart D x⁻¹ = (pPart D x)⁻¹ := funext fun _ => map_inv _ _

theorem pPart_diagonalEmbedding (γ : GL (Fin D.N) D.K) : pPart D (iK D γ) = diagonalPadicEmbedding D γ :=
  funext fun _ => Units.ext (Matrix.ext fun _ _ => rfl)

theorem latticeBaseChangeMap_twistedAction (ht : IsNebentypusTwistedAction W0 f cc) (u : LevelSubgroup D n cc) (x : LatticeScalarExtension W0 (c := c)) :
    latticeBaseChangeMap W0 (twistedLevelRepAtPoint₂ W0 f cc u x) = ((invNebentypusAtPoint f u.1 : (Ql B.p)ˣ) : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D u.1) (latticeBaseChangeMap W0 x) := by
  have e : twistedLevelRepAtPoint₂ W0 f cc u = twAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1) u := by
    unfold twistedLevelRepAtPoint₂ twRep
    rw [dif_pos ht.2]
    rfl
  rw [e]
  unfold twAct
  rw [dif_pos (ht.1 u), LinearMap.smul_apply, map_smul]
  congr 1
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    rw [LinearMap.baseChange_tmul, latticeBaseChangeMap_tmul₂, latticeBaseChangeMap_tmul₂, map_smul]
    rfl
  | add x y h1 h2 => simp only [map_add, h1, h2]

theorem invNebentypusAtPoint_mul (ht : IsNebentypusTwistedAction W0 f cc) {b : AmbientWeightTensorSpace (WFb W0)} (hb : b ∈ WeylModuleTensorSpan (WFb W0)) (hb0 : b ≠ 0) :
    ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v := by
  intro u hu v hv
  obtain ⟨x, rfl⟩ : b ∈ LinearMap.range (latticeBaseChangeMap W0 (c := c)) := by rw [range_latticeBaseChangeMap]; exact hb
  have e := latticeBaseChangeMap_twistedAction ht (⟨u, hu⟩ * ⟨v, hv⟩) x
  rw [map_mul, Module.End.mul_apply, latticeBaseChangeMap_twistedAction ht, latticeBaseChangeMap_twistedAction ht, map_smul, smul_smul, ← Module.End.mul_apply,
    ← map_mul, ← pPart_mul] at e
  have hne : WeylModulePadicRepresentation (WFb W0) (pPart D (u * v)) (latticeBaseChangeMap W0 x) ≠ 0 := by
    intro h
    have := congrArg (WeylModulePadicRepresentation (WFb W0) (pPart D (u * v))⁻¹) h
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_zero] at this
    exact hb0 this
  exact Units.ext (smul_left_injective _ hne e).symm

theorem invNebentypusAtPoint_inv_smul (ht : IsNebentypusTwistedAction W0 f cc) {b : AmbientWeightTensorSpace (WFb W0)} (hb : b ∈ WeylModuleTensorSpan (WFb W0)) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc) :
    ((invNebentypusAtPoint f u⁻¹ : (Ql B.p)ˣ) : Ql B.p) • b = (((invNebentypusAtPoint f u)⁻¹ : (Ql B.p)ˣ) : Ql B.p) • b := by
  by_cases hb0 : b = 0
  · simp [hb0]
  have hm := invNebentypusAtPoint_mul ht hb hb0
  have h1 : invNebentypusAtPoint f (1 : FiniteAdelicGL₁₁ D) = 1 := by
    have := hm 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have := hm u hu u⁻¹ (inv_mem hu)
  rw [mul_inv_cancel, h1] at this
  rw [eq_inv_of_mul_eq_one_right this.symm]

theorem invNebentypusAtPoint_smul_eq_self {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hl : IsAdmissibleComparisonLevel W0 f cc U' Uw) {b : AmbientWeightTensorSpace (WFb W0)} (hb : b ∈ WeylModuleTensorSpan (WFb W0)) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ U') :
    ((invNebentypusAtPoint f u : (Ql B.p)ˣ) : Ql B.p) • b = b := by
  obtain ⟨hP, hU, hle, _, ht⟩ := hl
  by_cases hb0 : b = 0
  · simp [hb0]
  have hm := invNebentypusAtPoint_mul ht hb hb0
  have h1 : invNebentypusAtPoint f (1 : FiniteAdelicGL₁₁ D) = 1 := by
    have := hm 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have key : ∀ S : Finset (RamanujanSelberg.Pl D.K), ∃ a ∈ LevelSubgroup D n cc, invNebentypusAtPoint f a = 1 ∧
      (∀ w ∈ S, atW D w a = atW D w u) ∧ ∀ w ∉ S, atW D w a = 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, h1, fun w hw => by simp at hw, fun w _ => map_one _⟩
    | @insert w0 S hw0 ih =>
      obtain ⟨a, ha, hna, haS, haN⟩ := ih
      obtain ⟨y, hy⟩ := ArtinGalois.Fam.locEx_holds B D w0 (atW D w0 u)
      have hmem := (ArtinGaloisProofs.OperatorTransferNebentypus.mem_localFactor_iff_mem_localLevel hP hU w0 _).1 ((ArtinGaloisProofs.OperatorTransferNebentypus.mem_U' hP hU u).1 hu w0)
      have hyw : atW D w0 y = atW D w0 u := Units.ext hy.1
      have hyU : y ∈ LevelSubgroup D n cc := ArtinGaloisProofs.OperatorTransferNebentypus.loc_mem hy.2 (by rw [hyw]; exact hmem.1)
      refine ⟨a * y, mul_mem ha hyU, by rw [hm a ha y hyU, hna, hmem.2 y hy, one_mul], fun w hw => ?_, fun w hw => ?_⟩
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · rw [map_mul, haN w hw0, hyw, one_mul]
        · rw [map_mul, haS w hw, hy.2 w (fun e => hw0 (e ▸ hw)), mul_one]
      · rw [Finset.mem_insert, not_or] at hw
        rw [map_mul, haN w hw.2, hy.2 w hw.1, mul_one]
  have hfin : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ D.P w ∨ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}.Finite :=
    (ArtinGaloisProofs.LevelSubgroupCompactOpen.bad_finite (D := D) n).subset fun w hw => by
      rcases hw with ⟨v, hv, hov⟩ | ⟨v, hv, hov⟩
      · exact ⟨v, Or.inl (Or.inr hv), hov⟩
      · exact ⟨v, Or.inr hv, hov⟩
  obtain ⟨a, _, hna, haS, _⟩ := key hfin.toFinset
  have : invNebentypusAtPoint f u = invNebentypusAtPoint f a := ArtinGaloisProofs.OperatorTransferNebentypus.invNebentypusAtPoint_congr₃ f
    (fun w hw => by rw [haS w (hfin.mem_toFinset.2 (Or.inl hw))])
    (fun w hw => by rw [haS w (hfin.mem_toFinset.2 (Or.inr hw))])
  rw [this, hna, Units.val_one, one_smul]

end ArtinGaloisProofs.EigenspaceEmbedding
