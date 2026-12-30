import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.NebentypusKernelLevels
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductLevelExistence
open ArtinGalois.Fam
open ArtinGaloisProofs.NebentypusLocalLevels (auxiliaryNebentypusAtPoint mu_hom invNebentypusAtPoint_one₂ nebentypusKernelLevel NebentypusLocalLevel loc_mem_iff coe_Uloc_eq_UpLoc nebentypusLocalLevel_eq_maximalCompact)
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}

theorem invNebentypusAtPoint_eq (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) (u : FiniteAdelicGL₁₁ D) :
    invNebentypusAtPoint f u = χ.μ (normDetCharacter D u)⁻¹ * auxiliaryNebentypusAtPoint f (logLowerBlockDet D n u)⁻¹ := by
  unfold invNebentypusAtPoint
  rw [map_mul]
  congr 1
  exact Units.ext (hE.1.2.1 _)

set_option maxHeartbeats 800000 in
theorem invNebentypusAtPoint_hom (hfin : IsOfFinOrder χ.μ) (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) :
    ∃ c0, ∀ cc ≥ c0, 1 ≤ cc ∧ ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v := by
  obtain ⟨c0, hc⟩ := mu_hom (n := n) hfin
  refine ⟨max c0 1, fun cc hcc => ?_⟩
  have hcc1 : 1 ≤ cc := le_of_max_le_right hcc
  refine ⟨hcc1, fun u hu v hv => ?_⟩
  have e1 := hc cc (le_of_max_le_left hcc) u hu v hv
  have e2 := (ArtinGalois.Fam.logDetIsHomomorphism_holds B D n cc hcc1).2 u hu v hv
  calc invNebentypusAtPoint f (u * v) = χ.μ (normDetCharacter D (u * v))⁻¹ * auxiliaryNebentypusAtPoint f (logLowerBlockDet D n (u * v))⁻¹ := invNebentypusAtPoint_eq hE _
    _ = (χ.μ (normDetCharacter D u) * χ.μ (normDetCharacter D v))⁻¹ * auxiliaryNebentypusAtPoint f (logLowerBlockDet D n u * logLowerBlockDet D n v)⁻¹ := by rw [map_inv, e1, e2]
    _ = (χ.μ (normDetCharacter D u)⁻¹ * auxiliaryNebentypusAtPoint f (logLowerBlockDet D n u)⁻¹) * (χ.μ (normDetCharacter D v)⁻¹ * auxiliaryNebentypusAtPoint f (logLowerBlockDet D n v)⁻¹) := by
        rw [mul_inv, mul_inv, map_mul, map_inv χ.μ (normDetCharacter D u), map_inv χ.μ (normDetCharacter D v)]
        exact mul_mul_mul_comm _ _ _ _
    _ = invNebentypusAtPoint f u * invNebentypusAtPoint f v := by rw [← invNebentypusAtPoint_eq hE, ← invNebentypusAtPoint_eq hE]

theorem main : ArtinGalois.Fam.ProductLevelAtPoint := by
  unfold ArtinGalois.Fam.ProductLevelAtPoint
  intro B D c W0 n χ f hyp
  obtain ⟨_, _, hfin, _, _, hE⟩ := hyp
  obtain ⟨c0, hc⟩ := invNebentypusAtPoint_hom hfin hE
  refine ⟨c0, fun cc hcc => ?_⟩
  obtain ⟨hcc1, hm⟩ := hc cc hcc
  have hset := (ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B D n cc hcc1).1
  let U' : Subgroup (FiniteAdelicGL₁₁ D) := ⨅ w, (NebentypusLocalLevel f cc hm w).comap (atW D w)
  have hU' : ∀ x, x ∈ U' ↔ ∀ w, atW D w x ∈ NebentypusLocalLevel f cc hm w := fun x => by simp [U', Subgroup.mem_iInf]
  refine ⟨U', fun w => NebentypusLocalLevel f cc hm w, ⟨fun g => ?_, ?_⟩, fun w => coe_Uloc_eq_UpLoc hcc1 hm w, ?_, ?_, ?_⟩
  · rw [hU']
    refine forall_congr' fun w => ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
    rintro ⟨h, hh, he⟩
    have : atW D w g = h := Units.ext he.symm
    rw [this]
    exact hh
  · refine Filter.eventually_cofinite.2 ((ArtinGaloisProofs.LevelSubgroupCompactOpen.bad_finite (D := D) n).subset fun w hw => ?_)
    by_contra hb
    refine hw (nebentypusLocalLevel_eq_maximalCompact hcc1 hm w fun ⟨v, hv, hov⟩ => hb ⟨v, ?_, hov⟩)
    rcases hv with hv | hv
    · exact Or.inl (Or.inl hv)
    · exact Or.inr hv
  · intro x hx
    rw [← SetLike.mem_coe, hset]
    intro w
    exact (loc_mem_iff hcc1 w _).1 ((hU' x).1 hx w).1
  · intro u hu x hx
    rw [hU']
    intro w
    obtain ⟨hxU, hx1⟩ := (hU' x).1 hx w
    have huw : ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w u) ∈ LevelSubgroup D n cc := by
      rw [loc_mem_iff hcc1]
      have h := hu
      rw [← SetLike.mem_coe, hset] at h
      exact h w
    show ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w (u * x * u⁻¹)) ∈ nebentypusKernelLevel f cc hm
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
    refine ⟨mul_mem (mul_mem huw hxU) (inv_mem huw), ?_⟩
    rw [hm _ (mul_mem huw hxU) _ (inv_mem huw), hm _ huw _ hxU, hx1, mul_one, ← hm _ huw _ (inv_mem huw),
      mul_inv_cancel, invNebentypusAtPoint_one₂ hm]
  · apply ArtinGaloisProofs.TwistedLevelAction.twIsAct_of
    · intro u y hy
      exact ArtinGalois.Fam.descendedLatticeIntegralStableAllBases_holds B D c W0 _ (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds hcc1 u.2) y hy
    · funext w; simp [pPart]
    · intro u v; funext w; simp [pPart]
    · simpa using invNebentypusAtPoint_one₂ hm
    · intro u v; exact hm u.1 u.2 v.1 v.2

end ArtinGaloisProofs.ProductLevelExistence

theorem ArtinGalois.Fam.productLevelAtPoint_holds : ArtinGalois.Fam.ProductLevelAtPoint := ArtinGaloisProofs.ProductLevelExistence.main
