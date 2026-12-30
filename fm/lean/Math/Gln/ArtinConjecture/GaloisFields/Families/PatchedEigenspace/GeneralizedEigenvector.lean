import Gln.ArtinConjecture.GaloisFields.Families.PatchedEigenspace.HeckeEigenvalue
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z ArtinGalois.ZZ
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PatchedPointEigenvalue

variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {n : ℕ}
  {B : Base J.p} {W0 : BasicWeightData D} {C : Cx D c (RamifiedHeckeFunction D c W0)} {Λ : WeightsAndLatticeBasis B c W0} {star : Bool}
  {Mx S T : Set QPlace} {le : D.K.fixingSubgroup ≤ B.E} {odd : Odd D.N}
  {m : B.IsModulus star D.K.fixingSubgroup S T} {o : IsO (CoefficientSubring c)}
  (Lv : Lev (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o))

theorem mem_eig (hB : FitsZ B) (e : LevelWeightDiamondAlgebra D c n →+* Lv.R) (hLe : ArtinGalois.FamilyLevelPatching.LevelConclusions C Lv e)
    (hoff : ArtinGalois.FamilyLevelPatching.PlacesOutsideAvoidBadSets D S n) {m' : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hF : ArtinGalois.Fam.IsForm n χ φ)
    {π : Form} (hπ : IsOf π φ) {e' : ArtinGalois.Fam.Sbr D c n →+* ℂ_[J.p]}
    {f' : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* PadicAlgCl J.p} (hf' : ArtinGalois.Fam.EvF n χ φ f')
    (x : Fin (C.loci.rk n (m' + 1)) → ℂ_[J.p]) (hx : (ArtinGalois.Fam.extendedDifferential C.loci n (m' + 1)).map e' *ᵥ x = 0)
    (hgen : ∀ t, ∃ k : ℕ, ∃ y, (((C.loci.opT n t (m' + 1)).map (ArtinGalois.Fam.toBreveLevelRing D c n)).map e' -
      algebraMap (PadicAlgCl J.p) ℂ_[J.p] (f' t) • 1) ^ k *ᵥ x = (ArtinGalois.Fam.extendedDifferential C.loci n m').map e' *ᵥ y) :
    x ∈ Eig B.ι (RingHom.id _) S Lv.C Lv.Tm (m' + 1) (e'.comp (psi e hLe.1 hLe.2.1)) π := by
  have hN : π.N = D.N := by obtain ⟨_, _, _, _, _, _, rfl⟩ := hπ; rfl
  refine ⟨?_, ?_⟩
  · rw [← dBr_map Lv e hLe e' (m' + 1)]
    exact hx
  · intro v hv w hvw j hj
    have hoffw := hoff v hv w hvw
    have hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := fun ⟨u, hu, hov⟩ => hoffw ⟨u, by
      rcases hu with hu | hu
      · exact Or.inl (Or.inl hu)
      · exact Or.inr hu, hov⟩
    have hwS : w ∉ auxiliaryObject₂ D.K S := not_mem_placesUnder_of_not_mem m.finS.stable hv hvw
    obtain ⟨-, ψ0, hψ0, hne, a, hsat⟩ := hF.2.2.2.1 w hw
    have ha : ArtinGalois.Fam.SatAt w φ a := ⟨ψ0, hψ0, hne, hsat⟩
    obtain ⟨k, y0, hk⟩ := hgen (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j))
    refine ⟨k, ?_⟩
    have hT := hLe.2.2.2.2 w hwS j (hN ▸ hj) (m' + 1)
    have hval := eig_val hB hf' hπ v w hvw hw a ha j hj
    have hmap : (Lv.Tm w j (m' + 1)).map (e'.comp (psi e hLe.1 hLe.2.1)) =
        ((C.loci.opT n (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j)) (m' + 1)).map (ArtinGalois.Fam.toBreveLevelRing D c n)).map e' := by
      rw [hT]
      refine Matrix.ext fun a b => ?_
      show (e'.comp (psi e hLe.1 hLe.2.1)) (e (C.opT n (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j)) (m' + 1) a b)) =
        e' (ArtinGalois.Fam.toBreveLevelRing D c n (C.opT n (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j)) (m' + 1) a b))
      rw [RingHom.comp_apply, psi_e]
    rw [hmap, RingHom.id_apply]
    have hBd : ((((C.loci.opT n (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j)) (m' + 1)).map (ArtinGalois.Fam.toBreveLevelRing D c n)).map e' -
        algebraMap (PadicAlgCl J.p) ℂ_[J.p] (f' (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j))) • 1) ^ k *ᵥ x) ∈
        LinearMap.range ((ArtinGalois.Fam.extendedDifferential C.loci n m').map e').mulVecLin := by
      rw [hk]; exact ⟨y0, rfl⟩
    rw [hval, dBr_map Lv e hLe e' m'] at hBd
    exact hBd

end ArtinGaloisProofs.PatchedPointEigenvalue
