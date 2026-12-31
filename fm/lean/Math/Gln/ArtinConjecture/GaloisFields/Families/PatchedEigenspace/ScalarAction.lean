import Gln.ArtinConjecture.GaloisFields.Families.PatchedEigenspace.GeneralizedEigenvector
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.LevelCharacters
import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.ClassicalForms
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z ArtinGalois.ZZ
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PatchedPointEigenvalue

section lev
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {n : ℕ}
  {B : Base J.p} {W0 : BasicWeightData D} {C : Cx D c (RamifiedHeckeFunction D c W0)} {Λ : WeightsAndLatticeBasis B c W0} {star : Bool}
  {Mx S T : Set QPlace} {le : D.K.fixingSubgroup ≤ B.E} {odd : Odd D.N}
  {m : B.IsModulus star D.K.fixingSubgroup S T} {o : IsO (CoefficientSubring c)}
  (Lv : Lev (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o))

theorem bd_case (e : LevelWeightDiamondAlgebra D c n →+* Lv.R) (hLe : ArtinGalois.FamilyLevelPatching.LevelConclusions C Lv e) (ee : Lv.GradedEndomorphismCoordinates ℂ_[J.p])
    (hee : ∀ i a a' β, ee i a a' β ∈ WittExtendedSubring (CoefficientSubring c)) (hch : Lv.Chain (RingHom.id _) ee) {m' : ℕ}
    (e' : ArtinGalois.Fam.Sbr D c n →+* ℂ_[J.p]) (z : ℂ_[J.p]) (y0 : Fin (C.loci.rk n m') → ℂ_[J.p]) :
    ∃ y, (ChainMapCoordinateMatrix Lv (psi e hLe.1 hLe.2.1) ee hee (m' + 1)).map e' *ᵥ ((ArtinGalois.Fam.extendedDifferential C.loci n m').map e' *ᵥ y0) -
      z • ((ArtinGalois.Fam.extendedDifferential C.loci n m').map e' *ᵥ y0) = (ArtinGalois.Fam.extendedDifferential C.loci n m').map e' *ᵥ y := by
  refine ⟨(ChainMapCoordinateMatrix Lv (psi e hLe.1 hLe.2.1) ee hee m').map e' *ᵥ y0 - z • y0, ?_⟩
  have h := congrArg (fun M => M.map e') (dBr_mul_Umat_eq_Umat_succ_mul_dBr Lv e hLe ee hee hch m')
  simp only [Matrix.map_mul] at h
  rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem pt_eq (hO : ArtinGalois.Fam.CoefficientRingProperties) (hS : ArtinGalois.Fam.WeightRingProperties) (e : LevelWeightDiamondAlgebra D c n →+* Lv.R) (hLe : ArtinGalois.FamilyLevelPatching.LevelConclusions C Lv e)
    {χ : Arith D} {e' : ArtinGalois.Fam.Sbr D c n →+* ℂ_[J.p]} (he' : ArtinGalois.Fam.IsEvalByCharacter χ n e')
    {g : LevelWeightDiamondAlgebra D c n →+* PadicAlgCl J.p} (hg : ArtinGalois.Fam.EvS χ n g) (s : LevelWeightDiamondAlgebra D c n) :
    (e'.comp (psi e hLe.1 hLe.2.1)) (e s) = algebraMap (PadicAlgCl J.p) ℂ_[J.p] (g s) := by
  rw [RingHom.comp_apply, psi_e]
  exact (ArtinGalois.Fam.F8t_cl.pChar_holds hO hS J D c χ).2.1 n e' g he' hg s

theorem key (hB : FitsZ B) (e : LevelWeightDiamondAlgebra D c n →+* Lv.R) (hLe : ArtinGalois.FamilyLevelPatching.LevelConclusions C Lv e)
    (hoff : ArtinGalois.FamilyLevelPatching.PlacesOutsideAvoidBadSets D S n) (ee : Lv.GradedEndomorphismCoordinates ℂ_[J.p]) (hee : ∀ i a a' β, ee i a a' β ∈ WittExtendedSubring (CoefficientSubring c)) {m' : ℕ}
    (hq : (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o).q = m' + 1)
    {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hF : ArtinGalois.Fam.IsForm n χ φ) {π : Form} (hπ : IsOf π φ) (s : ℂ_[J.p])
    {e' : ArtinGalois.Fam.Sbr D c n →+* ℂ_[J.p]} (he' : ∀ b : c.Br, e' (algebraMap c.Br _ b) = b)
    (hact : Lv.Acts (RingHom.id _) ee (e'.comp (psi e hLe.1 hLe.2.1)) π s)
    {f' : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* PadicAlgCl J.p} (hf' : ArtinGalois.Fam.EvF n χ φ f')
    (x : Fin (C.loci.rk n (m' + 1)) → ℂ_[J.p]) (hx : (ArtinGalois.Fam.extendedDifferential C.loci n (m' + 1)).map e' *ᵥ x = 0)
    (hgen : ∀ t, ∃ k : ℕ, ∃ y, (((C.loci.opT n t (m' + 1)).map (ArtinGalois.Fam.toBreveLevelRing D c n)).map e' -
      algebraMap (PadicAlgCl J.p) ℂ_[J.p] (f' t) • 1) ^ k *ᵥ x = (ArtinGalois.Fam.extendedDifferential C.loci n m').map e' *ᵥ y) :
    ∃ y, (ChainMapCoordinateMatrix Lv (psi e hLe.1 hLe.2.1) ee hee (m' + 1)).map e' *ᵥ x - s • x =
      (ArtinGalois.Fam.extendedDifferential C.loci n m').map e' *ᵥ y := by
  have hx' := mem_eig Lv hB e hLe hoff hF hπ hf' x hx hgen
  have tr : ∀ q, q = m' + 1 → (∀ x ∈ Eig B.ι (RingHom.id _) S Lv.C Lv.Tm q (e'.comp (psi e hLe.1 hLe.2.1)) π,
      Lv.push ee (e'.comp (psi e hLe.1 hLe.2.1)) q *ᵥ x - s • x ∈ Lv.C.Bd (e'.comp (psi e hLe.1 hLe.2.1)) q) →
      (∀ x ∈ Eig B.ι (RingHom.id _) S Lv.C Lv.Tm (m' + 1) (e'.comp (psi e hLe.1 hLe.2.1)) π,
      Lv.push ee (e'.comp (psi e hLe.1 hLe.2.1)) (m' + 1) *ᵥ x - s • x ∈
        Lv.C.Bd (e'.comp (psi e hLe.1 hLe.2.1)) (m' + 1)) := by
    rintro q rfl h; exact h
  obtain ⟨y1, hy1⟩ := tr _ hq hact x hx'
  refine ⟨y1, ?_⟩
  have h1 := Umat_map_eq_push Lv (psi e hLe.1 hLe.2.1) ee hee e' (fun b => (he' b).trans (Algebra.algebraMap_self_apply _).symm) (m' + 1)
  have h2 := dBr_map Lv e hLe e' m'
  rw [h1, h2]
  exact hy1.symm

end lev

theorem main : ArtinGalois.ZZ1.ScalarOperatorOfFormExistence := by
  unfold ArtinGalois.ZZ1.ScalarOperatorOfFormExistence
  intro hM hE
  unfold ArtinGalois.FamilyLevelPatching.ScalarOperatorAtLevel
  intro J B D c W0 C Λ n star Mx S T le odd m o Lv e hIn hLW hAv hB hok hSp hMx hLe hoff m' hβ ee hsc
  have hee : ∀ i a a' β, ee i a a' β ∈ WittExtendedSubring (CoefficientSubring c) := hsc.1
  have hO : ArtinGalois.Fam.CoefficientRingProperties := hIn.2.2.1
  have hS : ArtinGalois.Fam.WeightRingProperties := hIn.2.2.2.1
  have hch := dBr_mul_Umat_eq_Umat_succ_mul_dBr Lv e hLe ee hee hsc.2.1
  have hq : (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o).q = m' + 1 := by rw [← hβ, beta_eq]; rfl
  refine ⟨ChainMapCoordinateMatrix Lv (psi e hLe.1 hLe.2.1) ee hee (m' + 1), ⟨⟨_, (hch m').symm⟩, ⟨_, hch (m' + 1)⟩⟩, ?_, ?_⟩
  · intro χ φ hF hμ hδ
    have hfin : IsOfFinOrder χ.μ := isOfFinOrder_iff_pow_eq_one.2 ⟨J.p ^ n, pow_pos J.fp.out.pos n, hμ⟩
    obtain ⟨π, hπ⟩ := hE J D n χ φ hF hfin
    have hm0 := hM J D χ hfin
    by_cases hA : ∃ (e0 : ArtinGalois.Fam.Sbr D c n →+* ℂ_[J.p]) (f0 : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* PadicAlgCl J.p),
        ArtinGalois.Fam.IsEvalByCharacter χ n e0 ∧ ArtinGalois.Fam.EvF n χ φ f0 ∧ ∃ x : Fin (C.loci.rk n (m' + 1)) → ℂ_[J.p],
        (ArtinGalois.Fam.extendedDifferential C.loci n (m' + 1)).map e0 *ᵥ x = 0 ∧
        (∀ t, ∃ k : ℕ, ∃ y, (((C.loci.opT n t (m' + 1)).map (ArtinGalois.Fam.toBreveLevelRing D c n)).map e0 -
          algebraMap (PadicAlgCl J.p) ℂ_[J.p] (f0 t) • 1) ^ k *ᵥ x = (ArtinGalois.Fam.extendedDifferential C.loci n m').map e0 *ᵥ y) ∧
        ¬ ∃ y0, x = (ArtinGalois.Fam.extendedDifferential C.loci n m').map e0 *ᵥ y0
    · obtain ⟨e0, f0, he0, hf0, x0, hx0, hg0, hnb⟩ := hA
      have hx0' := mem_eig Lv hB e hLe hoff hF hπ hf0 x0 hx0 hg0
      have hunr : ∀ v ∉ S, π.Unr v := fun v hv => by
        have hw0 : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (ArtinSoluble.Main.LayerFamilies.pl D.K v) := fun ⟨u, hu, hov⟩ =>
          hoff v hv (ArtinSoluble.Main.LayerFamilies.pl D.K v) rfl ⟨u, by
            rcases hu with hu | hu
            · exact Or.inl (Or.inl hu)
            · exact Or.inr hu, hov⟩
        obtain ⟨-, ψ0, hψ0, hne, a, hsat⟩ := hF.2.2.2.1 _ hw0
        exact (euler_satAt hπ v a ⟨ψ0, hψ0, hne, hsat⟩).2
      have hocc : Lv.OccursInComplex (RingHom.id _) (e0.comp (psi e hLe.1 hLe.2.1)) π := by
        refine ⟨pt_of Lv e hLe e0 (fun b => (he0.1 b).trans (Algebra.algebraMap_self_apply _).symm),
          ⟨Λ.wts n χ φ π hF hm0 hπ, hunr⟩, ?_⟩
        have tr : ∀ q, q = m' + 1 → (∃ x ∈ Eig B.ι (RingHom.id _) S Lv.C Lv.Tm (m' + 1)
            (e0.comp (psi e hLe.1 hLe.2.1)) π, x ∉ Lv.C.Bd (e0.comp (psi e hLe.1 hLe.2.1)) (m' + 1)) →
            ∃ x ∈ Eig B.ι (RingHom.id _) S Lv.C Lv.Tm q (e0.comp (psi e hLe.1 hLe.2.1)) π,
              x ∉ Lv.C.Bd (e0.comp (psi e hLe.1 hLe.2.1)) q := by
          rintro q rfl h; exact h
        refine tr _ hq ⟨x0, hx0', fun hb => hnb ?_⟩
        obtain ⟨y1, hy1⟩ := hb
        refine ⟨y1, ?_⟩
        have h2 := dBr_map Lv e hLe e0 m'
        rw [h2]
        exact hy1.symm
      obtain ⟨s, hs⟩ := hsc.2.2 _ π hocc
      refine ⟨s, ?_⟩
      intro e' f' he' hf' x hx hgen
      have hy : e'.comp (psi e hLe.1 hLe.2.1) = e0.comp (psi e hLe.1 hLe.2.1) := by
        ext r
        obtain ⟨s0, rfl⟩ := hLe.1 r
        rw [pt_eq Lv hO hS e hLe he' hf0.1 s0, pt_eq Lv hO hS e hLe he0 hf0.1 s0]
      rw [← hy] at hs
      exact key Lv hB e hLe hoff ee hee hq hF hπ s he'.1 hs hf' x hx hgen
    · refine ⟨0, ?_⟩
      intro e' f' he' hf' x hx hgen
      by_cases hb : ∃ y0, x = (ArtinGalois.Fam.extendedDifferential C.loci n m').map e' *ᵥ y0
      · obtain ⟨y0, rfl⟩ := hb
        exact bd_case Lv e hLe ee hee hsc.2.1 e' 0 y0
      · exact (hA ⟨e', f', he', hf', x, hx, hgen, hb⟩).elim
  · intro χ f φ π y s hfa hpt hact e' f' he' hf' x hx hgen
    have hy : y = e'.comp (psi e hLe.1 hLe.2.1) := by
      ext r
      obtain ⟨s0, rfl⟩ := hLe.1 r
      rw [pt_eq Lv hO hS e hLe he' hfa.2.2.2.1.1 s0, hpt s0]
      rfl
    subst hy
    exact key Lv hB e hLe hoff ee hee hq hfa.2.2.1 hfa.2.2.2.2.2.1 s he'.1 hact hf' x hx hgen

end ArtinGaloisProofs.PatchedPointEigenvalue

theorem ArtinGalois.ZZ1.scalarOperatorOfFormExistence_holds : ArtinGalois.ZZ1.ScalarOperatorOfFormExistence := ArtinGaloisProofs.PatchedPointEigenvalue.main
