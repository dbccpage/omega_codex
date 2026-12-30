import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalOperators.CommutingFactorisation
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalOperators.IdentityDoubleCoset
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.OpenIdealHigherLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockSymmetricOperators
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

theorem bridge (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) (ψU : DistinguishedPlace₃ D → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc)
    (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ)
    [IsNoetherian (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)]
    (h0 : ∀ w, hop (ψP w 0) i = 1) (hH : ∀ a b, Commute (bas ψU ψP ψM i a) (bas ψU ψP ψM i b))
    (hz : ∀ w, IsUnit (hop (ψP w (B.b + 1)) i)) :
    ∀ t ∈ BlockSymmetricOperatorAlgebra ψP ψM i, ∃ t' ∈ NormalizedSymmetricOperatorAlgebra ψP ψM i, ∀ y ∈ P3b ψU ψP ψM i, t y = t' y := by
  intro t ht
  set z : AuxiliaryLevelPlace D n → Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) := fun w => hop (ψP w (B.b + 1)) i with hzdef
  let v := fun w => Ring.inverse (z w)
  let p : AuxiliaryLevelPlace D n → Fin (B.b + 2) → Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) :=
    fun w j => ((-1 : Rb D c n 𝔞) ^ j.val) • hop (ψP w j.val) i
  let r : AuxiliaryLevelPlace D n → Fin (B.b + 1) → Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) :=
    fun w k => v w * (((-1 : Rb D c n 𝔞) ^ k.val) • hop (ψM w k.val) i)
  have cP : ∀ w w' (j : Fin (B.b + 2)) (j' : Fin (B.b + 2)), Commute (hop (ψP w j.val) i) (hop (ψP w' j'.val) i) :=
    fun w w' j j' => hH (Sum.inr (Sum.inl (w, j))) (Sum.inr (Sum.inl (w', j')))
  have cPM : ∀ w w' (j : Fin (B.b + 2)) (k : Fin (B.b + 1)), Commute (hop (ψP w j.val) i) (hop (ψM w' k.val) i) :=
    fun w w' j k => hH (Sum.inr (Sum.inl (w, j))) (Sum.inr (Sum.inr (w', k)))
  have cM : ∀ w w' (j : Fin (B.b + 1)) (k : Fin (B.b + 1)), Commute (hop (ψM w j.val) i) (hop (ψM w' k.val) i) :=
    fun w w' j k => hH (Sum.inr (Sum.inr (w, j))) (Sum.inr (Sum.inr (w', k)))
  have cv : ∀ w {x}, Commute (z w) x → Commute (v w) x := fun w {x} h => by
    obtain ⟨u, hu⟩ := hz w
    have hu' : (u : Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)) = z w := hu
    simp only [v, ← hu', Ring.inverse_unit] at h ⊢
    exact h.units_inv_left
  let top : Fin (B.b + 2) := ⟨B.b + 1, Nat.lt_succ_self _⟩
  have cvP : ∀ w w' (j : Fin (B.b + 2)), Commute (v w) (hop (ψP w' j.val) i) := fun w w' j => cv w (cP w w' top j)
  have cvM : ∀ w w' (k : Fin (B.b + 1)), Commute (v w) (hop (ψM w' k.val) i) := fun w w' k => cv w (cPM w w' top k)
  have cvv : ∀ w w', Commute (v w) (v w') := fun w w' => cv w (cv w' (cP w' w top top)).symm
  have crp : ∀ w w' j k, Commute (p w j) (r w' k) := fun w w' j k =>
    (((cvP w' w j).symm).mul_right ((cPM w w' j k).smul_right _)).smul_left _
  have hcomm : ∀ a a', Commute (Sum.elim (fun x : AuxiliaryLevelPlace D n × Fin (B.b + 2) => p x.1 x.2) (fun x : AuxiliaryLevelPlace D n × Fin (B.b + 1) => r x.1 x.2) a)
      (Sum.elim (fun x : AuxiliaryLevelPlace D n × Fin (B.b + 2) => p x.1 x.2) (fun x : AuxiliaryLevelPlace D n × Fin (B.b + 1) => r x.1 x.2) a') := by
    rintro (⟨w, j⟩ | ⟨w, k⟩) (⟨w', j'⟩ | ⟨w', k'⟩)
    · exact ((cP w w' j j').smul_left _).smul_right _
    · exact crp w w' j k'
    · exact (crp w' w j' k).symm
    · exact ((cvv w w').mul_right ((cvM w w' k').smul_right _)).mul_left
        ((((cvM w' w k).symm).mul_right ((cM w w' k k').smul_right _)).smul_left _)
  have nil : ∀ a, ∃ e, ∀ y ∈ P3b ψU ψP ψM i,
      (((HomologicalComplex.homologyMap (N3 D c W0 n (bI D c n 𝔞) cc ψP ψM a) i).hom) ^ e) y = 0 := fun a => by
    obtain ⟨e, he⟩ := fittingNilpotentPart_uniform (HomologicalComplex.homologyMap (N3 D c W0 n (bI D c n 𝔞) cc ψP ψM a) i).hom
    refine ⟨e, fun y hy => LinearMap.mem_ker.mp (he ?_)⟩
    exact (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp hy).2 a
  have NP : ∀ w (j : Fin (B.b + 2)), (HomologicalComplex.homologyMap (N3 D c W0 n (bI D c n 𝔞) cc ψP ψM (Sum.inl (w, j))) i).hom
      = p w j - algebraMap (Rb D c n 𝔞) (Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)) (pc (Rb D c n 𝔞) B.b j.val) := fun w j => by
    dsimp only [N3]
    rw [ArtinGaloisProofs.FittingPartsCommutingFamily.homologyMap_smul_sub_smul_hom, HomologicalComplex.homologyMap_id, ModuleCat.hom_id, Algebra.algebraMap_eq_smul_one,
      q_one hp, zpowTerm_one, mul_one]
    rfl
  have NM : ∀ w (k : Fin (B.b + 1)), (HomologicalComplex.homologyMap (N3 D c W0 n (bI D c n 𝔞) cc ψP ψM (Sum.inr (w, k))) i).hom
      = (((-1 : Rb D c n 𝔞) ^ k.val) • hop (ψM w k.val) i) - (B.b.choose k.val : Rb D c n 𝔞) • z w := fun w k => by
    dsimp only [N3]
    rw [ArtinGaloisProofs.FittingPartsCommutingFamily.homologyMap_smul_sub_smul_hom, q_one hp, zpowTerm_one, mul_one]
    rfl
  refine ops_core B.b (two_unit hp) (P3b ψU ψP ψM i : Set _) p r hcomm
    (fun w => by simp [p, h0 w]) (fun w j => ?_) (fun w k => ?_) (NormalizedSymmetricOperatorAlgebra ψP ψM i) (fun w l => ?_) t ?_
  · obtain ⟨e, he⟩ := nil (Sum.inl (w, j.succ))
    rw [NP] at he
    exact ⟨e, fun y hy => he y hy⟩
  · obtain ⟨e, he⟩ := nil (Sum.inr (w, k))
    rw [NM] at he
    refine ⟨e, fun y hy => ?_⟩
    have e1 : r w k - algebraMap (Rb D c n 𝔞) (Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)) (B.b.choose k.val : Rb D c n 𝔞) =
        v w * ((((-1 : Rb D c n 𝔞) ^ k.val) • hop (ψM w k.val) i) - (B.b.choose k.val : Rb D c n 𝔞) • z w) := by
      rw [mul_sub, mul_smul_comm _ _ (z w), Ring.inverse_mul_cancel _ (hz w), Algebra.algebraMap_eq_smul_one]
    rw [e1]
    refine pow_apply_zero ?_ (he y hy)
    exact ((cvM w w k).smul_right _).sub_right ((cvP w w top).smul_right _)
  · refine Algebra.subset_adjoin ⟨(w, l), ?_⟩
    simp only [normalizedSymmetricHeckeCoeff, symmetricHeckeCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_ite, mul_zero, heckeCoefficient_eq_neg_one_pow hp, sM_eq_neg_one_pow hp]
    split_ifs
    · show v w * (p w j * _) = p w j * (v w * _)
      rw [← mul_assoc, ← mul_assoc, ((cvP w w j).smul_right _).eq]
    · rfl
  · set G := Algebra.adjoin (Rb D c n 𝔞) (Set.range (Sum.elim (fun x : AuxiliaryLevelPlace D n × Fin (B.b + 2) => p x.1 x.2)
      (fun x : AuxiliaryLevelPlace D n × Fin (B.b + 1) => r x.1 x.2)))
    have sgn : ∀ (m : ℕ) (x : Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)),
        ((-1 : Rb D c n 𝔞) ^ m) • (((-1 : Rb D c n 𝔞) ^ m) • x) = x := fun m x => by
      rw [smul_smul, ← mul_pow]; simp
    have hP : ∀ w (j : Fin (B.b + 2)), hop (ψP w j.val) i ∈ G := fun w j => by
      rw [← sgn j.val (hop (ψP w j.val) i)]
      exact G.smul_mem (Algebra.subset_adjoin ⟨Sum.inl (w, j), rfl⟩) _
    refine (Algebra.adjoin_le ?_ : BlockSymmetricOperatorAlgebra ψP ψM i ≤ G) ht
    rintro _ ⟨⟨w, j⟩ | ⟨w, k⟩, rfl⟩
    · exact hP w j
    · show hop (ψM w k.val) i ∈ G
      rw [← sgn k.val (hop (ψM w k.val) i), ← Ring.mul_inverse_cancel_left _ (((-1 : Rb D c n 𝔞) ^ k.val) • hop (ψM w k.val) i) (hz w)]
      exact G.smul_mem (G.mul_mem (hP w top) (Algebra.subset_adjoin ⟨Sum.inr (w, k), rfl⟩)) _

end ArtinGaloisProofs.BlockSymmetricOperators

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.locBridge2N_holds : ArtinGalois.Fam.LocBridge2N := by
  unfold ArtinGalois.Fam.LocBridge2N
  intro hOps hFin hHecke hUps
  intro B D c W0 n 𝔞 hp hk
  obtain ⟨cF, hF⟩ := hFin B D c W0 n 𝔞 hp hk
  obtain ⟨cH, hH⟩ := hHecke B D c W0 n 𝔞 hp hk
  obtain ⟨cU, hU⟩ := hUps B D c W0 n 𝔞 hp hk
  have hId := ArtinGaloisProofs.ResCorCochainOperators.open_baseChange_ideal (n := n) (ArtinGaloisProofs.ResCorCochainOperators.openId0 hp hk)
  obtain ⟨cN, hN⟩ := hOps.2.2.1 B D c W0 n (bI D c n 𝔞) hId
  refine ⟨max (max cF cH) (max cU (max cN 1)), fun cc hcc πU hπ ψU ψP ψM ψΥ hu hP hM hY i => ?_⟩
  simp only [max_le_iff] at hcc
  obtain ⟨⟨kF, kH⟩, kU, kN, k1⟩ := hcc
  obtain ⟨-, hn⟩ := hF cc kF πU hπ ψU ψP ψM ψΥ hu hP hM hY i
  have hop' : OpHyp D c W0 n (bI D c n 𝔞) cc := ⟨hId, k1, hN cc kN⟩
  exact ArtinGaloisProofs.BlockSymmetricOperators.bridge hp ψU ψP ψM i (fun w => ArtinGaloisProofs.BlockSymmetricOperators.cohomologyOperator_eq_one_of_index_zero hop' w _ (hP w 0 (Nat.zero_le _)) i)
    (hH cc kH πU hπ ψU ψP ψM ψΥ hu hP hM hY i) (hU cc kU πU hπ ψU ψP ψM ψΥ hu hP hM hY i).1
