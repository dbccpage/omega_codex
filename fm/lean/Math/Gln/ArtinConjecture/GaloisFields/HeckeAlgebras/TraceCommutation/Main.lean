import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TraceCommutation.TraceSplitting
import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.SymmetricOperators
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalOperators.IdentityDoubleCoset
import Gln.ArtinConjecture.GaloisFields.Families.HeckeActionOnComplexes.HeckeHomomorphism
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceMapHeckeCommute
open ArtinGalois.Fam ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44 ArtinGaloisProofs.OperatorSupportExpansion ArtinGaloisProofs.ResCorCochainOperators
open DworkFamily.St (Ql)

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

theorem cohomologyOperator_id₂ (i : ℕ) : hop (𝟙 _ : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) i = 1 := by
  unfold hop
  rw [show cochainMapOfHom D (𝟙 _ : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) = 𝟙 _ from CategoryTheory.Functor.map_id _ _,
    HomologicalComplex.homologyMap_id, ModuleCat.hom_id]
  rfl

theorem cohomologyOperator_sum₂ {ι : Type} (s : Finset ι) (f : ι → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ) :
    hop (∑ a ∈ s, f a) i = ∑ a ∈ s, hop (f a) i := by
  have hadd : ∀ a b : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc, hop (a + b) i = hop a i + hop b i := fun a b => by
    unfold hop
    rw [show cochainMapOfHom D (a + b) = cochainMapOfHom D a + cochainMapOfHom D b from CategoryTheory.Functor.map_add _,
      HomologicalComplex.homologyMap_add, ModuleCat.hom_add]
  exact map_sum (AddMonoidHom.mk' (fun a : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc => hop a i) hadd) f s

theorem place (hF : ParahoricHeckeRestrictionBijective) (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) (hcc : 1 ≤ cc)
    (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
    (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
      (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1))
    (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (ψΥ : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc)
    (hP : ∀ w (j : ℕ), j ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w.1 j
      (positiveMonoidAction D c W0 n (bI D c n 𝔞)) (ψP w j))
    (hM : ∀ w (j : ℕ), j ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w.1 j
      (positiveMonoidAction D c W0 n (bI D c n 𝔞)) (ψM w j))
    (hY : IsResCorOperator D c W0 n (bI D c n 𝔞) cc ψΥ) (w : AuxiliaryLevelPlace D n) (i : ℕ)
    (hcom : ∀ j : Fin (B.b + 2), Commute (hop (ψP w (B.b + 1)) i) (hop (ψP w j.val) i)) :
    IsUnit (hop (ψP w (B.b + 1)) i) ∧ ∀ l, Commute (normalizedSymmetricHeckeCoeff ψP ψM i w l) (hop ψΥ i) := by
  obtain ⟨j', hov, e, he, ϖ, hϖ, hϖe⟩ := ex_unif w.2
  have hN : B.b + 1 ≤ D.N := by have := B.hp; have := B.h7; show _ ≤ B.p; omega
  have hq : ((LocalCorrespondence.lf w.1).q : Rb D c n 𝔞) = 1 := ArtinGaloisProofs.BlockSymmetricOperators.q_one hp w
  let L := locR hcc H0 Hn w
  let J := J1g (x := LocalCorrespondence.lf w.1) (n := D.N) (B.b + 1)
  let A : (G (LocalCorrespondence.lf w.1) D.N → Rb D c n 𝔞) → Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) :=
    fun f => hop (act L f) i
  have hm : ∀ h m, positiveMonoidAction D c W0 n (bI D c n 𝔞) (L.jw h) m = m := fun h m => positiveMonoidAction_eq_self_of_supG H0 (supported_localEmbedding w h) m
  have bi : ∀ t : G (LocalCorrespondence.lf w.1) D.N, BiInv J J (ind J (Rb D c n 𝔞) t) := fun t => biInv_ind J t
  have fi : ∀ t : G (LocalCorrespondence.lf w.1) D.N, HasFiniteCosetSupport J (ind J (Rb D c n 𝔞) t) := fun t => finiteSupport_doubleCosetIndicator (parahoricSubgroup_le _) (isOpen_parahoricSubgroup _) t
  have brk : ∀ k ψ, IsPosK D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w.1 k (positiveMonoidAction D c W0 n (bI D c n 𝔞)) ψ →
      ψ = act L (ind J _ (ArtinGalois.CyclicBaseChangeInputs.lp k ϖ)) := fun k ψ hk => isDoubleCosetOperator_act L hm (hk n j' hov e he _ (by
    have := isLoc_lp (D := D) (w := w.1) k ϖ
    rw [hϖe] at this
    exact this))
  have eP : ∀ j ≤ B.b + 1, hop (ψP w j) i = A (ind J _ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ)) := fun j hj => by
    rw [brk j _ (hP w j hj).2]
  have eM : ∀ k ≤ B.b, hop (ψM w k) i = A (ind J _ (ArtinGalois.CyclicBaseChangeInputs.lp (B.b + 1 + k) ϖ)) := fun k hk => by
    rw [brk _ _ (hM w k hk).2]
  let z : Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) := A (ind J _ (te ϖ (-vec (low D.N (B.b + 1)))))
  have hA : ∀ f f', BiInv J J f → HasFiniteCosetSupport J f → BiInv J J f' → HasFiniteCosetSupport J f' → A (conv J f f') = A f * A f' := fun f f' a b a' b' => by
    show hop _ i = _
    rw [← act_conv L a b a' b', ArtinGaloisProofs.HeckeOperatorComposition.cohomologyOperator_comp₂]
  obtain ⟨z1, z2⟩ := z_inv (B := Rb D c n 𝔞) hϖ hN hq hF
  have hone : A (fun g => if g ∈ J then 1 else 0) = 1 := by
    show hop _ i = 1
    rw [act_one, cohomologyOperator_id₂]
  let u : (Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i))ˣ :=
    ⟨hop (ψP w (B.b + 1)) i, z,
      by rw [eP _ le_rfl, ← hA _ _ (bi _) (fi _) (bi _) (fi _)]; exact (congrArg A z2).trans hone,
      by rw [eP _ le_rfl, ← hA _ _ (bi _) (fi _) (bi _) (fi _)]; exact (congrArg A z1).trans hone⟩
  have hu : IsUnit (hop (ψP w (B.b + 1)) i) := ⟨u, rfl⟩
  refine ⟨hu, fun l => ?_⟩
  have hinv : Ring.inverse (hop (ψP w (B.b + 1)) i) = z := Ring.inverse_unit u
  have cz : ∀ j : Fin (B.b + 2), Commute z (hop (ψP w j.val) i) := fun j => Commute.units_inv_left (u := u) (hcom j)
  have bp : ∀ a b, BiInv J J (prodF (B.b + 1) ϖ (Rb D c n 𝔞) a b : G (LocalCorrespondence.lf w.1) D.N → _) :=
    fun a b => biInv_conv (bi _) (biInv_conv (bi _) (bi _))
  have fp : ∀ a b, HasFiniteCosetSupport J (prodF (B.b + 1) ϖ (Rb D c n 𝔞) a b : G (LocalCorrespondence.lf w.1) D.N → _) :=
    fun a b => finiteSupport_convolution (fi _) (finiteSupport_convolution (fi _) (fi _) (bi _)) (biInv_conv (bi _) (bi _))
  have e1 : normalizedSymmetricHeckeCoeff ψP ψM i w l = ((-1 : Rb D c n 𝔞) ^ l) • A (symmetricTorusFunction (B.b + 1) ϖ _ l) := by
    have e2 : A (symmetricTorusFunction (B.b + 1) ϖ _ l) = ∑ p ∈ idxs (B.b + 1) D.N l, A (prodF (B.b + 1) ϖ _ p.1 p.2) := by
      show hop _ i = _
      unfold symmetricTorusFunction
      rw [act_sum L _ (fun p _ => bp _ _) (fun p _ => fp _ _), cohomologyOperator_sum₂]
    have hb : D.N - (B.b + 1) + 1 = B.b + 1 := by have := B.hp; show B.p - (B.b + 1) + 1 = _; omega
    rw [e2]
    simp only [normalizedSymmetricHeckeCoeff, symmetricHeckeCoeff, Finset.mul_sum]
    rw [idxs, Finset.sum_filter, Finset.sum_product, hb, Finset.sum_range, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_ite, mul_zero, smul_ite, smul_zero]
    refine if_ctx_congr Iff.rfl (fun hjk => ?_) (fun _ => rfl)
    have hk : k.val ≤ B.b := Nat.lt_succ_iff.1 k.2
    have hj : j.val ≤ B.b + 1 := Nat.lt_succ_iff.1 j.2
    have ep : A (prodF (B.b + 1) ϖ _ j.val k.val) = hop (ψP w j.val) i * (z * hop (ψM w k.val) i) := by
      unfold prodF
      rw [hA _ _ (bi _) (fi _) (biInv_conv (bi _) (bi _)) (finiteSupport_convolution (fi _) (fi _) (bi _)),
        hA _ _ (bi _) (fi _) (bi _) (fi _), eP _ hj, eM _ hk]
    rw [ep, ArtinGaloisProofs.BlockSymmetricOperators.heckeCoefficient_eq_neg_one_pow hp, ArtinGaloisProofs.BlockSymmetricOperators.sM_eq_neg_one_pow hp, hinv, smul_mul_smul_comm, mul_smul_comm, ← pow_add, hjk,
      ← mul_assoc, (cz j).eq, mul_assoc]
  rw [e1]
  refine Commute.smul_left ?_ _
  have hb' : BiInv J J (symmetricTorusFunction (B.b + 1) ϖ (Rb D c n 𝔞) l : G (LocalCorrespondence.lf w.1) D.N → _) := biInv_sum _ fun p _ => bp _ _
  have hf' : HasFiniteCosetSupport J (symmetricTorusFunction (B.b + 1) ϖ (Rb D c n 𝔞) l : G (LocalCorrespondence.lf w.1) D.N → _) := finiteSupport_sum _ fun p _ => fp _ _
  exact ArtinGaloisProofs.HeckeOperatorComposition.commute_hop_of_comp_comm _ _ (localHeckeAction_comp_trace_comm hcc H0 Hn w ψΥ hY hb' hf' (symmetricTorusFunction_conv_comm hϖ hN hq hF l)) i

end ArtinGaloisProofs.TraceMapHeckeCommute

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.resCorNormalizedOfHeckeHom_holds : ArtinGalois.Fam.ResCorNormalizedOfHeckeHom := by
  unfold ArtinGalois.Fam.ResCorNormalizedOfHeckeHom
  intro hOps hF hHecke
  intro B D c W0 n 𝔞 hp hk
  obtain ⟨cH, hH⟩ := hHecke B D c W0 n 𝔞 hp hk
  have hId0 := ArtinGaloisProofs.ResCorCochainOperators.openId0 hp hk
  have hId := ArtinGaloisProofs.ResCorCochainOperators.open_baseChange_ideal (n := n) hId0
  obtain ⟨cN, hN⟩ := hOps.2.2.1 B D c W0 n (bI D c n 𝔞) hId
  obtain ⟨c0, h0⟩ := hOps.2.2.1 B D c W0 0 𝔞 hId0
  refine ⟨max (max cH cN) (max c0 1), fun cc hcc πU hπ ψU ψP ψM ψΥ hu hP hM hY i => ?_⟩
  have hc := hH cc (by omega) πU hπ ψU ψP ψM ψΥ hu hP hM hY i
  have key := fun w => ArtinGaloisProofs.TraceMapHeckeCommute.place hF hp (show 1 ≤ cc by omega) (h0 cc (by omega)) (hN cc (by omega))
    ψP ψM ψΥ hP hM hY w i
    (fun j => hc (Sum.inr (Sum.inl (w, ⟨B.b + 1, Nat.lt_succ_self _⟩))) (Sum.inr (Sum.inl (w, j))))
  refine ⟨fun w => (key w).1, fun t ht => ?_⟩
  induction ht using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨⟨w, l⟩, rfl⟩ := hx; exact (key w).2 l
  | algebraMap r => exact Algebra.commutes r _
  | add x y _ _ hx hy => exact hx.add_left hy
  | mul x y _ _ hx hy => exact hx.mul_left hy
