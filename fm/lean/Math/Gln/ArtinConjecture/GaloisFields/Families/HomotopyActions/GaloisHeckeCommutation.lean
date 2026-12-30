import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.HomotopyLimit
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.GeneratorsOpenIdeal
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisHeckeCommutation
open ArtinGaloisProofs.GaloisHomotopyComposition (om)
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

theorem mk_add {n : ℕ} (P Q : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) : AbstractLevelHeckeAlgebra.mk D c (P + Q) = AbstractLevelHeckeAlgebra.mk D c P + AbstractLevelHeckeAlgebra.mk D c Q :=
  map_add (Ideal.Quotient.mk (heckeRelationIdeal D c n)) P Q

theorem mk_mul {n : ℕ} (P Q : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) : AbstractLevelHeckeAlgebra.mk D c (P * Q) = AbstractLevelHeckeAlgebra.mk D c P * AbstractLevelHeckeAlgebra.mk D c Q :=
  map_mul (Ideal.Quotient.mk (heckeRelationIdeal D c n)) P Q

theorem mk_one {n : ℕ} : AbstractLevelHeckeAlgebra.mk D c (1 : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) = 1 :=
  map_one (Ideal.Quotient.mk (heckeRelationIdeal D c n))

theorem T_eq {n : ℕ} (w : PlaceOutsideLevel D n) (i : Fin D.N) :
    T D c n w (i.val + 1) = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, i))) := by
  have := i.isLt
  unfold T
  rw [dif_pos ⟨by omega, by omega⟩]
  rfl

def GaloisCommutesUpToHomotopy (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) (g : DworkFamily.St.AbsGaloisRat) (a a' : GradedMatrixMaps (C.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n)) : Prop :=
  MatrixHomotopic (C.d n) (C.d n) (fun i => C.opG n g i * a i) (fun i => a' i * C.opG n g i)

section abs
variable {A : Type} [CommRing A] {r : ℕ → ℕ} {d : MatrixDifferentials r A}

theorem smul_abs {G X : GradedMatrixMaps r r A} (hG : IsMatrixChainMap₂ d d G) (s : A) (e : MatrixHomotopic d d X (fun i => s • 1)) :
    MatrixHomotopic d d (fun i => G i * X i) (fun i => X i * G i) := by
  refine (MatrixHomotopic.mul_left G hG e).trans (MatrixHomotopic.trans ?_ (MatrixHomotopic.mul_right G hG e).symm)
  have : (fun i => G i * (s • (1 : Matrix (Fin (r i)) (Fin (r i)) A))) =
      fun i => (s • (1 : Matrix (Fin (r i)) (Fin (r i)) A)) * G i := funext fun i => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [this]
  exact MatrixHomotopic.refl _

theorem add_abs {G S T S' T' X X' : GradedMatrixMaps r r A} (hG : IsMatrixChainMap₂ d d G) (hX : MatrixHomotopic d d X (fun i => S i + T i))
    (hX' : MatrixHomotopic d d X' (fun i => S' i + T' i)) (h : MatrixHomotopic d d (fun i => G i * S i) (fun i => S' i * G i))
    (h' : MatrixHomotopic d d (fun i => G i * T i) (fun i => T' i * G i)) : MatrixHomotopic d d (fun i => G i * X i) (fun i => X' i * G i) := by
  refine (MatrixHomotopic.mul_left G hG hX).trans (MatrixHomotopic.trans ?_ (MatrixHomotopic.mul_right G hG hX').symm)
  simp only [Matrix.mul_add, Matrix.add_mul]
  exact MatrixHomotopic.add h h'

theorem mul_abs {G S T S' T' X X' : GradedMatrixMaps r r A} (hG : IsMatrixChainMap₂ d d G) (hT : IsMatrixChainMap₂ d d T) (hS : IsMatrixChainMap₂ d d S')
    (hX : MatrixHomotopic d d X (fun i => S i * T i)) (hX' : MatrixHomotopic d d X' (fun i => S' i * T' i))
    (h : MatrixHomotopic d d (fun i => G i * S i) (fun i => S' i * G i))
    (h' : MatrixHomotopic d d (fun i => G i * T i) (fun i => T' i * G i)) : MatrixHomotopic d d (fun i => G i * X i) (fun i => X' i * G i) := by
  refine (MatrixHomotopic.mul_left G hG hX).trans (MatrixHomotopic.trans ?_ (MatrixHomotopic.mul_right G hG hX').symm)
  have e3 := MatrixHomotopic.mul_right T hT h
  have e4 := MatrixHomotopic.mul_left S' hS h'
  simp only [Matrix.mul_assoc] at e3 e4 ⊢
  exact e3.trans e4

theorem comp_abs {G S X P : GradedMatrixMaps r r A} (hG : IsMatrixChainMap₂ d d G) (hX : MatrixHomotopic d d X P)
    (h : MatrixHomotopic d d (fun i => G i * S i) (fun i => P i * G i)) : MatrixHomotopic d d (fun i => G i * S i) (fun i => X i * G i) :=
  h.trans (MatrixHomotopic.mul_right G hG hX).symm

theorem chainHomotopic_of_MH {u v : GradedMatrixMaps r r A} (h : MatrixHomotopic d d u v) : ChainHomotopic d u v := h

end abs

theorem mx_comp_eq_map_mul {C : Cx D c (RamifiedHeckeFunction D c W0)} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)}
    (φ ψ : C.base n (Ideal.Quotient.mk 𝔞) ⟶ C.base n (Ideal.Quotient.mk 𝔞))
    (U V : GradedMatrixMaps (C.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n)) (hφ : ∀ i, mx φ i = (U i).map (Ideal.Quotient.mk 𝔞))
    (hψ : ∀ i, mx ψ i = (V i).map (Ideal.Quotient.mk 𝔞)) (i : ℕ) :
    mx (φ ≫ ψ) i = (V i * U i).map (Ideal.Quotient.mk 𝔞) :=
  (matrixOfChainMap_comp φ ψ i).trans ((congrArg₂ (fun M N => M * N) (hψ i) (hφ i)).trans Matrix.map_mul.symm)

theorem galoisCommutesUpToHomotopy_of_homotopic (hI : LiftIn) (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) (g : DworkFamily.St.AbsGaloisRat) (h : GalK D g)
    (a a' : GradedMatrixMaps (C.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n))
    (H : ∀ 𝔞 : Ideal (LevelWeightDiamondAlgebra D c n), IsOpenLevelIdeal n 𝔞 → ∃ φ ψ : C.base n (Ideal.Quotient.mk 𝔞) ⟶ C.base n (Ideal.Quotient.mk 𝔞),
      (∀ i, mx φ i = (a i).map (Ideal.Quotient.mk 𝔞)) ∧ (∀ i, mx ψ i = (a' i).map (Ideal.Quotient.mk 𝔞)) ∧
      Hq (φ ≫ opB C n 𝔞 (om D c W0 n g h)) (opB C n 𝔞 (om D c W0 n g h) ≫ ψ)) : GaloisCommutesUpToHomotopy C n g a a' := by
  obtain ⟨m, hm⟩ := C.bnd
  unfold GaloisCommutesUpToHomotopy
  refine MatrixHomotopic.mh_of_chainHomotopic (lift_open (D := D) (c := c) hI.2.2.1 hI.2.2.2 n (C.rk n) ⟨m, fun i hi => hm n i hi⟩ (C.d n)
    (fun i => C.opG n g i * a i) (fun i => a' i * C.opG n g i) fun 𝔞 ha => ?_)
  obtain ⟨φ, ψ, hφ, hψ, e⟩ := H 𝔞 ha
  exact chainHomotopic_of_MH (matrixHomotopic_congr (mh_mx_of_hq e) (mx_comp_eq_map_mul φ (opB C n 𝔞 (om D c W0 n g h)) a (C.opG n g) hφ (mx_opB_eq_map_opM C n 𝔞 _))
    (mx_comp_eq_map_mul (opB C n 𝔞 (om D c W0 n g h)) ψ (C.opG n g) a' (mx_opB_eq_map_opM C n 𝔞 _) hψ))

variable {C : Cx D c (RamifiedHeckeFunction D c W0)} {n : ℕ} {g : DworkFamily.St.AbsGaloisRat}

theorem isCh_pointwise_mul {u v : GradedMatrixMaps (C.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n)} (hu : IsMatrixChainMap₂ (C.d n) (C.d n) u) (hv : IsMatrixChainMap₂ (C.d n) (C.d n) v) :
    IsMatrixChainMap₂ (C.d n) (C.d n) (fun i => u i * v i) := fun i => by
  rw [← Matrix.mul_assoc, hu, Matrix.mul_assoc, hv, ← Matrix.mul_assoc]

def CmT (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) (g : DworkFamily.St.AbsGaloisRat) (s s' : AbstractLevelHeckeAlgebra D c n) : Prop := GaloisCommutesUpToHomotopy C n g (C.opT n s) (C.opT n s')

theorem cm_smul (s : LevelWeightDiamondAlgebra D c n) : CmT C n g (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) := by
  unfold CmT GaloisCommutesUpToHomotopy
  exact smul_abs (C.opGc n g) s (MatrixHomotopic.mh_of_chainHomotopic (C.opT_algebraMap n s))

theorem cm_add {s t s' t' : AbstractLevelHeckeAlgebra D c n} (h : CmT C n g s s') (h' : CmT C n g t t') : CmT C n g (s + t) (s' + t') := by
  unfold CmT GaloisCommutesUpToHomotopy at h h' ⊢
  exact add_abs (C.opGc n g) (MatrixHomotopic.mh_of_chainHomotopic (C.opT_add n s t)) (MatrixHomotopic.mh_of_chainHomotopic (C.opT_add n s' t')) h h'

theorem cm_mul {s t s' t' : AbstractLevelHeckeAlgebra D c n} (h : CmT C n g s s') (h' : CmT C n g t t') : CmT C n g (s * t) (s' * t') := by
  unfold CmT GaloisCommutesUpToHomotopy at h h' ⊢
  exact mul_abs (C.opGc n g) (C.opT_isChain n t) (C.opT_isChain n s') (MatrixHomotopic.mh_of_chainHomotopic (C.opT_mul n s t)) (MatrixHomotopic.mh_of_chainHomotopic (C.opT_mul n s' t')) h h'

theorem gen_inl (hI : LiftIn) (hD : D.Neat) (hC : C.Spec2 W0) (h : GalK D g) (w : PlaceOutsideLevel D n) (i : Fin D.N) :
    CmT C n g (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, i)))) (AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra n g (MvPolynomial.X (Sum.inl (w, i))))) := by
  have hlt := i.isLt
  have hn : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (mvF (D := D) g w.1) := (galoisMovePlace h w).2
  have act : galoisActionFreeHeckeAlgebra n g (MvPolynomial.X (Sum.inl (w, i))) = if g ∈ DworkFamily.St.Gal B.E then HeckeGenerator (c := c) n (mvF (D := D) g w.1) (i.val + 1)
      else HeckeGenerator n (mvF (D := D) g w.1) (D.N - (i.val + 1)) * InverseCentralHeckeGenerator n (mvF (D := D) g w.1) := by
    rw [galoisActionFreeHeckeAlgebra, MvPolynomial.aeval_X]
  have sI : InverseCentralHeckeGenerator (c := c) n (mvF (D := D) g w.1) = MvPolynomial.X (Sum.inr (galoisMovePlace h w)) := dif_pos hn
  by_cases ht : FixesBaseFieldPointwise (B := B) g
  · rw [act, if_pos (ArtinGaloisProofs.LevelGaloisStability.mem_gal.2 ht), HeckeGenerator, dif_pos hn, dif_pos ⟨by omega, by omega⟩, ← T_eq]
    show CmT C n g _ (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (galoisMovePlace h w, i))))
    rw [← T_eq]
    exact galoisCommutesUpToHomotopy_of_homotopic hI C n g h _ _ fun 𝔞 ha => ⟨_, _, fun j => mx_opB_eq_map_opM C n 𝔞 (omT D c W0 n w i) j,
      fun j => mx_opB_eq_map_opM C n 𝔞 (omT D c W0 n (galoisMovePlace h w) i) j, (level1 hI C hD hC n 𝔞 ha g h).1 ht w i⟩
  · rw [act, if_neg fun e => ht (ArtinGaloisProofs.LevelGaloisStability.mem_gal.1 e), sI]
    by_cases hi : i.val + 1 = D.N
    · rw [HeckeGenerator, dif_pos hn, dif_neg (by omega), if_pos (by omega), one_mul, ← T_eq]
      exact galoisCommutesUpToHomotopy_of_homotopic hI C n g h _ _ fun 𝔞 ha => ⟨_, _, fun j => mx_opB_eq_map_opM C n 𝔞 (omT D c W0 n w i) j,
        fun j => mx_opB_eq_map_opM C n 𝔞 (omI D c W0 n (galoisMovePlace h w)) j, (level1 hI C hD hC n 𝔞 ha g h).2.2.1 ht w i hi⟩
    · let k : Fin D.N := ⟨D.N - (i.val + 1) - 1, by omega⟩
      rw [HeckeGenerator, dif_pos hn, dif_pos ⟨by omega, by omega⟩]
      show CmT C n g _ (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (galoisMovePlace h w, k)) * MvPolynomial.X (Sum.inr (galoisMovePlace h w))))
      rw [mul_comm, mk_mul, ← T_eq, ← T_eq]
      have e : GaloisCommutesUpToHomotopy C n g (C.opT n (T D c n w (i.val + 1))) (fun j =>
          C.opT n (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr (galoisMovePlace h w)))) j * C.opT n (T D c n (galoisMovePlace h w) (k.val + 1)) j) :=
        galoisCommutesUpToHomotopy_of_homotopic hI C n g h _ _ fun 𝔞 ha => ⟨_, _, fun j => mx_opB_eq_map_opM C n 𝔞 (omT D c W0 n w i) j,
          mx_comp_eq_map_mul (opB C n 𝔞 (omT D c W0 n (galoisMovePlace h w) k)) (opB C n 𝔞 (omI D c W0 n (galoisMovePlace h w)))
            (C.opT n (T D c n (galoisMovePlace h w) (k.val + 1))) (C.opT n (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr (galoisMovePlace h w)))))
            (mx_opB_eq_map_opM C n 𝔞 _) (mx_opB_eq_map_opM C n 𝔞 _),
          (level1 hI C hD hC n 𝔞 ha g h).2.2.2.2 ht w i k (by show i.val + (D.N - (i.val + 1) - 1) + 2 = D.N; omega)⟩
      unfold CmT GaloisCommutesUpToHomotopy
      unfold GaloisCommutesUpToHomotopy at e
      exact comp_abs (C.opGc n g) (MatrixHomotopic.mh_of_chainHomotopic (C.opT_mul n (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr (galoisMovePlace h w))))
        (T D c n (galoisMovePlace h w) (k.val + 1)))) e

theorem gen_inr (hI : LiftIn) (hD : D.Neat) (hC : C.Spec2 W0) (h : GalK D g) (w : PlaceOutsideLevel D n) :
    CmT C n g (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) (AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra n g (MvPolynomial.X (Sum.inr w)))) := by
  have hn : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (mvF (D := D) g w.1) := (galoisMovePlace h w).2
  have act : galoisActionFreeHeckeAlgebra n g (MvPolynomial.X (Sum.inr w)) = if g ∈ DworkFamily.St.Gal B.E then InverseCentralHeckeGenerator (c := c) n (mvF (D := D) g w.1)
      else HeckeGenerator n (mvF (D := D) g w.1) D.N := by
    rw [galoisActionFreeHeckeAlgebra, MvPolynomial.aeval_X]
  have sI : InverseCentralHeckeGenerator (c := c) n (mvF (D := D) g w.1) = MvPolynomial.X (Sum.inr (galoisMovePlace h w)) := dif_pos hn
  by_cases ht : FixesBaseFieldPointwise (B := B) g
  · rw [act, if_pos (ArtinGaloisProofs.LevelGaloisStability.mem_gal.2 ht), sI]
    exact galoisCommutesUpToHomotopy_of_homotopic hI C n g h _ _ fun 𝔞 ha => ⟨_, _, fun j => mx_opB_eq_map_opM C n 𝔞 (omI D c W0 n w) j,
      fun j => mx_opB_eq_map_opM C n 𝔞 (omI D c W0 n (galoisMovePlace h w)) j, (level1 hI C hD hC n 𝔞 ha g h).2.1 ht w⟩
  · rw [act, if_neg fun e => ht (ArtinGaloisProofs.LevelGaloisStability.mem_gal.1 e)]
    by_cases hN : 0 < D.N
    · let k : Fin D.N := ⟨D.N - 1, by omega⟩
      rw [HeckeGenerator, dif_pos hn, dif_pos ⟨hN, le_rfl⟩]
      show CmT C n g _ (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (galoisMovePlace h w, k))))
      rw [← T_eq]
      refine galoisCommutesUpToHomotopy_of_homotopic hI C n g h _ _ fun 𝔞 ha => ⟨_, _, fun j => mx_opB_eq_map_opM C n 𝔞 (omI D c W0 n w) j,
        fun j => mx_opB_eq_map_opM C n 𝔞 (omT D c W0 n (galoisMovePlace h w) k) j,
        (level1 hI C hD hC n 𝔞 ha g h).2.2.2.1 ht w k (by show D.N - 1 + 1 = D.N; omega)⟩
    · exact absurd (lastIndex₂ D).isLt (by omega)

theorem gtN (hI : LiftIn) : ComplexGaloisHeckeProperty := by
  intro B D c W0 C hOK hC g h t t' hr n
  obtain ⟨P, hP, hP'⟩ := hr n
  rw [← hP, ← hP']
  show CmT C n g (AbstractLevelHeckeAlgebra.mk D c P) (AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra n g P))
  clear hP hP'
  induction P using MvPolynomial.induction_on with
  | C s =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact cm_smul s
  | add P Q hP hQ =>
    rw [map_add, mk_add, mk_add]
    exact cm_add hP hQ
  | mul_X P x hP =>
    rw [map_mul, mk_mul, mk_mul]
    refine cm_mul hP ?_
    rcases x with ⟨w, i⟩ | w
    · exact gen_inl hI hOK.2 hC h w i
    · exact gen_inr hI hOK.2 hC h w

end ArtinGaloisProofs.GaloisHeckeCommutation

theorem ArtinGalois.Fam.galois_hecke_commute_up_to_homotopy : ArtinGalois.Fam.GaloisHeckeOfLift := by
  unfold ArtinGalois.Fam.GaloisHeckeOfLift
  exact fun hI => ArtinGaloisProofs.GaloisHeckeCommutation.gtN hI
