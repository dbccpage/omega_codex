import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.TriangularTranslation
import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.Triangularity
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.MeasurePreserving
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.QuadraticExtensionCoordinates (re im BaseFieldSectionIndex baseFieldCoordEquiv baseFieldCoordProdEquiv re_cont im_cont)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r : ℕ} (h : r ≤ n) {j L : ℕ}

theorem continuous_Yb : Continuous fun P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) => ProductLowerRightBlock Q h j L P := by
  have he := ArtinGaloisProofs.QuadraticExtensionCoordinates.cont_e Q
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [ProductLowerRightBlock, lowerRightBlock_section_apply]
  split_ifs <;> fun_prop

theorem continuous_Zb : Continuous fun P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) => ProductUpperRightBlock Q h j L P := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [ProductUpperRightBlock, upperRightBlock_upperRightUnipotent_apply]
  split_ifs <;> fun_prop

theorem continuous_Qb : Continuous fun P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) => Qb Q h j L P := by
  have he := ArtinGaloisProofs.QuadraticExtensionCoordinates.cont_e Q
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Qb, uJ_lower_left_block_apply]
  split_ifs <;> fun_prop

theorem continuous_Pb : Continuous fun P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) => ProductLowerLeftBlock Q h j L P := by
  have he := ArtinGaloisProofs.QuadraticExtensionCoordinates.cont_e Q
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [ProductLowerLeftBlock, lowerLeftBlock_rowUnipotent_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, QL.zc]
  split_ifs <;> fun_prop

theorem out_cont (hrj : r < j) (hjn : j < n) (x : Fin r → Q.x.K) :
    Continuous fun P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) => (pJ Q h j L hrj hjn x P, pz Q h j L hrj hjn P) := by
  have he := ArtinGaloisProofs.QuadraticExtensionCoordinates.cont_e Q
  have hre := re_cont Q
  have him := im_cont Q
  have hY := continuous_Yb Q h (j := j) (L := L)
  have hZ := continuous_Zb Q h (j := j) (L := L)
  have hQ := continuous_Qb Q h (j := j) (L := L)
  have hP := continuous_Pb Q h (j := j) (L := L)
  have hW : Continuous fun P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) => SchurComplementLowerLeftBlock Q h j L x P :=
    (hP.add hQ).add (hY.matrix_mul continuous_const)
  have hYt : Continuous fun P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) => SchurComplementBlock Q h j L x P :=
    (((hP.add hQ).matrix_mul hZ).add hY).sub (hW.matrix_mul hZ)
  have hT : Continuous fun P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) => Tm Q h j L x P := hYt.matrix_map hre
  have hA : Continuous fun P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) => (BlockDiagonalUnipotent Q h j L x P).adjugate :=
    (continuous_const.add ((continuous_const.matrix_mul hT).matrix_mul continuous_const)).matrix_adjugate
  have hH : Continuous fun P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) => StabiliserNilpotentPartMap Q h j L x P :=
    (((continuous_const.matrix_mul hT).matrix_mul continuous_const).matrix_mul hA).matrix_map he
  have hX : Continuous fun P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) => NewSectionLowerLeft Q h j L x P :=
    ((hW.matrix_map him).matrix_map he).add (hH.matrix_mul continuous_const)
  have hYp : Continuous fun P : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) => NewSectionLowerRight Q h j L x P :=
    (continuous_const.sub hH).matrix_mul hYt
  refine continuous_prodMk.2 ⟨continuous_prodMk.2 ⟨?_, continuous_prodMk.2 ⟨?_, continuous_prodMk.2 ⟨?_, ?_⟩⟩⟩, ?_⟩
  · exact continuous_pi fun p => hre.comp (hX.matrix_elem _ _)
  · exact continuous_pi fun p => him.comp (hYp.matrix_elem _ _)
  · exact continuous_pi fun p => hYp.matrix_elem _ _
  · exact continuous_pi fun p => hZ.matrix_elem _ _
  · exact continuous_pi fun p => hZ.matrix_elem _ _

theorem continuous_negatedCoordinateEquiv : Continuous (negatedCoordinateEquiv Q n r j L) := by
  have h0 : Continuous fun b : I1 n r j L → Q.y.K =>
      (baseFieldCoordProdEquiv Q n r (j - 1) (Sum.elim (fun i => b (.inr i)) fun _ => 0)).1 := by
    refine continuous_fst.comp ((ArtinGaloisProofs.QuadraticExtensionCoordinates.continuous_baseFieldCoordProdEquiv Q).comp (continuous_pi fun s => ?_))
    rcases s with i | i
    · exact continuous_apply _
    · exact continuous_const
  refine continuous_prodMk.2 ⟨?_, h0⟩
  exact continuous_pi fun c => (continuous_apply (Sum.inl c : I1 n r j L)).neg

theorem continuous_coordinateEquiv_symm : Continuous (baseFieldCoordProdEquiv Q n r j).symm := by
  refine continuous_pi fun s => ?_
  rcases s with i | (t | t)
  · exact ((continuous_apply i).comp ((ArtinGaloisProofs.QuadraticExtensionCoordinates.continuous_baseFieldCoordEquiv_symm Q j).comp continuous_fst)).congr
      fun S => (coordinateEquiv_symm_inl Q S i).symm
  · exact ((re_cont Q).comp ((continuous_apply t).comp continuous_snd)).congr fun S => (coordinateEquiv_symm_inr_eq_re_im Q S t).1.symm
  · exact ((im_cont Q).comp ((continuous_apply t).comp continuous_snd)).congr fun S => (coordinateEquiv_symm_inr_eq_re_im Q S t).2.symm

theorem thetaE (hrj : r < j) (hjn : j < n) (hL : j + r = n + L) (h2r : 2 * r < n) (hL1 : 1 ≤ L)
    (x : Fin r → Q.x.K) : ∃ E : ((Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) ≃ᵐ (Q.SectionCoordinates n r j × (Fin r → Q.x.K)),
      MeasurePreserving E ((Measure.pi fun _ => Q.Dy.dx).prod (Q.muJ n r (j - 1)))
        ((Q.muJ n r j).prod (Measure.pi fun _ => Q.Dx.dx)) ∧
      ∀ s, E s = (pJ Q h j L hrj hjn x s, pz Q h j L hrj hjn s) := by
  have o : AdmissibleParameters n r j L := ⟨hrj, hjn, hL, h2r, hL1⟩
  set e := indexMatchingEquiv o
  let dd : (I2 n r j → Q.y.K) → (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) := fun a => negatedCoordinateEquiv Q n r j L fun i => a (e.symm i)
  let c : (I2 n r j → Q.y.K) → I2 n r j → Q.y.K := fun a i => a i - CoordinateMapBaseField Q h o x (dd a) i
  have hC : ∀ a, MatchedSourceCoordinate Q o (dd a) = a := fun a => funext fun i => by
    simp [MatchedSourceCoordinate, dd, e]
  have hdd : Continuous dd := (continuous_negatedCoordinateEquiv Q).comp (continuous_pi fun i => continuous_apply _)
  have hc : Continuous c := continuous_pi fun i => (continuous_apply i).sub
    ((continuous_apply i).comp ((continuous_coordinateEquiv_symm Q).comp ((out_cont Q h hrj hjn x).comp hdd)))
  have hd : ∀ a a' : I2 n r j → Q.y.K, ∀ i, (∀ t, lv n r j t < lv n r j i → a t = a' t) → c a i = c a' i := by
    intro a a' i hag
    have hm := matchedSourceCoordinate_sub_coordinateMap_eq Q h o x (dd a) (dd a') i (fun t ht => by rw [hC, hC]; exact hag t ht)
    rwa [hC, hC] at hm
  obtain ⟨S, hS, hSm⟩ := shearE Q.Dy.dx (lv n r j) c hc hd
  let R := MeasurableEquiv.piCongrLeft (fun _ : I1 n r j L => Q.y.K) e
  refine ⟨((negatedCoordinateEquiv Q n r j L).symm.trans (R.symm.trans (S.trans (baseFieldCoordProdEquiv Q n r j)))),
    ((((ArtinGaloisProofs.QuadraticExtensionCoordinates.measurePreserving_baseFieldCoordProdEquiv Q n r j).comp hSm).comp
      (MeasurePreserving.symm _ (measurePreserving_piCongrLeft (fun _ : I1 n r j L => Q.Dy.dx) e))).comp
      (MeasurePreserving.symm _ (measurePreserving_negatedCoordinateEquiv Q n r j L))), fun s => ?_⟩
  have e1 : dd (R.symm ((negatedCoordinateEquiv Q n r j L).symm s)) = s := by
    simp [dd, R, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  show baseFieldCoordProdEquiv Q n r j (S (R.symm ((negatedCoordinateEquiv Q n r j L).symm s))) = _
  have e2 : S (R.symm ((negatedCoordinateEquiv Q n r j L).symm s)) = CoordinateMapBaseField Q h o x s := funext fun i => by
    rw [hS]; simp only [c, e1]; abel
  rw [e2, CoordinateMapBaseField, MeasurableEquiv.apply_symm_apply]

end ArtinGaloisProofs.ThetaBlockAlgebra
