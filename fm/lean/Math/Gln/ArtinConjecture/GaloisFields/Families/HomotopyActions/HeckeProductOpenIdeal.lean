import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.LimitOverOpenIdeals
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.HeckeConvolution
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open HomologicalComplex (homologyMap)
open ArtinGaloisProofs.CochainHomotopyLifting
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeConvolutionHomotopy
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

theorem rnComm_of (h11 : PositiveOperatorsCommute) : RnComm := by
  intro B D c W0 n 𝔞 cc hop w hw ψ ψ' h h' q
  have a : ∀ φ, ((∃ i ≤ B.b + 1, IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) φ) ∨
      ∃ i ≤ B.b, IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) φ) → IsPositiveOperatorAt D c W0 n 𝔞 cc w φ :=
    fun φ h => h.elim (fun ⟨i, _, hi⟩ => Or.inl ⟨i, hi⟩) fun ⟨i, _, hi⟩ => Or.inr (Or.inl ⟨i, hi⟩)
  have hc : ∀ x y : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc),
      cochainMapOfHom D (x ≫ y) = cochainMapOfHom D x ≫ cochainMapOfHom D y := fun x y => Functor.map_comp _ x y
  rw [← hc, ← hc, h11 B D c W0 n 𝔞 cc ψ ψ' w hop hw (a ψ h) (a ψ' h')]

theorem eff_at (hI : LiftIn) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hD : D.Neat) (hC : C.Spec2 W0) (n : ℕ)
    (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (ha : IsOpenLevelIdeal n 𝔞) :
    ∃ (cc : ℕ) (ψH : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (f : C.base n (Ideal.Quotient.mk 𝔞) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
      (e : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (m : ℕ),
      OpHyp D c W0 n 𝔞 cc ∧ (∀ h, IsHeckeAlgebraOperator D c W0 n 𝔞 cc h (ψH h)) ∧ Eff f e m ∧
      ∀ h, Hq (C.opA n 𝔞 _ (C.opHc n h) ≫ f) (f ≫ cochainMapOfHom D (ψH h)) := by
  obtain ⟨hops, hG, -, hOF⟩ := hI
  obtain ⟨hid, hfin⟩ := hOF B D c n 𝔞 ha
  have hfinH := finite_Cc hops (fun B => descendedLatticeFreeSpanningAllBases_holds B) D c W0 hD n 𝔞 hfin
  obtain ⟨-, -, h7, h8T, h8U, h8H, h8R, h8G, h9, -, h11, -⟩ := hops
  have hRc := rnComm_of h11
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n 𝔞 hid
  obtain ⟨c8, hc8⟩ := h8G B D c W0 n 𝔞 hid
  obtain ⟨πU, hπ, hs⟩ := hC
  obtain ⟨c0, hc0⟩ := hs n 𝔞 ha
  obtain ⟨cc, k1, k8, k7, k0⟩ : ∃ cc, 1 ≤ cc ∧ c8 ≤ cc ∧ c7 ≤ cc ∧ c0 ≤ cc :=
    ⟨1 + c8 + c7 + c0, by omega, by omega, by omega, by omega⟩
  have hop : OpHyp D c W0 n 𝔞 cc := ⟨hid, k1, hc7 cc k7⟩
  let U := LevelSubgroup D n cc
  let ρ := coefficientModuleRep D c W0 n 𝔞 cc
  choose ψT hψT using fun (w : PlaceOutsideLevel D n) (i : Fin D.N) =>
    (h8T B D c W0 n 𝔞 cc hop w.1 w.2).1 (i.val + 1) (by omega) (by omega)
  choose ψI hψI using fun w : PlaceOutsideLevel D n => (h8T B D c W0 n 𝔞 cc hop w.1 w.2).2
  choose ψH hψH using h8H B D c W0 n 𝔞 cc hop
  choose ψU hψU using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => h8U B D c W0 n 𝔞 cc hop w.1 w.2 _ (hπ w)
  have eP : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b + 1 →
      IsPositiveDiagonalOperator D U ρ w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := fun w i =>
    if h : i ≤ B.b + 1 then ((h8R B D c W0 n 𝔞 cc hop w.1 w.2).1 i h).imp fun ψ hψ _ => hψ else ⟨0, fun h' => absurd h' h⟩
  choose ψP hψP using eP
  have eM : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b →
      IsShiftedNegativeDiagonalOperator D U ρ w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := fun w i =>
    if h : i ≤ B.b then ((h8R B D c W0 n 𝔞 cc hop w.1 w.2).2.1 i h).imp fun ψ hψ _ => hψ else ⟨0, fun h' => absurd h' h⟩
  choose ψM hψM using eM
  have eG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹), ∃ ψ, ∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' ψ := fun γ hγ' =>
    if h : GalK D γ then (hc8 cc k8 hop γ h hγ' (hG B D n cc γ h k1)).imp fun ψ hψ _ => hψ
    else ⟨0, fun h' => absurd h' h⟩
  choose ψG hψG using eG
  obtain ⟨f, hf, hfω⟩ := hc0 cc k0 ψT ψI ψH ψU ψP ψM ψG hψT hψI hψH hψU hψP hψM fun γ hγ hγ' => hψG γ hγ' hγ
  have q := fun ω => Hq.of_homotopy (hfω ω).some
  let S : (LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ) → Prop := Lifts f
  have hSU : ∀ w, S (cochainMapOfHom D (ψU w)) := fun w => ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inl w))))⟩
  have hSP : ∀ w i, i < B.b + 2 → S (cochainMapOfHom D (ψP w i)) := fun w i hi =>
    ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩))))))⟩
  have hSM : ∀ w i, i < B.b + 1 → S (cochainMapOfHom D (ψM w i)) := fun w i hi =>
    ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩)))))))⟩
  have o9 : ∀ (w w' : RamanujanSelberg.Pl D.K) ψ ψ', IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w' ψ' → w' ≠ w →
      ∀ i, Commute (hm (cochainMapOfHom D ψ) i) (hm (cochainMapOfHom D ψ') i) := by
    intro w w' ψ ψ' hw hw' hne i
    have := congrArg (fun x => hm (cochainMapOfHom D x) i) (h9 B D c W0 n 𝔞 cc ψ ψ' w hop hw (Or.inl ⟨w', hne, hw'⟩))
    change hm (cochainMapOfHom D (ψ ≫ ψ')) i = hm (cochainMapOfHom D (ψ' ≫ ψ)) i at this
    have hc : ∀ a b : FuR D U ρ ⟶ FuR D U ρ, cochainMapOfHom D (a ≫ b) = cochainMapOfHom D a ≫ cochainMapOfHom D b := fun a b => Functor.map_comp _ a b
    rw [hc, hc, cohomologyEnd_comp₂, cohomologyEnd_comp₂] at this
    exact this.symm
  have atU : ∀ w, IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 (ψU w) := fun w => Or.inr (Or.inl ⟨w.2, _, hψU w⟩)
  let Bs : (LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ) → Prop := fun e => (∃ w, e = cochainMapOfHom D (ψU w)) ∨
    ∃ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (ψ : _), e = cochainMapOfHom D ψ ∧
      ((∃ i ≤ B.b + 1, IsPositiveDiagonalOperator D U ρ w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ) ∨
        ∃ i ≤ B.b, IsShiftedNegativeDiagonalOperator D U ρ w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ)
  have atR : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) ψ, ((∃ i ≤ B.b + 1, IsPositiveDiagonalOperator D U ρ w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ) ∨
        ∃ i ≤ B.b, IsShiftedNegativeDiagonalOperator D U ρ w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ) → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 ψ := fun w ψ h =>
    Or.inr (Or.inr ⟨w.2, h.elim (fun ⟨i, _, hi⟩ => Or.inl ⟨i, hi⟩) fun ⟨i, _, hi⟩ => Or.inr (Or.inl ⟨i, hi⟩)⟩)
  have hBB : ∀ a b, Bs a → Bs b → ∀ i, Commute (hm a i) (hm b i) := by
    rintro a b (⟨w, rfl⟩ | ⟨w, ψ, rfl, hw⟩) (⟨w', rfl⟩ | ⟨w', ψ', rfl, hw'⟩) i
    · by_cases h : w' = w
      · subst h; exact Commute.refl _
      · exact o9 _ _ _ _ (atU w) (atU w') (fun e => h (Subtype.ext e)) i
    · by_cases h : w'.1 = w.1
      · exact absurd (h ▸ w.2) (fun hP => not_mem_both_place_sets D n w'.1 hP w'.2)
      · exact o9 _ _ _ _ (atU w) (atR w' ψ' hw') h i
    · by_cases h : w'.1 = w.1
      · exact absurd (h ▸ w'.2) (fun hP => not_mem_both_place_sets D n w.1 hP w.2)
      · exact o9 _ _ _ _ (atR w ψ hw) (atU w') h i
    · by_cases h : w' = w
      · subst h
        have := congrArg ModuleCat.Hom.hom (hRc B D c W0 n 𝔞 cc hop w'.1 w'.2 ψ ψ' hw hw' i)
        change hm (cochainMapOfHom D ψ ≫ cochainMapOfHom D ψ') i = hm (cochainMapOfHom D ψ' ≫ cochainMapOfHom D ψ) i at this
        rw [cohomologyEnd_comp₂, cohomologyEnd_comp₂] at this
        exact this.symm
      · exact o9 _ _ _ _ (atR w ψ hw) (atR w' ψ' hw') (fun e => h (Subtype.ext e)) i
  have bP : ∀ w i, i ≤ B.b + 1 → Bs (cochainMapOfHom D (ψP w i)) := fun w i hi => Or.inr ⟨w, _, rfl, Or.inl ⟨i, hi, hψP w i hi⟩⟩
  have bM : ∀ w i, i ≤ B.b → Bs (cochainMapOfHom D (ψM w i)) := fun w i hi => Or.inr ⟨w, _, rfl, Or.inr ⟨i, hi, hψM w i hi⟩⟩
  obtain ⟨m, hm₁⟩ := C.bnd
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (Rn_finite D n)).fintype
  let op := Sum.elim
    (fun j : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} => match j with
      | Sum.inl w => cochainMapOfHom D (ψU w)
      | Sum.inr w => cochainMapOfHom D (ψP w (B.b + 1)))
    (fun j : ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)) =>
      match j with
      | Sum.inl (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
            (((i.val * (i.val - 1) / 2 : ℕ) : ℤ) - ((i.val * B.b : ℕ) : ℤ))) • cochainMapOfHom D (ψP w i.val) -
          (((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * (Nat.choose (B.b + 1) i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) • 𝟙 (LevelCochainComplex₃ D U ρ))
      | Sum.inr (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
            ((i.val * (i.val + 1) / 2 : ℕ) : ℤ)) • cochainMapOfHom D (ψM w i.val) -
          ((Nat.choose B.b i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • cochainMapOfHom D (ψP w (B.b + 1))))
  have hbase : ∀ i u b, Bs b → Commute (hm (op u) i) (hm b i) := by
    rintro i ((w | w) | (⟨w, j⟩ | ⟨w, j⟩)) b hb
    · exact hBB _ _ (Or.inl ⟨w, rfl⟩) hb i
    · exact hBB _ _ (bP w _ le_rfl) hb i
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂, cohomologyEnd_id]
      exact ((hBB _ _ (bP w _ (by omega)) hb i).smul_left _).sub_left ((Commute.one_left _).smul_left _)
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂]
      exact ((hBB _ _ (bM w _ (by omega)) hb i).smul_left _).sub_left ((hBB _ _ (bP w _ le_rfl) hb i).smul_left _)
  have hcomm : ∀ i, i ≤ m → ∀ u v, Commute (hm (op u) i) (hm (op v) i) := by
    rintro i - u ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
    · exact hbase i u _ (Or.inl ⟨w, rfl⟩)
    · exact hbase i u _ (bP w _ le_rfl)
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂, cohomologyEnd_id]
      exact ((hbase i u _ (bP w _ (by omega))).smul_right _).sub_right ((Commute.one_right _).smul_right _)
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂]
      exact ((hbase i u _ (bM w _ (by omega))).smul_right _).sub_right ((hbase i u _ (bP w _ le_rfl)).smul_right _)
  obtain ⟨e, he, hproj⟩ := exists_proj (Sum.elim (fun _ => true) (fun _ => false)) op m (fun i _ => hfinH cc k1 i)
    hcomm S (Lifts.one f) (fun a b ha hb => ha.comp hb) (fun a b ha hb => ha.sub hb) (by
      rintro ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
      · exact hSU w
      · exact hSP w _ (by omega)
      · exact ((hSP w _ j.2).smul _).sub ((Lifts.one f).smul _)
      · exact ((hSM w _ j.2).smul _).sub ((hSP w _ (by omega)).smul _))
  have r1 : ∀ i, LinearMap.range (homologyMap f i).hom =
      ⨅ u, fittingPart (Sum.elim (fun _ => true) (fun _ => false) u) (hm (op u) i) := fun i => (hf i).2.trans (part3_eq _ _ i)
  exact ⟨cc, ψH, f, e, m, hop, hψH, eff_of (nice_base C n 𝔞 fun i hi => hm₁ n i hi) (fun i => (hf i).1)
    (fun i hi => (r1 i).symm ▸ (hproj i hi).1) (fun i hi x hx => (hproj i hi).2 x ((r1 i) ▸ hx)) he,
    fun h => q (Sum.inr (Sum.inr (Sum.inl h)))⟩

theorem hmul_mod (hI : LiftIn) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hD : D.Neat) (hC : C.Spec2 W0) (n : ℕ)
    (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (ha : IsOpenLevelIdeal n 𝔞) (hh hh' : RamifiedHeckeFunction D c W0) {Rs Rs' : Finset (FiniteAdelicGL₁₁ D)}
    (hR : ArtinGaloisProofs.LocalLevelHeckeOperator.Valid D hh Rs) (hR' : ArtinGaloisProofs.LocalLevelHeckeOperator.Valid D hh' Rs') :
    MatrixHomotopic (fun i => (C.d n i).map (Ideal.Quotient.mk 𝔞)) (fun i => (C.d n i).map (Ideal.Quotient.mk 𝔞))
      (fun i => (C.opH n hh i * C.opH n hh' i).map (Ideal.Quotient.mk 𝔞))
      (fun i => (C.opH n (conv hh hh' Rs Rs' hR hR') i).map (Ideal.Quotient.mk 𝔞)) := by
  obtain ⟨cc, ψH, f, e, m, hop, hψ, hE, hq⟩ := eff_at hI C hD hC n 𝔞 ha
  obtain ⟨R2, hR2⟩ := exists_valid (hI.1.1 B) (conv hh hh' Rs Rs' hR hR')
  have e2 : ψH hh' ≫ ψH hh = ψH (conv hh hh' Rs Rs' hR hR') :=
    isHeckeAlgebraOperator_unique₂ n 𝔞 cc _ hR2 (isHeckeAlgebraOperator_comp n 𝔞 cc hop.2.2 hh hh' hR hR' (hψ hh) (hψ hh')) (hψ _)
  have ec : cochainMapOfHom D (ψH hh') ≫ cochainMapOfHom D (ψH hh) = cochainMapOfHom D (ψH (conv hh hh' Rs Rs' hR hR')) := by
    rw [← e2]; exact (Functor.map_comp _ _ _).symm
  have h1 : Hq ((C.opA n 𝔞 _ (C.opHc n hh') ≫ C.opA n 𝔞 _ (C.opHc n hh)) ≫ f)
      (f ≫ cochainMapOfHom D (ψH (conv hh hh' Rs Rs' hR hR'))) := by
    have a1 := (hq hh).whiskerL (C.opA n 𝔞 _ (C.opHc n hh'))
    have a2 := (hq hh').whiskerR (cochainMapOfHom D (ψH hh))
    simp only [Category.assoc] at a1 a2 ⊢
    rw [← ec]
    exact a1.trans a2
  have h2 : Hq ((C.opA n 𝔞 _ (C.opHc n hh') ≫ C.opA n 𝔞 _ (C.opHc n hh)) ≫ f)
      (C.opA n 𝔞 _ (C.opHc n (conv hh hh' Rs Rs' hR hR')) ≫ f) := h1.trans (hq _).symm
  refine matrixHomotopic_congr (mh_mx_of_hq (hE.unique hE.1 h2)) (fun i => ?_) fun i => ?_
  · refine (matrixOfChainMap_comp _ _ i).trans ?_
    rw [Matrix.map_mul]
    exact congr_arg₂ (· * ·) (mx_toCCHom_apply _ _ i) (mx_toCCHom_apply _ _ i)
  · exact mx_toCCHom_apply _ _ i

end ArtinGaloisProofs.HeckeConvolutionHomotopy
