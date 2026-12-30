import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.UniformLevel
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.LevelLoweringReduction
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.LevelInclusion
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryComparison.CochainNaturality
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.QuotientCoefficients
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryOperators.DistinctPlacesCommute
import Gln.ArtinConjecture.GaloisFields.Families.ModelComparison.OpenIdealMatching
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RamifiedPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MatchesRestrictScalars
open ArtinGalois.Fam ArtinGalois.Fam.UniformLevelHeckeOperators
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

abbrev OpFam (W0 : BasicWeightData D) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Type := AllOperatorIndex D c W0 n → (CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc)

abbrev IsOperatorFamily (W0 : BasicWeightData D) (πU : ∀ w : PPl D, w.1.adicCompletion D.K) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (op : OpFam W0 𝔞 cc) : Prop :=
  ∀ x, IsIndexedOperatorOverRing W0 (Ideal.Quotient.mk 𝔞) cc πU x (op x)

def tC {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) :
    HeckeOperatorIndex₆ D c W0 n → ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)
  | Sum.inl a => C.opT n (T D c n a.1 (a.2.val + 1))
  | Sum.inr h => C.opH n h

theorem isChain_tC {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) : ∀ t, IsChain (C.d n) (tC C (n := n) t)
  | Sum.inl a => C.opT_isChain n (T D c n a.1 (a.2.val + 1))
  | Sum.inr h => C.opHc n h

def MatchesHeckeOperators (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (πU : ∀ w : PPl D, w.1.adicCompletion D.K)
    (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Prop :=
  ∃ op : OpFam W0 𝔞 cc, IsOperatorFamily W0 πU 𝔞 cc op ∧
    Matches (C.base n (Ideal.Quotient.mk 𝔞)) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (InvertibleOperatorIndex₃ D n) (NilpotentOperatorIndex₃ D n)
      (fun j => cochainMapOfHom D (op (invertibleOperatorSelect W0 j)))
      (nComb W0 (R := LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (𝟙 (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))) fun x => cochainMapOfHom D (op x))
      (HeckeOperatorIndex₆ D c W0 n) (fun w => C.opA n 𝔞 (tC C w) (isChain_tC C w)) (fun t => cochainMapOfHom D (op (Sum.inr t)))

def pOf {W0 : BasicWeightData D} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ} (op : OpFam W0 𝔞 cc) (w : RPl D n) (i : ℕ) :
    CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc :=
  if h : i < B.b + 2 then op (Sum.inl (Sum.inr (Sum.inl (w, ⟨i, h⟩)))) else 0

def mOf {W0 : BasicWeightData D} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ} (op : OpFam W0 𝔞 cc) (w : RPl D n) (i : ℕ) :
    CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc :=
  if h : i < B.b + 1 then op (Sum.inl (Sum.inr (Sum.inr (w, ⟨i, h⟩)))) else 0

variable {W0 : BasicWeightData D} {πU : ∀ w : PPl D, w.1.adicCompletion D.K} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)}

theorem hasOperatorPropertiesAt_of_operators {cc : ℕ} {op : OpFam W0 𝔞 cc} (h : IsOperatorFamily W0 πU 𝔞 cc op) :
    HasOperatorPropertiesAt W0 πU 𝔞 cc (fun w i => op (Sum.inr (Sum.inl (w, i)))) (fun w => op (Sum.inl (Sum.inl w))) (pOf op)
      (mOf op) := by
  refine ⟨fun w i => h (Sum.inr (Sum.inl (w, i))), fun w => h (Sum.inl (Sum.inl w)), fun w i hi => ?_, fun w i hi => ?_⟩
  · rw [pOf, dif_pos (by omega : i < B.b + 2)]; exact h (Sum.inl (Sum.inr (Sum.inl (w, ⟨i, by omega⟩))))
  · rw [mOf, dif_pos (by omega : i < B.b + 1)]; exact h (Sum.inl (Sum.inr (Sum.inr (w, ⟨i, by omega⟩))))

theorem pOf_val {cc : ℕ} (op : OpFam W0 𝔞 cc) (w : RPl D n) (i : Fin (B.b + 2)) :
    pOf op w i.val = op (Sum.inl (Sum.inr (Sum.inl (w, i)))) := dif_pos i.isLt

theorem mOf_val {cc : ℕ} (op : OpFam W0 𝔞 cc) (w : RPl D n) (i : Fin (B.b + 1)) :
    mOf op w i.val = op (Sum.inl (Sum.inr (Sum.inr (w, i)))) := dif_pos i.isLt

theorem ops_exist (hπ : ∀ w, IsUnif (D := D) (πU w)) {cc : ℕ} (h1 : OpHyp D c W0 n 𝔞 cc) :
    ∃ op : OpFam W0 𝔞 cc, IsOperatorFamily W0 πU 𝔞 cc op := by
  refine ⟨fun x => Classical.epsilon (IsIndexedOperatorOverRing W0 (Ideal.Quotient.mk 𝔞) cc πU x), fun x => Classical.epsilon_spec ?_⟩
  rcases x with (w | ⟨w, i⟩ | ⟨w, i⟩) | ⟨w, i⟩ | hh
  · exact upOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 w.1 w.2 (πU w) (hπ w)
  · exact (positiveOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 w.1 w.2).1 i.val (by omega)
  · exact (positiveOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 w.1 w.2).2.1 i.val (by omega)
  · exact (sphericalHeckeOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 w.1 w.2).1 (i.val + 1) (by omega) (by omega)
  · exact heckeAlgebraOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 hh

theorem down (hyp226 : D.Neat) (hNS : D.LevelSupportedAwayFromP) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hπ : ∀ w, IsUnif (D := D) (πU w))
    (hO : IsOpenLevelIdeal n 𝔞) {cc : ℕ} (h1 : OpHyp D c W0 n 𝔞 cc) (h2 : OpHyp D c W0 n 𝔞 (cc + 1))
    (hM : MatchesHeckeOperators W0 C πU 𝔞 (cc + 1)) : MatchesHeckeOperators W0 C πU 𝔞 cc := by
  obtain ⟨op', hop', hmat⟩ := hM
  obtain ⟨op, hop⟩ := ops_exist hπ h1
  refine ⟨op, hop, ?_⟩
  have hψ := hasOperatorPropertiesAt_of_operators hop
  have hψ' := hasOperatorPropertiesAt_of_operators hop'
  obtain ⟨cU, cP, cM⟩ := uCommP_holds B D c W0 πU hπ n 𝔞 cc h1 _ _ _ _ hψ
  obtain ⟨cU', cP', cM'⟩ := uCommP_holds B D c W0 πU hπ n 𝔞 (cc + 1) h2 _ _ _ _ hψ'
  letI : Fintype (PPl D) := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  let l := (Finset.univ : Finset (PPl D)).toList
  have hl : ∀ a, a ∈ l := fun a => Finset.mem_toList.2 (Finset.mem_univ a)
  let u := fun w : PPl D => op (Sum.inl (Sum.inl w))
  let u' := fun w : PPl D => op' (Sum.inl (Sum.inl w))
  let Fd := l.foldr (fun w g => u' w ≫ g) (𝟙 _)
  let R : ArtinGaloisProofs.LevelInclusion.UProductDescentData h1 h2 :=
    { πU := πU, hπU := hπ, ψU' := u', hψ := hψ'.2.1, Fd := Fd,
      hlast := fun a => ArtinGaloisProofs.LevelInclusion.fold_last u' cU' l a (hl a), l := l, hl := hl }
  let ι := ArtinGaloisProofs.LevelInclusion.incl h1 h2
  let ρ := ArtinGaloisProofs.LevelInclusion.uProductDescentHom R
  have hUc : ∀ w, u w ≫ ι = ι ≫ u' w := fun w => ArtinGaloisProofs.LevelInclusion.U_comm h1 h2 w.2 (hψ.2.1 w) (hψ'.2.1 w)
  have e2 : ρ ≫ ι = l.foldr (fun w g => u' w ≫ g) (𝟙 _) := ArtinGaloisProofs.LevelInclusion.rho_incl R
  have e1 : ι ≫ ρ = l.foldr (fun w g => u w ≫ g) (𝟙 _) := by
    apply ArtinGaloisProofs.LevelInclusion.incl_cancel h1 h2
    rw [Category.assoc, e2]
    exact (ArtinGaloisProofs.LevelInclusion.fold_incl u u' _ hUc l).symm
  have nw := distinctPlacesCommuteAllBases_holds B D c W0 n 𝔞 (cc + 1)
  have opU : ∀ a, IsLocalOperatorOnDomain D c W0 n 𝔞 (cc + 1) a.1 (u' a) := fun a => Or.inr (Or.inl ⟨a.2, πU a, hψ'.2.1 a⟩)
  have h1x : ∀ x, op x ≫ ι = ι ≫ op' x := by
    rintro ((w | ⟨w, i⟩ | ⟨w, i⟩) | ⟨w, i⟩ | hh)
    · exact hUc w
    · exact ArtinGaloisProofs.LevelInclusion.K_comm h1 h2 w.2 i.val (hop (Sum.inl (Sum.inr (Sum.inl (w, i))))).2
        (hop' (Sum.inl (Sum.inr (Sum.inl (w, i))))).2
    · exact ArtinGaloisProofs.LevelInclusion.K_comm h1 h2 w.2 (B.b + 1 + i.val) (hop (Sum.inl (Sum.inr (Sum.inr (w, i))))).2
        (hop' (Sum.inl (Sum.inr (Sum.inr (w, i))))).2
    · exact ArtinGaloisProofs.LevelInclusion.T_comm h1 h2 w.2 (i.val + 1) (hop (Sum.inr (Sum.inl (w, i)))) (hop' (Sum.inr (Sum.inl (w, i))))
    · exact ArtinGaloisProofs.CochainMapHeckeGaloisComparison.heckeOperator_comm_levelInclusion h1 h2 hh (hop (Sum.inr (Sum.inr hh))) (hop' (Sum.inr (Sum.inr hh)))
  have hcx : ∀ x a, op' x ≫ u' a = u' a ≫ op' x := by
    rintro ((w | ⟨w, i⟩ | ⟨w, i⟩) | ⟨w, i⟩ | hh) a
    · exact cU' w a
    · have := cP' a w i.val (by omega)
      rw [pOf_val] at this
      exact this.symm
    · have := cM' a w i.val (by omega)
      rw [mOf_val] at this
      exact this.symm
    · exact nw _ (u' a) w.1 h2 (Or.inl ⟨w.2, Or.inl ⟨i.val + 1, Nat.succ_pos _, i.isLt, hop' (Sum.inr (Sum.inl (w, i)))⟩⟩)
        (Or.inl ⟨a.1, fun h => ArtinGaloisProofs.LevelInclusion.notP_of_G w.2 (h ▸ a.2), opU a⟩)
    · exact (nw (u' a) _ a.1 h2 (opU a) (Or.inr ⟨hh, hop' (Sum.inr (Sum.inr hh))⟩)).symm
  have h2x : ∀ x, op' x ≫ ρ = ρ ≫ op x := fun x =>
    ArtinGaloisProofs.LevelInclusion.rho_comm R (h1x x) (ArtinGaloisProofs.LevelInclusion.fold_comm u' (op' x) l fun a _ => hcx x a)
  let F := groupCohomology.cochainsFunctor (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (GL (Fin D.N) D.K)
  have hfin := fun k (hk : OpHyp D c W0 n 𝔞 k) => finCc_holds B D c W0 hyp226 hNS n 𝔞 hO k hk
  have hcomm : ∀ {k : ℕ} (o : OpFam W0 𝔞 k), (∀ x a, o x ≫ o (Sum.inl (Sum.inl a)) = o (Sum.inl (Sum.inl a)) ≫ o x) →
      (∀ w j, cochainMapOfHom D (o (invertibleOperatorSelect W0 (Sum.inl w))) ≫ cochainMapOfHom D (o (invertibleOperatorSelect W0 j)) =
        cochainMapOfHom D (o (invertibleOperatorSelect W0 j)) ≫ cochainMapOfHom D (o (invertibleOperatorSelect W0 (Sum.inl w)))) ∧
      (∀ w j, cochainMapOfHom D (o (invertibleOperatorSelect W0 (Sum.inl w))) ≫ nComb W0 (R := LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (𝟙 _) (fun x => cochainMapOfHom D (o x)) j =
        nComb W0 (R := LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (𝟙 _) (fun x => cochainMapOfHom D (o x)) j ≫ cochainMapOfHom D (o (invertibleOperatorSelect W0 (Sum.inl w)))) := by
    intro k o ho
    refine ⟨fun w j => (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (ho (invertibleOperatorSelect W0 j) w)).symm, fun w j => ?_⟩
    rcases j with p | p
    · exact (ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_id_comp_comm _ _ _ (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (ho _ w)) _ _).symm
    · exact (ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_comp_comm _ _ _ _ _ (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (ho _ w))
        (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (ho _ w)) _ _).symm
  have hcx0 : ∀ x a, op x ≫ u a = u a ≫ op x := fun x a => ArtinGaloisProofs.LevelInclusion.incl_cancel h1 h2 (by
    rw [Category.assoc, Category.assoc, hUc, h1x, reassoc_of% (h1x x), reassoc_of% (hUc a), hcx])
  obtain ⟨hc1, hc2⟩ := hcomm op hcx0
  obtain ⟨hc1', hc2'⟩ := hcomm op' hcx
  refine ArtinGaloisProofs.LevelMatchingDescent.matches_down (fun j => cochainMapOfHom D (op (invertibleOperatorSelect W0 j))) _ (fun j => cochainMapOfHom D (op' (invertibleOperatorSelect W0 j))) _ _ _ _
    (F.map ι) (F.map ρ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hmat
  · exact fun j => ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (h1x _)
  · rintro (p | p)
    · exact ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_id_comp_comm _ _ _ (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (h1x _)) _ _
    · exact ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_comp_comm _ _ _ _ _ (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (h1x _)) (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (h1x _)) _ _
  · exact fun j => ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (h2x _)
  · rintro (p | p)
    · exact ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_id_comp_comm _ _ _ (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (h2x _)) _ _
    · exact ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_comp_comm _ _ _ _ _ (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (h2x _)) (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (h2x _)) _ _
  · exact fun t => ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (h2x _)
  · intro i
    have := hfin _ h2 i
    have : IsArtinian (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((LevelCochainComplex₃ D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1))).homology i) :=
      isArtinian_of_finite
    have e : F.map ρ ≫ F.map ι = l.foldr (fun w g => cochainMapOfHom D (op' (invertibleOperatorSelect W0 (Sum.inl w))) ≫ g) (𝟙 _) := by
      rw [← F.map_comp, e2, ArtinGaloisProofs.LevelMatchingDescent.map_fold]; rfl
    exact ArtinGaloisProofs.LevelMatchingDescent.inj_congr _ _ e.symm _
      (ArtinGaloisProofs.LevelMatchingDescent.fold_good (fun j => cochainMapOfHom D (op' (invertibleOperatorSelect W0 j))) _ Sum.inl hc1' hc2' i l).2
  · intro i
    have := hfin _ h1 i
    have : IsArtinian (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).homology i) :=
      isArtinian_of_finite
    have e : F.map ι ≫ F.map ρ = l.foldr (fun w g => cochainMapOfHom D (op (invertibleOperatorSelect W0 (Sum.inl w))) ≫ g) (𝟙 _) := by
      rw [← F.map_comp, e1, ArtinGaloisProofs.LevelMatchingDescent.map_fold]; rfl
    exact ArtinGaloisProofs.LevelMatchingDescent.onto_congr _ _ e.symm _
      (ArtinGaloisProofs.LevelMatchingDescent.fold_onto (fun j => cochainMapOfHom D (op (invertibleOperatorSelect W0 j))) _ Sum.inl hc1 hc2 i l)

theorem top (hops : OpsIn2) (hG : GalStabIn) (hOF : OpenFin) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0))
    (hSp : C.Spec2 W0) :
    ∃ πU : ∀ w : PPl D, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → ∃ K : ℕ, ∀ cc, K ≤ cc → MatchesHeckeOperators W0 C πU 𝔞 cc := by
  obtain ⟨πU, hπ, hs⟩ := hSp
  refine ⟨πU, hπ, fun n 𝔞 ha => ?_⟩
  obtain ⟨hid, -⟩ := hOF B D c n 𝔞 ha
  obtain ⟨-, -, h7, h8T, h8U, h8H, h8R, h8G, -⟩ := hops
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n 𝔞 hid
  obtain ⟨c8, hc8⟩ := h8G B D c W0 n 𝔞 hid
  obtain ⟨c0, hc0⟩ := hs n 𝔞 ha
  refine ⟨1 + c8 + c7 + c0, fun cc hK => ?_⟩
  have hop : OpHyp D c W0 n 𝔞 cc := ⟨hid, by omega, hc7 cc (by omega)⟩
  obtain ⟨op, hok⟩ := ops_exist (πU := πU) hπ hop
  choose ψI hψI using fun w : PlaceOutsideLevel D n => (h8T B D c W0 n 𝔞 cc hop w.1 w.2).2
  have eG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹), ∃ ψ, ∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' ψ := fun γ hγ' =>
    if h : GalK D γ then (hc8 cc (by omega) hop γ h hγ' (hG B D n cc γ h (by omega))).imp fun ψ hψ _ => hψ
    else ⟨0, fun h' => absurd h' h⟩
  choose ψG hψG using eG
  obtain ⟨hT, hU, hP, hM⟩ := hasOperatorPropertiesAt_of_operators hok
  obtain ⟨f, hf, hfω⟩ := hc0 cc (by omega) _ ψI (fun hh => op (Sum.inr (Sum.inr hh))) _ _ _ ψG hT hψI
    (fun hh => hok (Sum.inr (Sum.inr hh))) hU hP hM fun γ hγ hγ' => hψG γ hγ' hγ
  refine ⟨op, hok, f, fun i => ⟨(hf i).1, (hf i).2.trans ?_⟩, ?_⟩
  · congr 1
    · funext j
      rcases j with w | w
      · rfl
      · exact congrArg (cochainMapOfHom D) (pOf_val op w (Fin.last (B.b + 1)))
    · funext j
      rcases j with ⟨w, i⟩ | ⟨w, i⟩
      · simp only [nComb, nCoef, nCst, firstOperatorSelect, pOf_val]
      · simp only [nComb, nCoef, nCst, firstOperatorSelect, invertibleOperatorSelect, mOf_val]
        rw [← pOf_val op w (Fin.last (B.b + 1))]; rfl
  · rintro (⟨w, i⟩ | hh)
    · exact hfω (Sum.inl (w, i))
    · exact hfω (Sum.inr (Sum.inr (Sum.inl hh)))

end ArtinGaloisProofs.MatchesRestrictScalars
