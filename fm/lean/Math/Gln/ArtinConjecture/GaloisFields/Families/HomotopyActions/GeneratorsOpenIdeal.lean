import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.ExactCommutationGenerators
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.GaloisCompositionOpenIdeal
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory HomologicalComplex ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisHeckeCommutation
open ArtinGaloisProofs.GaloisHomotopyComposition (om)
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

def omT (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (w : PlaceOutsideLevel D n) (i : Fin D.N) : OperatorIndex D c W0 n := Sum.inl (w, i)

def omI (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (w : PlaceOutsideLevel D n) : OperatorIndex D c W0 n := Sum.inr (Sum.inl w)

theorem level1 (hI : LiftIn) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hD : D.Neat) (hC : C.Spec2 W0) (n : ℕ)
    (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (ha : IsOpenLevelIdeal n 𝔞) (g : DworkFamily.St.AbsGaloisRat) (h : GalK D g) :
    let G := opB C n 𝔞 (om D c W0 n g h)
    let T := fun w i => opB C n 𝔞 (omT D c W0 n w i)
    let I := fun w => opB C n 𝔞 (omI D c W0 n w)
    (FixesBaseFieldPointwise (B := B) g → ∀ w i, Hq (T w i ≫ G) (G ≫ T (galoisMovePlace h w) i)) ∧
    (FixesBaseFieldPointwise (B := B) g → ∀ w, Hq (I w ≫ G) (G ≫ I (galoisMovePlace h w))) ∧
    (¬ FixesBaseFieldPointwise (B := B) g → ∀ w (i : Fin D.N), i.val + 1 = D.N → Hq (T w i ≫ G) (G ≫ I (galoisMovePlace h w))) ∧
    (¬ FixesBaseFieldPointwise (B := B) g → ∀ w (i : Fin D.N), i.val + 1 = D.N → Hq (I w ≫ G) (G ≫ T (galoisMovePlace h w) i)) ∧
    (¬ FixesBaseFieldPointwise (B := B) g → ∀ w (i k : Fin D.N), i.val + k.val + 2 = D.N →
      Hq (T w i ≫ G) (G ≫ T (galoisMovePlace h w) k ≫ I (galoisMovePlace h w))) := by
  obtain ⟨hops, hG, -, hOF⟩ := hI
  obtain ⟨hid, hfin⟩ := hOF B D c n 𝔞 ha
  have hfinH := finite_Cc hops descendedLatticeFreeSpanningAllBases_holds D c W0 hD n 𝔞 hfin
  obtain ⟨-, -, h7, h8T, h8U, h8H, h8R, h8G, h9, -, h11, -⟩ := hops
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
  choose ψG hψG using fun γ hγ' => gal_ex hG k1 (hc8 cc k8 hop) γ hγ'
  obtain ⟨f, hf, hfω⟩ := hc0 cc k0 ψT ψI ψH ψU ψP ψM ψG hψT hψI hψH hψU hψP hψM fun γ hγ hγ' => (hψG γ hγ' hγ).1
  have q := fun ω => Hq.of_homotopy (hfω ω).some
  let S : (LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ) → Prop := fun e => Lifts f e
  have hSU : ∀ w, S (cochainMapOfHom D (ψU w)) := fun w => ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inl w))))⟩
  have hSP : ∀ w i, i < B.b + 2 → S (cochainMapOfHom D (ψP w i)) := fun w i hi =>
    ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩))))))⟩
  have hSM : ∀ w i, i < B.b + 1 → S (cochainMapOfHom D (ψM w i)) := fun w i hi =>
    ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩)))))))⟩
  have hc : ∀ a b : FuR D U ρ ⟶ FuR D U ρ, cochainMapOfHom D (a ≫ b) = cochainMapOfHom D a ≫ cochainMapOfHom D b := fun a b => Functor.map_comp _ a b
  have oc : ∀ ψ ψ' : FuR D U ρ ⟶ FuR D U ρ, ψ ≫ ψ' = ψ' ≫ ψ → ∀ i, Commute (hm (cochainMapOfHom D ψ) i) (hm (cochainMapOfHom D ψ') i) := by
    intro ψ ψ' h i
    have := congrArg (fun x => hm (cochainMapOfHom D x) i) h
    simp only [hc, cohomologyEnd_comp₂] at this
    exact this.symm
  let Bs : (LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ) → Prop := fun e => (∃ w, e = cochainMapOfHom D (ψU w)) ∨
    ∃ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (ψ : _), e = cochainMapOfHom D ψ ∧ IsPositiveOperatorAt D c W0 n 𝔞 cc w.1 ψ
  have atU : ∀ w, IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 (ψU w) := fun w => Or.inr (Or.inl ⟨w.2, _, hψU w⟩)
  have atR : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) ψ, IsPositiveOperatorAt D c W0 n 𝔞 cc w.1 ψ → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 ψ :=
    fun w ψ h => Or.inr (Or.inr ⟨w.2, h⟩)
  have o9 : ∀ (w w' : RamanujanSelberg.Pl D.K) ψ ψ', IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w' ψ' → w' ≠ w →
      ψ ≫ ψ' = ψ' ≫ ψ := fun w w' ψ ψ' hw hw' hne => h9 B D c W0 n 𝔞 cc ψ ψ' w hop hw (Or.inl ⟨w', hne, hw'⟩)
  have hBB : ∀ a b, Bs a → Bs b → ∀ i, Commute (hm a i) (hm b i) := by
    rintro a b (⟨w, rfl⟩ | ⟨w, ψ, rfl, hw⟩) (⟨w', rfl⟩ | ⟨w', ψ', rfl, hw'⟩) i
    · by_cases h : w' = w
      · subst h; exact Commute.refl _
      · exact oc _ _ (o9 _ _ _ _ (atU w) (atU w') fun e => h (Subtype.ext e)) i
    · exact oc _ _ (o9 _ _ _ _ (atU w) (atR w' ψ' hw') fun e => not_mem_both_place_sets D n w.1 w.2 (e ▸ w'.2)) i
    · exact oc _ _ (o9 _ _ _ _ (atR w ψ hw) (atU w') fun e => not_mem_both_place_sets D n w'.1 w'.2 (e ▸ w.2)) i
    · by_cases h : w' = w
      · subst h; exact oc _ _ (h11 B D c W0 n 𝔞 cc ψ ψ' w'.1 hop w'.2 hw hw') i
      · exact oc _ _ (o9 _ _ _ _ (atR w ψ hw) (atR w' ψ' hw') fun e => h (Subtype.ext e)) i
  have bU : ∀ w, Bs (cochainMapOfHom D (ψU w)) := fun w => Or.inl ⟨w, rfl⟩
  have bP : ∀ w i, i ≤ B.b + 1 → Bs (cochainMapOfHom D (ψP w i)) := fun w i hi => Or.inr ⟨w, _, rfl, Or.inl ⟨i, hψP w i hi⟩⟩
  have bM : ∀ w i, i ≤ B.b → Bs (cochainMapOfHom D (ψM w i)) := fun w i hi => Or.inr ⟨w, _, rfl, Or.inr (Or.inl ⟨i, hψM w i hi⟩)⟩
  obtain ⟨m, hm'⟩ := C.bnd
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
    · exact hBB _ _ (bU w) hb i
    · exact hBB _ _ (bP w _ le_rfl) hb i
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂, cohomologyEnd_id]
      exact ((hBB _ _ (bP w _ (by omega)) hb i).smul_left _).sub_left ((Commute.one_left _).smul_left _)
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂]
      exact ((hBB _ _ (bM w _ (by omega)) hb i).smul_left _).sub_left ((hBB _ _ (bP w _ le_rfl) hb i).smul_left _)
  have hcomm : ∀ i, i ≤ m → ∀ u v, Commute (hm (op u) i) (hm (op v) i) := by
    rintro i - u ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
    · exact hbase i u _ (bU w)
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
  have E1 : Eff f e m := eff_of (nice_base C n 𝔞 fun i hi => hm' n i hi) (fun i => (hf i).1)
    (fun i hi => (r1 i).symm ▸ (hproj i hi).1) (fun i hi x hx => (hproj i hi).2 x ((r1 i) ▸ hx)) he
  have hGood := (hψG g (ArtinGaloisProofs.f7_71.galK_inv h) h).2
  have hTq : ∀ w i, Hq (opB C n 𝔞 (omT D c W0 n w i) ≫ f) (f ≫ cochainMapOfHom D (ψT w i)) := fun w i => q (Sum.inl (w, i))
  have hIq : ∀ w, Hq (opB C n 𝔞 (omI D c W0 n w) ≫ f) (f ≫ cochainMapOfHom D (ψI w)) := fun w => q (Sum.inr (Sum.inl w))
  have hGq : Hq (opB C n 𝔞 (om D c W0 n g h) ≫ f)
      (f ≫ galMapI D c W0 n 𝔞 cc g (ArtinGaloisProofs.f7_71.galK_inv h) (ψG g (ArtinGaloisProofs.f7_71.galK_inv h))) :=
    q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨g, h, ArtinGaloisProofs.f7_71.galK_inv h⟩))))))
  have two : ∀ {a b : C.base n (Ideal.Quotient.mk 𝔞) ⟶ C.base n (Ideal.Quotient.mk 𝔞)} {x y : LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ},
      Hq (a ≫ f) (f ≫ x) → Hq (b ≫ f) (f ≫ y) → Hq ((a ≫ b) ≫ f) (f ≫ x ≫ y) := by
    intro a b x y e2 e3
    have e2' := e3.whiskerL a
    have e3' := e2.whiskerR y
    simp only [Category.assoc] at e2' e3' ⊢
    exact e2'.trans e3'
  have key : ∀ {a b : C.base n (Ideal.Quotient.mk 𝔞) ⟶ C.base n (Ideal.Quotient.mk 𝔞)} {x y : LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ},
      Hq (a ≫ f) (f ≫ x) → Hq (b ≫ f) (f ≫ y) →
      x ≫ galMapI D c W0 n 𝔞 cc g (ArtinGaloisProofs.f7_71.galK_inv h) (ψG g (ArtinGaloisProofs.f7_71.galK_inv h)) =
        galMapI D c W0 n 𝔞 cc g (ArtinGaloisProofs.f7_71.galK_inv h) (ψG g (ArtinGaloisProofs.f7_71.galK_inv h)) ≫ y →
      Hq (a ≫ opB C n 𝔞 (om D c W0 n g h)) (opB C n 𝔞 (om D c W0 n g h) ≫ b) := by
    intro a b x y e2 e3 e
    refine E1.unique E1.1 ?_
    have r := two e2 hGq
    rw [e] at r
    exact r.trans (Hq.symm (two hGq e3))
  refine ⟨fun ht w i => key (hTq w i) (hTq _ i) (top_triv hψT hGood ht w i),
    fun ht w => key (hIq w) (hIq _) (inv_triv hψI hGood ht w),
    fun ht w i hi => key (hTq w i) (hIq _) (top_flip_last hψT hψI hGood ht w i hi),
    fun ht w i hi => key (hIq w) (hTq _ i) (inv_flip hψT hψI hGood ht w i hi),
    fun ht w i k hk => key (hTq w i) (two (hTq _ k) (hIq _)) ?_⟩
  rw [← hc]
  exact top_flip hψT hψI hGood ht w i k hk

end ArtinGaloisProofs.GaloisHeckeCommutation
