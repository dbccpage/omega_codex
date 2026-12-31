import Gln.ArtinConjecture.GaloisFields.Families.LocalModels.HomotopyCancellation
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.CochainProjection
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.RingsAndOperators
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.UniquenessAndRelations
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam Matrix
open HomologicalComplex (homologyMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalModelRelations
open ArtinGaloisProofs.CochainHomotopyLifting

theorem main : MinimalModelHeckeRelations := by
  intro hops hGS hOF hFin B D c W0 hD hS πU hπU n 𝔞 ha P t ht hSpec
  obtain ⟨hid, hfin⟩ := hOF B D c n 𝔞 ha
  obtain ⟨c0, hc0⟩ := hSpec
  obtain ⟨c1, hc1⟩ := ArtinGaloisProofs.ResCorHomologicalComparison.ops_exist hops hGS W0 πU hπU n 𝔞 hid
  let cc := max c0 c1
  obtain ⟨hop, ψT, ψI, ψH, ψU, ψP, ψM, ψG, hψT, hψI, hψH, hψU, hψP, hψM, hψG⟩ := hc1 cc (le_max_right _ _)
  obtain ⟨f, hf, hfω⟩ := hc0 cc (le_max_left _ _) ψT ψI ψH ψU ψP ψM ψG hψT hψI hψH hψU hψP hψM hψG
  have h1 : 1 ≤ cc := hop.2.1
  have hfinH := hFin B D c W0 hD hS n 𝔞 ha cc hop
  obtain ⟨h6, h6b, -, -, -, -, -, -, h9, h10, h11, -, hL⟩ := hops
  obtain ⟨w0, hw0, htf⟩ := hD
  obtain ⟨-, hopen, hcpt⟩ := h6 B D n cc h1
  obtain ⟨Y, top, hYz, hY, ⟨eqv⟩⟩ := hL B D _ (coefficientModuleRep D c W0 n 𝔞 cc) (h6b B D n cc w0 hw0 htf) hopen hcpt
  have := (descendedLatticeFreeSpanningAllBases_holds B D c W0).1
  have := (descendedLatticeFreeSpanningAllBases_holds B D c W0).2.1
  have : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := hfin
  have : Finite (LatticeCoefficientModule D c W0 n 𝔞) := Module.finite_of_finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
  have hYfin : ∀ j, Finite (Y.X j) := fun j => by
    obtain ⟨r, s, u, hts⟩ := hY j
    exact Finite.of_injective s (Function.LeftInverse.injective (g := u) fun x => LinearMap.congr_fun hts x)
  have hYproj : ∀ j, Module.Projective (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (Y.X j) := fun j => by
    obtain ⟨r, s, u, hts⟩ := hY j
    exact Module.Projective.of_split s u hts
  obtain ⟨m₁, hm₁⟩ := P.rankEventuallyZero
  let M := max m₁ top
  have hPn : Nice (toCC P.rk P.d P.dd) M :=
    nice_loc P fun i hi => hm₁ i (lt_of_le_of_lt (le_max_left _ _) hi)
  have hYn : Nice Y M := ⟨hYproj, fun j hj x =>
    (ModuleCat.isZero_iff_subsingleton.1 (hYz j (lt_of_le_of_lt (le_max_right _ _) hj))).elim x 0⟩
  let U := LevelSubgroup D n cc
  let ρ := coefficientModuleRep D c W0 n 𝔞 cc
  have cm : ∀ a b : FuR D U ρ ⟶ FuR D U ρ, cochainMapOfHom D (a ≫ b) = cochainMapOfHom D a ≫ cochainMapOfHom D b := fun a b => Functor.map_comp _ a b
  have cid : cochainMapOfHom D (𝟙 (FuR D U ρ)) = 𝟙 (LevelCochainComplex₃ D U ρ) := CategoryTheory.Functor.map_id _ _
  have hmc : ∀ {a b : FuR D U ρ ⟶ FuR D U ρ}, a ≫ b = b ≫ a → ∀ i, Commute (hm (cochainMapOfHom D a) i) (hm (cochainMapOfHom D b) i) := by
    intro a b h i
    have := congrArg (fun x => hm (cochainMapOfHom D x) i) h
    change hm (cochainMapOfHom D (a ≫ b)) i = hm (cochainMapOfHom D (b ≫ a)) i at this
    rw [cm, cm, cohomologyEnd_comp₂, cohomologyEnd_comp₂] at this
    exact this.symm
  let Bs : (FuR D U ρ ⟶ FuR D U ρ) → Prop := fun ψ => (∃ w, ψ = ψU w) ∨
    ∃ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, IsPositiveOperatorAt D c W0 n 𝔞 cc w.1 ψ
  have atU : ∀ w, IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 (ψU w) := fun w => Or.inr (Or.inl ⟨w.2, _, hψU w⟩)
  have atR : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) ψ, IsPositiveOperatorAt D c W0 n 𝔞 cc w.1 ψ → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 ψ :=
    fun w ψ h => Or.inr (Or.inr ⟨w.2, h⟩)
  have o9 : ∀ (w w' : RamanujanSelberg.Pl D.K) ψ ψ', IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w' ψ' → w' ≠ w →
      ψ ≫ ψ' = ψ' ≫ ψ := fun w w' ψ ψ' hw hw' hne => h9 B D c W0 n 𝔞 cc ψ ψ' w hop hw (Or.inl ⟨w', hne, hw'⟩)
  have hBB : ∀ a b, Bs a → Bs b → a ≫ b = b ≫ a := by
    rintro a b (⟨w, rfl⟩ | ⟨w, hw⟩) (⟨w', rfl⟩ | ⟨w', hw'⟩)
    · by_cases h : w' = w
      · subst h; rfl
      · exact o9 _ _ _ _ (atU w) (atU w') fun e => h (Subtype.ext e)
    · exact o9 _ _ _ _ (atU w) (atR w' _ hw') fun e => not_mem_both_place_sets D n w.1 w.2 (e ▸ w'.2)
    · exact o9 _ _ _ _ (atR w _ hw) (atU w') fun e => not_mem_both_place_sets D n w'.1 w'.2 (e.symm ▸ w.2)
    · by_cases h : w' = w
      · subst h; exact h11 B D c W0 n 𝔞 cc a b w'.1 hop w'.2 hw hw'
      · exact o9 _ _ _ _ (atR w _ hw) (atR w' _ hw') fun e => h (Subtype.ext e)
  have bU : ∀ w, Bs (ψU w) := fun w => Or.inl ⟨w, rfl⟩
  have bP : ∀ w i, i ≤ B.b + 1 → Bs (ψP w i) := fun w i hi => Or.inr ⟨w, Or.inl ⟨i, hψP w i hi⟩⟩
  have bM : ∀ w i, i ≤ B.b → Bs (ψM w i) := fun w i hi => Or.inr ⟨w, Or.inr (Or.inl ⟨i, hψM w i hi⟩)⟩
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (Rn_finite D n)).fintype
  let op := Sum.elim (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM)
  have hbase : ∀ i u b, Bs b → Commute (hm (op u) i) (hm (cochainMapOfHom D b) i) := by
    rintro i ((w | w) | (⟨w, j⟩ | ⟨w, j⟩)) b hb
    · exact hmc (hBB _ _ (bU w) hb) i
    · exact hmc (hBB _ _ (bP w _ le_rfl) hb) i
    · simp only [op, Sum.elim_inr, NilpotentOperatorFamily]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂, cohomologyEnd_id]
      exact ((hmc (hBB _ _ (bP w _ (by omega)) hb) i).smul_left _).sub_left ((Commute.one_left _).smul_left _)
    · simp only [op, Sum.elim_inr, NilpotentOperatorFamily]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂]
      exact ((hmc (hBB _ _ (bM w _ (by omega)) hb) i).smul_left _).sub_left
        ((hmc (hBB _ _ (bP w _ le_rfl) hb) i).smul_left _)
  have hcomm : ∀ i, i ≤ M → ∀ u v, Commute (hm (op u) i) (hm (op v) i) := by
    rintro i - u ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
    · exact hbase i u _ (bU w)
    · exact hbase i u _ (bP w _ le_rfl)
    · simp only [op, Sum.elim_inr, NilpotentOperatorFamily]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂, cohomologyEnd_id]
      exact ((hbase i u _ (bP w _ (by omega))).smul_right _).sub_right ((Commute.one_right _).smul_right _)
    · simp only [op, Sum.elim_inr, NilpotentOperatorFamily]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂]
      exact ((hbase i u _ (bM w _ (by omega))).smul_right _).sub_right ((hbase i u _ (bP w _ le_rfl)).smul_right _)
  obtain ⟨e, -, hproj⟩ := exists_proj (Sum.elim (fun _ => true) (fun _ => false)) op M (fun i _ => hfinH i)
    hcomm (fun _ => True) trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ => trivial)
  have r1 : ∀ i, LinearMap.range (homologyMap f i).hom =
      ⨅ u, fittingPart (Sum.elim (fun _ => true) (fun _ => false) u) (hm (op u) i) := fun i => (hf i).2.trans (part3_eq _ _ i)
  obtain ⟨g, hg⟩ := ArtinGaloisProofs.RetractFromCohomologyInjection.ret_equiv hPn hYn hYfin eqv f e (fun i => (hf i).1)
    (fun i hi => (r1 i).symm ▸ (hproj i hi).1) (fun i hi x hx => (hproj i hi).2 x ((r1 i) ▸ hx))
  have key : ∀ (a b : OmT D c W0 n) (A A' : LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ),
      Hq (toCCHom P.rk P.d P.dd (t a) (ht a) ≫ f) (f ≫ A) →
      Hq (toCCHom P.rk P.d P.dd (t b) (ht b) ≫ f) (f ≫ A') → A ≫ A' = A' ≫ A →
      ChainHomotopic P.d (fun i => t a i * t b i) (fun i => t b i * t a i) := by
    intro a b A A' hA hA' hAA
    refine chainHomotopic_of_homotopic_matrixHom P.dd (chain_mul (ht a) (ht b)) (chain_mul (ht b) (ht a)) ?_
    rw [hom_mul P.dd (ht a) (ht b), hom_mul P.dd (ht b) (ht a)]
    exact cancel hg (inter_comp hA' hA) (hAA ▸ inter_comp hA hA')
  let opX : Gen D n → (FuR D U ρ ⟶ FuR D U ρ) := fun x => Sum.elim (fun p => ψT p.1 p.2) ψI x
  let pl : Gen D n → PlaceOutsideLevel D n := fun x => Sum.elim (fun p => p.1) (fun w => w) x
  have hX : ∀ x, Hq (toCCHom P.rk P.d P.dd (t (gω x)) (ht (gω x)) ≫ f) (f ≫ cochainMapOfHom D (opX x)) := by
    rintro (⟨w, i⟩ | w)
    · exact Hq.of_homotopy (hfω (Sum.inl (w, i))).some
    · exact Hq.of_homotopy (hfω (Sum.inr (Sum.inl w))).some
  have atX : ∀ x, IsLocalOperatorOnDomain D c W0 n 𝔞 cc (pl x).1 (opX x) := by
    rintro (⟨w, i⟩ | w)
    · exact Or.inl ⟨w.2, Or.inl ⟨i.val + 1, by omega, i.2, hψT w i⟩⟩
    · exact Or.inl ⟨w.2, Or.inr (hψI w)⟩
  have hN : (lastIndex₂ D).val + 1 = D.N := by
    have := (lastIndex₂ D).2
    simp only [lastIndex₂] at this ⊢
    omega
  have comX : ∀ x y, opX x ≫ opX y = opX y ≫ opX x := by
    intro x y
    by_cases h : pl y = pl x
    · rcases x with ⟨w, i⟩ | w <;> rcases y with ⟨w', j⟩ | w' <;> simp only [pl, Sum.elim_inl, Sum.elim_inr] at h <;>
        subst h <;> simp only [opX, Sum.elim_inl, Sum.elim_inr]
      · exact (h10 B D c W0 n 𝔞 cc _ _ w'.1 hop w'.2).1 _ _ (by omega) i.2 (by omega) j.2 (hψT w' i) (hψT w' j)
      · exact (h10 B D c W0 n 𝔞 cc _ _ w'.1 hop w'.2).2.2 _ (by omega) i.2 (hψT w' i) (hψI w')
      · exact ((h10 B D c W0 n 𝔞 cc _ _ w'.1 hop w'.2).2.2 _ (by omega) j.2 (hψT w' j) (hψI w')).symm
    · exact o9 _ _ _ _ (atX x) (atX y) fun e => h (Subtype.ext e)
  refine ⟨fun x y => key _ _ _ _ (hX x) (hX y) ?_, fun w => ?_, fun h x => ?_⟩
  · rw [← cm, ← cm, comX x y]
  · refine chainHomotopic_of_homotopic_matrixHom P.dd (chain_mul (ht _) (ht _)) chain_one ?_
    rw [hom_mul P.dd (ht _) (ht _), hom_one]
    have hT : IsTop D U ρ w.1 D.N (ψT w (lastIndex₂ D)) := by
      have := hψT w (lastIndex₂ D)
      rwa [hN] at this
    have e2 := ((h10 B D c W0 n 𝔞 cc _ _ w.1 hop w.2).2.1 hT (hψI w)).2
    refine cancel hg (inter_comp (hX (Sum.inr w)) (hX (Sum.inl (w, lastIndex₂ D)))) ?_
    rw [← cm]
    simp only [opX, Sum.elim_inl, Sum.elim_inr]
    rw [e2, cid, Category.id_comp, Category.comp_id]
    exact Hq.rfl' f
  · refine key _ _ _ _ (Hq.of_homotopy (hfω (Sum.inr (Sum.inr (Sum.inl h)))).some) (hX x) ?_
    rw [← cm, ← cm, h9 B D c W0 n 𝔞 cc (opX x) (ψH h) _ hop (atX x) (Or.inr ⟨h, hψH h⟩)]

end ArtinGaloisProofs.LocalModelRelations

theorem ArtinGalois.Fam.minimalModelHeckeRelations_holds : ArtinGalois.Fam.MinimalModelHeckeRelations := ArtinGaloisProofs.LocalModelRelations.main
