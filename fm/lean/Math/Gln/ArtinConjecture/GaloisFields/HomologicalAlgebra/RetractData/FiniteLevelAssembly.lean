import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.CochainProjection
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open HomologicalComplex (homologyMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RetractFromCohomologyInjection
open ArtinGaloisProofs.CochainHomotopyLifting

theorem main (hops : OpsIn2) (h2 : ∀ B : Base, DescendedLatticeFreeSpanning (B := B)) (hOF : OpenFin) (hRc : RnComm) : RetOfMatchT := by
  intro B D c W0 C πU hπU hD hS n 𝔞 cc h1 ha hop hM
  obtain ⟨ψT, ψU, ψP, ψM, ⟨hψT, hψU, hψP, hψM⟩, f, hf, hfω⟩ := hM
  obtain ⟨hid, hfin⟩ := hOF B D c n 𝔞 ha
  have hfinH := finite_Cc hops h2 D c W0 hD n 𝔞 hfin cc h1
  obtain ⟨h6, h6b, -, -, -, -, -, -, h9, -, -, -, hL⟩ := hops
  obtain ⟨w0, hw0, htf⟩ := hD
  obtain ⟨-, hopen, hcpt⟩ := h6 B D n cc h1
  obtain ⟨Y, top, hYz, hY, ⟨eqv⟩⟩ := hL B D _ (coefficientModuleRep D c W0 n 𝔞 cc) (h6b B D n cc w0 hw0 htf) hopen hcpt
  have := (h2 B D c W0).1
  have := (h2 B D c W0).2.1
  have : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := hfin
  have : Finite (LatticeCoefficientModule D c W0 n 𝔞) := Module.finite_of_finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
  have hYfin : ∀ j, Finite (Y.X j) := fun j => by
    obtain ⟨r, s, t, hts⟩ := hY j
    exact Finite.of_injective s (Function.LeftInverse.injective (g := t) fun x => LinearMap.congr_fun hts x)
  have hYproj : ∀ j, Module.Projective (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (Y.X j) := fun j => by
    obtain ⟨r, s, t, hts⟩ := hY j
    exact Module.Projective.of_split s t hts
  obtain ⟨m₁, hm₁⟩ := C.bnd
  let M := max m₁ top
  have hPn : Nice (C.base n (Ideal.Quotient.mk 𝔞)) M :=
    nice_mono (nice_base C n 𝔞 fun i hi => hm₁ n i hi) (le_max_left _ _)
  have hYn : Nice Y M := ⟨hYproj, fun j hj x =>
    (ModuleCat.isZero_iff_subsingleton.1 (hYz j (lt_of_le_of_lt (le_max_right _ _) hj))).elim x 0⟩
  let U := LevelSubgroup D n cc
  let ρ := coefficientModuleRep D c W0 n 𝔞 cc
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
  have bU : ∀ w, Bs (cochainMapOfHom D (ψU w)) := fun w => Or.inl ⟨w, rfl⟩
  have bP : ∀ w i, i ≤ B.b + 1 → Bs (cochainMapOfHom D (ψP w i)) := fun w i hi => Or.inr ⟨w, _, rfl, Or.inl ⟨i, hi, hψP w i hi⟩⟩
  have bM : ∀ w i, i ≤ B.b → Bs (cochainMapOfHom D (ψM w i)) := fun w i hi => Or.inr ⟨w, _, rfl, Or.inr ⟨i, hi, hψM w i hi⟩⟩
  have hZ2 : ∀ i (a b : LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ) (r r' : LevelWeightDiamondAlgebra D c n ⧸ 𝔞), Bs a → (b = 𝟙 _ ∨ Bs b) → ∀ e, Bs e ∨ e = 𝟙 _ →
      Commute (hm (r • a - r' • b) i) (hm e i) := by
    intro i a b r r' ha hb e he
    rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂]
    rcases he with he | rfl
    · refine Commute.sub_left ((hBB a e ha he i).smul_left r) (Commute.smul_left ?_ r')
      rcases hb with rfl | hb
      · rw [cohomologyEnd_id]; exact Commute.one_left _
      · exact hBB b e hb he i
    · rw [cohomologyEnd_id]; exact Commute.one_right _
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (Rn_finite D n)).fintype
  let op := Sum.elim (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM)
  have hbase : ∀ i u b, Bs b → Commute (hm (op u) i) (hm b i) := by
    rintro i ((w | w) | (⟨w, j⟩ | ⟨w, j⟩)) b hb
    · exact hBB _ _ (bU w) hb i
    · exact hBB _ _ (bP w _ le_rfl) hb i
    · exact hZ2 i _ _ _ _ (bP w _ (by omega)) (Or.inl rfl) b (Or.inl hb)
    · exact hZ2 i _ _ _ _ (bM w _ (by omega)) (Or.inr (bP w _ le_rfl)) b (Or.inl hb)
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
  obtain ⟨g, hg⟩ := ret_equiv hPn hYn hYfin eqv f e (fun i => (hf i).1)
    (fun i hi => (r1 i).symm ▸ (hproj i hi).1) (fun i hi x hx => (hproj i hi).2 x ((r1 i) ▸ hx))
  refine ⟨{ i := f, r := g, h := (ArtinGaloisProofs.RetractFromCohomologyInjection.ElementHomotopy.homotopy hg).some, t := fun w k ψ hψ => ?_ }⟩
  have hq : ψ = ψT w k := top_eq w.2 hψ (hψT w k)
  subst hq
  exact (hfω (w, k)).some

end ArtinGaloisProofs.RetractFromCohomologyInjection
