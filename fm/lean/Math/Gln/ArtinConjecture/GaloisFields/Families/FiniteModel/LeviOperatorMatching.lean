import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.LeviOperatorIndices
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelLeviOperatorIndices
open ArtinGalois.Fam ArtinGaloisProofs.ChainEndomorphismSymmetrisation
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem matchL_of (hops : OpsIn2) (hGS : GalStabIn) (hAd : AdUniqEx) (hPe : PermUniqEx) (W0 : BasicWeightData D)
    (C : Cx D c (RamifiedHeckeFunction D c W0)) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (hπ : ∀ w, IsUnif (D := D) (πU w)) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (hop : OpHyp D c W0 n 𝔞 cc)
    (hneb : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) a, AdExt D γ hγ a → (∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc) →
      ∀ v ∈ LevelSubgroup D n cc, inverseNebentypus D c n 𝔞 (gA D a γ v) = inverseNebentypus D c n 𝔞 v)
    (hM : C.MatchAt W0 πU n 𝔞 cc) : MatchL W0 C πU n 𝔞 cc := by
  obtain ⟨-, -, -, h8T, h8U, h8H, h8R, -⟩ := hops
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
  have eG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹), ∃ ψ, ∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' ψ := by
    intro γ hγ'
    by_cases hγ : GalK D γ
    swap
    · exact ⟨0, fun h' => absurd h' hγ⟩
    obtain ⟨⟨a0, ha0⟩, auniq⟩ := hAd B D γ hγ
    obtain ⟨⟨P0, hPerm0, hP0⟩, puniq⟩ := hPe B D c W0 γ hγ
    have hsub : ∀ u ∈ LevelSubgroup D n cc, gA D a0 γ u ∈ LevelSubgroup D n cc := fun u hu => hGS B D n cc γ hγ hop.2.1 u hu a0 ha0.1
    obtain ⟨φ, hφ⟩ := galCore_holds B D c W0 n 𝔞 cc γ hγ hγ' a0 P0 hP0 hop ha0 hPerm0
      (galStab_holds B D n cc γ hγ a0 ha0 hsub) (hneb γ hγ a0 ha0 hsub)
      (fun v _ x _ => galVRep_holds B D W0 γ hγ a0 P0 v ha0 hPerm0 x)
    refine ⟨φ, fun _ a P hP ha hac hPa g g' => ?_⟩
    obtain rfl : a = a0 := auniq a a0 ⟨ha, hac⟩ ha0
    obtain rfl : P = P0 := puniq P P0 hPa hPerm0
    exact hφ g g'
  choose ψG hψG using eG
  have hM' := hM ψT ψI ψH ψU ψP ψM ψG hψT hψI hψH hψU hψP hψM fun γ hγ hγ' => hψG γ hγ' hγ
  obtain ⟨f, hf, hfω⟩ := hM'
  refine ⟨ψT, ψU, ψP, ψM, ⟨hψT, hψU, hψP, hψM⟩, f, hf, ?_⟩
  rintro (⟨w, i⟩ | p | p)
  · exact hfω (Sum.inl (w, i))
  · exact hfω (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p.1.1, ⟨p.1.2, Nat.lt_succ_of_le p.2⟩))))))
  · exact hfω (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p.1.1, ⟨p.1.2, Nat.lt_succ_of_le p.2⟩)))))))

theorem levelsL (hLM : LevMatch) (hops : OpsIn2) (hGS : GalStabIn) (hAd : AdUniqEx) (hPe : PermUniqEx)
    (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hSp : C.Spec2 W0) (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p)
    (hμ : IsOfFinOrder χ.μ) (hm0 : ∀ τ, χ.m τ = 0) (hL : χ.Lev n)
    (hEv : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) (hle : ∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1)
    (I : ℕ → Ideal (chS f).range)
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (hop : ∀ m, IsOpenLevelIdeal n (aI f I m)) :
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ m, MatchL W0 C πU n (aI f I m) cc := by
  obtain ⟨πU, hπ, hK⟩ := (Cx.spec2_iff W0 C).1 hSp
  obtain ⟨c1, hc1⟩ := opUnifS_holds B D c W0 n χ f hμ hm0 hL hEv hle I hI hop
  obtain ⟨c2, hc2⟩ := galoisInvariantInverseNebentypus_unif n χ f hμ hL hEv I hI fun m => (hc1 m c1 le_rfl).1
  refine ⟨πU, hπ, max c1 c2, fun cc hcc m => ?_⟩
  obtain ⟨K, hKm⟩ := hK n _ (hop m)
  have hcc1 : c1 ≤ cc := le_of_max_le_left hcc
  refine matchL_of hops hGS hAd hPe W0 C πU hπ n _ cc (hc1 m cc hcc1)
    (hc2 m cc (le_of_max_le_right hcc)) ?_
  exact ArtinGaloisProofs.fmc0.desc (P := fun cc => C.MatchAt W0 πU n (aI f I m) cc)
    (fun cc h hs => hLM B D c W0 C πU hπ n _ cc (hop m) (hc1 m cc h) (hc1 m (cc + 1) (by omega)) hs)
    K hKm cc hcc1

end ArtinGaloisProofs.FiniteModelLeviOperatorIndices
