import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.OpennessUniformLevel
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.Part05
import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.Invariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainEndomorphismSymmetrisation
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem inverseNebentypus_eq_mk (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (u : FiniteAdelicGL₁₁ D) :
    ((inverseNebentypus D c n 𝔞 u : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) = Ideal.Quotient.mk 𝔞
      (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O (normDetCharacter D u)⁻¹) * LevelWeightDiamondAlgebra.of D c (logLowerBlockDet D n u)⁻¹) := by
  rw [ArtinGaloisProofs.NebentypusUnitProduct.inverseNebentypus_eq, Units.val_mul, map_mul]
  rfl

theorem galoisInvariantInverseNebentypus_unif (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (hμ : IsOfFinOrder χ.μ) (hL : χ.Lev n)
    (hEv : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) (I : ℕ → Ideal (chS f).range)
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (hop : ∀ m, OpenId (aI f I m)) :
    ∃ c0, ∀ m, ∀ cc ≥ c0, ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) a, AdExt D γ hγ a →
      (∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc) →
      ∀ v ∈ LevelSubgroup D n cc, inverseNebentypus D c n (aI f I m) (gA D a γ v) = inverseNebentypus D c n (aI f I m) v := by
  obtain ⟨hC, hG, -⟩ := hEv.1
  have hd := hEv.2
  obtain ⟨m', hm', he⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  let N := m' * B.p ^ n
  have hN : 0 < N := Nat.mul_pos hm' (pow_pos B.fp.out.pos _)
  have hval : ∀ (x : WeightGroup D) (l : DiamondGroupModPow D n),
      chS f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O x) * LevelWeightDiamondAlgebra.of D c l) ^ N = 1 := by
    intro x l
    have e1 : chS f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O x)) = χ.μ x := hG x
    have e2 : chS f (LevelWeightDiamondAlgebra.of D c l) = χ.δ (diamondRepresentativeLift l) := hd l
    have hx : (χ.μ x : Ql B.p) ^ m' = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, he]; simp
    have hxN : (χ.μ x : Ql B.p) ^ N = 1 := (pow_mul _ _ _).trans (by rw [hx, one_pow])
    have hlN : (χ.δ (diamondRepresentativeLift l) : Ql B.p) ^ N = 1 :=
      (pow_mul' _ _ _).trans (by rw [ArtinGaloisProofs.CharacterKernelOpenness.lev_pow χ hL l, one_pow])
    rw [map_mul, e1, e2, mul_pow, hxN, hlN, one_mul]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (norm_pos_iff.2 (Nat.cast_ne_zero.2 hN.ne') : 0 < ‖(N : Ql B.p)‖) (ArtinGaloisProofs.CharacterKernelOpenness.norm_p (B := B))
  obtain ⟨c0, hc0⟩ := ArtinGalois.Fam.galoisNebentypusOfLocalNorm_holds ArtinGalois.Fam.adLoc_holds ArtinGalois.Fam.strSwap_holds ArtinGalois.Fam.locNorm_holds B D c n _
    (hop k)
  refine ⟨c0, fun m cc hcc γ hγ a ha hst v hv => ?_⟩
  have h := congrArg Units.val (hc0 cc hcc γ hγ a ha hst v hv)
  rw [inverseNebentypus_eq_mk, inverseNebentypus_eq_mk, Ideal.Quotient.eq] at h
  have mem : ∀ (j : ℕ) (z : LevelWeightDiamondAlgebra D c n), z ∈ aI f I j ↔ ‖chS f z‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ j :=
    fun j z => hI j ((chS f).rangeRestrict z)
  rw [mem, map_sub] at h
  apply Units.ext
  rw [inverseNebentypus_eq_mk, inverseNebentypus_eq_mk, Ideal.Quotient.eq]
  rw [mem, map_sub]
  set x := chS f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O (normDetCharacter D (gA D a γ v))⁻¹) *
      LevelWeightDiamondAlgebra.of D c (logLowerBlockDet D n (gA D a γ v))⁻¹) with hxd
  set y := chS f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O (normDetCharacter D v)⁻¹) *
      LevelWeightDiamondAlgebra.of D c (logLowerBlockDet D n v)⁻¹) with hyd
  have hx1 : x ^ N = 1 := hxd ▸ hval _ _
  have hy1 : y ^ N = 1 := hyd ▸ hval _ _
  have hy0 : y ≠ 0 := fun h0 => by simp [h0, hN.ne'] at hy1
  have hyn : ‖y‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 (by rw [← norm_pow, hy1, norm_one])
  have hxy : x = y := by
    refine (div_eq_one_iff_eq hy0).1 (root_one hN (by rw [div_pow, hx1, hy1, div_one]) ?_)
    rw [div_sub_one hy0, norm_div, hyn, div_one]
    exact lt_of_le_of_lt h hk
  rw [hxy, sub_self, norm_zero]
  positivity

theorem matchG_of (hops : OpsIn2) (hGS : GalStabIn) (hAd : AdUniqEx) (hPe : PermUniqEx) (W0 : BasicWeightData D)
    (C : Cx D c (RamifiedHeckeFunction D c W0)) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (hπ : ∀ w, IsUnif (D := D) (πU w)) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (hop : OpHyp D c W0 n 𝔞 cc)
    (hneb : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) a, AdExt D γ hγ a → (∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc) →
      ∀ v ∈ LevelSubgroup D n cc, inverseNebentypus D c n 𝔞 (gA D a γ v) = inverseNebentypus D c n 𝔞 v)
    (hM : C.MatchAt W0 πU n 𝔞 cc) : MatchG W0 C πU n 𝔞 cc := by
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
  refine ⟨ψT, ψH, ψU, ψP, ψM, ψG, ⟨⟨hψT, hψU, hψP, hψM⟩, hψH, fun γ hγ hγ' => hψG γ hγ' hγ⟩, f, hf, ?_⟩
  rintro ((⟨w, i⟩ | h) | γ)
  · exact hfω (Sum.inl (w, i))
  · exact hfω (Sum.inr (Sum.inr (Sum.inl h)))
  · exact hfω (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ))))))

theorem levels (hLM : LevMatch) (hops : OpsIn2) (hGS : GalStabIn) (hAd : AdUniqEx) (hPe : PermUniqEx)
    (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hSp : C.Spec2 W0) (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p)
    (hμ : IsOfFinOrder χ.μ) (hm0 : ∀ τ, χ.m τ = 0) (hL : χ.Lev n)
    (hEv : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) (hle : ∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1)
    (I : ℕ → Ideal (chS f).range)
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (hop : ∀ m, IsOpenLevelIdeal n (aI f I m)) :
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ m, MatchG W0 C πU n (aI f I m) cc := by
  obtain ⟨πU, hπ, hK⟩ := (Cx.spec2_iff W0 C).1 hSp
  obtain ⟨c1, hc1⟩ := opUnifS_holds B D c W0 n χ f hμ hm0 hL hEv hle I hI hop
  obtain ⟨c2, hc2⟩ := galoisInvariantInverseNebentypus_unif n χ f hμ hL hEv I hI fun m => (hc1 m c1 le_rfl).1
  refine ⟨πU, hπ, max c1 c2, fun cc hcc m => ?_⟩
  obtain ⟨K, hKm⟩ := hK n _ (hop m)
  have hcc1 : c1 ≤ cc := le_of_max_le_left hcc
  refine matchG_of hops hGS hAd hPe W0 C πU hπ n _ cc (hc1 m cc hcc1)
    (hc2 m cc (le_of_max_le_right hcc)) ?_
  exact ArtinGaloisProofs.fmc0.desc (P := fun cc => C.MatchAt W0 πU n (aI f I m) cc)
    (fun cc h hs => hLM B D c W0 C πU hπ n _ cc (hop m) (hc1 m cc h) (hc1 m (cc + 1) (by omega)) hs)
    K hKm cc hcc1

end ArtinGaloisProofs.ChainEndomorphismSymmetrisation
