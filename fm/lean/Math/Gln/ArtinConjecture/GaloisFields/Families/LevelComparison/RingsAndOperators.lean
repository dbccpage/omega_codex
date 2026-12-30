import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ComplexComparison
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorHomologicalComparison
variable {B : Base} {D : Datum B} {c : Coef B}

theorem lift_alg {k G : Type} [CommRing k] [CommGroup G] (h : ∀ x y, Commute ((RingHom.id k) x) ((1 : G →* k) y)) :
    (MonoidAlgebra.liftNCRingHom (RingHom.id k) (1 : G →* k) h).comp (algebraMap k (MonoidAlgebra k G)) = RingHom.id k := by
  ext a
  simp [MonoidAlgebra.coe_algebraMap]

theorem residueMap_zero_toLevelZero (n : ℕ) (x : LevelWeightDiamondAlgebra D c n) : levelAlgebraAugmentation D c 0 (sn0 n x) = levelAlgebraAugmentation D c n x := by
  have h : ∀ z : WeightIwasawaAlgebra D c, (MonoidAlgebra.liftNCRingHom (RingHom.id (WeightIwasawaAlgebra D c)) (1 : DiamondGroupModPow D 0 →* WeightIwasawaAlgebra D c)
      (fun _ _ => Commute.one_right _)) (algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0)) z) = z := fun z =>
    congrArg (fun f => f z) (lift_alg (G := DiamondGroupModPow D 0) (fun _ _ => Commute.one_right _))
  exact congrArg (fun z => (((MonoidAlgebra.liftNCRingHom (RingHom.id c.O)
      (1 : (WeightGroup D ⧸ (⊤ : OpenSubgroup (WeightGroup D)).toSubgroup) →* c.O) fun _ _ => Commute.one_right _).comp
      (ArtinSoluble.Iwasawa.proj (⊤ : OpenSubgroup (WeightGroup D))).toRingHom) z)) (h _)

theorem alg_lift {k G : Type} [CommRing k] [CommGroup G] [Subsingleton G] (h : ∀ x y, Commute ((RingHom.id k) x) ((1 : G →* k) y)) :
    (algebraMap k (MonoidAlgebra k G)).comp (MonoidAlgebra.liftNCRingHom (RingHom.id k) (1 : G →* k) h) =
      RingHom.id (MonoidAlgebra k G) := by
  refine MonoidAlgebra.ringHom_ext (fun b => ?_) (fun a => ?_)
  · simp [MonoidAlgebra.coe_algebraMap]
  · rw [Subsingleton.elim a 1]
    simp [MonoidAlgebra.coe_algebraMap]

theorem subsingleton_diamondGroup_zero : Subsingleton (DiamondGroupModPow D 0) := ⟨fun a b => by
  have h : ∀ x : DiamondGroupModPow D 0, x = 1 := fun x => by
    apply Multiplicative.toAdd.injective
    funext i
    exact Subsingleton.elim (α := ZMod 1) _ _
  rw [h a, h b]⟩

theorem surjective_toLevelZeroQuotient (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) : Function.Surjective (toLevelZeroQuotient (D := D) (c := c) n 𝔞) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have := subsingleton_diamondGroup_zero (D := D)
  let L0 := MonoidAlgebra.liftNCRingHom (RingHom.id (WeightIwasawaAlgebra D c)) (1 : DiamondGroupModPow D 0 →* WeightIwasawaAlgebra D c) (fun _ _ => Commute.one_right _)
  refine ⟨algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) (L0 x), ?_⟩
  have h1 : (MonoidAlgebra.liftNCRingHom (RingHom.id (WeightIwasawaAlgebra D c)) (1 : DiamondGroupModPow D n →* WeightIwasawaAlgebra D c)
      (fun _ _ => Commute.one_right _)) (algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) (L0 x)) = L0 x :=
    congrArg (fun f => f (L0 x)) (lift_alg (G := DiamondGroupModPow D n) (fun _ _ => Commute.one_right _))
  have h2 : algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0)) (L0 x) = x :=
    congrArg (fun f => f x) (alg_lift (G := DiamondGroupModPow D 0) (fun _ _ => Commute.one_right _))
  exact congrArg (Ideal.Quotient.mk 𝔞) ((congrArg (algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0))) h1).trans h2)

theorem openIdeal_levelIdeal (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) (hpn : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞)
    (hk : ∃ k, (RingHom.ker (levelAlgebraAugmentation D c 0)) ^ k ≤ 𝔞) : IsOpenLevelIdeal n (bI D c n 𝔞) := by
  refine ⟨⟨n, ?_⟩, ?_⟩
  · show toLevelZeroQuotient n 𝔞 ((B.p : LevelWeightDiamondAlgebra D c n) ^ n) = 0
    rw [map_pow, map_natCast]
    exact (Ideal.Quotient.eq_zero_iff_mem.2 (by simpa using hpn))
  · obtain ⟨k, hk⟩ := hk
    refine ⟨k, ?_⟩
    have hle : Ideal.map (sn0 (D := D) (c := c) n) (RingHom.ker (levelAlgebraAugmentation D c n)) ≤ RingHom.ker (levelAlgebraAugmentation D c 0) := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker, residueMap_zero_toLevelZero]
      exact hx
    intro x hx
    have h1 : sn0 n x ∈ Ideal.map (sn0 (D := D) (c := c) n) (RingHom.ker (levelAlgebraAugmentation D c n) ^ k) := Ideal.mem_map_of_mem _ hx
    rw [Ideal.map_pow] at h1
    have h2 : sn0 n x ∈ 𝔞 := hk (Ideal.pow_right_mono hle k h1)
    show toLevelZeroQuotient n 𝔞 x = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 h2


theorem ops_exist (hops : OpsIn2) (hGS : GalStabIn) (W0 : BasicWeightData D)
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (hπ : ∀ w, IsUnif (D := D) (πU w))
    (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (hid : OpenId 𝔞) :
    ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → OpHyp D c W0 n 𝔞 cc ∧
    ∃ (ψT : PlaceOutsideLevel D n → Fin D.N → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψI : PlaceOutsideLevel D n → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψH : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹),
        Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
      (∀ w i, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (i.val + 1) (ψT w i)) ∧
      (∀ w, IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (ψI w)) ∧
      (∀ h, IsHeckeAlgebraOperator D c W0 n 𝔞 cc h (ψH h)) ∧
      (∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (ψU w)) ∧
      (∀ w (i : ℕ), i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψP w i)) ∧
      (∀ w (i : ℕ), i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψM w i)) ∧
      (∀ γ (hγ : GalK D γ) (hγ' : GalK D γ⁻¹), IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' (ψG γ hγ')) := by
  obtain ⟨-, -, h7, h8T, h8U, h8H, h8R, h8G, -⟩ := hops
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n 𝔞 hid
  obtain ⟨c8, hc8⟩ := h8G B D c W0 n 𝔞 hid
  refine ⟨1 + c7 + c8, fun cc hcc => ?_⟩
  have hop : OpHyp D c W0 n 𝔞 cc := ⟨hid, by omega, hc7 cc (by omega)⟩
  refine ⟨hop, ?_⟩
  choose ψT hψT using fun (w : PlaceOutsideLevel D n) (i : Fin D.N) =>
    (h8T B D c W0 n 𝔞 cc hop w.1 w.2).1 (i.val + 1) (by omega) (by omega)
  choose ψI hψI using fun w : PlaceOutsideLevel D n => (h8T B D c W0 n 𝔞 cc hop w.1 w.2).2
  choose ψH hψH using h8H B D c W0 n 𝔞 cc hop
  choose ψU hψU using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => h8U B D c W0 n 𝔞 cc hop w.1 w.2 _ (hπ w)
  have eP : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b + 1 →
      IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := fun w i =>
    if h : i ≤ B.b + 1 then ((h8R B D c W0 n 𝔞 cc hop w.1 w.2).1 i h).imp fun ψ hψ _ => hψ else ⟨0, fun h' => absurd h' h⟩
  choose ψP hψP using eP
  have eM : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b →
      IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := fun w i =>
    if h : i ≤ B.b then ((h8R B D c W0 n 𝔞 cc hop w.1 w.2).2.1 i h).imp fun ψ hψ _ => hψ else ⟨0, fun h' => absurd h' h⟩
  choose ψM hψM using eM
  have eG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹), ∃ ψ, ∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' ψ := fun γ hγ' =>
    if h : GalK D γ then (hc8 cc (by omega) hop γ h hγ' (hGS B D n cc γ h (by omega))).imp fun ψ hψ _ => hψ
    else ⟨0, fun h' => absurd h' h⟩
  choose ψG hψG using eG
  exact ⟨ψT, ψI, ψH, ψU, ψP, ψM, ψG, hψT, hψI, hψH, hψU, fun w i hi => hψP w i hi, fun w i hi => hψM w i hi,
    fun γ hγ hγ' => hψG γ hγ' hγ⟩

end ArtinGaloisProofs.ResCorHomologicalComparison
