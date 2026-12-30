import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.OperatorCombinations
set_option autoImplicit false
set_option maxHeartbeats 1600000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open HomologicalComplex (homologyMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

def cochainOperatorFamily (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (ψT : PlaceOutsideLevel D n → Fin D.N → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
    (ψI : PlaceOutsideLevel D n → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
    (ψH : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
    (ψG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹),
        Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) :
    OperatorIndex D c W0 n → (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
  | Sum.inl (w, i) => cochainMapOfHom D (ψT w i)
  | Sum.inr (Sum.inl w) => cochainMapOfHom D (ψI w)
  | Sum.inr (Sum.inr (Sum.inl h)) => cochainMapOfHom D (ψH h)
  | Sum.inr (Sum.inr (Sum.inr γ)) => galMapI D c W0 n 𝔞 cc γ.1 γ.2.2 (ψG γ.1 γ.2.2)


theorem level (hops : OpsIn2) (hOF : OpenFin) (hGP : GaloisConjugationOfOperators) (hD : D.Neat) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hC : C.Spec2 W0)
    {m : ℕ} (hbnd : ∀ n i, m < i → C.rk n i = 0) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (ha : IsOpenLevelIdeal n 𝔞) :
    ∃ c0 : ℕ, ∀ cc, c0 ≤ cc →
    ∀ (ψT : PlaceOutsideLevel D n → Fin D.N → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψI : PlaceOutsideLevel D n → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψH : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹),
        Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
      (∀ w i, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (i.val + 1) (ψT w i)) →
      (∀ w, IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (ψI w)) →
      (∀ h, IsHeckeAlgebraOperator D c W0 n 𝔞 cc h (ψH h)) →
      (∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (hC.choose w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (hC.choose w)) (ψU w)) →
      (∀ w (i : ℕ), i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψP w i)) →
      (∀ w (i : ℕ), i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψM w i)) →
      (∀ γ (hγ : GalK D γ) (hγ' : GalK D γ⁻¹), IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' (ψG γ hγ')) →
    ∃ (f : C.base n (Ideal.Quotient.mk 𝔞) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
      (e : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
      Eff f e m ∧ (∀ i, Function.Injective (homologyMap f i).hom) ∧
      (∀ i, LinearMap.range (homologyMap f i).hom = InvertibleNilpotentSummand (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) _ _
        (U3 D c W0 n 𝔞 cc ψU ψP) (N3 D c W0 n 𝔞 cc ψP ψM) i) ∧
      (∀ i, i ≤ m → ∀ x ∈ LinearMap.range (homologyMap f i).hom, hm e i x = x) ∧
      (∀ i, i ≤ m → ∀ x ∈ NilpotentPartSum (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) _ _
        (U3 D c W0 n 𝔞 cc ψU ψP) (N3 D c W0 n 𝔞 cc ψP ψM) i, hm e i x = 0) ∧
      (∀ ω, Hq (opB C n 𝔞 ω ≫ f) (f ≫ cochainOperatorFamily n 𝔞 cc ψT ψI ψH ψG ω)) ∧
      (∀ ω, e ≫ cochainOperatorFamily n 𝔞 cc ψT ψI ψH ψG ω = cochainOperatorFamily n 𝔞 cc ψT ψI ψH ψG ω ≫ e) := by
  obtain ⟨hid, hfin⟩ := hOF B D c n 𝔞 ha
  have hfinH := finite_Cc hops descendedLatticeFreeSpanningAllBases_holds D c W0 hD n 𝔞 hfin
  obtain ⟨-, -, h7, -, -, -, -, -, h9, -, h11, -⟩ := hops
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n 𝔞 hid
  obtain ⟨c0, hc0⟩ := hC.choose_spec.2 n 𝔞 ha
  obtain ⟨cG, hcG⟩ := hGP B D c W0 n 𝔞 ha
  refine ⟨1 + c7 + c0 + cG, fun cc hcc ψT ψI ψH ψU ψP ψM ψG hψT hψI hψH hψU hψP hψM hψG => ?_⟩
  have hop : OpHyp D c W0 n 𝔞 cc := ⟨hid, by omega, hc7 cc (by omega)⟩
  obtain ⟨f, hf, hfω⟩ := hc0 cc (by omega) ψT ψI ψH ψU ψP ψM ψG hψT hψI hψH hψU hψP hψM hψG
  have q := fun ω => Hq.of_homotopy (hfω ω).some

  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} :=
    (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (Rn_finite D n)).fintype
  let op := Sum.elim (U3 D c W0 n 𝔞 cc ψU ψP) (N3 D c W0 n 𝔞 cc ψP ψM)
  let s : (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) ⊕
      (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)))) → Bool :=
    Sum.elim (fun _ => true) (fun _ => false)
  let Bs : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) → Prop := fun e =>
    (∃ w, e = cochainMapOfHom D (ψU w)) ∨ ∃ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (ψ : _), e = cochainMapOfHom D ψ ∧
      ((∃ i ≤ B.b + 1, IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ) ∨
        ∃ i ≤ B.b, IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ)
  have atU : ∀ w, IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 (ψU w) := fun w => Or.inr (Or.inl ⟨w.2, _, hψU w⟩)
  have atR : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) ψ,
      ((∃ i ≤ B.b + 1, IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ) ∨
        ∃ i ≤ B.b, IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ) →
      IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 ψ := fun w ψ h =>
    Or.inr (Or.inr ⟨w.2, h.elim (fun ⟨i, _, hi⟩ => Or.inl ⟨i, hi⟩) fun ⟨i, _, hi⟩ => Or.inr (Or.inl ⟨i, hi⟩)⟩)
  have hplace : ∀ x, Bs x → ∃ (w : RamanujanSelberg.Pl D.K) (ψ : _), x = cochainMapOfHom D ψ ∧ IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ ∧
      D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
    rintro x (⟨w, rfl⟩ | ⟨w, ψ, rfl, hw⟩)
    · exact ⟨w.1, _, rfl, atU w, in_S0 n w.2⟩
    · exact ⟨w.1, ψ, rfl, atR w ψ hw, in_R n w.2⟩
  have hBB : ∀ x y, Bs x → Bs y → x ≫ y = y ≫ x := by
    have d9 : ∀ (w w' : RamanujanSelberg.Pl D.K) ψ ψ', IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w' ψ' → w' ≠ w →
        cochainMapOfHom D ψ ≫ cochainMapOfHom D ψ' = cochainMapOfHom D ψ' ≫ cochainMapOfHom D ψ := fun w w' ψ ψ' hw hw' hne =>
      cochainsMap_comm_of_comm (h9 B D c W0 n 𝔞 cc ψ ψ' w hop hw (Or.inl ⟨w', hne, hw'⟩))
    rintro x y (⟨w, rfl⟩ | ⟨w, ψ, rfl, hw⟩) (⟨w', rfl⟩ | ⟨w', ψ', rfl, hw'⟩)
    · by_cases h : w' = w
      · subst h; rfl
      · exact d9 _ _ _ _ (atU w) (atU w') (fun e => h (Subtype.ext e))
    · exact d9 _ _ _ _ (atU w) (atR w' ψ' hw') (fun e => not_mem_both_place_sets D n w.1 w.2 (e ▸ w'.2))
    · exact d9 _ _ _ _ (atR w ψ hw) (atU w') (fun e => not_mem_both_place_sets D n w'.1 w'.2 (e.symm ▸ w.2))
    · by_cases h : w' = w
      · subst h
        have bk : ∀ ψ, ((∃ i ≤ B.b + 1, IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w'.1 i (positiveMonoidAction D c W0 n 𝔞) ψ) ∨
            ∃ i ≤ B.b, IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w'.1 i (positiveMonoidAction D c W0 n 𝔞) ψ) →
            IsPositiveOperatorAt D c W0 n 𝔞 cc w'.1 ψ := fun ψ h =>
          h.elim (fun ⟨i, _, hi⟩ => Or.inl ⟨i, hi⟩) fun ⟨i, _, hi⟩ => Or.inr (Or.inl ⟨i, hi⟩)
        exact cochainsMap_comm_of_comm (h11 B D c W0 n 𝔞 cc ψ ψ' w'.1 hop w'.2 (bk ψ hw) (bk ψ' hw'))
      · exact d9 _ _ _ _ (atR w ψ hw) (atR w' ψ' hw') (fun e => h (Subtype.ext e))
  have hcomb : ∀ u, Comb Bs (op u) := by
    rintro ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
    · exact Comb.single (Or.inl ⟨w, rfl⟩)
    · exact Comb.single (Or.inr ⟨w, _, rfl, Or.inl ⟨B.b + 1, le_rfl, hψP w _ le_rfl⟩⟩)
    · exact ⟨_, _, cochainMapOfHom D (ψP w j.val), 𝟙 _,
        Or.inl (Or.inr ⟨w, _, rfl, Or.inl ⟨j.val, by omega, hψP w _ (by omega)⟩⟩), Or.inr rfl, rfl⟩
    · exact ⟨_, _, cochainMapOfHom D (ψM w j.val), cochainMapOfHom D (ψP w (B.b + 1)),
        Or.inl (Or.inr ⟨w, _, rfl, Or.inr ⟨j.val, by omega, hψM w _ (by omega)⟩⟩),
        Or.inl (Or.inr ⟨w, _, rfl, Or.inl ⟨_, le_rfl, hψP w _ le_rfl⟩⟩), rfl⟩
  have hc : ∀ u v, op u ≫ op v = op v ≫ op u := fun u v => Comb.comm hBB (hcomb u) (hcomb v)

  have hfinE : ∀ i, Finite (Module.End (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).homology i)) :=
    fun i => by
      have := hfinH cc (by omega) i
      exact Finite.of_injective _ DFunLike.coe_injective
  choose Nf hNf using fun x : ((({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) ⊕
      (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)))) ×
      Fin (m + 1)) => @exists_idem _ _ (hfinE x.2) (hm (op x.1) x.2)
  have : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ := Finite.of_injective _ Units.val_injective
  set K := Nat.card (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ with hK
  have hK0 : 0 < K := Nat.card_pos
  set N := K * ∏ x, Nf x with hN
  have hprod : 0 < ∏ x, Nf x := Finset.prod_pos fun x _ => (hNf x).1
  have hN0 : 0 < N := Nat.mul_pos hK0 hprod
  have hid : ∀ i, i ≤ m → ∀ u, hm (op u) i ^ N * hm (op u) i ^ N = hm (op u) i ^ N := by
    intro i hi u
    obtain ⟨k, hk⟩ : Nf (u, ⟨i, by omega⟩) ∣ ∏ x, Nf x := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; omega
      · exact h
    have e : N = Nf (u, ⟨i, by omega⟩) * (K * k) := by rw [hN, hk]; ring
    have := (hNf (u, ⟨i, by omega⟩)).2
    rw [e, idem_mul this _ (Nat.mul_pos hK0 hk0)]
    exact this
  have hunit : ∀ t : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ, (t : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ N = 1 := fun t => by
    rw [← Units.val_pow_eq_pow_val, hN, pow_mul, hK, pow_card_eq_one', one_pow, Units.val_one]
  have PH := fun i (hi : i ≤ m) => homologyMap_proj_fittingPart (s := s) hc hN0 i (hid i hi)
  have r1 : ∀ i, LinearMap.range (homologyMap f i).hom = ⨅ u, fittingPart (s u) (hm (op u) i) := fun i =>
    (hf i).2.trans (part3_eq _ _ i)
  have hL : ∀ u, Lifts f (op u) := by
    rintro ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
    · exact ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inl w))))⟩
    · exact ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨B.b + 1, by omega⟩))))))⟩
    · exact Lifts.sub (Lifts.smul _ ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j))))))⟩)
        (Lifts.smul _ (Lifts.one f))
    · exact Lifts.sub (Lifts.smul _ ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j)))))))⟩)
        (Lifts.smul _ ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨B.b + 1, by omega⟩))))))⟩)
  have hE : Eff f (proj s op N) m := eff_of (nice_base C n 𝔞 fun i hi => hbnd n i hi) (fun i => (hf i).1)
    (fun i hi => by rw [r1]; exact le_iInf fun u => (PH i hi).1 u)
    (fun i hi x hx => (PH i hi).2.1 x (r1 i ▸ hx))
    (proj_mem (Lifts f) (Lifts.one f) (fun _ _ => Lifts.comp) (fun _ _ => Lifts.sub) hL)
  refine ⟨f, proj s op N, hE, fun i => (hf i).1, fun i => (hf i).2, fun i hi x hx => (PH i hi).2.1 x (r1 i ▸ hx), ?_, ?_, ?_⟩
  · intro i hi x hx
    have hk : NilpotentPartSum (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) _ _ (U3 D c W0 n 𝔞 cc ψU ψP) (N3 D c W0 n 𝔞 cc ψP ψM) i ≤
        LinearMap.ker (hm (proj s op N) i) := by
      refine sup_le (iSup_le fun j => fun y hy => ?_) (iSup_le fun j => fun y hy => ?_)
      · exact (PH i hi).2.2 (Sum.inl j) y (by simp only [fittingPart, s, Sum.elim_inl, Bool.not_true, Bool.false_eq_true, if_false]; exact hy)
      · exact (PH i hi).2.2 (Sum.inr j) y (by simp only [fittingPart, s, Sum.elim_inr, Bool.not_false, if_true]; exact hy)
    exact hk hx
  · rintro (x | x | x | x)
    exacts [q (Sum.inl x), q (Sum.inr (Sum.inl x)), q (Sum.inr (Sum.inr (Sum.inl x))),
      q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))))]
  · have baseC : ∀ (w : RamanujanSelberg.Pl D.K) ψ', ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ' →
        ∀ x, Bs x → x ≫ cochainMapOfHom D ψ' = cochainMapOfHom D ψ' ≫ x := by
      intro w ψ' hw hψ' x hx
      obtain ⟨w', ψ, rfl, hat, hin⟩ := hplace x hx
      exact cochainsMap_comm_of_comm (h9 B D c W0 n 𝔞 cc ψ ψ' w' hop hat (Or.inl ⟨w, fun e => hw (e ▸ hin), hψ'⟩))
    have hs : ∀ u, s u = u.isLeft := by rintro (u | u) <;> rfl
    rintro (⟨w, i⟩ | w | h | γ)
    · exact proj_comm _ fun u => Comb.comm_of (hcomb u)
        (baseC w.1 _ w.2 (Or.inl ⟨w.2, Or.inl ⟨i.val + 1, by omega, by omega, hψT w i⟩⟩))
    · exact proj_comm _ fun u => Comb.comm_of (hcomb u) (baseC w.1 _ w.2 (Or.inl ⟨w.2, Or.inr (hψI w)⟩))
    · refine proj_comm _ fun u => Comb.comm_of (hcomb u) fun x hx => ?_
      obtain ⟨w', ψ, rfl, hat, -⟩ := hplace x hx
      exact cochainsMap_comm_of_comm (h9 B D c W0 n 𝔞 cc ψ (ψH h) w' hop hat (Or.inr ⟨h, hψH h⟩))
    · obtain ⟨σ, hσ, hσs⟩ := hcG cc (by omega) hC.choose hC.choose_spec.1 ψU ψP ψM hψU hψP hψM γ.1 γ.2.1 γ.2.2
        (ψG γ.1 γ.2.2) (hψG γ.1 γ.2.1 γ.2.2)
      choose t ht using hσs
      exact (proj_conj hc _ σ (fun u => by rw [hs, hs]; exact hσ u) (fun u => (t u : LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
        (fun u => hunit (t u)) ht).symm
end ArtinGaloisProofs.ResCorHomologicalComparison
