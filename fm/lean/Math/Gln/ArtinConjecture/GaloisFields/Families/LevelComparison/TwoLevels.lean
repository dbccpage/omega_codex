import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.RingsAndOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
open CategoryTheory ArtinGalois.Fam Matrix NumberField IsDedekindDomain
open HomologicalComplex (homologyMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting
variable {B : Base} {D : Datum B} {c : Coef B}

theorem rn0 (w : RamanujanSelberg.Pl D.K) : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ 0) w := fun ⟨v, hv, _⟩ => by simp [Datum.AuxiliaryPlaceSet₂] at hv

theorem gn0 {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w :=
  fun ⟨v, hv, hw⟩ => h ⟨v, hv.elim Or.inl (fun h0 => absurd ⟨v, h0, hw⟩ (rn0 w)), hw⟩

def om0 {W0 : BasicWeightData D} (n : ℕ) : OperatorIndex D c W0 n → OperatorIndex D c W0 0
  | Sum.inl (w, i) => Sum.inl (⟨w.1, gn0 w.2⟩, i)
  | Sum.inr (Sum.inl w) => Sum.inr (Sum.inl ⟨w.1, gn0 w.2⟩)
  | Sum.inr (Sum.inr (Sum.inl h)) => Sum.inr (Sum.inr (Sum.inl h))
  | Sum.inr (Sum.inr (Sum.inr γ)) => Sum.inr (Sum.inr (Sum.inr γ))


theorem main_levels (hops : OpsIn2) (hGS : GalStabIn) (hOF : OpenFin) (hGP : GaloisConjugationOfOperators) (hRC : ResCor) (hE4 : IdempotentSandwichIdentity)
    (W0 : BasicWeightData D) (hD : D.Neat) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hC : C.Spec2 W0) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0))
    (hpn : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) (hk : ∃ k, (RingHom.ker (levelAlgebraAugmentation D c 0)) ^ k ≤ 𝔞) :
    ∃ (ι : C.base n (toLevelZeroQuotient n 𝔞) ⟶ C.base 0 (Ideal.Quotient.mk 𝔞))
      (π : C.base 0 (Ideal.Quotient.mk 𝔞) ⟶ C.base n (toLevelZeroQuotient n 𝔞)), Hq (ι ≫ π) (𝟙 _) ∧ ∀ ω : OperatorIndex D c W0 n,
      Hq (toCCHom _ _ _ (fun i => (opM C n ω i).map (toLevelZeroQuotient n 𝔞)) (chain_map _ (operatorMatrix_isChain C n ω)) ≫ ι)
        (ι ≫ toCCHom _ _ _ (fun i => (opM C 0 (om0 n ω) i).map (Ideal.Quotient.mk 𝔞)) (chain_map _ (operatorMatrix_isChain C 0 (om0 n ω)))) ∧
      Hq (π ≫ toCCHom _ _ _ (fun i => (opM C n ω i).map (toLevelZeroQuotient n 𝔞)) (chain_map _ (operatorMatrix_isChain C n ω)))
        (toCCHom _ _ _ (fun i => (opM C 0 (om0 n ω) i).map (Ideal.Quotient.mk 𝔞)) (chain_map _ (operatorMatrix_isChain C 0 (om0 n ω))) ≫ π) := by
  obtain ⟨m, hbnd⟩ := C.bnd
  have hφ : Function.Bijective (quotientToLevelZeroQuotient D c n 𝔞) := ⟨RingHom.kerLift_injective _, fun y => by
    obtain ⟨x, rfl⟩ := surjective_toLevelZeroQuotient n 𝔞 y; exact ⟨Ideal.Quotient.mk _ x, RingHom.kerLift_mk _ x⟩⟩
  have htoS0 : toLevelZeroQuotient n 𝔞 = (quotientToLevelZeroQuotient D c n 𝔞).comp (Ideal.Quotient.mk (bI D c n 𝔞)) :=
    RingHom.ext fun x => (RingHom.kerLift_mk _ x).symm
  have hmk : Ideal.Quotient.mk 𝔞 = (quotientToLevelZeroQuotient D c n 𝔞).comp
      ((RingEquiv.ofBijective _ hφ).symm.toRingHom.comp (Ideal.Quotient.mk 𝔞)) := RingHom.ext fun x =>
    ((RingEquiv.ofBijective _ hφ).apply_symm_apply _).symm
  have ha0 : IsOpenLevelIdeal 0 𝔞 := ⟨⟨n, hpn⟩, hk⟩
  have han : IsOpenLevelIdeal n (bI D c n 𝔞) := openIdeal_levelIdeal n 𝔞 hpn hk
  obtain ⟨c1, hc1⟩ := hRC B D c W0 n 𝔞 hpn hk
  obtain ⟨c2, hc2⟩ := hE4 B D c W0 n 𝔞 hpn hk
  obtain ⟨cL0, hL0⟩ := level hops hOF hGP hD C hC hbnd 0 𝔞 ha0
  obtain ⟨cLn, hLn⟩ := level hops hOF hGP hD C hC hbnd n (bI D c n 𝔞) han
  obtain ⟨cO0, hO0⟩ := ops_exist hops hGS W0 hC.choose hC.choose_spec.1 0 𝔞 (hOF B D c 0 𝔞 ha0).1
  obtain ⟨cOn, hOn⟩ := ops_exist hops hGS W0 hC.choose hC.choose_spec.1 n (bI D c n 𝔞) (hOF B D c n _ han).1
  obtain ⟨-, ψT0, ψI0, ψH0, ψU0, ψP0, ψM0, ψG0, hψT0, hψI0, hψH0, hψU0, hψP0, hψM0, hψG0⟩ :=
    hO0 (c1 + c2 + cL0 + cLn + cO0 + cOn) (by omega)
  obtain ⟨-, ψTn, ψIn, ψHn, ψUn, ψPn, ψMn, ψGn, hψTn, hψIn, hψHn, hψUn, hψPn, hψMn, hψGn⟩ :=
    hOn (c1 + c2 + cL0 + cLn + cO0 + cOn) (by omega)
  obtain ⟨res, cor, ⟨ψΥ, hΥu, ⟨hΥ⟩⟩, hRT, hRI, hRH, hRU, hRG⟩ := hc1 (c1 + c2 + cL0 + cLn + cO0 + cOn) (by omega)
  obtain ⟨f0, e0, E0, -, r0, fix0, -, q0, cm0⟩ := hL0 (c1 + c2 + cL0 + cLn + cO0 + cOn) (by omega)
    ψT0 ψI0 ψH0 ψU0 ψP0 ψM0 ψG0 hψT0 hψI0 hψH0 hψU0 hψP0 hψM0 hψG0
  obtain ⟨fn, en, En, injn, rn, fixn, killn, qn, cmn⟩ := hLn (c1 + c2 + cL0 + cLn + cO0 + cOn) (by omega)
    ψTn ψIn ψHn ψUn ψPn ψMn ψGn hψTn hψIn hψHn hψUn hψPn hψMn hψGn
  have e4 := hc2 (c1 + c2 + cL0 + cLn + cO0 + cOn) (by omega) hC.choose hC.choose_spec.1 ψUn ψPn ψMn ψΥ
    hψUn hψPn hψMn hΥu
  have hP3 : ∀ i, (⨅ j, fittingInvertiblePart (hm (cochainMapOfHom D (ψU0 j)) i)) ≤ LinearMap.range (homologyMap f0 i).hom := by
    intro i x hx
    rw [r0 i]
    refine Submodule.mem_inf.2 ⟨(Submodule.mem_iInf _).2 fun j => ?_, (Submodule.mem_iInf _).2 fun j => ?_⟩
    · rcases j with w | w
      · exact (Submodule.mem_iInf _).1 hx w
      · exact absurd w.2 (rn0 w.1)
    · rcases j with ⟨w, _⟩ | ⟨w, _⟩ <;> exact absurd w.2 (rn0 w.1)
  have hUcor : ∀ j, Hq (cochainMapOfHom D (ψUn j) ≫ cor) (cor ≫ (rsC (quotientToLevelZeroQuotient D c n 𝔞)).map (cochainMapOfHom D (ψU0 j))) := fun j =>
    (Hq.of_homotopy (hRU j.1 (hC.choose j) (ψUn j) (ψU0 j) j.2 (hψUn j) (hψU0 j)).1.some).symm
  have hPn3 : ∀ i, LinearMap.range (homologyMap fn i).hom ≤ ⨅ j, fittingInvertiblePart (hm (cochainMapOfHom D (ψUn j)) i) := by
    intro i x hx
    rw [rn i] at hx
    exact (Submodule.mem_iInf _).2 fun j => (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hx).1 (Sum.inl j)
  have hE : ∀ s, ∀ i, i ≤ m → ∀ y ∈ LinearMap.range (homologyMap fn i).hom,
      hm (pw en (s + 1)) i (hm (cochainMapOfHom D ψΥ) i y) = y := by
    intro s i hi y hy
    have hc := e4 i y (rn i ▸ hy)
    have hk0 := killn i hi _ hc
    have hf := fixn i hi y hy
    have h1 : hm en i (hm (cochainMapOfHom D ψΥ) i y) = y := by
      rw [map_sub] at hk0
      exact (sub_eq_zero.1 hk0).trans hf
    rw [hm_pw_eq_pow, pow_succ, Module.End.mul_apply, h1, ← hm_pw_eq_pow, hm_pw_apply_of_fixed en i y hf s]
  have RC : ∀ ω : OperatorIndex D c W0 n, ResCorHomotopyCommute res cor
      ((rsF D c n 𝔞).map (cochainOperatorFamily 0 𝔞 (c1 + c2 + cL0 + cLn + cO0 + cOn) ψT0 ψI0 ψH0 ψG0 (om0 n ω)))
      (cochainOperatorFamily n (bI D c n 𝔞) (c1 + c2 + cL0 + cLn + cO0 + cOn) ψTn ψIn ψHn ψGn ω) := by
    rintro (⟨w, i⟩ | w | h | γ)
    · exact hRT w.1 (i.val + 1) (ψTn w i) (ψT0 ⟨w.1, gn0 w.2⟩ i) w.2 (by omega) (by omega) (hψTn w i) (hψT0 ⟨w.1, gn0 w.2⟩ i)
    · exact hRI w.1 (ψIn w) (ψI0 ⟨w.1, gn0 w.2⟩) w.2 (hψIn w) (hψI0 ⟨w.1, gn0 w.2⟩)
    · exact hRH h (ψHn h) (ψH0 h) (hψHn h) (hψH0 h)
    · exact hRG γ.1 γ.2.1 γ.2.2 (ψGn γ.1 γ.2.2) (ψG0 γ.1 γ.2.2) (hψGn _ _ _) (hψG0 _ _ _)
  exact fin_gen C n hφ _ (Ideal.Quotient.mk (bI D c n 𝔞)) (Ideal.Quotient.mk 𝔞) (toLevelZeroQuotient n 𝔞) hmk htoS0 hbnd
    f0 e0 E0 fn en En res cor
    (fun g r s hg => homologyMap_bijective_of (quotientToLevelZeroQuotient D c n 𝔞) fn injn En.1 f0 e0 fix0 (fun w => cochainMapOfHom D (ψU0 w)) (fun w => cochainMapOfHom D (ψUn w))
      hP3 res cor hUcor hPn3 (cochainMapOfHom D ψΥ) (Hq.of_homotopy hΥ) en (s + 1) (hE s) g r hg)
    (fun ω => opM C n ω) (fun ω => opM C 0 (om0 n ω)) (operatorMatrix_isChain C n) (fun ω => operatorMatrix_isChain C 0 (om0 n ω))
    (cochainOperatorFamily n (bI D c n 𝔞) (c1 + c2 + cL0 + cLn + cO0 + cOn) ψTn ψIn ψHn ψGn)
    (fun ω => cochainOperatorFamily 0 𝔞 (c1 + c2 + cL0 + cLn + cO0 + cOn) ψT0 ψI0 ψH0 ψG0 (om0 n ω))
    qn (fun ω => q0 (om0 n ω)) (fun ω => Hq.of_homotopy (RC ω).2.some) (fun ω => Hq.of_homotopy (RC ω).1.some)
    cmn (fun ω => cm0 (om0 n ω))

end ArtinGaloisProofs.ResCorHomologicalComparison
