import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.IntertwinedEndomorphisms
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.Hypotheses
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RamifiedPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open HomologicalComplex (homologyMap cyclesMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainHomotopyLifting
variable {B : Base} {D : Datum B} {c : Coef B}

abbrev OperatorIndex (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) : Type :=
  (PlaceOutsideLevel D n × Fin D.N) ⊕ PlaceOutsideLevel D n ⊕ RamifiedHeckeFunction D c W0 ⊕ {γ : DworkFamily.St.AbsGaloisRat // GalK D γ ∧ GalK D γ⁻¹}

theorem not_mem_both_place_sets (D : Datum B) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (hP : D.LiesAbovePlaceSet₂ D.P w) (hR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : False := by
  obtain ⟨v, hv, hw⟩ := hP
  obtain ⟨v', hv', hw'⟩ := hR
  obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hw hw'
  unfold Datum.AuxiliaryPlaceSet₂ at hv'
  split at hv'
  · exact hv'.elim
  · obtain ⟨i, rfl⟩ := hv'
    exact D.qS i n (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv)

theorem Rn_finite (D : Datum B) (n : ℕ) : (D.AuxiliaryPlaceSet₂ n).Finite := by
  unfold Datum.AuxiliaryPlaceSet₂
  split
  exacts [Set.finite_empty, Set.finite_range _]

variable {W0 : BasicWeightData D}
def opM (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) : OperatorIndex D c W0 n → ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)
  | Sum.inl (w, i) => C.opT n (T D c n w (i.val + 1))
  | Sum.inr (Sum.inl w) => C.opT n (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)))
  | Sum.inr (Sum.inr (Sum.inl h)) => C.opH n h
  | Sum.inr (Sum.inr (Sum.inr γ)) => C.opG n γ.1

theorem operatorMatrix_isChain (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) : ∀ ω, IsChain (C.d n) (opM C n ω)
  | Sum.inl (w, i) => C.opT_isChain n _
  | Sum.inr (Sum.inl w) => C.opT_isChain n _
  | Sum.inr (Sum.inr (Sum.inl h)) => C.opHc n h
  | Sum.inr (Sum.inr (Sum.inr γ)) => C.opGc n γ.1

def opB (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (ω : OperatorIndex D c W0 n) :
    C.base n (Ideal.Quotient.mk 𝔞) ⟶ C.base n (Ideal.Quotient.mk 𝔞) := C.opA n 𝔞 _ (operatorMatrix_isChain C n ω)

theorem nice_base (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) {m : ℕ} (hm : ∀ i, m < i → C.rk n i = 0) :
    Nice (C.base n (Ideal.Quotient.mk 𝔞)) m := by
  refine ⟨fun j => ?_, fun j hj x => ?_⟩
  · change Module.Projective (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (Fin (C.rk n j) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
    infer_instance
  · funext a
    exact absurd (lt_of_lt_of_eq a.2 (hm j hj)) (Nat.not_lt_zero _)

variable {R : Type} [CommRing R] {P X : CochainComplex (ModuleCat.{0} R) ℕ}

theorem cohomologyEnd_smul₂ (r : R) (φ : X ⟶ X) (i : ℕ) : hm (r • φ) i = r • hm φ i := by
  refine LinearMap.ext fun η => ?_
  obtain ⟨c, rfl⟩ := class_surj X i η
  change (homologyMap (r • φ) i).hom _ = r • (homologyMap φ i).hom _
  rw [(class_map (r • φ) i c).1, (class_map φ i c).1, ← map_smul]
  congr 1
  refine iCycles_inj X i ?_
  rw [map_smul, (class_map (r • φ) i c).2, (class_map φ i c).2]
  rfl

theorem fittingInvertiblePart_smul {M : Type} [AddCommGroup M] [Module R M] (s : Rˣ) (u : M →ₗ[R] M) : fittingInvertiblePart ((s : R) • u) = fittingInvertiblePart u := by
  refine iInf_congr fun k => ?_
  rw [smul_pow]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact ⟨((s : R) ^ k) • y, by rw [map_smul, LinearMap.smul_apply]⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨(((s⁻¹ : Rˣ) : R) ^ k) • y, ?_⟩
    rw [LinearMap.smul_apply, map_smul, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]

theorem part3_smul {ι κ : Type} (U U' : ι → (X ⟶ X)) (N : κ → (X ⟶ X))
    (h : ∀ j, ∃ s : Rˣ, U' j = (s : R) • U j) (i : ℕ) : InvertibleNilpotentSummand X ι κ U' N i = InvertibleNilpotentSummand X ι κ U N i := by
  unfold InvertibleNilpotentSummand
  congr 1
  refine iInf_congr fun j => ?_
  obtain ⟨s, hs⟩ := h j
  have := cohomologyEnd_smul₂ (s : R) (U j) i
  unfold hm at this
  rw [hs, this, fittingInvertiblePart_smul]

theorem finite_homology {Y : CochainComplex (ModuleCat.{0} R) ℕ} (h : ∀ i, Finite (Y.X i)) (e : HomotopyEquiv X Y) (i : ℕ) :
    Finite (X.homology i) := by
  have := h i
  have : Finite (Y.cycles i) := Finite.of_injective _ (iCycles_inj Y i)
  have : Finite (Y.homology i) := Finite.of_surjective _ (class_surj Y i)
  exact Finite.of_injective _ (e.toHomologyIso i).toLinearEquiv.injective

theorem finite_Cc (hops : OpsIn2) (h2 : ∀ B : Base, DescendedLatticeFreeSpanning (B := B)) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (hD : D.Neat)
    (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (hfin : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (cc : ℕ) (h1 : 1 ≤ cc) (i : ℕ) :
    Finite ((LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).homology i) := by
  obtain ⟨h6, h6b, -, -, -, -, -, -, -, -, -, -, hL⟩ := hops
  obtain ⟨w, hw, htf⟩ := hD
  obtain ⟨-, hopen, hcpt⟩ := h6 B D n cc h1
  obtain ⟨Y, top, -, hY, ⟨e⟩⟩ := hL B D _ (coefficientModuleRep D c W0 n 𝔞 cc) (h6b B D n cc w hw htf) hopen hcpt
  have := (h2 B D c W0).2.1
  have : Finite (LatticeCoefficientModule D c W0 n 𝔞) := Module.finite_of_finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
  refine finite_homology (fun j => ?_) e i
  obtain ⟨r, s, t, hts⟩ := hY j
  exact Finite.of_injective s (Function.LeftInverse.injective (g := t) fun x => LinearMap.congr_fun hts x)

theorem level (hI : Inputs) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C C' : Cx D c (RamifiedHeckeFunction D c W0)) (hD : D.Neat)
    (hC : C.Spec2 W0) (hC' : C'.Spec2 W0) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (ha : IsOpenLevelIdeal n 𝔞) :
    ∃ (g : C'.base n (Ideal.Quotient.mk 𝔞) ⟶ C.base n (Ideal.Quotient.mk 𝔞))
      (g' : C.base n (Ideal.Quotient.mk 𝔞) ⟶ C'.base n (Ideal.Quotient.mk 𝔞)),
      Hq (g ≫ g') (𝟙 _) ∧ Hq (g' ≫ g) (𝟙 _) ∧ ∀ ω, Hq (opB C' n 𝔞 ω ≫ g) (g ≫ opB C n 𝔞 ω) := by
  obtain ⟨hops, h2, -, hOF, hG, hUu, hRc, -⟩ := hI
  obtain ⟨hid, hfin⟩ := hOF B D c n 𝔞 ha
  have hfinH := finite_Cc hops h2 D c W0 hD n 𝔞 hfin
  obtain ⟨-, -, h7, h8T, h8U, h8H, h8R, h8G, h9, -⟩ := hops
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n 𝔞 hid
  obtain ⟨c8, hc8⟩ := h8G B D c W0 n 𝔞 hid
  obtain ⟨πU, hπ, hs⟩ := hC
  obtain ⟨πU', hπ', hs'⟩ := hC'
  obtain ⟨c0, hc0⟩ := hs n 𝔞 ha
  obtain ⟨c0', hc0'⟩ := hs' n 𝔞 ha
  obtain ⟨cc, k1, k8, k7, k0, k0'⟩ : ∃ cc, 1 ≤ cc ∧ c8 ≤ cc ∧ c7 ≤ cc ∧ c0 ≤ cc ∧ c0' ≤ cc :=
    ⟨1 + c8 + c7 + c0 + c0', by omega, by omega, by omega, by omega, by omega⟩
  have hop : OpHyp D c W0 n 𝔞 cc := ⟨hid, k1, hc7 cc k7⟩
  let U := LevelSubgroup D n cc
  let ρ := coefficientModuleRep D c W0 n 𝔞 cc
  choose ψT hψT using fun (w : PlaceOutsideLevel D n) (i : Fin D.N) =>
    (h8T B D c W0 n 𝔞 cc hop w.1 w.2).1 (i.val + 1) (by omega) (by omega)
  choose ψI hψI using fun w : PlaceOutsideLevel D n => (h8T B D c W0 n 𝔞 cc hop w.1 w.2).2
  choose ψH hψH using h8H B D c W0 n 𝔞 cc hop
  choose ψU hψU using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => h8U B D c W0 n 𝔞 cc hop w.1 w.2 _ (hπ w)
  choose ψU' hψU' using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => h8U B D c W0 n 𝔞 cc hop w.1 w.2 _ (hπ' w)
  choose su hsu using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} =>
    hUu B D c W0 n 𝔞 cc hop w.1 w.2 _ _ _ _ (hψU w) (hψU' w)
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
  obtain ⟨f', hf', hfω'⟩ := hc0' cc k0' ψT ψI ψH ψU' ψP ψM ψG hψT hψI hψH hψU' hψP hψM fun γ hγ hγ' => hψG γ hγ' hγ
  have q := fun ω => Hq.of_homotopy (hfω ω).some
  have q' := fun ω => Hq.of_homotopy (hfω' ω).some
  let S : (LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ) → Prop := fun e => Lifts f e ∧ Lifts f' e
  have hSsub : ∀ a b, S a → S b → S (a - b) := fun a b ha hb => ⟨ha.1.sub hb.1, ha.2.sub hb.2⟩
  have hSsm : ∀ (r : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) a, S a → S (r • a) := fun r a ha => ⟨ha.1.smul r, ha.2.smul r⟩
  have hS1 : S (𝟙 _) := ⟨Lifts.one f, Lifts.one f'⟩
  have hSU : ∀ w, S (cochainMapOfHom D (ψU w)) := fun w => by
    refine ⟨⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inl w))))⟩, ?_⟩
    have h : Lifts f' (cochainMapOfHom D (ψU' w)) := ⟨_, q' (Sum.inr (Sum.inr (Sum.inr (Sum.inl w))))⟩
    have := h.smul ((su w)⁻¹ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ).val
    rwa [hsu w, smul_smul, Units.inv_mul, one_smul] at this
  have hSP : ∀ w i, i < B.b + 2 → S (cochainMapOfHom D (ψP w i)) := fun w i hi =>
    ⟨⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩))))))⟩,
      ⟨_, q' (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩))))))⟩⟩
  have hSM : ∀ w i, i < B.b + 1 → S (cochainMapOfHom D (ψM w i)) := fun w i hi =>
    ⟨⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩)))))))⟩,
      ⟨_, q' (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩)))))))⟩⟩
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
  let Z : ℕ → (LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ) → Prop := fun i a => ∀ b, Bs b → Commute (hm a i) (hm b i)
  obtain ⟨m₁, hm₁⟩ := C.bnd
  obtain ⟨m₂, hm₂⟩ := C'.bnd
  let m := max m₁ m₂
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
    · exact hZ2 i _ _ _ _ (bP w _ (by omega)) (Or.inl rfl) b (Or.inl hb)
    · exact hZ2 i _ _ _ _ (bM w _ (by omega)) (Or.inr (bP w _ le_rfl)) b (Or.inl hb)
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
    hcomm S hS1 (fun a b ha hb => ⟨ha.1.comp hb.1, ha.2.comp hb.2⟩) hSsub (by
      rintro ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
      · exact hSU w
      · exact hSP w _ (by omega)
      · exact hSsub _ _ (hSsm _ _ (hSP w _ j.2)) (hSsm _ _ hS1)
      · exact hSsub _ _ (hSsm _ _ (hSM w _ j.2)) (hSsm _ _ (hSP w _ (by omega))))
  have r1 : ∀ i, LinearMap.range (homologyMap f i).hom =
      ⨅ u, fittingPart (Sum.elim (fun _ => true) (fun _ => false) u) (hm (op u) i) := fun i => (hf i).2.trans (part3_eq _ _ i)
  have r2 : ∀ i, LinearMap.range (homologyMap f' i).hom =
      ⨅ u, fittingPart (Sum.elim (fun _ => true) (fun _ => false) u) (hm (op u) i) := fun i => by
    refine (hf' i).2.trans (Eq.trans ?_ (part3_eq _ _ i))
    refine part3_smul _ _ _ (fun j => ?_) i
    rcases j with w | w
    · exact ⟨su w, hsu w⟩
    · exact ⟨1, by simp⟩
  have E1 : Eff f e m := eff_of (nice_base C n 𝔞 fun i hi => hm₁ n i (by omega)) (fun i => (hf i).1)
    (fun i hi => (r1 i).symm ▸ (hproj i hi).1) (fun i hi x hx => (hproj i hi).2 x ((r1 i) ▸ hx)) he.1
  have E2 : Eff f' e m := eff_of (nice_base C' n 𝔞 fun i hi => hm₂ n i (by omega)) (fun i => (hf' i).1)
    (fun i hi => (r2 i).symm ▸ (hproj i hi).1) (fun i hi x hx => (hproj i hi).2 x ((r2 i) ▸ hx)) he.2
  refine compare E1 E2 (opB C n 𝔞) (opB C' n 𝔞) (fun ω => match ω with
    | Sum.inl (w, i) => cochainMapOfHom D (ψT w i)
    | Sum.inr (Sum.inl w) => cochainMapOfHom D (ψI w)
    | Sum.inr (Sum.inr (Sum.inl h)) => cochainMapOfHom D (ψH h)
    | Sum.inr (Sum.inr (Sum.inr γ)) => galMapI D c W0 n 𝔞 cc γ.1 γ.2.2 (ψG γ.1 γ.2.2)) ?_ ?_
  · rintro (x | x | x | x)
    exacts [q (Sum.inl x), q (Sum.inr (Sum.inl x)), q (Sum.inr (Sum.inr (Sum.inl x))),
      q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))))]
  · rintro (x | x | x | x)
    exacts [q' (Sum.inl x), q' (Sum.inr (Sum.inl x)), q' (Sum.inr (Sum.inr (Sum.inl x))),
      q' (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))))]

end ArtinGaloisProofs.CochainHomotopyLifting
