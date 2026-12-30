import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.LimitOverOpenIdeals
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.KrullIntersection
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CommutingOperators.AuxiliaryPlace
import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.UniquenessAndRelations
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open ArtinGaloisProofs.CochainHomotopyLifting
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MinimalComplexReduction
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ}

theorem local_quot (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (ha : IsOpenLevelIdeal n 𝔞) [Nontrivial (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)] :
    IsLocalRing (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := by
  have : IsLocalRing c.O := (ArtinGaloisProofs.KrullIntersection.isLocalRing_coefficients_and_prime_mem_nonunits c).1
  obtain ⟨-, j, hj⟩ := ha
  have key : ∀ x : LevelWeightDiamondAlgebra D c n, IsUnit (levelAlgebraAugmentation D c n x) → IsUnit (Ideal.Quotient.mk 𝔞 x) := fun x hx => by
    obtain ⟨u, hu⟩ := hx
    have h1 : x * algebraMap c.O (LevelWeightDiamondAlgebra D c n) (u⁻¹ : (c.O)ˣ).val - 1 ∈ RingHom.ker (levelAlgebraAugmentation D c n) := by
      rw [RingHom.mem_ker, map_sub, map_mul, resS_algebraMap₂, ← hu, Units.mul_inv, map_one, sub_self]
    have h2 : IsNilpotent (Ideal.Quotient.mk 𝔞 (x * algebraMap c.O (LevelWeightDiamondAlgebra D c n) (u⁻¹ : (c.O)ˣ).val - 1)) :=
      ⟨j, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hj (Ideal.pow_mem_pow h1 j))⟩
    have h3 := h2.isUnit_one_add
    rw [map_sub, map_one, add_sub_cancel, map_mul] at h3
    exact isUnit_of_mul_isUnit_left h3
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun y => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (levelAlgebraAugmentation D c n x) with h | h
  · exact Or.inl (key x h)
  · refine Or.inr ?_
    rw [← map_one (Ideal.Quotient.mk 𝔞), ← map_sub]
    exact key _ (by rwa [map_sub, map_one])

variable {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)}

def opU (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} →
      (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
    (ψP : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ →
      (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))) :
    {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} →
      (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
  | Sum.inl w => cochainMapOfHom D (ψU w)
  | Sum.inr w => cochainMapOfHom D (ψP w (B.b + 1))

def opN (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ →
      (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))) :
    ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)) →
      (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
  | Sum.inl (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
        (((i.val * (i.val - 1) / 2 : ℕ) : ℤ) - ((i.val * B.b : ℕ) : ℤ))) • cochainMapOfHom D (ψP w i.val) -
      (((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * (Nat.choose (B.b + 1) i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) •
        𝟙 (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
  | Sum.inr (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
        ((i.val * (i.val + 1) / 2 : ℕ) : ℤ)) • cochainMapOfHom D (ψM w i.val) -
      ((Nat.choose B.b i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • cochainMapOfHom D (ψP w (B.b + 1)))

theorem op_comm (hops : OpsIn2) (hop : OpHyp D c W0 n 𝔞 cc)
    {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} {ψU ψP ψM}
    (hψU : ∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (ψU w))
    (hψP : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), i ≤ B.b + 1 →
      IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψP w i))
    (hψM : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), i ≤ B.b →
      IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψM w i)) (i : ℕ) :
    ∀ u v, Commute (hm (Sum.elim (opU ψU ψP) (opN ψP ψM) u) i) (hm (Sum.elim (opU ψU ψP) (opN ψP ψM) v) i) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hops
  let U := LevelSubgroup D n cc
  let ρ := coefficientModuleRep D c W0 n 𝔞 cc
  have o9 : ∀ (w w' : RamanujanSelberg.Pl D.K) ψ ψ', IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w' ψ' → w' ≠ w →
      Commute (hm (cochainMapOfHom D ψ) i) (hm (cochainMapOfHom D ψ') i) := by
    intro w w' ψ ψ' hw hw' hne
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
  have hBB : ∀ a b, Bs a → Bs b → Commute (hm a i) (hm b i) := by
    rintro a b (⟨w, rfl⟩ | ⟨w, ψ, rfl, hw⟩) (⟨w', rfl⟩ | ⟨w', ψ', rfl, hw'⟩)
    · by_cases h : w' = w
      · subst h; exact Commute.refl _
      · exact o9 _ _ _ _ (atU w) (atU w') fun e => h (Subtype.ext e)
    · by_cases h : w'.1 = w.1
      · exact absurd (h ▸ w.2) (fun hP => not_mem_both_place_sets D n w'.1 hP w'.2)
      · exact o9 _ _ _ _ (atU w) (atR w' ψ' hw') h
    · by_cases h : w'.1 = w.1
      · exact absurd (h ▸ w'.2) (fun hP => not_mem_both_place_sets D n w.1 hP w.2)
      · exact o9 _ _ _ _ (atR w ψ hw) (atU w') h
    · by_cases h : w' = w
      · subst h
        have := congrArg ModuleCat.Hom.hom (rnComm_holds B D c W0 n 𝔞 cc hop w'.1 w'.2 ψ ψ' hw hw' i)
        change hm (cochainMapOfHom D ψ ≫ cochainMapOfHom D ψ') i = hm (cochainMapOfHom D ψ' ≫ cochainMapOfHom D ψ) i at this
        rw [cohomologyEnd_comp₂, cohomologyEnd_comp₂] at this
        exact this.symm
      · exact o9 _ _ _ _ (atR w ψ hw) (atR w' ψ' hw') fun e => h (Subtype.ext e)
  have bU : ∀ w, Bs (cochainMapOfHom D (ψU w)) := fun w => Or.inl ⟨w, rfl⟩
  have bP : ∀ w i, i ≤ B.b + 1 → Bs (cochainMapOfHom D (ψP w i)) := fun w i hi => Or.inr ⟨w, _, rfl, Or.inl ⟨i, hi, hψP w i hi⟩⟩
  have bM : ∀ w i, i ≤ B.b → Bs (cochainMapOfHom D (ψM w i)) := fun w i hi => Or.inr ⟨w, _, rfl, Or.inr ⟨i, hi, hψM w i hi⟩⟩
  have hbase : ∀ u b, Bs b → Commute (hm (Sum.elim (opU ψU ψP) (opN ψP ψM) u) i) (hm b i) := by
    rintro ((w | w) | (⟨w, j⟩ | ⟨w, j⟩)) b hb <;> simp only [Sum.elim_inl, Sum.elim_inr, opU, opN]
    · exact hBB _ _ (bU w) hb
    · exact hBB _ _ (bP w _ le_rfl) hb
    · rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂, cohomologyEnd_id]
      exact ((hBB _ _ (bP w _ (by omega)) hb).smul_left _).sub_left ((Commute.one_left _).smul_left _)
    · rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂]
      exact ((hBB _ _ (bM w _ (by omega)) hb).smul_left _).sub_left ((hBB _ _ (bP w _ le_rfl) hb).smul_left _)
  rintro u ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
  · exact hbase u _ (bU w)
  · exact hbase u _ (bP w _ le_rfl)
  · change Commute _ (hm (opN ψP ψM (Sum.inl (w, j))) i)
    simp only [opN]
    rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂, cohomologyEnd_id]
    exact ((hbase u _ (bP w _ (by omega))).smul_right _).sub_right ((Commute.one_right _).smul_right _)
  · change Commute _ (hm (opN ψP ψM (Sum.inr (w, j))) i)
    simp only [opN]
    rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂]
    exact ((hbase u _ (bM w _ (by omega))).smul_right _).sub_right ((hbase u _ (bP w _ le_rfl)).smul_right _)

end ArtinGaloisProofs.MinimalComplexReduction
