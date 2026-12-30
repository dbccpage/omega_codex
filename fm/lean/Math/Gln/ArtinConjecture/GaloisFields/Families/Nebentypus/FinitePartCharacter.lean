import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.FinitePartNearOne
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.ProductLevelIsLevel
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightNebentypus
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.NebentypusWeightPart

variable {B : Base} {D : Datum B}

def PiF (χ : Arith D) (u : FiniteAdelicGL₁₁ D) : Ql B.p := ∏ᶠ (w) (_ : D.LiesAbovePlaceSet₂ D.P w), NebentypusFinitePartAt χ u w

def IsUniformConductorBound (χ : Arith D) (M : ℕ) : Prop := ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ D.P w → ∀ (h : ∃ v : D.P, PlaceLiesAbove w v.1)
  (x : (w.adicCompletionIntegers D.K)ˣ) (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
  Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(M : ℤ)) →
  IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
    ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) → χ.χ h.choose y = 1

theorem exists_isUniformConductorBound (χ : Arith D) : ∃ M : ℕ, IsUniformConductorBound χ M := by
  have hm : ∀ w : RamanujanSelberg.Pl D.K, ∃ m : ℕ, ∀ (h : ∃ v : D.P, PlaceLiesAbove w v.1)
      (x : (w.adicCompletionIntegers D.K)ˣ) (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) → χ.χ h.choose y = 1 := by
    intro w
    by_cases h : ∃ v : D.P, PlaceLiesAbove w v.1
    · obtain ⟨m, hm⟩ := psi_bound χ h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose mf hmf using hm
  obtain ⟨M, hM⟩ := ((finite_In (D := D)).image mf).bddAbove
  refine ⟨M, fun w hw h x y h1 h2 => hmf w h x y (h1.trans ?_) h2⟩
  have := hM ⟨w, hw, rfl⟩
  rw [WithZero.exp_le_exp]; omega

theorem Pw_mul_of_mem_levelSubgroup (χ : Arith D) {M cc : ℕ} (hM : IsUniformConductorBound χ M) (hcc : 1 ≤ cc) (hMc : M ≤ cc) {u u' : FiniteAdelicGL₁₁ D}
    (hu : u ∈ LevelSubgroup D 0 cc) (hu' : u' ∈ LevelSubgroup D 0 cc) {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) :
    NebentypusFinitePartAt χ (u * u') w = NebentypusFinitePartAt χ u w * NebentypusFinitePartAt χ u' w := by
  have h := In_h hw
  obtain ⟨h1, h2⟩ := J_of_levelSubgroup hcc hu hw
  obtain ⟨h3, h4⟩ := J_of_levelSubgroup hcc hu' hw
  obtain ⟨h5, h6⟩ := J_of_levelSubgroup hcc (mul_mem hu hu') hw
  rw [map_mul] at h5 h6
  simp only [NebentypusFinitePartAt, dif_pos h]
  rw [map_mul, Psi_mul χ h hcc h1 h2 h3 h4 h5 h6 M hMc (hM w hw h), mul_zpow]

theorem nebentypusFinitePart_mul (χ : Arith D) {M cc : ℕ} (hM : IsUniformConductorBound χ M) (hcc : 1 ≤ cc) (hMc : M ≤ cc) {u u' : FiniteAdelicGL₁₁ D}
    (hu : u ∈ LevelSubgroup D 0 cc) (hu' : u' ∈ LevelSubgroup D 0 cc) : PiF χ (u * u') = PiF χ u * PiF χ u' := by
  unfold PiF
  refine Eq.trans ?_ (finprod_mem_mul_distrib (f := fun w => NebentypusFinitePartAt χ u w) (g := fun w => NebentypusFinitePartAt χ u' w)
    (s := {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ D.P w}) finite_In)
  exact finprod_mem_congr rfl fun w hw => Pw_mul_of_mem_levelSubgroup χ hM hcc hMc hu hu' hw

theorem Pw_eq_one_of_atW_eq_one (χ : Arith D) (u : FiniteAdelicGL₁₁ D) {w : RamanujanSelberg.Pl D.K} (h1 : atW D w u = 1) : NebentypusFinitePartAt χ u w = 1 := by
  unfold NebentypusFinitePartAt
  split_ifs with h
  · rw [h1, Psi_one, one_zpow]
  · rfl

theorem nebentypusFinitePart_one (χ : Arith D) : PiF χ (1 : FiniteAdelicGL₁₁ D) = 1 :=
  finprod_mem_eq_one_of_forall_eq_one fun _ _ => Pw_eq_one_of_atW_eq_one χ 1 (map_one _)

theorem nebentypusFinitePart_loc (χ : Arith D) (w : RamanujanSelberg.Pl D.K) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    PiF χ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = if D.LiesAbovePlaceSet₂ D.P w then NebentypusFinitePartAt χ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) w else 1 := by
  unfold PiF
  rw [finprod_eq_single _ w fun u hu => ?_]
  · rw [finprod_eq_if]
  · rw [finprod_eq_if]
    split_ifs
    · exact Pw_eq_one_of_atW_eq_one χ _ (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu g)
    · rfl

theorem localFinitePart_loc_eq_pow (χ : Arith D) {w : RamanujanSelberg.Pl D.K} (h : ∃ v : D.P, PlaceLiesAbove w v.1) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    NebentypusFinitePartAt χ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) w = Psi χ h g ^ eW w := by
  rw [NebentypusFinitePartAt, dif_pos h, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]

end ArtinGaloisProofs.LowestWeightNebentypus
