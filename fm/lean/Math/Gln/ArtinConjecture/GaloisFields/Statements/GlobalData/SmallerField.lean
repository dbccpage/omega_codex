import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.QuadraticExtensionCase
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.Statements
import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.SpecializationLeviOperators
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep

set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.DataTransportSubfield

theorem gap_ge {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (Tw : ArtinGalois.FieldTowers.Tower k) (b κ : ℕ) (hb : 1 ≤ b)
    (hκ : 0 < κ) (hl : ∀ τ, Tw.l τ = ArtinGalois.Data.stepWeights b κ) : κ ≤ Tw.Gap := by
  have hne : Nonempty (k →+* ℂ) := ⟨(IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := k)).toRingHom⟩
  obtain ⟨τ⟩ := hne
  have hG : ArtinGalois.FieldTowers.GapGe Tw.l κ := by
    intro τ' a ha c hc hac
    rw [hl τ'] at ha hc
    simp only [ArtinGalois.Data.stepWeights, Multiset.mem_map, Finset.mem_val] at ha hc
    obtain ⟨i, -, rfl⟩ := ha
    obtain ⟨j, -, rfl⟩ := hc
    have hij : i ≠ j := fun h => hac (by rw [h])
    have : (1 : ℤ) ≤ |i - j| := Int.one_le_abs (sub_ne_zero.mpr hij)
    rw [← sub_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg κ)]
    nlinarith [Int.natCast_nonneg κ]
  have hB : BddAbove {g : ℕ | ArtinGalois.FieldTowers.GapGe Tw.l g} := by
    refine ⟨κ, fun g hg => ?_⟩
    have h0 : (0 : ℤ) ∈ Tw.l τ := by
      rw [hl τ]; simp only [ArtinGalois.Data.stepWeights, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc]
      exact ⟨0, ⟨by omega, by omega⟩, by simp⟩
    have h1 : (κ : ℤ) ∈ Tw.l τ := by
      rw [hl τ]; simp only [ArtinGalois.Data.stepWeights, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc]
      exact ⟨1, ⟨by omega, by omega⟩, by simp⟩
    have := hg τ _ h1 _ h0 (by exact_mod_cast hκ.ne')
    simp only [sub_zero] at this
    rw [abs_of_nonneg (Int.natCast_nonneg κ)] at this
    exact_mod_cast this
  exact le_csSup hB hG

theorem e_choice (e0 : ℕ) (Q : ℕ → Prop) (h : ∀ e ≥ e0, Q e) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∃ e : ℕ, x ≤ e ∧ (e : ℝ) ≤ 2 * x ∧ Q e := by
  refine ⟨e0 + 1, fun x hx => ⟨⌈x⌉₊, Nat.le_ceil x, ?_, h _ ?_⟩⟩
  · have h1 : (1 : ℝ) ≤ x := by have : (0 : ℝ) ≤ e0 := Nat.cast_nonneg e0; linarith
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    linarith
  · have : (e0 : ℝ) ≤ x := by linarith
    exact_mod_cast le_trans this (Nat.le_ceil x)
end ArtinGaloisProofs.DataTransportSubfield

set_option autoImplicit false
open NumberField
open ArtinGalois.Data ArtinGalois.BNodes3 ArtinGalois.BNodes10 DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.DataTransportSubfield

def KFacts : Prop := ∀ (d1 : I1) (d2 : I2 d1), IsCMField d2.k ∧ IsGalois ℚ d2.k' ∧
  ∀ a b : d2.k' ≃ₐ[ℚ] d2.k', a * b = b * a

def WeakBaseChangeSatakeOfRep : Prop := ArtinGalois.TopN.SatRec → ArtinGalois.TopN.LocExists → RegularReciprocity.St.LocalComponentsWellDefined →
  ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (K : Fld) [NumberField K]
    (hk : d2.k ≤ K) (S : RamanujanSelberg.RealIsobaricSum K),
    (∀ (P : Ideal DworkFamily.St.Zb) (v : RamanujanSelberg.Pl K), P.IsMaximal → (p : DworkFamily.St.Zb) ∉ P → v.asIdeal = P.under (𝓞 K) →
      (∀ l : ℕ, l.Prime → (l : DworkFamily.St.Zb) ∈ P → UnrIn (d1.L ⊔ d2.k') l ∧
        ∀ w : RamanujanSelberg.Pl d2.k, (l : 𝓞 d2.k) ∈ w.asIdeal → ArtinGalois.Aut.Unr w d4.f.φ) →
      ArtinGalois.Aut.Matches d3.ι S d4.r P v) →
    letI := d4.cm
    ∀ (Tw : ArtinGalois.FieldTowers.Tower2 d2.k) (e : ℕ) (t : Tw.Dat), Tw.Member e t d4.f → ArtinGalois.FieldTowers.WeakBCDat hk t

theorem unrIn_mono {F F' : Fld} (h : F' ≤ F) {l : ℕ} (hl : UnrIn F l) : UnrIn F' l :=
  fun P hP hlP g hg σ x hx => hl P hP hlP g hg σ x (h hx)

def tr2 {d1 d1' : I1} (h : d1'.L ≤ d1.L) (d2 : I2 d1) : I2 d1' :=
  { d2 with unr := fun l hl => unrIn_mono h (d2.unr l hl) }

def tr3 {p : ℕ} [Fact p.Prime] {d1 d1' : I1} (h : d1'.L ≤ d1.L) {d2 : I2 d1} (d3 : I3 p d1 d2) :
    I3 p d1' (tr2 h d2) :=
  { d3 with
    unr := unrIn_mono (sup_le_sup_right h _) d3.unr
    cop := by
      have := d1.fdL
      exact Nat.Coprime.coprime_dvd_right (IntermediateField.finrank_dvd_of_le_right h) d3.cop }

def tr4 {p : ℕ} [Fact p.Prime] {d1 d1' : I1} (h : d1'.L ≤ d1.L) {d2 : I2 d1} {d3 : I3 p d1 d2} (d4 : I4 d3) :
    I4 (tr3 h d3) := ⟨d4.κ, d4.pos, d4.dvd, d4.cm, d4.f, d4.r, d4.linked⟩

end ArtinGaloisProofs.DataTransportSubfield

set_option autoImplicit false
open NumberField Polynomial
open ArtinGalois.Data DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.DataTransportSubfield

theorem cube_sub : {z : Qb | z ^ 3 = 2} ⊆ ((X ^ 3 - C (2 : ℚ)).rootSet Qb : Set Qb) := by
  intro z hz
  rw [Polynomial.mem_rootSet]
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  · simp [hz.out]

theorem finiteDimensional_cubeRootTwoSplittingField : FiniteDimensional ℚ cubeRootTwoSplittingField := by
  have hfin : Set.Finite {z : Qb | z ^ 3 = 2} := (Polynomial.rootSet_finite _ _).subset cube_sub
  have : Finite {z : Qb | z ^ 3 = 2} := hfin.to_subtype
  unfold cubeRootTwoSplittingField
  refine IntermediateField.finiteDimensional_adjoin (fun z hz => ?_)
  refine ⟨X ^ 3 - C 2, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
  · simp [hz.out]

theorem map_stable {A : Fld} (h : ∀ g : AbsGaloisRat, A.map (g : Qb →ₐ[ℚ] Qb) ≤ A) : ∀ g : AbsGaloisRat, ∀ x ∈ A, g x ∈ A :=
  fun g x hx => h g ⟨x, hx, rfl⟩

theorem stable_map {A : Fld} (h : ∀ g : AbsGaloisRat, ∀ x ∈ A, g x ∈ A) (g : AbsGaloisRat) : A.map (g : Qb →ₐ[ℚ] Qb) ≤ A := by
  rintro _ ⟨x, hx, rfl⟩; exact h g x hx

theorem sup_stable (A B : Fld) (hA : ∀ g : AbsGaloisRat, ∀ x ∈ A, g x ∈ A) (hB : ∀ g : AbsGaloisRat, ∀ x ∈ B, g x ∈ B) :
    ∀ g : AbsGaloisRat, ∀ x ∈ A ⊔ B, g x ∈ A ⊔ B := by
  refine map_stable (fun g => ?_)
  rw [IntermediateField.map_sup]
  exact sup_le_sup (stable_map hA g) (stable_map hB g)

theorem inf_stable (A B : Fld) (hA : ∀ g : AbsGaloisRat, ∀ x ∈ A, g x ∈ A) (hB : ∀ g : AbsGaloisRat, ∀ x ∈ B, g x ∈ B) :
    ∀ g : AbsGaloisRat, ∀ x ∈ A ⊓ B, g x ∈ A ⊓ B :=
  fun g x hx => ⟨hA g x hx.1, hB g x hx.2⟩

theorem cubeRootTwoSplittingField_stable : ∀ g : AbsGaloisRat, ∀ x ∈ cubeRootTwoSplittingField, g x ∈ cubeRootTwoSplittingField := by
  refine map_stable (fun g => ?_)
  unfold cubeRootTwoSplittingField
  rw [IntermediateField.adjoin_map]
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  refine IntermediateField.subset_adjoin _ _ ?_
  show (g z) ^ 3 = 2
  have : g (z ^ 3) = g 2 := by rw [hz.out]
  rw [map_pow] at this
  exact this.trans (map_ofNat g 2)

theorem stable_of_finiteGalois (L0 : Fld) (hL0 : FinGal L0) : ∀ g : AbsGaloisRat, ∀ x ∈ L0, g x ∈ L0 := by
  have h2 := hL0.2
  exact map_stable (fun g => IntermediateField.normal_iff_forall_map_le.1 h2.to_normal _)

theorem fd_of_le {K0 L0 : Fld} (hL : FiniteDimensional ℚ L0) (hK : K0 ≤ L0) : FiniteDimensional ℚ K0 :=
  FiniteDimensional.of_injective (IntermediateField.inclusion hK).toLinearMap
    (IntermediateField.inclusion hK).injective

theorem nf_sup (K0 L0 : Fld) (hL0 : FinGal L0) (hK : K0 ≤ L0) (F : Fld) [FiniteDimensional ℚ F] :
    NumberField ↥(K0 ⊔ F) := by
  have := hL0.1
  have := fd_of_le hL0.1 hK
  exact { to_charZero := inferInstance, to_finiteDimensional := inferInstance }

end ArtinGaloisProofs.DataTransportSubfield

set_option autoImplicit false
open NumberField
open ArtinGalois.Data ArtinGalois.BNodes3 ArtinGalois.BNodes10 DworkFamily.St
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.DataTransportSubfield

def LayersL : Prop := ∀ (d1 : I1) (d2 : I2 d1) (L0 : Fld) (l3 : ℕ), FinGal L0 →
  d1.L = L0 ⊔ cubeRootTwoSplittingField ⊔ sqrtF (l3 : ℚ) → d2.Claims →
  ∀ M : Fld, ArtinGalois.FieldTowers.ALayer d2.k' (L0 ⊔ d2.k') M → ∃ K0' : Fld, K0' ⊔ d2.k' = M ∧ ArtinGalois.BEnd.Sol K0' d1.L

end ArtinGaloisProofs.DataTransportSubfield

namespace ArtinGalois.BNodes32
def MainExistenceOfLayers : Prop := ArtinGaloisProofs.DataTransportSubfield.WeakBaseChangeSatakeOfRep → ArtinGaloisProofs.DataTransportSubfield.KFacts → ArtinGaloisProofs.DataTransportSubfield.LayersL → ArtinGalois.BNodes31.MainExistenceQuadraticExtension
def WeakBaseChangeSatake : Prop := ArtinGaloisProofs.DataTransportSubfield.WeakBaseChangeSatakeOfRep
def KFacts : Prop := ArtinGaloisProofs.DataTransportSubfield.KFacts
def LayersL : Prop := ArtinGaloisProofs.DataTransportSubfield.LayersL
end ArtinGalois.BNodes32
