import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.TraceConjugation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.NumberFields.DecompositionGroups.Commutativity
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ScalarProducts.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField DworkFamily.St Polynomial
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.decLayer

theorem mem_range_of_pow {K L : Type} [Field K] [Fintype K] [Field L] [Algebra K L] (y : L)
    (hy : y ^ Fintype.card K = y) : ∃ a : K, algebraMap K L a = y := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  let p : L[X] := X ^ Fintype.card K - X
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  let s : Finset L := Finset.univ.image (algebraMap K L)
  have hs : s ⊆ p.roots.toFinset := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
    rw [Multiset.mem_toFinset, mem_roots hp]
    simp [p, ← map_pow, FiniteField.pow_card]
  have hcard : s.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ (algebraMap K L).injective, Finset.card_univ]
  have hle : p.roots.toFinset.card ≤ s.card := by
    rw [hcard]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' p).trans ?_)
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
  have heq := Finset.eq_of_subset_of_card_le hs hle
  have hy' : y ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hp]
    simp [p, hy]
  rw [← heq] at hy'
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hy'
  exact ⟨a, ha⟩

variable {F : Fld} [NumberField F]

theorem nZ1 (u : RamanujanSelberg.Pl F) (i : Qb →+* (lf u).Kb) (z : CharactersWithLocalConditions.Zb) :
    spectralNorm (lf u).K (lf u).Kb (i (z : Qb)) ≤ 1 :=
  ArtinGaloisProofs.AlgebraicClosurePlaces.spectralNorm_le_one_of_isIntegral₂ (by
    convert map_isIntegral_int i (RingOfIntegers.isIntegral_coe z) <;>
      first | rfl | exact Subsingleton.elim _ _)

def AlgebraicClosurePlaceIdeal (u : RamanujanSelberg.Pl F) (i : Qb →+* (lf u).Kb) : Ideal CharactersWithLocalConditions.Zb where
  carrier := {z | spectralNorm (lf u).K (lf u).Kb (i (z : Qb)) < 1}
  add_mem' {a b} ha hb := by
    show spectralNorm _ _ (i ((a + b : CharactersWithLocalConditions.Zb) : Qb)) < 1
    rw [show ((a + b : CharactersWithLocalConditions.Zb) : Qb) = (a : Qb) + (b : Qb) from rfl, map_add]
    exact (ArtinGaloisProofs.AlgebraicClosurePlaces.spectralNorm_add_le_max₂ _ _).trans_lt (max_lt ha hb)
  zero_mem' := by
    show spectralNorm _ _ (i ((0 : CharactersWithLocalConditions.Zb) : Qb)) < 1
    rw [show ((0 : CharactersWithLocalConditions.Zb) : Qb) = 0 from rfl, map_zero, spectralNorm_zero]
    exact one_pos
  smul_mem' c a ha := by
    show spectralNorm _ _ (i ((c * a : CharactersWithLocalConditions.Zb) : Qb)) < 1
    rw [show ((c * a : CharactersWithLocalConditions.Zb) : Qb) = (c : Qb) * (a : Qb) from rfl, map_mul, ArtinGaloisProofs.AlgebraicClosurePlaces.nmul]
    exact (mul_le_of_le_one_left (spectralNorm_nonneg _) (nZ1 u i c)).trans_lt ha

theorem mem_algebraicIntegerPrime {u : RamanujanSelberg.Pl F} {i : Qb →+* (lf u).Kb} {z : CharactersWithLocalConditions.Zb} :
    z ∈ AlgebraicClosurePlaceIdeal u i ↔ spectralNorm (lf u).K (lf u).Kb (i (z : Qb)) < 1 := Iff.rfl

theorem PZ_isPrime (u : RamanujanSelberg.Pl F) (i : Qb →+* (lf u).Kb) : (AlgebraicClosurePlaceIdeal u i).IsPrime where
  ne_top' h := by
    have : (1 : CharactersWithLocalConditions.Zb) ∈ AlgebraicClosurePlaceIdeal u i := h ▸ Submodule.mem_top
    rw [mem_algebraicIntegerPrime, show ((1 : CharactersWithLocalConditions.Zb) : Qb) = 1 from rfl, map_one, spectralNorm_one] at this
    exact lt_irrefl _ this
  mem_or_mem' {a b} h := by
    rw [mem_algebraicIntegerPrime, show ((a * b : CharactersWithLocalConditions.Zb) : Qb) = (a : Qb) * (b : Qb) from rfl, map_mul,
      ArtinGaloisProofs.AlgebraicClosurePlaces.nmul] at h
    by_contra c
    rw [not_or] at c
    rw [le_antisymm (nZ1 u i a) (not_lt.1 fun k => c.1 (mem_algebraicIntegerPrime.2 k)),
      le_antisymm (nZ1 u i b) (not_lt.1 fun k => c.2 (mem_algebraicIntegerPrime.2 k))] at h
    simp at h

theorem PZ_under_eq_asIdeal {u : RamanujanSelberg.Pl F} {i : Qb →+* (lf u).Kb} (hi : RegularReciprocity.St.Over u i) :
    (AlgebraicClosurePlaceIdeal u i).under (𝓞 F) = u.asIdeal := by
  haveI := PZ_isPrime u i
  refine (u.isMaximal.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) fun a ha => ?_).symm
  show spectralNorm _ _ (i ((algebraMap (𝓞 F) CharactersWithLocalConditions.Zb a : CharactersWithLocalConditions.Zb) : Qb)) < 1
  rw [show ((algebraMap (𝓞 F) CharactersWithLocalConditions.Zb a : CharactersWithLocalConditions.Zb) : Qb) = (((a : F) : Qb)) from rfl, hi,
    spectralNorm_extends]
  exact (FinitePlace.norm_lt_one_iff_mem F u a).2 ha

theorem PZ_isMaximal {u : RamanujanSelberg.Pl F} {i : Qb →+* (lf u).Kb} (hi : RegularReciprocity.St.Over u i) : (AlgebraicClosurePlaceIdeal u i).IsMaximal := by
  haveI := PZ_isPrime u i
  refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 F) _ ?_
  have e := PZ_under_eq_asIdeal hi
  rw [Ideal.under] at e
  rw [e]
  exact u.isMaximal

end ArtinGaloisProofs.decLayer
