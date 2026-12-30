import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.LocalCharacters
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.AlgebraicClosurePlaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianCharacters.GaloisCharacters
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField DworkFamily.St
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.decComm

variable {F L : Fld} [NumberField F] [NumberField L]

theorem fixF {u : RamanujanSelberg.Pl F} {i : Qb →+* (lf u).Kb} (hi : RegularReciprocity.St.Over u i) {g : (lf u).W} {γ : AbsGaloisRat}
    (hγ : RegularReciprocity.St.IsWeilGroupImage i g γ) : γ ∈ Gal F := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  apply i.injective
  show i (γ x) = i x
  rw [hγ x]
  have e := hi ⟨x, hx⟩
  simp only at e
  rw [e]
  exact g.1.1.commutes _

theorem nO1 (u : RamanujanSelberg.Pl F) (i : Qb →+* (lf u).Kb) (z : 𝓞 L) :
    spectralNorm (lf u).K (lf u).Kb (i ((z : L) : Qb)) ≤ 1 :=
  ArtinGaloisProofs.AlgebraicClosurePlaces.spectralNorm_le_one_of_isIntegral₂ (by
    convert map_isIntegral_int (i.comp (algebraMap L Qb)) (RingOfIntegers.isIntegral_coe z) <;>
      first | rfl | exact Subsingleton.elim _ _)

def PI (u : RamanujanSelberg.Pl F) (i : Qb →+* (lf u).Kb) : Ideal (𝓞 L) where
  carrier := {z | spectralNorm (lf u).K (lf u).Kb (i ((z : L) : Qb)) < 1}
  add_mem' {a b} ha hb := by
    show spectralNorm _ _ (i (((a + b : 𝓞 L) : L) : Qb)) < 1
    rw [show (((a + b : 𝓞 L) : L) : Qb) = ((a : L) : Qb) + ((b : L) : Qb) from rfl, map_add]
    exact (ArtinGaloisProofs.AlgebraicClosurePlaces.spectralNorm_add_le_max₂ _ _).trans_lt (max_lt ha hb)
  zero_mem' := by
    show spectralNorm _ _ (i (((0 : 𝓞 L) : L) : Qb)) < 1
    rw [show (((0 : 𝓞 L) : L) : Qb) = 0 from rfl, map_zero, spectralNorm_zero]
    exact one_pos
  smul_mem' c a ha := by
    show spectralNorm _ _ (i (((c * a : 𝓞 L) : L) : Qb)) < 1
    rw [show (((c * a : 𝓞 L) : L) : Qb) = ((c : L) : Qb) * ((a : L) : Qb) from rfl, map_mul, ArtinGaloisProofs.AlgebraicClosurePlaces.nmul]
    exact (mul_le_of_le_one_left (spectralNorm_nonneg _) (nO1 u i c)).trans_lt ha

theorem mem_primeOfEmbedding {u : RamanujanSelberg.Pl F} {i : Qb →+* (lf u).Kb} {z : 𝓞 L} :
    z ∈ (PI u i : Ideal (𝓞 L)) ↔ spectralNorm (lf u).K (lf u).Kb (i ((z : L) : Qb)) < 1 := Iff.rfl

theorem primeOfEmbedding_isPrime₃ (u : RamanujanSelberg.Pl F) (i : Qb →+* (lf u).Kb) : (PI (L := L) u i).IsPrime where
  ne_top' h := by
    have : (1 : 𝓞 L) ∈ PI (L := L) u i := h ▸ Submodule.mem_top
    rw [mem_primeOfEmbedding, show (((1 : 𝓞 L) : L) : Qb) = 1 from rfl, map_one, spectralNorm_one] at this
    exact lt_irrefl _ this
  mem_or_mem' {a b} h := by
    rw [mem_primeOfEmbedding, show (((a * b : 𝓞 L) : L) : Qb) = ((a : L) : Qb) * ((b : L) : Qb) from rfl, map_mul,
      ArtinGaloisProofs.AlgebraicClosurePlaces.nmul] at h
    by_contra c
    rw [not_or] at c
    rw [le_antisymm (nO1 u i a) (not_lt.1 fun k => c.1 (mem_primeOfEmbedding.2 k)),
      le_antisymm (nO1 u i b) (not_lt.1 fun k => c.2 (mem_primeOfEmbedding.2 k))] at h
    simp at h

theorem primeOfEmbedding_under (h : F ≤ L) {u : RamanujanSelberg.Pl F} {i : Qb →+* (lf u).Kb} (hi : RegularReciprocity.St.Over u i) :
    letI := ArtinGalois.alg h; (PI (L := L) u i).under (𝓞 F) = u.asIdeal := by
  letI := ArtinGalois.alg h
  haveI := primeOfEmbedding_isPrime₃ (L := L) u i
  refine (u.isMaximal.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) fun a ha => ?_).symm
  show spectralNorm _ _ (i (((algebraMap (𝓞 F) (𝓞 L) a : 𝓞 L) : L) : Qb)) < 1
  rw [show (((algebraMap (𝓞 F) (𝓞 L) a : 𝓞 L) : L) : Qb) = (((a : F) : Qb)) from rfl, hi,
    spectralNorm_extends]
  exact (FinitePlace.norm_lt_one_iff_mem F u a).2 ha

end ArtinGaloisProofs.decComm
