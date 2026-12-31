import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModule.Irreducible
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open ArtinGaloisProofs.WeylModuleTensorBasis

theorem weylDataExist_holds : ArtinGalois.Fam.WeylDataExist := by
  intro p _ n a ha
  let k : ℕ := ∑ i, (a i).natAbs
  have hka : ∀ i, 0 ≤ a i + k := by
    intro i
    have h1 : (a i).natAbs ≤ k := Finset.single_le_sum (f := fun j => (a j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : -a i ≤ ((a i).natAbs : ℤ) := by omega
    omega
  let c : Fin n → ℕ := fun i => (a i + k).toNat
  let B : ℕ := ∑ i, c i
  have hc : Monotone c := fun i j hij => Int.toNat_le_toNat (by have := ha hij; omega)
  have hB : ∀ i, c i ≤ B := fun i => Finset.single_le_sum (f := c) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hk : ∀ i, (c i : ℤ) - k = a i := by
    intro i
    simp only [c]
    rw [Int.toNat_of_nonneg (hka i)]
    ring
  refine ⟨{
    m := mm c B
    k := k
    S := WW c B (PadicAlgCl p) k
    rat := WW_span_rational_points k
    stab := fun g x hx => tensorPowerDetRep_mem_WW k g x hx
    irr := lowestWeightCyclicSpan_irreducible hc k
    v := vv c B
    vS := lowestWeightVector_mem_cyclicSpan k
    ne := lowestWeightVector_ne_zero
    lw := fun b hb => ?_ }⟩
  rw [tensorPowerDetRep_vv_of_lowerTriangular hc hB k b hb]
  simp_rw [hk]

end ArtinGalois.Fam
