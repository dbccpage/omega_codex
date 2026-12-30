import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.OpenLevel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelGluing
open ArtinGalois.Fam
section bridge
variable {R : Type} [CommRing R] {rk : ℕ → ℕ} (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)
  (dd : ∀ i, d (i + 1) * d i = 0)

theorem ker_g_eq_cycles (i : ℕ) : LinearMap.ker ((toCC rk d dd).sc i).g.hom = Cy d i := by
  show LinearMap.ker ((toCC rk d dd).d i ((ComplexShape.up ℕ).next i)).hom = _
  rw [CochainComplex.next]
  simp [toCC, CochainComplex.of_d]
  rfl

theorem mem_range_f_iff_mem_boundaries (i : ℕ) (x : Fin (rk i) → R) :
    (∃ y, ((toCC rk d dd).sc i).f.hom y = x) ↔ x ∈ Bd d i := by
  show (∃ y, ((toCC rk d dd).d ((ComplexShape.up ℕ).prev i) i).hom y = x) ↔ _
  cases i with
  | zero =>
    rw [CochainComplex.prev_nat_zero, (toCC rk d dd).shape 0 0 (by simp)]
    simp only [Bd, Submodule.mem_bot, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  | succ j =>
    rw [CochainComplex.prev_nat_succ]
    simp [toCC, CochainComplex.of_d, Bd]
    exact Iff.rfl

variable {d dd}
def matrixCohomologyEquivLeftHomology (i : ℕ) : MatrixComplexCohomology d i ≃ₗ[R] ((toCC rk d dd).sc i).moduleCatLeftHomologyData.H :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (ker_g_eq_cycles d dd i).symm) (by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨v, hv⟩, hvP, he⟩
      have hvx : v = x := congrArg Subtype.val he
      have hB : (x : Fin (rk i) → R) ∈ Bd d i := hvx ▸ hvP
      obtain ⟨y, hy⟩ := (mem_range_f_iff_mem_boundaries d dd i x).2 hB
      exact ⟨y, Subtype.ext hy⟩
    · rintro ⟨y, hy⟩
      have hB : (x : Fin (rk i) → R) ∈ Bd d i := (mem_range_f_iff_mem_boundaries d dd i x).1 ⟨y, congrArg Subtype.val hy⟩
      exact ⟨⟨x, (ker_g_eq_cycles d dd i) ▸ hx⟩, hB, rfl⟩)

def hmE (i : ℕ) : MatrixComplexCohomology d i ≃ₗ[R] (toCC rk d dd).homology i :=
  (matrixCohomologyEquivLeftHomology i).trans ((toCC rk d dd).sc i).moduleCatHomologyIso.symm.toLinearEquiv

theorem hmE_mk (i : ℕ) (x : Fin (rk i) → R) (hx : x ∈ Cy d i) (hx' : x ∈ LinearMap.ker ((toCC rk d dd).sc i).g.hom) :
    hmE (dd := dd) i (Submodule.Quotient.mk ⟨x, hx⟩) =
      (((toCC rk d dd).sc i).homologyπ).hom ((((toCC rk d dd).sc i).moduleCatCyclesIso.inv).hom ⟨x, hx'⟩) := by
  have h := congrArg (fun φ => φ.hom (⟨x, hx'⟩ : LinearMap.ker ((toCC rk d dd).sc i).g.hom))
    (((toCC rk d dd).sc i).moduleCatCyclesIso_inv_π)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at h
  exact Eq.trans rfl h.symm

theorem iCyc (i : ℕ) (x : Fin (rk i) → R) (hx' : x ∈ LinearMap.ker ((toCC rk d dd).sc i).g.hom) :
    (((toCC rk d dd).sc i).iCycles).hom ((((toCC rk d dd).sc i).moduleCatCyclesIso.inv).hom ⟨x, hx'⟩) = x := by
  have h := congrArg (fun φ => φ.hom (⟨x, hx'⟩ : LinearMap.ker ((toCC rk d dd).sc i).g.hom))
    (((toCC rk d dd).sc i).moduleCatCyclesIso_inv_iCycles)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at h
  exact h.trans rfl

theorem mem_ker_g_of_mem_cycles (i : ℕ) (x : Fin (rk i) → R) (hx : x ∈ Cy d i) : x ∈ LinearMap.ker ((toCC rk d dd).sc i).g.hom := by
  rw [ker_g_eq_cycles]; exact hx

theorem hmE_nat {rk' : ℕ → ℕ} {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R} {dd' : ∀ i, d' (i + 1) * d' i = 0}
    (h : toCC rk d dd ⟶ toCC rk' d' dd') (F : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) R) (hF : IsCM d d' F)
    (hFe : ∀ i (x : Fin (rk i) → R), (h.f i).hom x = F i *ᵥ x) (i : ℕ) (z : MatrixComplexCohomology d i) :
    (HomologicalComplex.homologyMap h i).hom (hmE (dd := dd) i z) = hmE (dd := dd') i (cohomologyMapOfChainMap hF i z) := by
  induction z using Submodule.Quotient.induction_on with
  | H y =>
  obtain ⟨x, hx⟩ := y
  have hFx : F i *ᵥ x ∈ Cy d' i := mulVec_mem_matrixComplexCycles hF i x hx
  have e1 : cohomologyMapOfChainMap hF i (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨F i *ᵥ x, hFx⟩ := rfl
  rw [e1, hmE_mk i x hx (mem_ker_g_of_mem_cycles i x hx), hmE_mk i _ hFx (mem_ker_g_of_mem_cycles (dd := dd') i _ hFx)]
  have n1 := congrArg (fun φ => φ.hom ((((toCC rk d dd).sc i).moduleCatCyclesIso.inv).hom ⟨x, mem_ker_g_of_mem_cycles i x hx⟩))
    (HomologicalComplex.homologyπ_naturality h i)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at n1
  have hc : (HomologicalComplex.cyclesMap h i).hom
      ((((toCC rk d dd).sc i).moduleCatCyclesIso.inv).hom ⟨x, mem_ker_g_of_mem_cycles i x hx⟩) =
      (((toCC rk' d' dd').sc i).moduleCatCyclesIso.inv).hom ⟨F i *ᵥ x, mem_ker_g_of_mem_cycles (dd := dd') i _ hFx⟩ := by
    apply (ModuleCat.mono_iff_injective ((toCC rk' d' dd').iCycles i)).1 inferInstance
    have n2 := congrArg (fun φ => φ.hom ((((toCC rk d dd).sc i).moduleCatCyclesIso.inv).hom ⟨x, mem_ker_g_of_mem_cycles i x hx⟩))
      (HomologicalComplex.cyclesMap_i h i)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at n2
    refine n2.trans ?_
    have i1 := iCyc (dd := dd) i x (mem_ker_g_of_mem_cycles i x hx)
    have i2 := iCyc (dd := dd') i (F i *ᵥ x) (mem_ker_g_of_mem_cycles (dd := dd') i _ hFx)
    refine Eq.trans ?_ i2.symm
    refine Eq.trans ?_ (hFe i x)
    exact congrArg (h.f i).hom i1
  refine Eq.trans n1 ?_
  show ((toCC rk' d' dd').homologyπ i).hom ((HomologicalComplex.cyclesMap h i).hom _) = _
  rw [hc]
  rfl
end bridge
end ArtinGaloisProofs.FiniteModelGluing
