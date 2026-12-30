import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.Boundaries
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdempotentComplexCone
open ArtinGalois.Fam

section lev2
variable {R : Type} [CommRing R] {rankAtPoint rkZ : ℕ → ℕ}
  {dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) R} {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) R}
  {F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} {E : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) R}

theorem mem_cycles_iff_mulVec_eq_zero {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} (i : ℕ) (x : Fin (rk i) → R) :
    x ∈ Cy d i ↔ d i *ᵥ x = 0 := by
  simp [Cy, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem cond_I (hF : IsCM dY dZ F) (hE : IsCM dZ dZ E) (hEE : ∀ i, E i * E i = E i)
    (hinj : ∀ i, Function.Injective (cohomologyMapOfChainMap hF i)) (hrng : ∀ i, LinearMap.range (cohomologyMapOfChainMap hF i) = LinearMap.range (cohomologyMapOfChainMap hE i))
    (i : ℕ) (y : Fin (rankAtPoint i) → R) (hy : y ∈ Cy dY i) (h : E i *ᵥ (F i *ᵥ y) ∈ Bd dZ i) : y ∈ Bd dY i := by
  have hq : cohomologyMapOfChainMap hF i (Submodule.Quotient.mk ⟨y, hy⟩) ∈ LinearMap.range (cohomologyMapOfChainMap hE i) := by
    rw [← hrng]; exact ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ := hq
  obtain ⟨⟨z0, hz0⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z'
  rw [cohomologyMap_mk_eq_mk_mulVec, cohomologyMap_mk_eq_mk_mulVec, Submodule.Quotient.eq] at hz'
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub] at hz'
  have h2 := bd_map hE i _ hz'
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hEE] at h2
  have h3 : E i *ᵥ z0 ∈ Bd dZ i := by
    have := (Bd dZ i).add_mem h2 h
    simpa using this
  have h4 : F i *ᵥ y ∈ Bd dZ i := by
    have := (Bd dZ i).sub_mem h3 hz'
    simpa using this
  have h5 : cohomologyMapOfChainMap hF i (Submodule.Quotient.mk ⟨y, hy⟩) = cohomologyMapOfChainMap hF i 0 := by
    rw [cohomologyMap_mk_eq_mk_mulVec, map_zero, Submodule.Quotient.mk_eq_zero]
    simpa using h4
  have h6 := hinj i h5
  rw [Submodule.Quotient.mk_eq_zero] at h6
  simpa using h6

theorem cond_S (hF : IsCM dY dZ F) (hE : IsCM dZ dZ E)
    (hrng : ∀ i, LinearMap.range (cohomologyMapOfChainMap hF i) = LinearMap.range (cohomologyMapOfChainMap hE i))
    (i : ℕ) (z : Fin (rkZ i) → R) (hz : z ∈ Cy dZ i) (hEz : E i *ᵥ z = z) :
    ∃ y, y ∈ Cy dY i ∧ z - E i *ᵥ (F i *ᵥ y) ∈ Bd dZ i := by
  have hq : (Submodule.Quotient.mk ⟨z, hz⟩ : MatrixComplexCohomology dZ i) ∈ LinearMap.range (cohomologyMapOfChainMap hE i) := by
    refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, ?_⟩
    rw [cohomologyMap_mk_eq_mk_mulVec]
    congr 1
    exact Subtype.ext hEz
  rw [← hrng] at hq
  obtain ⟨w, hw⟩ := hq
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [cohomologyMap_mk_eq_mk_mulVec, Submodule.Quotient.eq] at hw
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub] at hw
  have h2 := bd_map hE i _ hw
  rw [Matrix.mulVec_sub, hEz] at h2
  refine ⟨y, hy, ?_⟩
  have := (Bd dZ i).neg_mem h2
  simpa using this

theorem level2 (hdY : ∀ i, dY (i + 1) * dY i = 0) (hdZ : ∀ i, dZ (i + 1) * dZ i = 0) (hF : IsCM dY dZ F)
    (hE : IsCM dZ dZ E) (hEE : ∀ i, E i * E i = E i) (m0 : ℕ) (hb : ∀ i, m0 < i → rankAtPoint i = 0 ∧ rkZ i = 0)
    (hinj : ∀ i, Function.Injective (cohomologyMapOfChainMap hF i)) (hrng : ∀ i, LinearMap.range (cohomologyMapOfChainMap hF i) = LinearMap.range (cohomologyMapOfChainMap hE i)) :
    ∃ Gb : ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkZ i)) R, IsCM dZ dY Gb ∧
      MatrixFamiliesHomotopic dY dY (fun _ => 1) (fun i => Gb i * (E i * F i)) ∧ MatrixFamiliesHomotopic dZ dZ (fun i => (E i * F i) * Gb i) E := by
  have hG : IsCM dY dZ (fun i => E i * F i) := isChainMap_comp hE hF
  have hEG : ∀ i, E i * (E i * F i) = E i * F i := fun i => by rw [← Matrix.mul_assoc, hEE]
  have eG : ∀ i y, (E i * F i) *ᵥ y = E i *ᵥ (F i *ᵥ y) := fun i y => (Matrix.mulVec_mulVec _ _ _).symm
  refine level dY dZ (fun i => E i * F i) E hdY hdZ hG hE hEE hEG m0 hb ?_ ?_ ?_ ?_
  · intro y hy hGy
    have := cond_I hF hE hEE hinj hrng 0 y ((mem_cycles_iff_mulVec_eq_zero 0 y).mpr hy) (by rw [← eG, hGy]; exact (Bd dZ 0).zero_mem)
    exact (mem_bd_zero y).mp this
  · intro n y v hy hGy
    have := cond_I hF hE hEE hinj hrng (n + 1) y ((mem_cycles_iff_mulVec_eq_zero _ y).mpr hy)
      (by rw [← eG, hGy, mem_bd_succ]; exact ⟨v, rfl⟩)
    exact (mem_bd_succ n y).mp this
  · intro z hz hEz
    obtain ⟨y, hy, h⟩ := cond_S hF hE hrng 0 z ((mem_cycles_iff_mulVec_eq_zero 0 z).mpr hz) hEz
    refine ⟨y, (mem_cycles_iff_mulVec_eq_zero 0 y).mp hy, ?_⟩
    rw [eG]
    exact (sub_eq_zero.mp ((mem_bd_zero _).mp h)).symm
  · intro n z hz hEz
    obtain ⟨y, hy, h⟩ := cond_S hF hE hrng (n + 1) z ((mem_cycles_iff_mulVec_eq_zero _ z).mpr hz) hEz
    obtain ⟨v, hv⟩ := (mem_bd_succ n _).mp h
    exact ⟨y, v, (mem_cycles_iff_mulVec_eq_zero _ y).mp hy, by rw [eG, hv]⟩

end lev2
end ArtinGaloisProofs.IdempotentComplexCone
