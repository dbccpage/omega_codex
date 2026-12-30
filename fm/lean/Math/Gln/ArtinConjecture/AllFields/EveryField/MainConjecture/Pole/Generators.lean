import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.GeneratorsLemmas
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC.CohomologyPosition
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ A : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsCNL Λ]
  [CommRing A] [IsCNL A] {t : Bool} {j : Unr p →+* Λ} {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ} {T : Λ}

variable (f r) in
structure Gens where
  N : ℕ
  Δ : Λ
  y : Fin N → contCocycles Λ r.lin ∅
  L : Fin N → Form K.fixingSubgroup ι Λ
  unit : IsUnit (f Δ)
  eq : ∀ (R : Type) [NormedCommRing R] [IsUltrametricDist R] (e : Λ →+* R), IsPoint e → ∀ z ∈ Blk.cocycles fun g => (r g).map e,
    ∀ g i, e Δ * z g i = ∑ l, ((L l).map e).val z * e ((y l).1 g i)

theorem nonempty_gens (hp : p ≠ 2) (h : AtEdge f r) : Nonempty (Gens f r) := by
  obtain ⟨φ⟩ := padicHom_nonempty (CocycleGenerators.p_mem h)
  obtain ⟨g, un⟩ := CocycleGenerators.exists_det h
  obtain ⟨m, n, D, u, P, -, k⟩ := CocycleGenerators.exists_presents (CocycleGenerators.p_mem h) h.cont φ
  obtain ⟨X, k⟩ := k g
  obtain ⟨y, L, H⟩ := CocycleGenerators.exists_gens P k
  refine ⟨n, _, y, L, un φ (fixingCyclotomicCharacter g), fun R _ _ e pt z hz g i => ?_⟩
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra Λ R, algebraMap Λ R = e := ⟨e.toAlgebra, rfl⟩
  refine CocycleGenerators.eq_of_quot pt hz fun N c => ?_
  rw [← Algebra.smul_def, map_smul, H _ _ c, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, Form.val, Form.map, Finsupp.sum_mapRange_index (by simp)]
  simp only [← Algebra.smul_def, map_smul, map_finsuppSum]

end ArtinAllFields.EF.MC.CohomologyPosition
