import Gln.ArtinConjecture.AllFields.EveryField.Companions.TriangularRepresentations.LocalCocycles
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.GeneratorsLemmas
noncomputable section
namespace ArtinAllFields.EF.Companions₂.CentreLocalConditions
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing MC Matrix
variable {Γ ι σ J Λ Λ' k : Type} [Field k] [CommRing Λ] [CommRing Λ'] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

theorem pick (v : J → σ → k) {M : Matrix σ σ k} (ne : M.det ≠ 0) (h : ∀ i, ∃ c : J →₀ k, (c.sum fun j a => a • v j) = M i) :
    ∃ z : σ → J, IsUnit (Matrix.of (v ∘ z)).det := by
  classical
  choose c e using h
  rw [← show Matrix.of _ = M from funext e] at ne
  obtain ⟨z, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (((detRowAlternating (R := k)).toMultilinearMap.map_sum_finset (fun i j => c i j • v j) fun i => (c i).support).symm.trans_ne ne)
  rw [MultilinearMap.map_smul_univ] at n
  exact ⟨z, (right_ne_zero_of_smul n).isUnit⟩

theorem map_sub_one (f : Λ →+* Λ') (M : Matrix ι ι Λ) : (M - 1).map f = M.map f - 1 := by simp [Matrix.map_sub]
theorem det_sub_one (f : Λ →+* Λ') (M : Matrix ι ι Λ) : f (M - 1).det = (M.map f - 1).det := by rw [f.map_det, ← map_sub_one]; rfl

def nf (r : Γ → Matrix ι ι Λ) (g : Γ) (a : Γ × ι) : Form Γ ι Λ :=
  .single a (r g - 1).det - ∑ j, Finsupp.single (g, j) (((r a.1 - 1) * (r g - 1).adjugate) a.2 j)

section
variable (r : Γ → Matrix ι ι Λ) (g : Γ) (a : Γ × ι)

theorem nf_val (z) : (nf r g a).val z = (r g - 1).det * z a.1 a.2 - ((r a.1 - 1) *ᵥ (r g - 1).adjugate *ᵥ z g) a.2 := by
  change Finsupp.linearCombination Λ (fun a : Γ × ι => z a.1 a.2) _ = _
  simp only [nf, map_sub, map_sum, Finsupp.linearCombination_single, mulVec_mulVec]; rfl

theorem nf_map (f : Λ →+* Λ') : (nf r g a).map f = nf (fun g => (r g).map f) g a := by
  change Finsupp.mapRange.addMonoidHom f.toAddMonoidHom _ = _
  simp only [nf, map_sub, map_sum, ← map_sub_one]
  simp only [← f.mapMatrix_apply, ← f.map_adjugate, ← f.map_det, ← map_mul]
  simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]; rfl

theorem nf_cyc (v) : (nf r g a).val (fun g => r g *ᵥ v - v) = 0 := by
  have (g : Γ) : r g *ᵥ v - v = (r g - 1) *ᵥ v := by rw [sub_mulVec, one_mulVec]
  rw [nf_val, this, this, mulVec_mulVec v, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul]; exact sub_self _
end

variable {f : Λ →+* k}

section
variable [Group Γ] [TopologicalSpace Γ] {r : MatRep Γ ι Λ} {g : Γ} (a : f (r g - 1).det ≠ 0)
include a

theorem regular_of {ε : Γ → Λ} (b : f (r g - ε g • 1).det ≠ 0) : Regular f r ε := by
  rw [det_sub_one] at a
  rw [f.map_det, show f.mapMatrix (r g - ε g • 1) = (r g).map f - f (ε g) • 1 by ext; simp [one_apply, apply_ite f]] at b
  constructor <;> simp only [mem_nonunits_iff, isUnit_iff_ne_zero, not_not] <;> intro v h
  · exact congrFun (eq_zero_of_mulVec_eq_zero a (by rw [sub_mulVec, one_mulVec]; exact funext (h g)))
  · exact congrFun (eq_zero_of_vecMul_eq_zero b (by rw [vecMul_sub, vecMul_smul, vecMul_one]; exact funext (h g)))

theorem exists_nf {c : σ → _} (h : IsCond f r c) : ∃ s : σ → _, IsCond f r fun i => nf (r.map f) g (s i) := by
  obtain ⟨z, u⟩ := h.indep
  refine (pick (fun a l => (nf (r.map f) g a).on f r (z l)) ((det_smul ..).trans_ne (mul_ne_zero (pow_ne_zero _ a) u.ne_zero)) fun i =>
    ⟨c i, funext fun l => ?_⟩).imp fun s u => ⟨fun _ => nf_cyc (r.map f) _ _, z, u⟩
  have (z : Γ → ι → k) (d : k) (v) : Det.formValueLinear (c i) (d • z - fun g => (r.map f g - 1) *ᵥ v) = d * (c i).val z := by
    simp only [map_sub, map_smul, sub_mulVec, one_mulVec]; exact sub_eq_self.2 (h.cycle i v)
  simp only [Finsupp.sum, Finset.sum_apply, Form.on, nf_val, det_sub_one]
  exact this (fun g => f ∘ (z l).1 g) _ _
end

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {r : MatRep K.fixingSubgroup ι Λ} {g : K.fixingSubgroup}

variable (f r g) in
structure Off : Prop where
  eps : fixingCyclotomicCharacter g = 1
  det : (r.map f g - 1).det ≠ 0

variable [IsCNL Λ] [IsCNL Λ'] [PComplete p Λ] [PComplete p Λ'] (h : Off f r g)
include h

theorem Off.det' : f (r g - padicIntHom p Λ (fixingCyclotomicCharacter g) • 1).det ≠ 0 := by rw [h.eps, Units.val_one, map_one, one_smul, det_sub_one]; exact h.det
theorem Off.regular : Regular f r fun g => padicIntHom p Λ (fixingCyclotomicCharacter g) := regular_of (g := g) (by rw [det_sub_one]; exact h.det) h.det'

theorem Off.nice (c : r.Cont Λ) : TriangularRepresentations.Nice f r := by
  obtain ⟨m, n, D, u, P, card, H⟩ := CohomologyPosition.CocycleGenerators.exists_presents (PComplete.mem_maximalIdeal p Λ) c (padicIntHom p Λ)
  exact (H g).elim fun _ e => TriangularRepresentations.nice_of c P e h.det' card

variable (σ) in
theorem Off.exists_cond (c : r.Cont Λ) (le : Fintype.card σ ≤ Module.finrank ℚ_[p] K * Fintype.card ι) :
    ∃ s : σ → _, IsCond f r fun i => nf (r.map f) g (s i) := by
  have n := h.nice c; have := n.fin
  obtain ⟨c, k, -⟩ := TriangularRepresentations.exists_cond (f := f) (r := r) σ (P := LinearMap.range (LinearMap.pi fun g => ((r g).map f).mulVecLin - LinearMap.id))
    (by rintro _ ⟨v, rfl⟩; exact n.bd v) (fun v => ⟨v, rfl⟩) (by
      rw [n.rank, add_one_mul, add_comm]; exact add_le_add le ((LinearMap.finrank_range_le _).trans (by simp)))
  exact exists_nf (by rw [det_sub_one]; exact h.det) k

theorem Off.lift (c : r.Cont Λ) (φ : Λ →+* Λ') [IsLocalHom φ] {r'} (er : r' = r.map φ) (c' : r'.Cont Λ') {f' : Λ' →+* k} (e : f'.comp φ = f) {s : σ → _}
    (H : IsCond f' r' fun i => nf (r'.map f') g (s i)) : IsCond f r fun i => nf (r.map f) g (s i) := by
  have eq : r'.map f' = r.map f := by rw [er, ← e]; rfl
  have Z : TriangularRepresentations.Z f' r' = TriangularRepresentations.Z f r := by
    cases (h.nice c).same (Off.nice ⟨h.eps, eq ▸ h.det⟩ c') er e; first | assumption | (symm; assumption)
  have := TriangularRepresentations.onto H
  rw [Z, eq, TriangularRepresentations.Z, Submodule.map_span, ← Set.range_comp] at this
  obtain ⟨z, u⟩ := pick (M := 1) _ (by simp) fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (this.ge trivial)
  exact ⟨fun _ => nf_cyc (r.map f) _ _, z, by rwa [← det_transpose]⟩

end ArtinAllFields.EF.Companions₂.CentreLocalConditions
