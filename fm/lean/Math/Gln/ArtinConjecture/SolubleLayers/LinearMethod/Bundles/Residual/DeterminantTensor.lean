import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.AlternatingShuffle
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Basic
namespace ArtinSoluble.L.LagrangianBundles.Tr.ResidualPrimitiveTensor
open Charts Matrix Module Function AlternatingShuffle
variable {ι ρ K O : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Field K] [CommRing O] [IsLocalRing O]

theorem vec_space {M : Matrix (ι ⊕ ι) (ι ⊕ ρ) K} {N : Matrix ρ (ι ⊕ ρ) K} (i : Injective M.mulVecLin) (s : Surjective N.mulVecLin) :
    IsVec (AlternatingShuffle.vec M N) ∧ space (AlternatingShuffle.vec M N) = (LinearMap.ker N.mulVecLin).map M.mulVecLin := by
  have r : Fintype.card ι = finrank K ((LinearMap.ker N.mulVecLin).map M.mulVecLin) := by
    have := N.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 s, finrank_top, finrank_pi, finrank_pi, Fintype.card_sum] at this
    rw [← (Submodule.equivMapOfInjective _ i _).finrank_eq]; omega
  obtain ⟨a, h⟩ := exists_coords _ r
  have v : IsVec (AlternatingShuffle.vec M N) := ⟨(vec_spec M N).1, fun z => by
    obtain ⟨x, n, e⟩ := exists_mulVec_eq_zero_iff.2 (congrFun z a)
    exact n (i ((h _ ⟨x, funext fun j => congrFun e (.inr j), rfl⟩ (funext fun j => congrFun e (.inl j))).trans (LinearMap.map_zero _).symm))⟩
  exact ⟨v, Submodule.eq_of_le_of_finrank_eq (vec_spec M N).2 (v.finrank_space.trans r)⟩

theorem tensor_ne {M : Matrix (ι ⊕ ι) (ι ⊕ ρ) K} {N : Matrix (ρ ⊕ ρ) (ι ⊕ ρ) K} (i : Injective M.mulVecLin) (s : Surjective N.mulVec) :
    ∃ X a, Fits (Fintype.card ρ) X ∧ tensor (pair M N) X a ≠ 0 := by
  have h (t : Bool) := vec_space (N := N.submatrix (cond t .inl .inr) id) i fun y => (s (Sum.elim y y)).imp fun x e => funext fun j => by
    cases t; exacts [congrFun e (.inr j), congrFun e (.inl j)]
  refine exists_tensor_ne_zero (w := pair M N) (fun t => (h t).1) ?_
  have : flag (pair M N) true = LinearMap.range M.mulVecLin := by
    rw [flag, pair, pair, (h _).2, (h _).2, ← Submodule.map_sup, ← Submodule.map_top]
    refine congrArg _ (top_unique fun x _ => ?_)
    obtain ⟨y, e⟩ := s (Sum.elim 0 ((N *ᵥ x) ∘ .inr))
    exact Submodule.mem_sup.2 ⟨y, funext fun j => congrFun e (.inl j), x - y, LinearMap.sub_mem_ker_iff.2 (funext fun j => (congrFun e (.inr j)).symm), by simp⟩
  rw [this, LinearMap.finrank_range_of_inj i]; simp

theorem tensor_unit {M : Matrix (ι ⊕ ι) (ι ⊕ ρ) O} {N : Matrix (ρ ⊕ ρ) (ι ⊕ ρ) O} (i : ∃ D : Matrix (ι ⊕ ρ) (ι ⊕ ι) O, D * M = 1)
    (s : ∃ E : Matrix (ι ⊕ ρ) (ρ ⊕ ρ) O, N * E = 1) (f : O →+* K) :
    ∃ (X : _) (Ω : _ → O), Fits (Fintype.card ρ) X ∧ (∃ a, IsUnit (Ω a)) ∧ tensor (pair (M.map f) (N.map f)) X = f ∘ Ω := by
  let w : Pair ι O := fun t a => (fromRows (M.submatrix a id) (N.submatrix (cond t .inl .inr) id)).det
  have e {K : Type} [Field K] (f : O →+* K) (X) : tensor (pair (M.map f) (N.map f)) X = f ∘ tensor w X := by
    rw [← tensor_map]; congr 1; ext t a
    exact ((f.map_det _).trans (congrArg det (fromRows_map ..))).symm
  obtain ⟨D, i⟩ := i; obtain ⟨E, s⟩ := s
  obtain ⟨X, a, x, n⟩ := tensor_ne (M := M.map (IsLocalRing.residue O)) (N := N.map (IsLocalRing.residue O))
    (LeftInverse.injective (g := (D.map (IsLocalRing.residue O)).mulVec) fun x => by simp [← Matrix.map_mul, i])
    fun x => ⟨E.map (IsLocalRing.residue O) *ᵥ x, by simp [← Matrix.map_mul, s]⟩
  rw [e] at n
  exact ⟨X, _, x, ⟨a, (IsLocalRing.residue_ne_zero_iff_isUnit _).1 n⟩, e f X⟩

end ArtinSoluble.L.LagrangianBundles.Tr.ResidualPrimitiveTensor
