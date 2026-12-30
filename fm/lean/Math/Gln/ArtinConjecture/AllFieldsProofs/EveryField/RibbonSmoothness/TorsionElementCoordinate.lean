import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.ConditionIdeals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.SmoothnessBaseChangeDescent
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA

section
variable {R : Type} [CommRing R]

theorem det_sub_one_mem {ι : Type} [LinearOrder ι] [Fintype ι] [DecidableEq ι] (Q : Ideal R) (M : Matrix ι ι R) (up : Bool)
    (off : ∀ i k, (if up then k < i else i < k) → M i k ∈ Q) (diag : ∀ i, M i i - 1 ∈ Q) : M.det - 1 ∈ Q := by
  let φ := Ideal.Quotient.mk Q
  have d1 (i) : φ (M i i) = 1 := by
    rw [← sub_eq_zero, ← map_one φ, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.2 (diag i)
  have e : φ M.det = 1 := by
    rw [RingHom.map_det]
    cases up with
    | true =>
      rw [Matrix.det_of_isUpperTriangular (M := φ.mapMatrix M) fun i k h => ?_]
      · simp [d1]
      · simpa using Ideal.Quotient.eq_zero_iff_mem.2 (off i k (by simpa using h))
    | false =>
      rw [Matrix.det_of_isLowerTriangular (M := φ.mapMatrix M) fun i k h => ?_]
      · simp [d1]
      · simpa using Ideal.Quotient.eq_zero_iff_mem.2 (off i k (by simpa using h))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, e, map_one, sub_self]

theorem wt_self {n : ℕ} (t : Fin n → R) (i : Fin (n + 1)) : ArtinAllFields.Gal.wt t i i = 1 :=
  Finset.prod_eq_one fun _ _ => if_neg fun h => (lt_irrefl _ (h.1.trans_lt h.2))

theorem minor_sub_one_mem {n : ℕ} (Q : Ideal R) (t : Fin n → R) (y : ArtinAllFields.Gal.Mat n R) (up : Bool)
    (hout : ∀ i k, ArtinAllFields.Gal.Out up i k → y i k ∈ Q) (hdiag : ∀ i, y i i - 1 ∈ Q) (j : Fin n) :
    ArtinAllFields.Gal.minor t j y - 1 ∈ Q := by
  refine det_sub_one_mem Q _ up (fun i k h => ?_) fun i => ?_
  · show ArtinAllFields.Gal.wt t i.1 k.1 * y i.1 k.1 ∈ Q
    refine Q.mul_mem_left _ (hout _ _ ?_)
    unfold ArtinAllFields.Gal.Out; cases up <;> simpa using h
  · show ArtinAllFields.Gal.wt t i.1 i.1 * y i.1 i.1 - 1 ∈ Q
    rw [wt_self, one_mul]; exact hdiag _
end

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {n : ℕ} {S : F.Lev}

omit [IsScal p O] in
theorem mem_sols {r : 𝒰 O F n} (h : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (f : 𝒰 O F n →ₐ[O] B),
    IsLocalHom f → IsSol S ((uS O F n).map f) → f r = 0) : r ∈ sols O n S := by
  simp only [sols, Ser.cut, Submodule.mem_iInf]
  intro B i1 i2 i3 f i4 hs
  rw [RingHom.mem_ker]
  refine h B f i4 ?_
  rwa [uS, Rep.sol_map_of]

theorem tors_a_mem (v : WildPrime F) (g : ArtinAllFields.Gal.Dec v.1) (hg : ↑g ∈ ArtinAllFields.Gal.Tors v.1) (j : Fin n) :
    ((uS O F n).c v g).a (uS O F n).t j - 1 ∈ sols O n S := mem_sols fun B _ _ _ f _ hs => by
  have := (hs.tors v g hg).2 j
  rw [map_sub, map_one, sub_eq_zero]
  exact (Rep.map_a f.toRingHom _ j).trans this

theorem tors_δ_mem (v : WildPrime F) (g : ArtinAllFields.Gal.Dec v.1) (hg : ↑g ∈ ArtinAllFields.Gal.Tors v.1) (i : Fin (n + 1)) :
    (uS O F n).δ v g i - 1 ∈ sols O n S := mem_sols fun B _ _ _ f _ hs => by
  rw [map_sub, map_one, sub_eq_zero]
  exact (hs.chr v i).tors g hg

end ArtinAllFieldsProofs.SmoothnessBaseChangeDescent
