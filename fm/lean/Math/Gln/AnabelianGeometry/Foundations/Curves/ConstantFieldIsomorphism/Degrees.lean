import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldIsomorphism.Places

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k k' L : Type} [Field k] [Field k'] [Field L] [Algebra k L] [Algebra k' L]

theorem range_algebraMap_eq_of_constantEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c) :
    Set.range (algebraMap k L) = Set.range (algebraMap k' L) := by
  ext x; constructor
  · rintro ⟨c, rfl⟩; exact ⟨e c, he c⟩
  · rintro ⟨c, rfl⟩; exact ⟨e.symm c, by rw [← he, e.apply_symm_apply]⟩

theorem smul_eq_smul_of_constantEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (c : k) (x : L) : c • x = e c • x := by
  rw [Algebra.smul_def, Algebra.smul_def, he]

def AddEquivOfSubmoduleCarrierEq (P : Submodule k L) (P' : Submodule k' L) (h : (P : Set L) = P') : P ≃+ P' where
  toFun x := ⟨x.1, by rw [← SetLike.mem_coe, ← h]; exact x.2⟩
  invFun x := ⟨x.1, by rw [← SetLike.mem_coe, h]; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem rank_eq_of_constantEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (P : Submodule k L) (P' : Submodule k' L) (h : (P : Set L) = P') :
    Module.rank k P = Module.rank k' P' :=
  rank_eq_of_equiv_equiv e (AddEquivOfSubmoduleCarrierEq P P' h) e.bijective
    (fun c m => Subtype.ext (smul_eq_smul_of_constantEquiv e he c m.1))

theorem finrank_eq_of_constantEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (P : Submodule k L) (P' : Submodule k' L) (h : (P : Set L) = P') :
    Module.finrank k P = Module.finrank k' P' := by
  unfold Module.finrank; rw [rank_eq_of_constantEquiv e he P P' h]

theorem finiteDimensional_iff_of_constantEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (P : Submodule k L) (P' : Submodule k' L) (h : (P : Set L) = P') :
    FiniteDimensional k P ↔ FiniteDimensional k' P' := by
  show Module.Finite k P ↔ Module.Finite k' P'
  rw [← Module.rank_lt_aleph0_iff, ← Module.rank_lt_aleph0_iff, rank_eq_of_constantEquiv e he P P' h]

theorem rank_quotient_eq_of_constantEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (P : Submodule k L) (P' : Submodule k' L) (h : (P : Set L) = P') (Q : Submodule k P)
    (Q' : Submodule k' P') (hQ : ∀ x : P, x ∈ Q ↔ AddEquivOfSubmoduleCarrierEq P P' h x ∈ Q') :
    Module.rank k (P ⧸ Q) = Module.rank k' (P' ⧸ Q') := by
  have hm : Q.toAddSubgroup.map (AddEquivOfSubmoduleCarrierEq P P' h).toAddMonoidHom = Q'.toAddSubgroup := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact (hQ x).1 hx
    · intro hy
      refine ⟨(AddEquivOfSubmoduleCarrierEq P P' h).symm y, (hQ _).2 ?_, ?_⟩
      · simpa using hy
      · simp
  let j : (P ⧸ Q) ≃+ (P' ⧸ Q') :=
    QuotientAddGroup.congr Q.toAddSubgroup Q'.toAddSubgroup (AddEquivOfSubmoduleCarrierEq P P' h) hm
  refine rank_eq_of_equiv_equiv e j e.bijective ?_
  intro c m
  induction m using Submodule.Quotient.induction_on with
  | H x =>
    change (Submodule.Quotient.mk (AddEquivOfSubmoduleCarrierEq P P' h (c • x)) : P' ⧸ Q') =
      Submodule.Quotient.mk (e c • AddEquivOfSubmoduleCarrierEq P P' h x)
    congr 1
    exact Subtype.ext (smul_eq_smul_of_constantEquiv e he c x.1)

theorem deg_placeOfConstantFieldEquiv (e : k ≃+* k') (he : ∀ c, algebraMap k' L (e c) = algebraMap k L c)
    (V : HPlace k' L) : (PlaceOfConstantFieldEquiv e he V).deg = V.deg := by
  unfold HPlace.deg Module.finrank
  rw [rank_quotient_eq_of_constantEquiv e he (PlaceOfConstantFieldEquiv e he V).ring V.ring rfl
    ((PlaceOfConstantFieldEquiv e he V).max.comap (PlaceOfConstantFieldEquiv e he V).ring.subtype)
    ((V.max).comap V.ring.subtype) (fun x => Iff.rfl)]

end

end G
end PadicSections
