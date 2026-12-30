import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Module Submodule Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
theorem k0_bd {A C J : Type} [CommRing A] [Field C] [Fintype J] (e : A →+* C) (κ : Matrix J J A) (m m' : J → A) (o : J)
    (inj : ∀ (w : J → C) (t u : C), (∀ i, ∑ j, e (κ i j) * w j + t * e (m' i) + u * (if i = o then 1 else 0) = 0) → ∑ j, e (m j) * w j = 0 → w o = 0 → w = 0 ∧ t = 0 ∧ u = 0) :
    ∃ d : A, e d ≠ 0 ∧ ∀ l : J → A, ∃ (w : J → A) (t u : A), (∀ i, ∑ j, κ i j * w j + t * m' i + u * (if i = o then 1 else 0) = d * l i) ∧ ∑ j, m j * w j = 0 := by
  let N : Matrix (J ⊕ Fin 2) (J ⊕ Fin 2) A := fromBlocks κ (of fun i k => ![m' i, if i = o then 1 else 0] k) (of fun k j => ![m j, if j = o then 1 else 0] k) 0
  have mv : ∀ {B : Type} [CommRing B] (f : A →+* B) (z : J ⊕ Fin 2 → B), (N.map f) *ᵥ z =
      Sum.elim (fun i => ∑ j, f (κ i j) * z (.inl j) + z (.inr 0) * f (m' i) + z (.inr 1) * (if i = o then 1 else 0)) ![∑ j, f (m j) * z (.inl j), z (.inl o)] := fun f z => by
    ext (i | k)
    · simp [N, mulVec, dotProduct, Fin.sum_univ_two, apply_ite f, mul_comm, add_assoc]
    · fin_cases k <;> simp [N, mulVec, dotProduct, apply_ite f]
  refine ⟨N.det, fun h => ?_, fun l => ?_⟩
  · rw [RingHom.map_det] at h
    obtain ⟨z, n, k⟩ := exists_mulVec_eq_zero_iff.2 h
    rw [RingHom.mapMatrix_apply, mv] at k
    obtain ⟨a, b, c⟩ := inj (z ∘ .inl) (z (.inr 0)) (z (.inr 1)) (fun i => congrFun k (.inl i)) (congrFun k (.inr 0)) (congrFun k (.inr 1))
    refine n (funext ?_)
    rintro (i | i)
    · exact congrFun a i
    · fin_cases i <;> assumption
  · have k := mv (.id A) (N.adjugate *ᵥ Sum.elim l 0)
    rw [show N.map (RingHom.id A) = N from Matrix.ext fun _ _ => rfl, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec] at k
    exact ⟨_, _, _, fun i => (congrFun k (.inl i)).symm.trans (by simp), (congrFun k (.inr 0)).symm.trans (by simp)⟩
end ProPGrothendieck.SO.U
