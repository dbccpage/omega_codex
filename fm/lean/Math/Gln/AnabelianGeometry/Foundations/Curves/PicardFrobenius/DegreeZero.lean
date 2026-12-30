import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.NonconstantMultiples
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.PrincipalOfReductions
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.ClassOfPointDifference

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section G2
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L]

theorem isBaseChangePoint_im (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) {a : κ}
    (u0 : PtL a F) : IsBaseChangePoint u0 (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') u0 :
      PtL (algebraMap κ K a) L) := by
  rcases PadicSections.G.LtL_TR_A.co_cases u0 with rfl | ⟨x, y, ⟨h, rfl⟩⟩
  · exact Or.inl ⟨rfl, ConstantExtensionPoints.point_image_zero _ _⟩
  · obtain ⟨h', e'⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap F L) (hc a) h
    exact Or.inr ⟨x, y, ⟨h, rfl⟩, ⟨h', e'⟩⟩

theorem exists_addHom_eq_frobeniusCorrespondenceMap {K' L' : Type} [Field K'] [Field L'] [Algebra K' L'] (b : K') (N : ℕ) (c : Polynomial ℤ)
    (s : ConstantPreservingAut₃ K' L') {n : ℕ} (u w : Fin n → PtL b L') :
    ∃ h : Pic K' L' →+ Pic K' L', ∀ x, h x = FrobeniusCorrespondenceMap b N c s u w x :=
  ⟨N • (Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic K' L')) c).toAddMonoidHom -
    ∑ i, (pl b (u i)).comp (pu b (w i)), fun x => by simp [FrobeniusCorrespondenceMap]⟩

theorem aeval_push_mem_p0 {K' L' : Type} [Field K'] [Field L'] [Algebra K' L'] (s : ConstantPreservingAut₃ K' L') (c : Polynomial ℤ) :
    ∀ x ∈ P0 K' L', Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic K' L')) c x ∈ P0 K' L' := by
  have h1 : ∀ x ∈ P0 K' L', Pic.push s x ∈ P0 K' L' := by
    intro x hx
    have : (P0 K' L').map (Pic.push s) ≤ P0 K' L' := by
      rw [P0, AddMonoidHom.map_closure, AddSubgroup.closure_le]
      rintro _ ⟨_, ⟨Q, Q', rfl⟩, rfl⟩
      rw [pic_push_df]
      exact AddSubgroup.subset_closure ⟨_, _, rfl⟩
    exact this ⟨x, hx, rfl⟩
  have hk : ∀ k, ∀ x ∈ P0 K' L', (⇑(Pic.push s))^[k] x ∈ P0 K' L' := by
    intro k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih => intro x hx; rw [Function.iterate_succ_apply']; exact h1 _ (ih x hx)
  intro x hx
  rw [aeval_push_eq_sum_iterate]
  exact (P0 K' L').sum_mem fun k _ => (P0 K' L').zsmul_mem (hk k x hx) _

theorem deg_eq_zero_of_mk_mem_p0 {K' L' : Type} [Field K'] [IsAlgClosed K'] [Field L'] [Algebra K' L'] (hL : IsFunField K' L')
    (D : HDiv K' L') (hD : (QuotientAddGroup.mk D : Pic K' L') ∈ P0 K' L') : D.deg = 0 := by
  have hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have hdeg1 : ∀ V : HPlace K' L', V.deg = 1 := (PadicSections.V.CBaseT_base K' L' hL).2.2.2.2.2.1
  let dP : Pic K' L' →+ ℤ := QuotientAddGroup.lift (Prin K' L') (degHom K' L') (fun D hD => hDeg K' L' hL D hD)
  have hdP : ∀ E : HDiv K' L', dP (QuotientAddGroup.mk E) = HDiv.deg E := fun E => rfl
  have hle : P0 K' L' ≤ dP.ker := by
    rw [P0, AddSubgroup.closure_le]
    rintro _ ⟨Q, Q', rfl⟩
    show dP (df Q Q') = 0
    unfold df
    rw [hdP]
    show degHom K' L' _ = 0
    rw [map_sub, PadicSections.B.TranslateDifferenceClass.deg_single, PadicSections.B.TranslateDifferenceClass.deg_single, hdeg1, hdeg1, sub_self]
  have := hle hD
  rwa [AddMonoidHom.mem_ker, hdP] at this

end G2
end PadicSections.G.LocalCurveModels
