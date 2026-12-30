import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.Decomposition

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem map_psi_of_comm_frobenius {A B : Type} [CommRing A] [CommRing B] {q : ℕ} [NeZero q]
    (DA : PsiSemilinearData.Dat A q) (DB : PsiSemilinearData.Dat B q) (f : A →+* B)
    (hsi : ∀ a, f (DA.si a) = DB.si (f a)) (hy : f DA.y = DB.y) (a : A) :
    f (PsiSemilinearData.psi DA a) = PsiSemilinearData.psi DB (f a) := by
  set b := (Equiv.ofBijective _ DA.dec).symm a with hb
  have ha : (∑ i, DA.si (b i) * DA.y ^ (i : ℕ)) = a :=
    Equiv.ofBijective_apply_symm_apply _ DA.dec a
  have hfb : (Equiv.ofBijective _ DB.dec) (fun i => f (b i)) = f a := by
    rw [Equiv.ofBijective_apply, ← ha, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow, hsi, hy]
  unfold PsiSemilinearData.psi
  rw [← hfb, Equiv.symm_apply_apply]

theorem inclusionInducesModelMap_holds : InclusionInducesModelMap := by
  intro p _ K _ X _ _ om Gu Gt hGu hGt hIo
  obtain ⟨io, hinj, hsi, hy, hH, hred⟩ := hIo
  have hps : ∀ κ a, io κ (PsiSemilinearData.psi (Gu.D κ) a) = PsiSemilinearData.psi (Gt.D κ) (io κ a) := fun κ a =>
    map_psi_of_comm_frobenius (Gu.D κ) (Gt.D κ) (io κ).toRingHom (hsi κ) (hy κ) a
  have hTu := hGu.2.2.2.2.2.2.2.2.1
  have hTt := hGt.2.2.2.2.2.2.2.2.1
  have hPu := hGu.2.2.2.2.2.2.2.2.2.1
  have hPt := hGt.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun κ => (io κ).toLinearMap, hinj, ?_, ?_⟩
  · intro d κ
    change ∀ x : Gu.A κ, io κ (Gu.T d κ x) = Gt.T d κ (io κ x)
    intro x
    rw [hTu, hTt, hps, map_mul, map_prod]
    simp only [map_pow, hH]
  · intro κ
    change ∀ x : Gu.A (κ + 1), io κ (Gu.Ps κ x) = Gt.Ps κ (io (κ + 1) x)
    intro x
    rw [hPu, hPt, ← hps, hred]

theorem QTwo_holds : TwoLeBaseFieldCard := by
  intro p _ K _ X hX
  have : Finite X.k := hX.1
  exact Finite.one_lt_card

end Hzk
end G
end PadicSections
