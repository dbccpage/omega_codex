import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartDescent.FrobeniusPowerStatement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem cFCutOrd_of (hId : BId) (hFP : FrobeniusPowModInertia) : PullbackCharacterOrderDvd := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi K1 hfd ka1 _ _ _ _ hK1 pi1 hpi1 ch ch1 hH1 hrel m et
    hker hG x
  have : Fact p.Prime := ⟨hp⟩
  have hB0 := base_holds ka K hK
  have hB1 := base_holds ka1 K1 hK1
  have hw : ∀ w : B.HPlace ka1 K1, ch1 (piE pi1 (Finsupp.single w 1)) ^ m = 1 := by
    intro w
    let v : B.HPlace ka K := ⟨w.1.comap (algebraMap K K1), fun c => algebraMap_finiteField_mem_valuationSubring₃ hp _ c,
      comap_algebraMap_ne_top_of_finiteDimensional K1 w.1 w.2.2⟩
    have hov : PlaceLiesOver₄ w v := rfl
    obtain ⟨r, hrc, hr⟩ := hrel w (Finset.notMem_empty w) v hov
    have hr' : ch1 (piE pi1 (Finsupp.single w 1)) = ch (piE pi (Finsupp.single v 1)) ^ r := hr
    obtain ⟨W, hmem, -⟩ := exists_valuationSubring_closure_extending K1 w.1
    have hWc : W.comap (K1.val : K1 →+* HE.Cl K) = w.1 := by
      ext z
      rw [ValuationSubring.mem_comap]
      exact (hmem z).symm
    have hbW : HE.below W = v.1 := by
      show W.comap (algebraMap K (HE.Cl K)) = w.1.comap (algebraMap K K1)
      rw [← hWc]
      ext a
      simp [ValuationSubring.mem_comap]
    have hWt : W ≠ ⊤ := by
      intro h
      apply v.2.2
      rw [← hbW, h]
      ext a
      simp [HE.below]
    have hfin := finite_residueField_below hK W hWt
    obtain ⟨F, hFk, hFf⟩ := exists_frobenius_algClosure_pow_card W 1
    simp only [pow_one] at hFf
    have hFr : HE.FrobAt F W := ⟨hFk, hFf⟩
    have hFv : IsFrobeniusOverPlace v F := ⟨W, hbW, hFr⟩
    have e1 := congrArg (fun V : ValuationSubring K1 => Nat.card (IsLocalRing.ResidueField V)) hWc
    have e0 := congrArg (fun V : ValuationSubring K => Nat.card (IsLocalRing.ResidueField V)) hbW
    have c1 : Nat.card (IsLocalRing.ResidueField w.1) = Nat.card ka1 ^ w.deg :=
      (hB1.2.2.2.2.2.2.1 w).2
    have c0 : Nat.card (IsLocalRing.ResidueField v.1) = Nat.card ka ^ v.deg :=
      (hB0.2.2.2.2.2.2.1 v).2
    have hcardW : Nat.card (IsLocalRing.ResidueField (W.comap (K1.val : K1 →+* HE.Cl K))) =
        Nat.card (IsLocalRing.ResidueField (HE.below W)) ^ r := by
      rw [e1, e0, c1, c0, hrc, pow_mul]
    obtain ⟨i, hi, hFi⟩ := hFP p hp ka K hK K1 hfd W hWt F hFr r hcardW
    have hetF : et (F ^ r) = 1 := by
      rw [← hker, MonoidHom.mem_ker, map_mul, hG.2.1 W hWt (by simp) i hi, mul_one] at hFi
      exact hFi
    have hGv := hG.2.2 v (Finset.notMem_empty v) F hFv
    have hm : ch (piE pi (Finsupp.single v 1)) ^ m = et F := by
      rw [hGv]; simp
    rw [hr', ← pow_mul, mul_comm, pow_mul, hm, ← map_pow, hetF]
  obtain ⟨c1, -, -, hu⟩ := hId ka1 K1 hK1 l pi1 hpi1 ∅ (fun _ => 1) (fun _ _ => by simp)
    ⟨1, one_pos, fun _ => by simp⟩ (fun _ _ _ _ _ => rfl)
  have h1 : IsHecke ∅ (1 : Ide ka1 K1 →* (PadicAlgCl l)ˣ) :=
    ⟨⟨1, one_pos, fun _ => by simp⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have e1 := hu 1 h1 (fun _ _ => rfl)
  have e2 := hu ((powMonoidHom m).comp ch1) (isHecke_powMonoidHom_comp hH1 m) (fun D _ => by
    rw [character_piE_eq_finsupp_prod]
    refine Finset.prod_eq_one fun w _ => ?_
    simp [hw w])
  have := congrArg (fun f : Ide ka1 K1 →* (PadicAlgCl l)ˣ => f x) (e2.trans e1.symm)
  simpa using this

end FunctionFieldLFunctionRoots
end G
end PadicSections
