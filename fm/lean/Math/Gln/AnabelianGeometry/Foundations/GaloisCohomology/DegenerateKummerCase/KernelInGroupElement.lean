import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.KernelStatements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.TorsionFreeRoots
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.CommutatorValue
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.KernelGroup
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main02
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G

theorem kummerKerClosedInGroupElement_holds : KummerKerClosedInGroupElement := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m x hx hx0
  have hClp : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have hOmp : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  have hOm : HE.OmAx l D := hR.2.1
  have xL : ∀ b, x ∈ HE.LevelCompositumField l D m b := fun b => (le_sup_left : D.Omm m ≤ HE.LevelCompositumField l D m b) hx
  have hG := fun b (hb : 1 ≤ b) g hg => mem_levelGroup_of_mem_barPart (D := D) p l hp hl hpl m b hb g hg
  have hCh := fun b (hb : 1 ≤ b) => hKo.2.1 m b hb x (xL b) hx0
  have hcore := fun b hb g hg =>
    kummerKerIffCharacterPow_holds p l hp hl hpl ka K hK D hR io ch hKo m b hb x hx hx0 g hg
  have hQ := fun b (hb : 1 ≤ b) => (prime_pow_dvd_Qb_sub_one p l D hp hl hpl hOm b hb).1
  have hne : ∀ b, 1 ≤ b → ∀ g ∈ HE.GLa l D m b, ch m b x g ≠ 0 := by
    intro b hb g hg h0
    have := (hCh b hb).2.2.1 g hg
    rw [h0, zero_pow (hQ b hb).ne'] at this
    exact zero_ne_one this
  have hone : ∀ b, 1 ≤ b → ch m b x 1 = 1 := by
    intro b hb
    have h1 := (hCh b hb).1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [mul_one] at h1
    exact (mul_right_eq_self₀.1 h1.symm).resolve_right (hne b hb 1 (Subgroup.one_mem _))
  have hbinv : ∀ g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup,
      g⁻¹ ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup := fun g hg =>
    ⟨Subgroup.inv_mem _ hg.1, fun y hy => by
      conv_lhs => rw [← hg.2 y hy]
      exact AlgEquiv.symm_apply_apply g y⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg h hh hkg hkh
    have hgh : g * h ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup :=
      ⟨Subgroup.mul_mem _ hg.1 hh.1, fun y hy => by rw [AlgEquiv.mul_apply, hh.2 y hy, hg.2 y hy]⟩
    rw [kummerKerAtLevel_iff] at hkg hkh ⊢
    intro b hb
    rw [hcore b hb _ hgh, (hCh b hb).1 g (hG b hb g hg) h (hG b hb h hh), mul_pow,
      (hcore b hb g hg).1 (hkg b hb), (hcore b hb h hh).1 (hkh b hb), one_mul]
  · intro g hg hkg
    rw [kummerKerAtLevel_iff] at hkg ⊢
    intro b hb
    rw [hcore b hb _ (hbinv g hg)]
    have h1 := (hCh b hb).1 g⁻¹ (hG b hb _ (hbinv g hg)) g (hG b hb g hg)
    rw [inv_mul_cancel, hone b hb] at h1
    have h2 := congrArg (· ^ ((HE.Qb l D b - 1) / l ^ padicValNat l (HE.Qb l D b - 1))) h1
    simp only [one_pow, mul_pow] at h2
    rw [(hcore b hb g hg).1 (hkg b hb), mul_one] at h2
    exact h2.symm
  · intro g hg N hN hkg
    rw [kummerKerAtLevel_iff] at hkg ⊢
    have hpw : ∀ b, 1 ≤ b → ∀ k, ch m b x (g ^ k) = ch m b x g ^ k := by
      intro b hb k
      induction k with
      | zero => rw [pow_zero, pow_zero, hone b hb]
      | succ k ih =>
        rw [pow_succ, (hCh b hb).1 _ (hG b hb _ (pow_of_mem_barPart p D m g hg k)) g (hG b hb g hg),
          ih, pow_succ]
    have hr := primeToPart_pow_eq_one_of_pow_compatible l hl (fun b => HE.Qb l D b) (fun b => ch m b x g)
      (fun b hb => prime_pow_dvd_Qb_sub_one p l D hp hl hpl hOm b hb)
      (fun b b' hb hbb => Qb_sub_one_dvd_of_le p l D hp hl hpl b b' hb hbb)
      (fun b hb => (hCh b hb).2.2.1 g (hG b hb g hg))
      (fun b b' hb hbb => hKo.2.2.2.2.1 m b m b' hb le_rfl hbb x (xL b) hx0 g
        (hG b' (le_trans hb hbb) g hg)) N hN
      (fun b hb => by
        have := (hcore b hb _ (pow_of_mem_barPart p D m g hg N)).1 (hkg b hb)
        rw [hpw b hb N] at this
        exact this)
    intro b hb
    exact (hcore b hb g hg).2 (hr b hb)
  · intro s hs g hg hkg
    have hN : (D.Km m).fixingSubgroup.Normal := by
      have : Normal K (D.Km m) := (hOm.2.2.2.2.2.2.2.1 m).2.to_normal
      rw [← IntermediateField.restrictNormalHom_ker]
      exact MonoidHom.normal_ker _
    have hsg : s * g * s⁻¹ ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup :=
      ⟨hN.conj_mem _ hg.1 s, fun y hy => by
        simp only [AlgEquiv.mul_apply]
        rw [hg.2 _ (apply_mem_kSet p _ y hy)]
        exact AlgEquiv.apply_symm_apply s y⟩
    have hsx : s • x = x := hOm.2.2.2.2.2.2.2.2.1 m s hs x hx
    rw [kummerKerAtLevel_iff] at hkg ⊢
    intro b hb
    rw [hcore b hb _ hsg]
    have h1 := hKo.2.2.2.1 m b hb x (xL b) hx0 s g (hG b hb g hg)
    rw [hsx] at h1
    rw [h1, ← map_pow, (hcore b hb g hg).1 (hkg b hb), map_one]

end G
end PadicSections
