import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.LinearRelations
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.ScaledTranslates
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairing.TranslationCommutator

noncomputable section

open Classical

namespace PadicSections.G.ScaledTranslatesNonzero

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.ThetaTransformationLaws

variable {p h : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω}

theorem tr_add (n : ℕ) (A : T.M) (g g' : T.M → Ω) : T.Tr n A (g + g') = T.Tr n A g + T.Tr n A g' := by
  funext X; simp [ThetaVarietyData.Tr, add_div]

theorem tr_smul (n : ℕ) (A : T.M) (c : Ω) (g : T.M → Ω) : T.Tr n A (c • g) = c • T.Tr n A g := by
  funext X; simp [ThetaVarietyData.Tr, mul_div_assoc]

theorem smul_mem_eigenSections (hS0d : S0d) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {ν : ℕ} {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L)
    {e : ℕ} (h2 : 2 ≤ e ^ 2 * ν) (hβ : T.IsFixedOverSubfield L ((e ^ 2 * ν) • β)) {F : T.M → Ω}
    (hF : F ∈ EigenSectionsOfSquareLevel T ν W β f L e) {c : Ω} (hc : c ∈ L) : c • F ∈ EigenSectionsOfSquareLevel T ν W β f L e := by
  refine ⟨(hS0d p K k Ω hp hU h T hT L hL _ _ h2 hβ).2.2 c hc F hF.1, fun w hw a ha => ?_⟩
  rw [tr_smul, hF.2 w hw a ha, smul_comm]

theorem ndvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) : ¬ p ∣ q := fun hd =>
  hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd).symm

theorem psi_mem (hF3 : F3) (hS0a : S0a) (hS0b : S0b) (hS0d : S0d) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (hT : T.IsThetaVariety p k h) {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hm : 1 ≤ m) {W : AddSubgroup T.M}
    {β : T.M} {f : T.M → Ω} (hSy : IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f) (hMi : IsStableMaximalIsotropic T (l ^ (2 * m)) W)
    {e : ℕ} (he : e.Prime) (hep : e ≠ p) (hel : e ≠ l) {N : ℕ} {b : Fin N → T.M}
    (hb : Reps k T (e ^ 2) b) {κ : Fin N → Ω} (hκ : ∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) (j : Fin N) :
    psi T (l ^ (2 * m)) e b κ f j ∈ EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f (k0 K k Ω) e := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hν : 2 ≤ l ^ (2 * m) := by
    calc 2 ≤ l := hl.two_le
      _ = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ (2 * m) := Nat.pow_le_pow_right hl.pos (by omega)
  have hF := PadicSections.G.SectionPowerEigenspace.pow_sq_mem_eigenSections hS0a hS0b hp hU hT hSy hMi hν hk0 hk0 le_rfl (e := e) he.one_lt.le
  have hTr := (hF3 p K k Ω hp hU h T hT l m W β f e (k0 K k Ω) hl hlp hm hSy hMi (ndvd hp he hep)
    (ndvd hl he hel) he.two_le hk0).2.1 (b j) (hb.1 j).1 (hb.1 j).2 _ hF
  have h2 : 2 ≤ e ^ 2 * l ^ (2 * m) := le_trans hν (Nat.le_mul_of_pos_left _ (pow_pos he.pos 2))
  have e1 : psi T (l ^ (2 * m)) e b κ f j = κ j • T.Tr (e ^ 2 * l ^ (2 * m)) (b j) (fun Y => f Y ^ (e ^ 2)) := by
    funext X; simp [psi]
  rw [e1]
  exact smul_mem_eigenSections hS0d hp hU hT hk0 h2 (PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hSy.1 _) hTr (hκ j).1

theorem psi_ne {l m e N : ℕ} {f : T.M → Ω} (hf : f ≠ 0) {b : Fin N → T.M} {κ : Fin N → Ω}
    (hκ : ∀ j, κ j ≠ 0) (j : Fin N) : psi T (l ^ (2 * m)) e b κ f j ≠ 0 := by
  obtain ⟨X, hX⟩ := Function.ne_iff.1 hf
  refine Function.ne_iff.2 ⟨X - b j, ?_⟩
  simp only [psi, ThetaVarietyData.Tr, sub_add_cancel, Pi.zero_apply]
  exact mul_ne_zero (hκ j) (div_ne_zero (pow_ne_zero _ hX) (chi_ne_zero T _ _))

end PadicSections.G.ScaledTranslatesNonzero
