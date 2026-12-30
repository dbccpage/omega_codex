import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.ScaledTranslatesNonzero

noncomputable section

open Classical

namespace PadicSections.G.ScaledTranslatesStable

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.ThetaTransformationLaws PadicSections.G.ScaledTranslatesNonzero

variable {p h : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω}

theorem section_translation_smul {L : IntermediateField K Ω} (n : ℕ) (A : T.M) (c : L) (g : T.M → Ω) :
    T.Tr n A (c • g) = c • T.Tr n A g := by
  funext X; simp only [ThetaVarietyData.Tr, Pi.smul_apply, Algebra.smul_def, mul_div_assoc]

theorem tr_zero (n : ℕ) (A : T.M) : T.Tr n A (0 : T.M → Ω) = 0 := by
  funext X; simp [ThetaVarietyData.Tr]

theorem sq_mul_smul_mem_of_mem_Tn {e ν : ℕ} {B : T.M} (hB : B ∈ T.TorsionPreimageSubgroup (e ^ 2)) : (e ^ 2 * ν) • B ∈ T.Λ := by
  rw [mul_comm, mul_smul]; exact T.Λ.nsmul_mem hB ν

theorem psi_step (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (hT : T.IsThetaVariety p k h) {l m : ℕ} (hl : l.Prime) {W : AddSubgroup T.M}
    {β : T.M} {f : T.M → Ω} (hSy : IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f) (hMi : IsStableMaximalIsotropic T (l ^ (2 * m)) W)
    (hm : 1 ≤ m) {e : ℕ} (he : e.Prime) {N : ℕ} {b : Fin N → T.M}
    (hb : Reps k T (e ^ 2) b) {κ : Fin N → Ω} (hκ : ∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0)
    {b' : T.M} (hb' : b' ∈ T.TorsionPreimageSubgroup (e ^ 2)) (j : Fin N) :
    ∃ (j' : Fin N) (c : Ω), T.Tr (e ^ 2 * l ^ (2 * m)) b' (psi T (l ^ (2 * m)) e b κ f j) =
      c • psi T (l ^ (2 * m)) e b κ f j' := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hν : 2 ≤ l ^ (2 * m) := by
    calc 2 ≤ l := hl.two_le
      _ = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ (2 * m) := Nat.pow_le_pow_right hl.pos (by omega)
  have hF := PadicSections.G.SectionPowerEigenspace.pow_sq_mem_eigenSections hS0a hS0b hp hU hT hSy hMi hν hk0 hk0 le_rfl (e := e) he.one_lt.le
  have h2 : 2 ≤ e ^ 2 * l ^ (2 * m) := le_trans hν (Nat.le_mul_of_pos_left _ (pow_pos he.pos 2))
  have hA : T.IsFixedOverSubfield (k0 K k Ω) ((e ^ 2 * l ^ (2 * m)) • β) := PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hSy.1 _
  have hper := ((hS0c p K k Ω hp hU h T hT _ hk0).1 _ _ 0 _ h2 hA (fun σ _ => smul_zero σ) hF.1).2.2.2
  have hsum : b' + b j ∈ T.TorsionPreimageSubgroup (e ^ 2) := (T.TorsionPreimageSubgroup (e ^ 2)).add_mem hb' (hb.1 j).1
  obtain ⟨j', hy⟩ := hb.2 _ hsum
  refine ⟨j', κ j * (T.χx ((e ^ 2 * l ^ (2 * m)) • b j) b')⁻¹ *
    (T.cx (b' + b j - b j') ^ (e ^ 2 * l ^ (2 * m)) *
      T.χx (b' + b j - b j') ((e ^ 2 * l ^ (2 * m)) • b j' + (e ^ 2 * l ^ (2 * m)) • β)) * (κ j')⁻¹, ?_⟩
  have ej : ∀ i, psi T (l ^ (2 * m)) e b κ f i =
      κ i • T.Tr (e ^ 2 * l ^ (2 * m)) (b i) (fun Y => f Y ^ (e ^ 2)) := fun i => by
    funext X; simp [psi]
  rw [ej, ej, tr_smul, PadicSections.G.TranslationOfPowers.tr_tr T (sq_mul_smul_mem_of_mem_Tn hb') (sq_mul_smul_mem_of_mem_Tn (hb.1 j).1)]
  have e2 : b' + b j = b j' + (b' + b j - b j') := by abel
  rw [e2, PadicSections.G.TranslationOfPowers.tr_lat T (sq_mul_smul_mem_of_mem_Tn (hb.1 j').1) hy _ hper]
  have hk : κ j' ≠ 0 := (hκ j').2
  funext X
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  rw [show b j' + (b' + b j - b j') - b j' = b' + b j - b j' by abel]
  ring

theorem psi_stab (hF3 : F3) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hm : 1 ≤ m)
    {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} (hSy : IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f)
    (hMi : IsStableMaximalIsotropic T (l ^ (2 * m)) W) {e : ℕ} (he : e.Prime) (hep : e ≠ p) (hel : e ≠ l) {N : ℕ}
    {b : Fin N → T.M} (hb : Reps k T (e ^ 2) b) {κ : Fin N → Ω} (hκ : ∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (hkL : k0 K k Ω ≤ L) :
    ∀ b' ∈ T.TorsionPreimageSubgroup (e ^ 2), T.IsFixedOverSubfield (k0 K k Ω) b' →
      ∀ g ∈ Submodule.span L (Set.range (psi T (l ^ (2 * m)) e b κ f)),
        T.Tr (e ^ 2 * l ^ (2 * m)) b' g ∈ Submodule.span L (Set.range (psi T (l ^ (2 * m)) e b κ f)) := by
  intro b' hb' hb'F g hg
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hν : 2 ≤ l ^ (2 * m) := by
    calc 2 ≤ l := hl.two_le
      _ = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ (2 * m) := Nat.pow_le_pow_right hl.pos (by omega)
  have h2 : 2 ≤ e ^ 2 * l ^ (2 * m) := le_trans hν (Nat.le_mul_of_pos_left _ (pow_pos he.pos 2))
  have hAL : T.IsFixedOverSubfield L ((e ^ 2 * l ^ (2 * m)) • β) := fun σ hσ =>
    PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hSy.1 _ σ fun c hc => hσ c (hkL hc)
  have hmono := PadicSections.G.EigenspaceMonotone.eigenSections_base_subset hS0b hp hU hT (l := l) (W := W) (f := f) hSy.1 hν hk0 hL hkL he.one_lt.le
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨j', c, hc⟩ := psi_step hS0a hS0b hS0c hp hU hT hl hSy hMi hm he hb hκ hb' j
    have hmem := psi_mem hF3 hS0a hS0b hS0d hp hU hT hl hlp hm hSy hMi he hep hel hb hκ
    have g1 := hmono ((hF3 p K k Ω hp hU h T hT l m W β f e (k0 K k Ω) hl hlp hm hSy hMi (ndvd hp he hep)
      (ndvd hl he hel) he.two_le hk0).2.1 b' hb' hb'F _ (hmem j))
    have g2 := hmono (hmem j')
    have hcL : c ∈ L := PadicSections.G.EigenspaceMonotone.const_mem hS0b hp hU hT hL h2 hAL g1.1 g2.1 hc (psi_ne hSy.2.2.2.1 (fun i => (hκ i).2) j')
    rw [hc]
    have : c • psi T (l ^ (2 * m)) e b κ f j' = (⟨c, hcL⟩ : L) • psi T (l ^ (2 * m)) e b κ f j' := by
      funext X; simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', rfl⟩)
  | zero => rw [tr_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [tr_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [section_translation_smul]; exact Submodule.smul_mem _ _ hx

end PadicSections.G.ScaledTranslatesStable
