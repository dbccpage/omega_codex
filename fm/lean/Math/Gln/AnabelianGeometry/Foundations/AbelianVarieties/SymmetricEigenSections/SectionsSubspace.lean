import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.HeisenbergData

noncomputable section

namespace PadicSections.G.SectionProductClosure₂

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Lemmas₅ PadicSections.G.SimilarTranslates PadicSections.G.Uniqueness₄ PadicSections.G.TranslationLinearMap PadicSections.G.TranslationOfSum

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}

theorem mem_torsion_mul_left {n : ℕ} {A : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n) (j : ℕ) : A ∈ T.TorsionPreimageSubgroup (j * n) := by
  show (j * n) • A ∈ T.Λ
  rw [mul_comm, mul_nsmul]
  exact T.Λ.nsmul_mem hA j

theorem mem_Tn_mul_of_mem {n : ℕ} {A : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n) (j : ℕ) : A ∈ T.TorsionPreimageSubgroup (n * j) := by
  rw [mul_comm]; exact mem_torsion_mul_left hA j

theorem tr_pow {n : ℕ} {w : T.M} (hw : n • w ∈ T.Λ) (j : ℕ) (f : T.M → Ω) :
    T.Tr (j * n) w (fun X => f X ^ j) = fun X => T.Tr n w f X ^ j := by
  funext X
  simp only [ThetaVarietyData.Tr]
  rw [mul_comm, mul_nsmul, chix_nsmul_left hw, div_pow]

theorem tr_zero_pt (n : ℕ) (f : T.M → Ω) : T.Tr n 0 f = f := by
  funext X
  simp only [ThetaVarietyData.Tr, add_zero, smul_zero]
  rw [chix_eq_coe_toMul_chi T.Λ.zero_mem]
  have e : (⟨0, T.Λ.zero_mem⟩ : T.Λ) = 0 := rfl
  rw [e, map_zero, AddMonoidHom.zero_apply, toMul_zero, Units.val_one, div_one]

end

theorem weilPairing_nsmul_left_of_not_dvd (hS2 : S2) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {n : ℕ} (hn : ¬ p ∣ n) {A B : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n)
    (hB : B ∈ T.TorsionPreimageSubgroup n) (j : ℕ) : T.ee n (j • A) B = T.ee n A B ^ j := by
  obtain ⟨hbil, hlam, -⟩ := hS2 p K k Ω hp hU h T hT n hn
  induction j with
  | zero => rw [zero_smul, pow_zero]; exact (hlam B 0 hB T.Λ.zero_mem).2
  | succ j ih =>
    rw [succ_nsmul, (hbil _ _ _ ((T.TorsionPreimageSubgroup n).nsmul_mem hA j) hA hB).1, ih, pow_succ]

theorem pow_sec (hS0a : S0a) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} (hn : 2 ≤ n)
    {P : T.M} (hP : T.IsFixedOverSubfield L P) {f : T.M → Ω} (hf : f ∈ T.Sec L n P) (j : ℕ) :
    (fun X => f X ^ (j + 1)) ∈ T.Sec L ((j + 1) * n) ((j + 1) • P) := by
  induction j with
  | zero =>
    simp only [zero_add, pow_one, one_mul, one_smul]
    exact hf
  | succ j ih =>
    have h2 := (hS0a p K k Ω hp hU h T hT L hL).2.1 _ n _ P _ f
      (le_trans hn (Nat.le_mul_of_pos_left n (by omega))) hn (galoisFixed_nsmul₂ _ hP _) hP ih hf
    have e1 : (j + 1) * n + n = (j + 1 + 1) * n := by ring
    have e2 : (j + 1) • P + P = (j + 1 + 1) • P := by rw [succ_nsmul _ (j + 1)]
    rw [e1, e2] at h2
    have e3 : ((fun X => f X ^ (j + 1)) * f) = fun X => f X ^ (j + 1 + 1) := by
      funext X; simp [pow_succ]
    rw [e3] at h2
    exact h2

theorem sec_closed (hS0d : S0d) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} (hn : 2 ≤ n)
    {P : T.M} (hP : T.IsFixedOverSubfield L P) {v : T.M → Ω} (hv : v ∈ Submodule.span L (T.Sec L n P)) :
    v ∈ T.Sec L n P := by
  obtain ⟨h0, hadd, hsm⟩ := hS0d p K k Ω hp hU h T hT L hL n P hn hP
  induction hv using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd _ _ hx hy
  | smul r x _ hx =>
    rw [PadicSections.G.EigenvectorScalar.lsmul_eq]
    exact hsm _ r.2 _ hx

end PadicSections.G.SectionProductClosure₂

end
