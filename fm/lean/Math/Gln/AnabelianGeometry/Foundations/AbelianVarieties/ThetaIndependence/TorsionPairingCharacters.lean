import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.PairingCharacterSum

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)

theorem torsionPairing_ne_zero₂ (n : ℕ) (A B : T.M) : T.ee n A B ≠ 0 := by
  unfold ThetaVarietyData.ee
  have h1 : ∀ y X : T.M, T.χx y X ≠ 0 := by
    intro y X; unfold ThetaVarietyData.χx; split_ifs
    · exact Units.ne_zero _
    · exact one_ne_zero
  exact div_ne_zero (h1 _ _) (h1 _ _)

def chr (m : ℕ) (b : T.M)
    (hmul1 : ∀ A A' : T.M, A ∈ T.TorsionPreimageSubgroup m → A' ∈ T.TorsionPreimageSubgroup m → T.ee m (A + A') b = T.ee m A b * T.ee m A' b) :
    Multiplicative ↥(T.TorsionPreimageSubgroup m) →* Ω where
  toFun c := T.ee m ((Multiplicative.toAdd c : ↥(T.TorsionPreimageSubgroup m)) : T.M) b
  map_one' := by
    have h0 := hmul1 0 0 (T.TorsionPreimageSubgroup m).zero_mem (T.TorsionPreimageSubgroup m).zero_mem
    simp only [add_zero] at h0
    have hne := torsionPairing_ne_zero₂ T m 0 b
    have : T.ee m 0 b * (T.ee m 0 b - 1) = 0 := by rw [mul_sub, mul_one, ← h0, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · simpa using (sub_eq_zero.1 h)
  map_mul' x y := by
    simp only [toAdd_mul, AddSubgroup.coe_add]
    exact hmul1 _ _ (Multiplicative.toAdd x).2 (Multiplicative.toAdd y).2

theorem char_sum (m : ℕ) (b : T.TorsionQuotient m → T.M)
    (hb : ∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x)
    (hmul1 : ∀ A A' B, A ∈ T.TorsionPreimageSubgroup m → A' ∈ T.TorsionPreimageSubgroup m → B ∈ T.TorsionPreimageSubgroup m →
      T.ee m (A + A') B = T.ee m A B * T.ee m A' B)
    (hmul2 : ∀ A B B', A ∈ T.TorsionPreimageSubgroup m → B ∈ T.TorsionPreimageSubgroup m → B' ∈ T.TorsionPreimageSubgroup m →
      T.ee m A (B + B') = T.ee m A B * T.ee m A B')
    (hdiag : ∀ A ∈ T.TorsionPreimageSubgroup m, T.ee m A A = 1)
    (hnd : ∀ A ∈ T.TorsionPreimageSubgroup m, (∀ B ∈ T.TorsionPreimageSubgroup m, T.ee m A B = 1) → A ∈ T.Λ)
    [Fintype (T.TorsionQuotient m)] (w : T.TorsionQuotient m → Ω)
    (hw : ∀ c ∈ T.TorsionPreimageSubgroup m, ∑ x, w x * T.ee m c (b x) = 0) : ∀ x, w x = 0 := by
  have hbm : ∀ x, b x ∈ T.TorsionPreimageSubgroup m := fun x => (hb x).1
  let χ : T.TorsionQuotient m → (Multiplicative ↥(T.TorsionPreimageSubgroup m) →* Ω) := fun x =>
    chr T m (b x) (fun A A' hA hA' => hmul1 A A' (b x) hA hA' (hbm x))
  have hinj : Function.Injective χ := by
    intro x y hxy
    have hval : ∀ c ∈ T.TorsionPreimageSubgroup m, T.ee m c (b x) = T.ee m c (b y) := by
      intro c hc
      have := congrArg (fun φ : Multiplicative ↥(T.TorsionPreimageSubgroup m) →* Ω => φ (Multiplicative.ofAdd ⟨c, hc⟩)) hxy
      simpa [χ, chr] using this
    have hd : b x - b y ∈ T.TorsionPreimageSubgroup m := (T.TorsionPreimageSubgroup m).sub_mem (hbm x) (hbm y)
    have h1 : ∀ c ∈ T.TorsionPreimageSubgroup m, T.ee m c (b x - b y) = 1 := by
      intro c hc
      have e := hmul2 c (b y) (b x - b y) hc (hbm y) hd
      rw [add_sub_cancel, hval c hc] at e
      have hne := torsionPairing_ne_zero₂ T m c (b y)
      have : T.ee m c (b y) * (T.ee m c (b x - b y) - 1) = 0 := by
        rw [mul_sub, mul_one, ← e, sub_self]
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hne
      · exact sub_eq_zero.1 h
    have h2 : ∀ c ∈ T.TorsionPreimageSubgroup m, T.ee m (b x - b y) c = 1 := by
      intro c hc
      have hs := hdiag _ ((T.TorsionPreimageSubgroup m).add_mem hd hc)
      rw [hmul1 _ _ _ hd hc ((T.TorsionPreimageSubgroup m).add_mem hd hc), hmul2 _ _ _ hd hd hc,
        hmul2 _ _ _ hc hd hc, hdiag _ hd, hdiag _ hc, h1 c hc] at hs
      simpa using hs
    have hΛ := hnd _ hd h2
    obtain ⟨hx, ex⟩ := hb x
    obtain ⟨hy, ey⟩ := hb y
    rw [← ex, ← ey, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have : -(b x) + b y = -(b x - b y) := by abel
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    rw [this]
    exact T.Λ.neg_mem hΛ
  have hli := (linearIndependent_monoidHom (Multiplicative ↥(T.TorsionPreimageSubgroup m)) Ω).comp χ hinj
  rw [Fintype.linearIndependent_iff] at hli
  apply hli
  funext c
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
  have := hw _ (Multiplicative.toAdd c).2
  simpa [χ, chr] using this

end PadicSections.G.PairingCharacterSum
