import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.KrullTopology

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem same_act {W KM : Fld} {e : ℕ} {κ : AbsGaloisRat → ZMod e} (hadd : ∀ a ∈ Gal W, ∀ b ∈ Gal W, κ (a * b) = κ a + κ b)
    (hker : ∀ k ∈ Gal W, κ k = 0 → k ∈ Gal KM) {a b : AbsGaloisRat} (ha : a ∈ Gal W) (hb : b ∈ Gal W) (hab : κ a = κ b) :
    ∀ y ∈ KM, a y = b y := by
  have h1 : κ 1 = 0 := by
    have := hadd 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at this
    exact left_eq_add.mp this
  have hinv : κ b⁻¹ = -κ b := by
    have := hadd b hb b⁻¹ (inv_mem hb)
    rw [mul_inv_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have h0 : κ (b⁻¹ * a) = 0 := by rw [hadd _ (inv_mem hb) _ ha, hinv, hab, neg_add_cancel]
  have hk := mem_Gal.mp (hker _ (mul_mem (inv_mem hb) ha) h0)
  intro y hy
  have := hk y hy
  rw [AlgEquiv.mul_apply] at this
  have h2 := congrArg b this
  simpa using h2

theorem inf_KM_eq_base {F W KM Ω : Fld} [FiniteDimensional ℚ W] {p : ℕ} (hp : Odd p) (hFΩ : F ≤ Ω) (hSΩ : Stab F Ω)
    (hFW : F ≤ W) (hSW : Stab F W) (hFK : F ≤ KM) (hdis : Ω ⊓ W = F) (κ : AbsGaloisRat → ZMod p)
    (hadd : ∀ a ∈ Gal W, ∀ b ∈ Gal W, κ (a * b) = κ a + κ b) (hker : ∀ k ∈ Gal W, κ k = 0 → k ∈ Gal KM)
    {c0 : AbsGaloisRat} (hc0 : c0 ∈ Gal F) (hinvc : ∀ k ∈ Gal W, κ (c0 * k * c0⁻¹) = -κ k) : Ω ⊓ KM = F := by
  refine le_antisymm ?_ (le_inf hFΩ hFK)
  have hWF : Gal W ≤ Gal F := Gal_anti hFW
  have h1 : κ 1 = 0 := by
    have := hadd 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at this
    exact left_eq_add.mp this
  have hinv : ∀ b ∈ Gal W, κ b⁻¹ = -κ b := by
    intro b hb
    have := hadd b hb b⁻¹ (inv_mem hb)
    rw [mul_inv_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have key : ∀ k ∈ Gal W, ∀ x ∈ Ω ⊓ KM, k x = x := by
    intro k hk x hx
    obtain ⟨hc, hcΩ, hcW⟩ := surj hFΩ hSW hdis c0 hc0
    set k1 := hc⁻¹ * c0 with hk1
    have hk1W : k1 ∈ Gal W := mem_Gal.mpr fun w hw => by
      rw [hk1, AlgEquiv.mul_apply, hcW w hw]; simp
    have hconjW : c0 * k * c0⁻¹ ∈ Gal W := Gal_conj hSW hc0 hk
    have e1 : (c0 * k * c0⁻¹) x = k⁻¹ x :=
      same_act hadd hker hconjW (inv_mem hk) (by rw [hinvc k hk, hinv k hk]) x hx.2
    have hyp373 : c0 = hc * k1 := by rw [hk1]; group
    have hxΩ : ∀ g ∈ Gal F, g x ∈ Ω := fun g hg => hSΩ g hg x hx.1
    have e2 : (c0 * k * c0⁻¹) x = (k1 * k * k1⁻¹) x := by
      have hinvx : hc⁻¹ x = x := mem_Gal.mp (inv_mem hcΩ) x hx.1
      have hin : (k1 * k * k1⁻¹) x ∈ Ω :=
        hxΩ _ (mul_mem (mul_mem (hWF hk1W) (hWF hk)) (inv_mem (hWF hk1W)))
      rw [hyp373, mul_inv_rev]
      simp only [AlgEquiv.mul_apply] at hin ⊢
      rw [hinvx, mem_Gal.mp hcΩ _ hin]
    have e3 : (k1 * k * k1⁻¹) x = k x := by
      refine same_act hadd hker (mul_mem (mul_mem hk1W hk) (inv_mem hk1W)) hk ?_ x hx.2
      rw [hadd _ (mul_mem hk1W hk) _ (inv_mem hk1W), hadd _ hk1W _ hk, hinv _ hk1W]
      ring
    have hsq : k * k ∈ MulAction.stabilizer AbsGaloisRat x := by
      show (k * k) • x = x
      rw [AlgEquiv.smul_def, AlgEquiv.mul_apply]
      have : k x = k⁻¹ x := by rw [← e3, ← e2, e1]
      rw [this]; simp
    have hp' : k ^ p ∈ MulAction.stabilizer AbsGaloisRat x := by
      have hkp : k ^ p ∈ Gal KM := by
        apply hker _ (pow_mem hk p)
        have : ∀ n : ℕ, κ (k ^ n) = n • κ k := by
          intro n
          induction n with
          | zero => simp [h1]
          | succ n ih => rw [pow_succ, hadd _ (pow_mem hk n) _ hk, ih, succ_nsmul]
        rw [this, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      show (k ^ p) • x = x
      rw [AlgEquiv.smul_def]
      exact mem_Gal.mp hkp x hx.2
    obtain ⟨j, rfl⟩ := hp
    have hj : (k * k) ^ j ∈ MulAction.stabilizer AbsGaloisRat x := pow_mem hsq j
    have : k = ((k * k) ^ j)⁻¹ * k ^ (2 * j + 1) := by
      rw [pow_succ, pow_mul, pow_two]; group
    have hk' : k ∈ MulAction.stabilizer AbsGaloisRat x := this ▸ mul_mem (inv_mem hj) hp'
    have := hk'
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    exact this
  intro x hx
  apply mem_of_fix
  intro g hg
  obtain ⟨h, hh, hgh⟩ := surj hFΩ hSW hdis g hg
  have hkW : h⁻¹ * g ∈ Gal W := mem_Gal.mpr fun w hw => by
    rw [AlgEquiv.mul_apply, hgh w hw]; simp
  have : g = h * (h⁻¹ * g) := by group
  rw [this, AlgEquiv.mul_apply, key _ hkW x hx, mem_Gal.mp hh x hx.1]

end ArtinGaloisProofs.b1_omega
