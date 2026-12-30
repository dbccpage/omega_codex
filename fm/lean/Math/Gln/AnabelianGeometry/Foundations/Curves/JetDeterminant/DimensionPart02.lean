import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.CartierKernelDimension

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def VDetDim_Psi [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p C) (t : F)
    (hS : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (hdt : dd (k := k) t ≠ 0) : KaehlerDifferential k F →ₗ[k] KaehlerDifferential k F where
  toFun ω := (VDetDim_Q t hS (C ω)) ^ p • (t ^ (p - 1) • dd (k := k) t)
  map_add' ω η := by
    have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
    have : Fact p.Prime := ⟨hp⟩
    rw [map_add, VDetDim_Q_add t hS hdt, add_pow_char, add_smul]
  map_smul' c ω := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
    have h1 : c • ω = (algebraMap k F r) ^ p • ω := by rw [← map_pow, hr, algebraMap_smul]
    rw [h1, hC.semi, VDetDim_Q_smul t hS hdt, mul_pow, ← map_pow, hr, RingHom.id_apply, mul_smul,
      algebraMap_smul]

theorem VDetDim_Psi_apply [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p C) (t : F)
    (hS : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (hdt : dd (k := k) t ≠ 0) (ω : KaehlerDifferential k F) :
    VDetDim_Psi hp C hC t hS hdt ω = (VDetDim_Q t hS (C ω)) ^ p • (t ^ (p - 1) • dd (k := k) t) :=
  rfl

theorem VDetDim_Psi_eq_zero [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p C) (t : F) (ht0 : t ≠ 0)
    (hS : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (hdt : dd (k := k) t ≠ 0) (ω : KaehlerDifferential k F)
    (h : VDetDim_Psi hp C hC t hS hdt ω = 0) : C ω = 0 := by
  rw [VDetDim_Psi_apply] at h
  have h2 : t ^ (p - 1) • dd (k := k) t ≠ 0 := smul_ne_zero (pow_ne_zero _ ht0) hdt
  have h3 := (smul_eq_zero.1 h).resolve_right h2
  have h4 : VDetDim_Q t hS (C ω) = 0 := pow_eq_zero_iff hp.ne_zero |>.1 h3
  rw [VDetDim_Q_spec t hS (C ω), h4, zero_smul]

end G
end PadicSections
