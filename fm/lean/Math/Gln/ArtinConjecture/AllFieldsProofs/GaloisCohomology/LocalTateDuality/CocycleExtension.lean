import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalTateDuality.DoubleDualInvariants
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGaloisProofs.TateDualityFromEuler
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem index_ne_zero {H : Subgroup (Γ p)} (hO : IsOpen (H : Set (Γ p))) : H.index ≠ 0 := by
  haveI := Subgroup.quotient_finite_of_isOpen H hO
  exact Subgroup.index_ne_zero_of_finite

theorem finrank_restrictedCocycles_euler (hE : @ArtinGalois.IwasawaControlTateDuality.TateEuler p _) {U : Type} [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U}
    (hO : IsOpen (H : Set (Γ p))) (hR : IsRep H ρ) (hd : 0 < Module.finrank (Qp p) U) :
    FiniteDimensional (Qp p) (RestrictedCocycles H ρ) ∧ Module.finrank (Qp p) (RestrictedCocycles H ρ) =
      H.index * Module.finrank (Qp p) U + Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ)) +
        Module.finrank (Qp p) U := by
  have e := hE H U ρ hO hR
  have hn := index_ne_zero hO
  have hpos : 0 < Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.H1 H ρ) := by
    rw [e]
    have : 0 < H.index * Module.finrank (Qp p) U := Nat.mul_pos (Nat.pos_of_ne_zero hn) hd
    omega
  haveI : FiniteDimensional (Qp p) (ArtinGalois.TateSenFontaineInputs.H1 H ρ) := Module.finite_of_finrank_pos hpos
  obtain ⟨hf, h2⟩ := finrank_restrictedCocycles_add_invariants hR
  refine ⟨hf, ?_⟩
  rw [e] at h2
  omega

section
variable {U : Type} [AddCommGroup U] [Module (Qp p) U]

def ext (ρ : Γ p → Module.End (Qp p) U) (c : Γ p → U) : Γ p → Module.End (Qp p) (U × Qp p) :=
  fun g => LinearMap.prod (ρ g ∘ₗ LinearMap.fst _ _ _ + (LinearMap.snd _ _ _).smulRight (c g)) (LinearMap.snd _ _ _)

theorem ext_apply (ρ : Γ p → Module.End (Qp p) U) (c : Γ p → U) (g : Γ p) (u : U) (x : Qp p) :
    ext ρ c g (u, x) = (ρ g u + x • c g, x) := rfl

theorem c_one {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U} (hR : IsRep H ρ) {c : Γ p → U}
    (hc : c ∈ Z1 H ρ) : c 1 = 0 := by
  have e := hc.1 1 H.one_mem 1 H.one_mem
  rw [mul_one, hR.one, Module.End.one_apply] at e
  have : c 1 + c 1 = c 1 + 0 := by rw [← e, add_zero]
  exact add_left_cancel this

theorem c_inv {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U} (hR : IsRep H ρ) {c : Γ p → U}
    (hc : c ∈ Z1 H ρ) {g : Γ p} (hg : g ∈ H) : c g⁻¹ = -ρ g⁻¹ (c g) := by
  have e := hc.1 g⁻¹ (H.inv_mem hg) g hg
  rw [inv_mul_cancel, c_one hR hc] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem isRep_ext {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U} (hR : IsRep H ρ) {c : Γ p → U}
    (hc : c ∈ Z1 H ρ) : IsRep H (ext ρ c) where
  one := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨u, x⟩ := v
    rw [ext_apply, hR.one, c_one hR hc, smul_zero, add_zero]; rfl
  mul a ha b hb := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨u, x⟩ := v
    rw [Module.End.mul_apply, ext_apply, ext_apply, ext_apply, hR.mul a ha b hb, hc.1 a ha b hb,
      Module.End.mul_apply, map_add, map_smul, smul_add]
    congr 1
    abel
  cont φ v := by
    obtain ⟨u, x⟩ := v
    let φ1 : Module.Dual (Qp p) U := φ ∘ₗ LinearMap.inl _ _ _
    have ex : ∀ g, φ (ext ρ c g (u, x)) = φ1 (ρ g u) + x * φ1 (c g) + φ (0, x) := by
      intro g
      have : ext ρ c g (u, x) = LinearMap.inl (Qp p) U (Qp p) (ρ g u) + x • LinearMap.inl (Qp p) U (Qp p) (c g) +
          ((0 : U), x) := by
        rw [ext_apply]; ext <;> simp
      rw [this, map_add, map_add, map_smul, smul_eq_mul]; rfl
    exact (((hR.cont φ1 u).add (continuousOn_const.mul (hc.2 φ1))).add continuousOn_const).congr fun g _ => ex g

end
end
end ArtinGaloisProofs.TateDualityFromEuler
