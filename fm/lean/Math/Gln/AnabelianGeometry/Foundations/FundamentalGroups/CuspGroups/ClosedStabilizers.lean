import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.Defs

noncomputable section

namespace PadicSections
namespace G

open B

theorem isClosed_twStab {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} [Algebra.IsIntegral L (twT k L A l S)]
    (W : towerPlace k L A l S) : IsClosed (twStab W : Set (towerGaloisGroup₂ k L A l S)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  have hex : ∃ a, ¬ (σ a ∈ W.1 ↔ a ∈ W.1) := not_forall.mp hσ
  obtain ⟨a, ha⟩ := hex
  refine ⟨{τ | τ a = σ a}, ?_, ?_, rfl⟩
  · intro τ hτ hτs
    apply ha
    have hτ' : τ a = σ a := hτ
    rw [← hτ']
    exact hτs a
  · have ho := stabilizer_isOpen_of_isIntegral (K := L) (L := twT k L A l S) a
    have e : {τ : towerGaloisGroup₂ k L A l S | τ a = σ a} =
        (fun τ => σ⁻¹ * τ) ⁻¹' (MulAction.stabilizer (towerGaloisGroup₂ k L A l S) a : Set (towerGaloisGroup₂ k L A l S)) := by
      ext τ
      simp only [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
        AlgEquiv.smul_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
      constructor
      · intro h; rw [h]; exact σ.symm_apply_apply a
      · intro h
        calc τ a = σ (σ.symm (τ a)) := (σ.apply_symm_apply _).symm
          _ = σ a := by rw [h]
    rw [e]
    exact ho.preimage (continuous_const_mul _)

theorem map_twStab_placeComap {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} {F : Type} [Group F] (ρ : towerGaloisGroup₂ k L A l S →* F)
    (τ : towerGaloisGroup₂ k L A l S) (q : towerPlace k L A l S) :
    (twStab (ConjugatePlaceStabilizer.placeComap τ q)).map ρ = ((twStab q).map ρ).comap (MulAut.conj (ρ τ)).toMonoidHom := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := (mem_twStab_placeComap_iff τ x q).mp hx
    refine ⟨τ * x * τ⁻¹, hx', ?_⟩
    simp [map_mul, map_inv, MulAut.conj_apply]
  · intro hy
    obtain ⟨z, hz, hzy⟩ := hy
    refine ⟨τ⁻¹ * z * τ, ?_, ?_⟩
    · apply (mem_twStab_placeComap_iff τ _ q).mpr
      have e : τ * (τ⁻¹ * z * τ) * τ⁻¹ = z := by group
      rw [e]; exact hz
    · have hzy' : ρ z = ρ τ * y * (ρ τ)⁻¹ := hzy
      simp only [map_mul, map_inv, hzy']
      group

end G
end PadicSections
