import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConductorOnSupport.Reduction
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConductorCarrier
open LocalCorrespondence (lf WD)

def stab {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (a : σ.V) : Subgroup (x.G n) where
  carrier := {g | σ.π g a = a}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *
    rw [hh, hg]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at *
    calc σ.π g⁻¹ a = σ.π g⁻¹ (σ.π g a) := by rw [hg]
      _ = a := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem exists_pair_ne {x : LocalCorrespondence.LF} {n : ℕ} (σ τ : LocalCorrespondence.Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (hB0 : B ≠ 0)
    (hB : ∀ g a b, B (σ.π g a) (τ.π g b) = B a b) (y : τ.V) (hy : y ≠ 0) : ∃ a, B a y ≠ 0 := by
  by_contra hno
  push Not at hno
  let R : Subrepresentation τ.π :=
    { toSubmodule := LinearMap.ker B.flip
      apply_mem_toSubmodule := by
        intro g z hz
        rw [LinearMap.mem_ker] at hz ⊢
        ext a
        have h1 := hB g (σ.π g⁻¹ a) z
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h1
        simp only [LinearMap.flip_apply, LinearMap.zero_apply]
        rw [h1]
        exact LinearMap.congr_fun hz (σ.π g⁻¹ a) }
  have hyR : y ∈ R.toSubmodule := by
    rw [LinearMap.mem_ker]; ext a; exact hno a
  have := τ.irr
  rcases IsSimpleOrder.eq_bot_or_eq_top R with h | h
  · have : y ∈ (⊥ : Subrepresentation τ.π).toSubmodule := h ▸ hyR
    exact hy ((Submodule.mem_bot ℂ).1 this)
  · apply hB0
    ext a b
    have hb : b ∈ R.toSubmodule := by rw [h]; exact Submodule.mem_top
    rw [LinearMap.mem_ker] at hb
    exact LinearMap.congr_fun hb a

theorem dual : ArtinGalois.AutomorphicHeckeAnalysis.CCDual := by
  intro x n σ τ U hUc ⟨B, hB0, hB⟩ ⟨y, hy0, hyU⟩
  obtain ⟨a, ha⟩ := exists_pair_ne σ τ B hB0 hB y hy0
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  let H := (stab σ a).subgroupOf U
  have hHo : IsOpen (H : Set U) := Subgroup.subgroupOf_isOpen U (stab σ a) (σ.smooth a)
  have : Finite (U ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
  have : Fintype (U ⧸ H) := Fintype.ofFinite _
  let f : U ⧸ H → σ.V := Quotient.lift (fun u : U => σ.π u a) (by
    intro u u' huu
    have h2 : u⁻¹ * u' ∈ H := QuotientGroup.leftRel_apply.1 huu
    have h3 : σ.π ((u⁻¹ * u' : U) : x.G n) a = a := h2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, Module.End.mul_apply] at h3
    calc σ.π u a = σ.π u (σ.π (u : x.G n)⁻¹ (σ.π u' a)) := by rw [h3]
      _ = σ.π u' a := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
  have hf : ∀ (u : U) (q : U ⧸ H), f (u • q) = σ.π u (f q) := by
    intro u q
    induction q using QuotientGroup.induction_on with
    | H z => simp [f, map_mul, Module.End.mul_apply]
  have hfB : ∀ q, B (f q) y = B a y := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H z =>
      show B (σ.π z a) y = B a y
      calc B (σ.π z a) y = B (σ.π z a) (τ.π z y) := by rw [hyU z z.2]
        _ = B a y := hB _ _ _
  refine ⟨∑ q, f q, ?_, ?_⟩
  · intro h0
    have : B (∑ q, f q) y = 0 := by rw [h0]; simp
    rw [map_sum, LinearMap.sum_apply] at this
    simp only [hfB, Finset.sum_const, Finset.card_univ] at this
    rw [nsmul_eq_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · have : 0 < Fintype.card (U ⧸ H) := Fintype.card_pos
      exact absurd h (by exact_mod_cast this.ne')
    · exact ha h
  · intro u hu
    rw [map_sum]
    simp_rw [← show ∀ q, f ((⟨u, hu⟩ : U) • q) = σ.π u (f q) from hf ⟨u, hu⟩]
    exact Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : U)) _ _ (fun q => rfl)

end ArtinGaloisProofs.ConductorCarrier
