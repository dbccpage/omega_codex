import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.FiniteLevelVectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.CuspFormCentralCharacter
open ArtinGaloisProofs.F8B_cen
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def ccH {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) : (RamanujanSelberg.Ad F)ˣ →* ℂ where
  toFun := cc φ g0
  map_one' := cc_one h0
  map_mul' := cc_mul h h0

theorem cc_le {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) (z : (RamanujanSelberg.Ad F)ˣ) :
    ‖cc φ g0 z‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := h.bdd
  have hp : 0 < ‖φ g0‖ := norm_pos_iff.2 h0
  by_contra hx
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖φ g0‖) (not_le.1 hx)
  have e := cc_spec h h0 (z ^ k) g0
  have e2 : cc φ g0 (z ^ k) = cc φ g0 z ^ k := map_pow (ccH h h0) z k
  have := hC (RamanujanSelberg.blockScalarDiagonal n (z ^ k) * g0)
  rw [e, e2, norm_mul, norm_pow] at this
  rw [div_lt_iff₀ hp] at hk
  linarith

theorem cc_norm {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) (z : (RamanujanSelberg.Ad F)ˣ) :
    ‖cc φ g0 z‖ = 1 := by
  have e : cc φ g0 z⁻¹ * cc φ g0 z = 1 := by
    rw [← cc_mul h h0, inv_mul_cancel, cc_one h0]
  have e' : ‖cc φ g0 z⁻¹‖ * ‖cc φ g0 z‖ = 1 := by rw [← norm_mul, e, norm_one]
  have a := cc_le h h0 z
  have b := cc_le h h0 z⁻¹
  nlinarith [norm_nonneg (cc φ g0 z), norm_nonneg (cc φ g0 z⁻¹)]

end ArtinGaloisProofs.CuspFormCentralCharacter

open ArtinGaloisProofs.F8B_cen ArtinGaloisProofs.CuspFormCentralCharacter in
theorem ArtinGalois.AutomorphicHeckeAnalysis.SpanCentralCharacter.unitaryCentralCharacterOfSatake_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpanCentralCharacter.UnitaryCentralCharacterOfSatake := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpanCentralCharacter.UnitaryCentralCharacterOfSatake
  intro k _ _ N f f' H z
  let Q : (RamanujanSelberg.G k N → ℂ) → Prop := fun ψ => RamanujanSelberg.IsCuspForm ψ ∧
    ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u f a ∧ RamanujanSelberg.Sat u f' a → RamanujanSelberg.Sat u ψ a
  have hS : ArtinGalois.Aut.SatakeSpan f ⊔ ArtinGalois.Aut.SatakeSpan f' ≤ Submodule.span ℂ {ψ | Q ψ} := by
    refine sup_le (Submodule.span_le.2 fun ψ hψ => Submodule.subset_span ?_)
      (Submodule.span_le.2 fun ψ hψ => Submodule.subset_span ?_)
    · obtain ⟨-, hc, hev⟩ := hψ
      exact ⟨hc, hev.mono fun u hu a ha => hu a ha.1⟩
    · obtain ⟨-, hc, hev⟩ := hψ
      exact ⟨hc, hev.mono fun u hu a ha => hu a ha.2⟩
  by_cases hex : ∃ φ, Q φ
  · obtain ⟨φ, hφ, hφs⟩ := hex
    obtain ⟨g0, h0⟩ := Function.ne_iff.1 hφ.ne
    refine ⟨cc φ g0 z, cc_norm hφ h0 z, fun ψ hψ => ?_⟩
    have hψ' := hS hψ
    clear hψ
    induction hψ' using Submodule.span_induction with
    | mem χ hχ =>
      obtain ⟨hc, hev⟩ := hχ
      obtain ⟨g1, h1⟩ := Function.ne_iff.1 hc.ne
      have hcom : ∀ᶠ u in cofinite, ∃ a, RamanujanSelberg.Sat u φ a ∧ RamanujanSelberg.Sat u χ a :=
        ((H.and hφs).and hev).mono fun u hu => hu.1.1.elim fun a ha => ⟨a, hu.1.2 a ha, hu.2 a ha⟩
      intro g
      rw [cc_eq hφ hc h0 h1 hcom z]
      exact cc_spec hc h1 z g
    | zero => intro g; simp
    | add x y _ _ hx hy =>
      intro g
      simp only [Pi.add_apply]
      rw [hx g, hy g, mul_add]
    | smul c x _ hx =>
      intro g
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hx g]
      ring
  · refine ⟨1, norm_one, fun ψ hψ g => ?_⟩
    have e : {ψ | Q ψ} = (∅ : Set (RamanujanSelberg.G k N → ℂ)) := Set.eq_empty_iff_forall_notMem.2 fun ψ h => hex ⟨ψ, h⟩
    have h0 := hS hψ
    rw [e, Submodule.span_empty, Submodule.mem_bot] at h0
    subst h0
    simp
