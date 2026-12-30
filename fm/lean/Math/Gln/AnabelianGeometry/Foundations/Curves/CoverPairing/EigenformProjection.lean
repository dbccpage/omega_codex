import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.IsotypicPartStatements
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.CharacterProjectionVanishing
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.CartierIterates
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Orthogonality
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.CharacterPower
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.ReductionToPairing

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

namespace CharacterProjectionEigenfunction

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem isCharacterEigenvector_sum {Cm : Cv k Ω} {G : Type} [CommGroup G] [Fintype G] (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (χ' : G →* Ωˣ) (h : Cm.F) :
    IsCharacterEigenvector ρ χ' (∑ g : G, (((χ' g)⁻¹ : Ωˣ) : Ω) • ρ g h) := by
  intro g'
  calc ρ g' (∑ g : G, (((χ' g)⁻¹ : Ωˣ) : Ω) • ρ g h)
      = ∑ g : G, (((χ' g)⁻¹ : Ωˣ) : Ω) • ρ (g' * g) h := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_smul, map_mul, AlgEquiv.mul_apply]
    _ = ∑ x : G, (((χ' (g'⁻¹ * x))⁻¹ : Ωˣ) : Ω) • ρ x h :=
        Fintype.sum_equiv (Equiv.mulLeft g') _ _ (fun g => by simp)
    _ = ((χ' g' : Ωˣ) : Ω) • ∑ g : G, (((χ' g)⁻¹ : Ωˣ) : Ω) • ρ g h := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_smul]
        congr 1
        simp [map_mul, map_inv, mul_inv, mul_comm]

theorem charId {G : Type} [CommGroup G] [Fintype G] (l : ℕ) [Fact l.Prime] (s : ℕ)
    (χ χ' : G →* Ωˣ) (hs : 1 ≤ s) (ho : orderOf χ = l ^ s)
    (hG0 : ((Fintype.card G : ℕ) : Ω) ≠ 0)
    (hsum : ∑ g : G, (rm l s χ g : Ω) * ((χ' g : Ωˣ) : Ω) = (Fintype.card G : Ω)) :
    ∃ b : ℕ, ¬ l ∣ b ∧ χ' = χ ^ b := by
  have hc : ∀ a b : G, ((χ' (a * b) : Ωˣ) : Ω) = ((χ' a : Ωˣ) : Ω) * ((χ' b : Ωˣ) : Ω) := by
    intro a b; simp
  obtain ⟨hker, h, hh1, hh2⟩ := trivial_on_ker_of_ramanujan_sum_eq_card l s χ hs ho (fun g => ((χ' g : Ωˣ) : Ω)) hc hG0 hsum
  obtain ⟨b, hb⟩ := exists_eq_character_pow_of_ker χ (fun g => ((χ' g : Ωˣ) : Ω)) hc hker
  refine ⟨b, ?_, ?_⟩
  · rintro ⟨b', rfl⟩
    apply hh2
    have : ((χ h : Ωˣ) : Ω) ^ l = 1 := by rw [← Units.val_pow_eq_pow_val, hh1, Units.val_one]
    show ((χ' h : Ωˣ) : Ω) = 1
    rw [hb h, pow_mul, this, one_pow]
  · ext g
    rw [hb g, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]

theorem eh_eq_sum_smul_of_eg {Cm : Cv k Ω} (Δm : CoordinateDerivation₂ Cm) {G : Type} [CommGroup G] [Fintype G]
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (hsh : ∀ g h, Δm.sh (ρ g) h = ρ g h) (ε : G → ℤ) (χ' : G →* Ωˣ)
    (h : Cm.F) (hE : IsCharacterEigenvector ρ χ' h) :
    Δm.eh ρ ε h = (∑ g : G, (ε g : Ω) * ((χ' g : Ωˣ) : Ω)) • h := by
  unfold CoordinateDerivation₂.eh
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hsh, hE g, ← Int.cast_smul_eq_zsmul Ω, smul_smul]

theorem proj_comm {Cm : Cv k Ω} {G : Type} [CommGroup G] [Fintype G] (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (ψ : G →* Ωˣ) (x : Cm.F) (g₀ : G) :
    ∑ g : G, (((ψ g)⁻¹ : Ωˣ) : Ω) • ρ g (ρ g₀ x) =
      ((ψ g₀ : Ωˣ) : Ω) • ∑ g : G, (((ψ g)⁻¹ : Ωˣ) : Ω) • ρ g x := by
  rw [← isCharacterEigenvector_sum ρ ψ x g₀, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul, mul_comm]

end CharacterProjectionEigenfunction

theorem nonzeroIsotypicCharacterExists_of (hAu0 : CurveAutomorphismProperties) : NonzeroIsotypicCharacterExists := by
  intro p k Ω _ _ _ hp hU l _ hl C C' Cm Cm' hC hC' hCm hCm' Δ Δ' G G' _ _ _ _ φ hφ hG' j j' ρ ρ'
    hCov hCov' χ s hs ho Δm Δm' hΔm hΔm' A₀ B₀ hne hPQ
  haveI : IsAlgClosed Ω := hU.2.2.1
  haveI : CharP k p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨hcG, hcG'⟩ := not_dvd_card_of_injective p l hp (Fact.out : l.Prime) hl φ hφ hG'
  have hG0 : ((Fintype.card G : ℕ) : Ω) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Ω p]; exact hcG
  have hG0' : ((Fintype.card G' : ℕ) : Ω) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Ω p]; exact hcG'
  have ht : ∀ g, ρ g Δm.t₀ = Δm.t₀ := fun g => by
    rw [hΔm]; exact ((hCov.2.2.2.2 (j Δ.t₀)).1 ⟨Δ.t₀, rfl⟩) g
  have ht' : ∀ g, ρ' g Δm'.t₀ = Δm'.t₀ := fun g => by
    rw [hΔm']; exact ((hCov'.2.2.2.2 (j' Δ'.t₀)).1 ⟨Δ'.t₀, rfl⟩) g
  have hsh : ∀ g h, Δm.sh (ρ g) h = ρ g h := fun g h => sh_eq_apply_of_fixes_coordinate Δm (ρ g) (ht g) h
  have hsh' : ∀ g h, Δm'.sh (ρ' g) h = ρ' g h := fun g h => sh_eq_apply_of_fixes_coordinate Δm' (ρ' g) (ht' g) h
  have hOm : ∀ g, ∀ h ∈ Δm.FormsWithBoundedPoles 0, ρ g h ∈ Δm.FormsWithBoundedPoles 0 := by
    intro g h hh; rw [← hsh]; exact (hAu0 p k k Ω hp hU Cm hCm.1 Δm (ρ g) (hCov.2.2.2.1 g)).1 h hh
  have hOm' : ∀ g, ∀ h ∈ Δm'.FormsWithBoundedPoles 0, ρ' g h ∈ Δm'.FormsWithBoundedPoles 0 := by
    intro g h hh; rw [← hsh']; exact (hAu0 p k k Ω hp hU Cm' hCm'.1 Δm' (ρ' g) (hCov'.2.2.2.1 g)).1 h hh
  obtain ⟨-, -, hA3, hB4, hA5, hB6⟩ := hPQ
  have hAeq : ∀ (g : G) (h : Δm.FormsWithBoundedPoles 0),
      ((A₀ ⟨ρ g h, hOm g h h.2⟩ : Δm'.FormsWithBoundedPoles 0) : Cm'.F) = ρ' (φ g) (A₀ h) := by
    intro g h
    rw [hA3 g h ⟨ρ g h, hOm g h h.2⟩ (hsh g h).symm]
    exact hsh' (φ g) _
  have hBeq : ∀ (g : G) (η : Δm'.FormsWithBoundedPoles 0),
      ((B₀ ⟨ρ' (φ g) η, hOm' (φ g) η η.2⟩ : Δm.FormsWithBoundedPoles 0) : Cm.F) = ρ g (B₀ η) := by
    intro g η
    rw [hB4 g η ⟨ρ' (φ g) η, hOm' (φ g) η η.2⟩ (hsh' (φ g) η).symm]
    exact hsh g _
  rcases hne with hA | hB
  · obtain ⟨h₀, hh₀⟩ : ∃ h₀, A₀ h₀ ≠ 0 := by
      by_contra hc; push_neg at hc; exact hA (LinearMap.ext hc)
    obtain ⟨χ', hχ'⟩ : ∃ χ' : G →* Ωˣ,
        ∑ g : G, (((χ' g)⁻¹ : Ωˣ) : Ω) • ρ' (φ g) ((A₀ h₀ : Δm'.FormsWithBoundedPoles 0) : Cm'.F) ≠ 0 := by
      by_contra hc; push_neg at hc
      apply hh₀
      have := apply_one_eq_zero_of_character_projections hG0 (fun g => ρ' (φ g) ((A₀ h₀ : Δm'.FormsWithBoundedPoles 0) : Cm'.F)) hc
      simp only [map_one, AlgEquiv.one_apply] at this
      exact Subtype.ext this
    let hs0 : Δm.FormsWithBoundedPoles 0 := ∑ g : G, (((χ' g)⁻¹ : Ωˣ) : Ω) • (⟨ρ g h₀, hOm g h₀ h₀.2⟩ : Δm.FormsWithBoundedPoles 0)
    have hcs : (hs0 : Cm.F) = ∑ g : G, (((χ' g)⁻¹ : Ωˣ) : Ω) • ρ g h₀ := by
      simp [hs0, Submodule.coe_sum]
    have hAs : ((A₀ hs0 : Δm'.FormsWithBoundedPoles 0) : Cm'.F) =
        ∑ g : G, (((χ' g)⁻¹ : Ωˣ) : Ω) • ρ' (φ g) ((A₀ h₀ : Δm'.FormsWithBoundedPoles 0) : Cm'.F) := by
      simp only [hs0, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, hAeq]
    have hAs0 : ((A₀ hs0 : Δm'.FormsWithBoundedPoles 0) : Cm'.F) ≠ 0 := by rw [hAs]; exact hχ'
    have hEg : IsCharacterEigenvector ρ χ' (hs0 : Cm.F) := by rw [hcs]; exact CharacterProjectionEigenfunction.isCharacterEigenvector_sum ρ χ' h₀
    have heh := CharacterProjectionEigenfunction.eh_eq_sum_smul_of_eg Δm ρ hsh (rm l s χ) χ' _ hEg
    set σ := ∑ g : G, (rm l s χ g : Ω) * ((χ' g : Ωˣ) : Ω) with hσ
    have h5 := hA5 hs0 (σ • hs0) (by rw [Submodule.coe_smul, heh])
    have hσc : σ = (Fintype.card G : Ω) := by
      rw [map_smul] at h5
      have h6 : (σ - (Fintype.card G : Ω)) • ((A₀ hs0 : Δm'.FormsWithBoundedPoles 0) : Cm'.F) = 0 := by
        rw [sub_smul, ← Submodule.coe_smul, h5, Submodule.coe_smul_of_tower, Nat.cast_smul_eq_nsmul,
          sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h6).resolve_right hAs0)
    obtain ⟨b, hb, hχb⟩ := CharacterProjectionEigenfunction.charId l s χ χ' hs ho hG0 (hσ ▸ hσc)
    set x : Cm'.F := ((A₀ hs0 : Δm'.FormsWithBoundedPoles 0) : Cm'.F) with hx
    obtain ⟨ψ, hψ⟩ : ∃ ψ : G' →* Ωˣ, ∑ g : G', (((ψ g)⁻¹ : Ωˣ) : Ω) • ρ' g x ≠ 0 := by
      by_contra hc; push_neg at hc
      apply hAs0
      have := apply_one_eq_zero_of_character_projections hG0' (fun g => ρ' g x) hc
      simpa using this
    have hρx : ∀ g : G, ρ' (φ g) x = ((χ' g : Ωˣ) : Ω) • x := by
      intro g
      rw [hx, ← hAeq g hs0]
      have hsub : (⟨ρ g hs0, hOm g hs0 hs0.2⟩ : Δm.FormsWithBoundedPoles 0) = ((χ' g : Ωˣ) : Ω) • hs0 :=
        Subtype.ext (by rw [Submodule.coe_smul]; exact hEg g)
      rw [hsub, map_smul, Submodule.coe_smul]
    have hψφ : ψ.comp φ = χ' := by
      refine MonoidHom.ext fun g => Units.ext ?_
      have e1 := CharacterProjectionEigenfunction.proj_comm ρ' ψ x (φ g)
      have e2 : ∑ g' : G', (((ψ g')⁻¹ : Ωˣ) : Ω) • ρ' g' (ρ' (φ g) x) =
          ((χ' g : Ωˣ) : Ω) • ∑ g' : G', (((ψ g')⁻¹ : Ωˣ) : Ω) • ρ' g' x := by
        rw [hρx g, Finset.smul_sum]
        refine Finset.sum_congr rfl fun g' _ => ?_
        rw [map_smul, smul_comm]
      rw [e1] at e2
      exact smul_left_injective Ω hψ e2
    refine ⟨ψ, b, hb, by rw [hψφ, hχb], Or.inl ⟨hs0, hψφ ▸ hEg, ?_⟩⟩
    simp only [hsh']
    exact hψ
  · obtain ⟨η₀, hη₀⟩ : ∃ η₀, B₀ η₀ ≠ 0 := by
      by_contra hc; push_neg at hc; exact hB (LinearMap.ext hc)
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : G' →* Ωˣ,
        ∑ g : G', (((ψ' g)⁻¹ : Ωˣ) : Ω) •
          ((B₀ (⟨ρ' g η₀, hOm' g η₀ η₀.2⟩ : Δm'.FormsWithBoundedPoles 0) : Δm.FormsWithBoundedPoles 0) : Cm.F) ≠ 0 := by
      by_contra hc; push_neg at hc
      apply hη₀
      have := apply_one_eq_zero_of_character_projections hG0'
        (fun g => ((B₀ (⟨ρ' g η₀, hOm' g η₀ η₀.2⟩ : Δm'.FormsWithBoundedPoles 0) : Δm.FormsWithBoundedPoles 0) : Cm.F)) hc
      have e : (⟨ρ' 1 η₀, hOm' 1 η₀ η₀.2⟩ : Δm'.FormsWithBoundedPoles 0) = η₀ := Subtype.ext (by simp)
      simp only [e] at this
      exact Subtype.ext this
    let η : Δm'.FormsWithBoundedPoles 0 := ∑ g : G', (((ψ' g)⁻¹ : Ωˣ) : Ω) • (⟨ρ' g η₀, hOm' g η₀ η₀.2⟩ : Δm'.FormsWithBoundedPoles 0)
    have hcη : (η : Cm'.F) = ∑ g : G', (((ψ' g)⁻¹ : Ωˣ) : Ω) • ρ' g η₀ := by
      simp [η, Submodule.coe_sum]
    have hBη : ((B₀ η : Δm.FormsWithBoundedPoles 0) : Cm.F) ≠ 0 := by
      simp only [η, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
      exact hψ'
    have hEη : IsCharacterEigenvector ρ' ψ' (η : Cm'.F) := by rw [hcη]; exact CharacterProjectionEigenfunction.isCharacterEigenvector_sum ρ' ψ' η₀
    have hEB : IsCharacterEigenvector ρ (ψ'.comp φ) ((B₀ η : Δm.FormsWithBoundedPoles 0) : Cm.F) := by
      intro g
      rw [← hBeq g η]
      have hsub : (⟨ρ' (φ g) η, hOm' (φ g) η η.2⟩ : Δm'.FormsWithBoundedPoles 0) = ((ψ' (φ g) : Ωˣ) : Ω) • η :=
        Subtype.ext (by rw [Submodule.coe_smul]; exact hEη (φ g))
      rw [hsub, map_smul, Submodule.coe_smul]
      rfl
    have heh := CharacterProjectionEigenfunction.eh_eq_sum_smul_of_eg Δm ρ hsh (rm l s χ) (ψ'.comp φ) _ hEB
    have h6 := hB6 η
    rw [heh, ← Nat.cast_smul_eq_nsmul Ω] at h6
    have hσc : ∑ g : G, (rm l s χ g : Ω) * (((ψ'.comp φ) g : Ωˣ) : Ω) = (Fintype.card G : Ω) :=
      smul_left_injective Ω hBη h6
    obtain ⟨b, hb, hχb⟩ := CharacterProjectionEigenfunction.charId l s χ (ψ'.comp φ) hs ho hG0 hσc
    have hl' : l.Prime := Fact.out
    refine ⟨ψ'⁻¹, b * (l ^ s - 1), ?_, ?_, Or.inr ⟨η, by rw [inv_inv]; exact hEη, fun h => hBη (by rw [h]; rfl)⟩⟩
    · intro h
      rcases (Nat.Prime.dvd_mul hl').mp h with h | h
      · exact hb h
      · have h1 : l ∣ l ^ s := dvd_pow_self l (by omega)
        have h2 : l ∣ l ^ s - (l ^ s - 1) := Nat.dvd_sub h1 h
        have h3 : l ^ s - (l ^ s - 1) = 1 := by
          have : 1 ≤ l ^ s := Nat.one_le_pow _ _ hl'.pos
          omega
        rw [h3] at h2
        exact hl'.one_lt.ne' (Nat.dvd_one.mp h2)
    · refine MonoidHom.ext fun g => ?_
      have hg : ψ' (φ g) = χ g ^ b := by simpa using DFunLike.congr_fun hχb g
      have hpow : χ g ^ (l ^ s) = 1 := by
        rw [← ho, ← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply]
      rw [MonoidHom.comp_apply, MonoidHom.inv_apply, hg, MonoidHom.pow_apply]
      apply inv_eq_of_mul_eq_one_right
      have h1 : 1 ≤ l ^ s := Nat.one_le_pow _ _ hl'.pos
      rw [← pow_add, show b + b * (l ^ s - 1) = l ^ s * b by
        zify [h1]; ring]
      rw [pow_mul, hpow, one_pow]

end PadicSections.G.Mv
