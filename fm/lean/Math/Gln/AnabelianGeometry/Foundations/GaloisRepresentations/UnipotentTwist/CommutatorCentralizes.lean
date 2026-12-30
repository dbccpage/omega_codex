import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnipotentTwist.CoprimalityContradiction
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismMatrix
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem Gk_mul_of_Gk {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {σ σ' : Au l} (h : IsIsometryFixingField k σ) (h' : IsIsometryFixingField k σ') : IsIsometryFixingField k (σ * σ') :=
  ⟨fun z => by show ‖σ (σ' z)‖ = ‖z‖; rw [h.1, h'.1], fun c hc => by show σ (σ' c) = c; rw [h'.2 c hc, h.2 c hc]⟩

theorem galoisSubgroup_inv_mem {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField k σ) : IsIsometryFixingField k σ⁻¹ :=
  ⟨fun z => by
    have := h.1 (σ.symm z)
    rw [σ.apply_symm_apply] at this
    exact this.symm, fun c hc => by
    show σ.symm c = c
    rw [σ.symm_apply_eq]
    exact (h.2 c hc).symm⟩

theorem LtL_As_grp {H : Type} [Group H] (a b z : H) (ha : a * z = z * a ∨ z * a * z = a)
    (hb : b * z = z * b ∨ z * b * z = b) : a * b * a⁻¹ * b⁻¹ * z = z * (a * b * a⁻¹ * b⁻¹) := by
  have key : ∀ g : H, (g * z = z * g ∨ z * g * z = g) → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ g * z * g⁻¹ = z ^ e ∧ g⁻¹ * z * g = z ^ e := by
    intro g hg
    rcases hg with h | h
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · rw [h, zpow_one, mul_inv_cancel_right]
      · rw [zpow_one, mul_assoc, ← h, inv_mul_cancel_left]
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · rw [zpow_neg_one]
        calc g * z * g⁻¹ = g * z * (z * g * z)⁻¹ := by rw [h]
          _ = z⁻¹ := by group
      · rw [zpow_neg_one]
        calc g⁻¹ * z * g = (z * g * z)⁻¹ * z * g := by rw [h]
          _ = z⁻¹ := by group
  obtain ⟨ea, hea, ha1, ha2⟩ := key a ha
  obtain ⟨eb, heb, hb1, hb2⟩ := key b hb
  have conjpow : ∀ (g : H) (n : ℤ), g * z ^ n * g⁻¹ = (g * z * g⁻¹) ^ n := fun g n => by
    rw [← MulAut.conj_apply, ← MulAut.conj_apply, map_zpow]
  have conjpow' : ∀ (g : H) (n : ℤ), g⁻¹ * z ^ n * g = (g⁻¹ * z * g) ^ n := fun g n => by
    have := conjpow g⁻¹ n
    rwa [inv_inv] at this
  have hγ : a * b * a⁻¹ * b⁻¹ * z * (a * b * a⁻¹ * b⁻¹)⁻¹ = z := by
    have e1 : a * b * a⁻¹ * b⁻¹ * z * (a * b * a⁻¹ * b⁻¹)⁻¹ = a * (b * (a⁻¹ * (b⁻¹ * z * b) * a) * b⁻¹) * a⁻¹ := by group
    rw [e1, hb2, conjpow', ha2, ← zpow_mul, conjpow, hb1, ← zpow_mul, conjpow, ha1, ← zpow_mul]
    have : ea * eb * eb * ea = 1 := by rcases hea with rfl | rfl <;> rcases heb with rfl | rfl <;> norm_num
    rw [show ea * (eb * (ea * eb)) = ea * eb * eb * ea by ring, this, zpow_one]
  calc a * b * a⁻¹ * b⁻¹ * z = (a * b * a⁻¹ * b⁻¹ * z * (a * b * a⁻¹ * b⁻¹)⁻¹) * (a * b * a⁻¹ * b⁻¹) := by group
    _ = z * (a * b * a⁻¹ * b⁻¹) := by rw [hγ]


theorem LtL_As_comm {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : Ω →+* ℂ_[l])
    (k₀ : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (hAc : Ac j k₀ τ) (ζ : ConstantPreservingAut₃ Ω F)
    (hpm : ∀ σ, IsIsometryFixingField k₀ σ → (τ σ).σ * ζ.σ = ζ.σ * (τ σ).σ ∨ ζ.σ * (τ σ).σ * ζ.σ = (τ σ).σ) (σ σ' : Au l)
    (hσ : IsIsometryFixingField k₀ σ) (hσ' : IsIsometryFixingField k₀ σ') :
    Commute ((Pic.push (τ (σ * σ' * σ⁻¹ * σ'⁻¹))).toIntLinearMap : Module.End ℤ (Pic Ω F))
      ((Pic.push ζ).toIntLinearMap : Module.End ℤ (Pic Ω F)) := by
  have h1 : IsIsometryFixingField k₀ (1 : Au l) := ⟨fun z => rfl, fun c _ => rfl⟩
  have hτ1 : (τ 1).σ = 1 := by
    have := hAc.mul 1 1 h1 h1
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have hτinv : ∀ s, IsIsometryFixingField k₀ s → (τ s⁻¹).σ = ((τ s).σ)⁻¹ := fun s hs => by
    have := hAc.mul s s⁻¹ hs (galoisSubgroup_inv_mem hs)
    rw [mul_inv_cancel, hτ1] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  have hγ : (τ (σ * σ' * σ⁻¹ * σ'⁻¹)).σ = (τ σ).σ * (τ σ').σ * ((τ σ).σ)⁻¹ * ((τ σ').σ)⁻¹ := by
    have g1 := Gk_mul_of_Gk hσ hσ'
    have g2 := Gk_mul_of_Gk g1 (galoisSubgroup_inv_mem hσ)
    rw [hAc.mul _ _ g2 (galoisSubgroup_inv_mem hσ'), hAc.mul _ _ g1 (galoisSubgroup_inv_mem hσ), hAc.mul _ _ hσ hσ',
      hτinv σ hσ, hτinv σ' hσ']
  have hc : (τ (σ * σ' * σ⁻¹ * σ'⁻¹)).σ * ζ.σ = ζ.σ * (τ (σ * σ' * σ⁻¹ * σ'⁻¹)).σ := by
    rw [hγ]; exact LtL_As_grp _ _ _ (hpm σ hσ) (hpm σ' hσ')
  have hu : PadicSections.V.CPDesc_comp (τ (σ * σ' * σ⁻¹ * σ'⁻¹)) ζ = PadicSections.V.CPDesc_comp ζ (τ (σ * σ' * σ⁻¹ * σ'⁻¹)) := by
    have e : (PadicSections.V.CPDesc_comp (τ (σ * σ' * σ⁻¹ * σ'⁻¹)) ζ).σ = (PadicSections.V.CPDesc_comp ζ (τ (σ * σ' * σ⁻¹ * σ'⁻¹))).σ := hc
    cases h₁ : PadicSections.V.CPDesc_comp (τ (σ * σ' * σ⁻¹ * σ'⁻¹)) ζ
    cases h₂ : PadicSections.V.CPDesc_comp ζ (τ (σ * σ' * σ⁻¹ * σ'⁻¹))
    rw [h₁, h₂] at e
    simp only at e
    subst e
    rfl
  have p1 := ArtinSchreierPicard.pic_push_of_eq_mul (τ (σ * σ' * σ⁻¹ * σ'⁻¹)) ζ (PadicSections.V.CPDesc_comp (τ (σ * σ' * σ⁻¹ * σ'⁻¹)) ζ) rfl
  have p2 := ArtinSchreierPicard.pic_push_of_eq_mul ζ (τ (σ * σ' * σ⁻¹ * σ'⁻¹)) (PadicSections.V.CPDesc_comp ζ (τ (σ * σ' * σ⁻¹ * σ'⁻¹))) rfl
  rw [hu] at p1
  show _ * _ = _ * _
  refine LinearMap.ext fun x => ?_
  have := congrArg (fun F => F x) (p1.symm.trans p2)
  simpa using this

theorem commutatorTwistNotUnipotent_of_unipotentTwistProperty (hIL : CoverLatticeStatement) (hL1 : UnipotentTwistProperty) : CommutatorTwistNotUnipotent := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0 hIc hg0
    Pp p σ σ' J hPm hPp hp hpl hσ hσ' hIr hIn hWm gE hLf
  by_contra hcon
  push Not at hcon
  obtain ⟨-, hOnK, -, hζt, hζk, hζpm, m, q, hz', -, hφ, hpq⟩ := id hSc
  obtain ⟨s, z, hsz, hILh⟩ := hL1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0
    hIc hg0 σ σ' hσ hσ' hIn hWm gE hLf hcon m hz'
  obtain ⟨hAc, hNl, hτt, hSr, n, u, u', N, hBl⟩ := hGc
  obtain ⟨c, hc⟩ := hIL l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ (σ * σ' * σ⁻¹ * σ'⁻¹) ζ
    ((Polynomial.X : Polynomial ℤ) ^ l ^ m - 1) p J gE s z n u u' N hAc hNl.1 hIn hWm hSr hBl hOnK hζt
    (hτt _ hIn.1) hp hpl hζk hLf hsz hILh
  refine coprimalityContradiction_holds l (Pic Ω F) ((Pic.push (τ (σ * σ' * σ⁻¹ * σ'⁻¹))).toIntLinearMap)
    ((Pic.push ζ).toIntLinearMap) (ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J) Pp q m p hp
    (LtL_As_comm b.j k₀ τ hAc ζ hζpm σ σ' hσ hσ') (hpq Pp hPp).2 ⟨c, hc⟩ fun c' => ?_
  obtain ⟨x, N', hx, hPx, hnot⟩ := hIr c'
  refine ⟨x, N', hx, ?_, hnot⟩
  rw [← hφ]
  exact hPx

end PadicSections.G.LocalCurveModels
