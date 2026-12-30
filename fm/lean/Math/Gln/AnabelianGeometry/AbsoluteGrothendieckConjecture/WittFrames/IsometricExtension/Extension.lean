import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IsometricExtension.Factorization
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IsometricExtension.AlgebraicallyClosed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IsometricExtension.MatchingPoint

namespace AbsoluteGrothendieck.WittFrames.IsometricExtension
noncomputable section
open Polynomial

variable {E₁ K : Type} [NormedField E₁] [NormedField K]

theorem all_mem [IsUltrametricDist E₁] [IsUltrametricDist K] {M : Subring (E₁ × K)} (hM : IsIsometricSubring M)
    (hmax : ∀ H : Subring (E₁ × K), IsIsometricSubring H → M ≤ H → H ≤ M) (D : Subfield E₁)
    (hD : ∀ x : E₁, x ∈ D ↔ ∃ y : K, (x, y) ∈ M) [IsAlgClosed D] (hsph : IsSphericallyCompleteSeq K) (hfull : Full K)
    (hres : ∀ y : E₁, ‖y‖ ≤ 1 → ∃ x : E₁, x ∈ D ∧ ‖y - x‖ < 1) (z : E₁) : z ∈ D := by
  by_contra hz
  let ψ : D →+* K := isometricSubfieldHom hM D (fun x hx => (hD x).1 hx)
  have hψ : ∀ d : D, ‖ψ d‖ = ‖(d : E₁)‖ := fun d => fn_norm hM ((hD d).1 d.2)
  obtain ⟨y', hy'⟩ := point D ψ hψ hsph hfull hres z hz
  have hF := ex_fac D E₁ K D.subtype ψ z y' (fun x => (hψ x).symm) hy'
  let H' : Subring (E₁ × K) := ((eval₂RingHom D.subtype z).prod (eval₂RingHom ψ y')).range
  have hiso : IsIsometricSubring H' := by
    rintro _ ⟨P, rfl⟩; exact hF P
  have hle : M ≤ H' := by
    intro p hp
    have hx : p.1 ∈ D := (hD _).2 ⟨p.2, hp⟩
    refine ⟨C ⟨p.1, hx⟩, Prod.ext ?_ ?_⟩
    · show (C (⟨p.1, hx⟩ : D)).eval₂ D.subtype z = p.1
      rw [eval₂_C]; rfl
    · show (C (⟨p.1, hx⟩ : D)).eval₂ ψ y' = p.2
      rw [eval₂_C]; exact fn_eq hM hp
  have hzy : (z, y') ∈ M := by
    apply hmax H' hiso hle
    refine ⟨X, Prod.ext ?_ ?_⟩
    · show (X : D[X]).eval₂ D.subtype z = z
      rw [eval₂_X]
    · show (X : D[X]).eval₂ ψ y' = y'
      rw [eval₂_X]
  exact hz ((hD z).2 ⟨y', hzy⟩)

theorem ex_of (hU : Uniqueness₂) : ExtensionStatement := by
  intro E₁ _ _ _ _ K _ G hBig hGiso hGres
  have := hBig.ultra
  have := hBig.completeSpace₂
  have := hBig.alg
  obtain ⟨M, hGM, hMmax⟩ := zorn_le_nonempty₀ {H : Subring (E₁ × K) | G ≤ H ∧ IsIsometricSubring H}
    (fun c hcs hc y hy => by
      refine ⟨sSup c, ⟨(hcs hy).1.trans (le_sSup hy), fun x hx => ?_⟩, fun t ht => le_sSup ht⟩
      rw [← SetLike.mem_coe, Subring.coe_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn,
        Set.mem_iUnion₂] at hx
      obtain ⟨t, ht, hxt⟩ := hx
      exact (hcs ht).2 x hxt) G ⟨le_rfl, hGiso⟩
  have hM : IsIsometricSubring M := hMmax.1.2
  have hmax : ∀ H : Subring (E₁ × K), IsIsometricSubring H → M ≤ H → H ≤ M :=
    fun H h1 h2 => hMmax.2 ⟨hGM.trans h2, h1⟩ h2
  have hinv : ∀ p : E₁ × K, p ∈ M → p.1 ≠ 0 → (p.1⁻¹, p.2⁻¹) ∈ M :=
    fun p hp h0 => inv_mem hM hmax hp h0
  let D : Subfield E₁ := dom hinv
  have hD : ∀ x : E₁, x ∈ D ↔ ∃ y : K, (x, y) ∈ M := fun x => Iff.rfl
  have hDcl : IsClosed (D : Set E₁) := dom_closed hM (closed_of_max hM hmax)
  have : IsAlgClosed D := alg_cl hU hM hmax D hD hDcl
  have hres : ∀ y : E₁, ‖y‖ ≤ 1 → ∃ x : E₁, x ∈ D ∧ ‖y - x‖ < 1 := by
    intro y hy
    obtain ⟨x, hx, hlt⟩ := hGres y hy
    exact ⟨x.1, ⟨x.2, hGM hx⟩, hlt⟩
  have hall : ∀ x : E₁, ∃ y : K, (x, y) ∈ M :=
    fun x => (hD x).1 (all_mem hM hmax D hD hBig.sph hBig.full hres x)
  refine ⟨isometricTotalHom hM hall, fun x => fn_norm hM (hall x), fun x hx => fn_eq hM (hGM hx)⟩

end
end AbsoluteGrothendieck.WittFrames.IsometricExtension
