import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Degree

noncomputable section

namespace PadicSections
namespace G

open ConstantDegreeTransfer in
theorem kummerPullBackTransport_holds : KummerPullBackTransport := by
  intro p _ E _ M K' _ φ Φ hcomp th h
  obtain ⟨j', y', hbij, hring, hy, hg⟩ := h
  have hφ : Set.BijOn φ (HE.kSet (K := K') p) (HE.kSet (K := E) p) := by
    refine ⟨fun c hc => (kSet_iff (φ := φ) c).1 hc, φ.injective.injOn, fun c hc => ?_⟩
    exact ⟨φ.symm c, (kSet_iff (φ := φ) _).2 (by simpa using hc), by simp⟩
  refine ⟨fun x => φ (j' x), φ y', hφ.comp hbij, ?_, ?_, ?_⟩
  · intro x hx x' hx'
    obtain ⟨h1, h2⟩ := hring x hx x' hx'
    exact ⟨by simp only; rw [h1, map_add], by simp only; rw [h2, map_mul]⟩
  · intro hk
    exact hy ((kSet_iff (φ := φ) y').2 hk)
  · intro g hgb
    have hgg : Φ (Φ.symm g) = g := MulEquiv.apply_symm_apply Φ g
    have hb' : ((⟨Φ.symm g, Subgroup.mem_top _⟩ : (⊤ : Subgroup (HE.GK K'))) : HE.GK K') ∈
        HE.barPart (K := K') p ⊤ := by
      refine ⟨Subgroup.mem_top _, ?_⟩
      rw [triv_iff hcomp, hgg]
      exact hgb.2
    obtain ⟨hfix, hk⟩ := hg _ hb'
    have hth : ((th.comp Φ.toMonoidHom).comp (⊤ : Subgroup (HE.GK K')).subtype)
        ⟨Φ.symm g, Subgroup.mem_top _⟩ = th g := by
      simp
    have hact : ∀ x : HE.Cl K', φ ((Φ.symm g) x) = (g : HE.GK E) (φ x) := by
      intro x; rw [hcomp, hgg]
    refine ⟨?_, ?_⟩
    · have := hact y'
      simp only at hfix
      rw [hfix] at this
      exact this.symm
    · intro c hc n hn hpn w w' hw hw'
      have hw'' : (φ.symm w') ^ n = y' - j' c := by
        apply φ.injective
        rw [map_pow, RingEquiv.apply_symm_apply, hw', map_sub]
      have := hk c hc n hn hpn w (φ.symm w') hw hw''
      rw [hth] at this
      simp only
      rw [this]
      show φ ((Φ.symm g) (φ.symm w') / φ.symm w') = _
      rw [map_div₀, hact, RingEquiv.apply_symm_apply]

end G
end PadicSections
