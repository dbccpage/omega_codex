import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Properties
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

theorem inverseLimitAuxStatement_of_auxProperty (h : TeichmullerAuxProperty) : InverseLimitAuxStatement := fun I _ a z hz hc => h I a z hz fun g hg => hc g hg

private theorem commute_inv_mul_of_conj_eq {H : Type} [Group H] {X Y W : H} (h : X * W * X⁻¹ = Y * W * Y⁻¹) :
    Commute (Y⁻¹ * X) W := by
  change Y⁻¹ * X * W = W * (Y⁻¹ * X)
  calc Y⁻¹ * X * W = Y⁻¹ * (X * W * X⁻¹) * X := by group
    _ = Y⁻¹ * (Y * W * Y⁻¹) * X := by rw [h]
    _ = W * (Y⁻¹ * X) := by group

theorem gaugePushforward_of_premises (hcf : InverseLimitAuxStatement) (hup : Up) : GaugePushforward := by
  intro m B hS I J _ j a a' b b'
  have : Finite J := Finite.of_injective j j.injective
  have fill : ∀ x : M I, ∀ h ∈ ProfiniteFundamentalGroup (fg j x), ∃ g ∈ ProfiniteFundamentalGroup x, h = B J (profinitePathMap (fg j) g) := by
    intro x h hh
    rw [mem_Pi] at hh
    obtain ⟨h0, hh0, rfl⟩ := (hS.bij J (fg j x) (fg j x)).surjOn hh
    obtain ⟨g, hg, rfl⟩ := hup I J j x x hh0
    exact ⟨g, mem_Pi.2 hg, rfl⟩
  have ovd : ∀ x : M I, ∃ d ∈ ProfiniteFundamentalGroup (fg j x), ∀ c, GaugeLiesOver B j x c (profinitePathMap (fg j) c * d) := by
    intro x
    obtain ⟨d, hd, hdB⟩ := hS.forgetAux I J j x
    refine ⟨d, hd, fun c g hg => ?_⟩
    simp only [tr, map_mul, map_inv, hdB g hg]
    group
  refine ⟨fun c hc => ?_, fun c hc d hd c' hc' d' hd' hov hov' p hp => ?_, fun c' hc' => ?_⟩
  · obtain ⟨d, hd, hov⟩ := ovd a
    have h1 : profinitePathMap (fg j) c * d ∈ P (fg j a) (fg j a') := P.mul (P.map (fg j) hc) (mem_Pi.1 hd)
    refine ⟨profinitePathMap (fg j) c * d, ⟨h1, hov c⟩, ?_⟩
    rintro c₂ ⟨hc₂, hov₂⟩
    have hz : c₂⁻¹ * (profinitePathMap (fg j) c * d) ∈ ProfiniteFundamentalGroup (fg j a) := mem_Pi.2 (P.mul (P.inv hc₂) h1)
    have := hcf J (fg j a) _ hz fun h hh => by
      obtain ⟨g, hg, rfl⟩ := fill a h hh
      have e1 := hov c g hg
      have e2 := hov₂ g hg
      unfold tr at e1 e2
      rw [e1] at e2
      exact commute_inv_mul_of_conj_eq e2
    exact inv_mul_eq_one.1 this
  · have hX : profinitePathMap (fg j) (tr B c d p) ∈ P (fg j a') (fg j b') :=
      P.map (fg j) (P.mul (P.mul hd ((hS.bij I a b).mapsTo hp)) (P.inv hc))
    have hY : tr B c' d' (profinitePathMap (fg j) p) ∈ P (fg j a') (fg j b') :=
      P.mul (P.mul hd' ((hS.bij J (fg j a) (fg j b)).mapsTo (P.map (fg j) hp))) (P.inv hc')
    have hz := mem_Pi.2 (P.mul (P.inv hY) hX)
    have := hcf J (fg j a') _ hz fun h hh => by
      have hh' : c'⁻¹ * h * c' ∈ ProfiniteFundamentalGroup (fg j a) :=
        mem_Pi.2 (P.mul (P.mul (P.inv hc') (mem_Pi.1 hh)) hc')
      obtain ⟨g, hg, hge⟩ := fill a _ hh'
      have hW : h = c' * B J (profinitePathMap (fg j) g) * c'⁻¹ := by rw [← hge]; group
      rw [hW]
      apply commute_inv_mul_of_conj_eq
      have hpg : p * g * p⁻¹ ∈ ProfiniteFundamentalGroup b := mem_Pi.2 (P.mul (P.mul hp (mem_Pi.1 hg)) (P.inv hp))
      have e_a := hov g hg
      have e_b := hov' _ hpg
      unfold tr at e_a e_b ⊢
      conv_lhs => rw [← e_a]
      simp only [map_mul, map_inv, mul_assoc, mul_inv_rev, inv_inv,
        inv_mul_cancel_left] at e_b ⊢
      exact e_b
    exact (inv_mul_eq_one.1 this).symm
  · obtain ⟨d, hd, hov⟩ := ovd a
    obtain ⟨c, hc, hce⟩ := hup I J j a a' (P.mul hc' (P.inv (mem_Pi.1 hd)))
    refine ⟨c, hc, ?_⟩
    have := hov c
    rwa [hce, inv_mul_cancel_right] at this

end PadicSections.GrothendieckTeichmullerTheory
