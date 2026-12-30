import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.GenericVanishing
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem eq_zero_on_p0_of_cofinite_df {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : IsFunField κ F)
    (φ : Pic κ F →+ Pic κ F) (Qs : HPlace κ F) (hφ : ∀ᶠ W in Filter.cofinite, φ (df W Qs) = 0) :
    ∀ x ∈ P0 κ F, φ x = 0 := by
  have hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have hdeg1 : ∀ V : HPlace κ F, V.deg = 1 := (PadicSections.V.CBaseT_base κ F hF).2.2.2.2.2.1
  have hfin := Filter.eventually_cofinite.1 hφ
  set S := hfin.toFinset
  have key : ∀ D : HDiv κ F, (∀ V ∈ D.support, V ∉ S) →
      φ ((QuotientAddGroup.mk D : Pic κ F) - degHom κ F D • QuotientAddGroup.mk (Finsupp.single Qs 1)) = 0 := by
    intro D
    induction D using Finsupp.induction with
    | zero => intro _; simp
    | single_add V b D hV hb ih =>
      intro hS
      have hVS : V ∉ S := hS V (by rw [Finsupp.support_single_add hV hb]; exact Finset.mem_cons.2 (Or.inl rfl))
      have hDS : ∀ V' ∈ D.support, V' ∉ S := fun V' h =>
        hS V' (by rw [Finsupp.support_single_add hV hb]; exact Finset.mem_cons.2 (Or.inr h))
      have hVφ : φ (df V Qs) = 0 := by
        by_contra h
        exact hVS (hfin.mem_toFinset.2 h)
      have e : (QuotientAddGroup.mk (Finsupp.single V b + D) : Pic κ F) -
          degHom κ F (Finsupp.single V b + D) • QuotientAddGroup.mk (Finsupp.single Qs 1) =
          b • df V Qs + ((QuotientAddGroup.mk D : Pic κ F) - degHom κ F D • QuotientAddGroup.mk (Finsupp.single Qs 1)) := by
        rw [map_add, QuotientAddGroup.mk_add, show Finsupp.single V b = b • Finsupp.single V 1 from
          (Finsupp.smul_single_one V b).symm, map_zsmul, PadicSections.B.TranslateDifferenceClass.deg_single, hdeg1, Nat.cast_one, smul_eq_mul,
          mul_one, QuotientAddGroup.mk_zsmul, df, QuotientAddGroup.mk_sub, add_smul, smul_sub]
        abel
      rw [e, map_add, map_zsmul, hVφ, smul_zero, zero_add, ih hDS]
  intro x hx
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hD0 : D.deg = 0 := deg_eq_zero_of_mk_mem_p0 hF D hx
  obtain ⟨h, E, hh, hE, hES⟩ := PadicSections.K.moving_lemma_curve κ F hF D S
  have hEP : E ∈ Prin κ F := ⟨h, hh, hE⟩
  have hE0 : degHom κ F E = 0 := hDeg κ F hF E hEP
  have hmk : (QuotientAddGroup.mk (D + E) : Pic κ F) = QuotientAddGroup.mk D := by
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff E).2 hEP, add_zero]
  have hdeg : degHom κ F (D + E) = 0 := by rw [map_add, hE0, add_zero]; exact hD0
  have := key (D + E) (fun V hV hVS => (Finsupp.mem_support_iff.1 hV) (hES V hVS))
  rw [hdeg, zero_smul, sub_zero, hmk] at this
  exact this

end PadicSections.G.LocalCurveModels
