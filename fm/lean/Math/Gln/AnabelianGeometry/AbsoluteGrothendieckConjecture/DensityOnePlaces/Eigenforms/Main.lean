import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Eigenforms.FormsOfWholeGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Eigenforms.RestrictionKernel

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.LocalLinesDensityOne
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section

theorem eigenformsInRestrictionField_of_inputs (p : ℕ) [Fact p.Prime] (hF : Forms_Cut p) (hT : ProfiniteSurfaceGroupLocal.OpenSubgroupProPQuotientType p) (hUp : ProfiniteSurfaceGroupLocal.Up_Cut)
    (malnormal_quotientKernel : ProfiniteSurfaceGroupLocal.Mal_Cut p) (hSt : ProfiniteSurfaceGroupLocal.Step_Cut p) (hSub : ProfiniteSurfaceGroupLocal.Sub_Cut) : EigenformsInRestrictionField p := by
  intro hp k _ _ E _ _ _ _ _ _ pr ε m x ι x' KK _ _ ac t y M hM hcl hc hs hx hP _ hA hTw hW l hl
  have : CompactSpace (Gam pr p ι) := isCompact_iff_compactSpace.1 hcl.isCompact
  obtain ⟨w, ⟨u0, w0, w0'⟩, w1, w2, ⟨W, w3, w4⟩, w5, w6⟩ := hW l hl
  let j : (prT pr p ι).ker →* E := pr.ker.subtype.comp kt
  have hj : Continuous j := continuous_subtype_val.comp continuous_padicRestrictionKerMap
  have jk : ∀ f : (prT pr p ι).ker, j f ∈ pr.ker := fun f => (kt f).2
  have hUn : (Uab pr M).Normal := ⟨fun u hu e => ⟨(inferInstance : pr.ker.Normal).conj_mem _ hu.1 e, fun l' hl' => by
    obtain ⟨a, ha⟩ := MarkedExtensions.gr_chi (pr e) M
    rw [MarkedExtensions.gr_conj hM hl' ha hu.1, hu.2 l' hl', mul_zero]⟩⟩
  have jp : ∀ (c : Fin (m + 3)) (f : (prT pr p ι).ker), j (f * x' c ^ (M : ℕ) * f⁻¹) = j f * x c ^ (M : ℕ) * (j f)⁻¹ :=
    fun c f => by rw [map_mul, map_mul, map_inv, map_pow, show j (x' c) = x c from hx c]
  obtain ⟨g0, r0, r1, r2, r3⟩ := exists_eigenforms_wholeGroup (U := (Uab pr M).comap j) hF hT hUp malnormal_quotientKernel hSt hSub hp isOpen_univ hc hs hP
    ⟨(AbelianCover.isOpen_characterKernel₂ hM).preimage continuous_padicRestrictionKerMap, fun e u hu => hUn.conj_mem _ hu (e : E × padicAbsGaloisGroup p).1⟩ hA hTw.tr hTw.act_fixes_t
    (w1 := fun f => w (j f)) ⟨ks ⟨u0, w0.1⟩, w0, w0'⟩ (w1.comp hj.continuousOn fun _ h => h)
    (fun u hu v hv => by simp only [map_mul]; exact w2 _ hu _ hv) ⟨W, w3, fun e he u hu => w4 e he _ hu⟩ M.pos
    fun c f => ⟨by
      show j _ ∈ Uab pr M
      rw [jp]; exact hUn.conj_mem _ (AbelianCover.pow_mem_characterKernel (hM.mem c)) _, by
      show w (j _) = 0
      rw [jp]; exact w5 c _ (jk f)⟩
  refine ⟨g0, r0, r1, r2, fun g hg => ?_⟩
  have := r3 ⟨g, Subtype.ext hg⟩ (ι (ε M) ^ (l (g : E × padicAbsGaloisGroup p).1).val) fun u hu => by
    rw [map_pow]
    exact w6 _ (AbelianCover.gm_ker g hg) _ hu
  rwa [map_pow] at this

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
