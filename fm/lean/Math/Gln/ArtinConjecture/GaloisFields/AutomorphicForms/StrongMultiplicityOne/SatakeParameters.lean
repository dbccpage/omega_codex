import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.StrongMultiplicityOneSatake₂
open DworkFamily.St (Fld)
open LocalCorrespondence (lf)

section gen
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem hecke_sum (v : RamanujanSelberg.Pl F) (ϖ : (v.adicCompletion F)ˣ) (hϖ : RamanujanSelberg.Unif v ϖ) {i : ℕ} (hi : i ≤ n)
    (f : RamanujanSelberg.G F n → ℂ) (g : RamanujanSelberg.G F n) :
    RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal i ϖ) f g = ∑ h ∈ ((RamanujanSelberg.hkL F n v).2.2.2 ϖ hϖ i hi).1.toFinset, f (g * RamanujanSelberg.finitePlaceEmbedding v h.out) :=
  finsum_mem_eq_finite_toFinset_sum _ _

theorem sat_add {v : RamanujanSelberg.Pl F} {f f' : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v f a) (h' : RamanujanSelberg.Sat v f' a) :
    RamanujanSelberg.Sat v (f + f') a := by
  refine ⟨h.1, fun k hk g => by simp [h.2.1 k hk g, h'.2.1 k hk g], fun ϖ hϖ i hi g => ?_⟩
  have e1 := h.2.2 ϖ hϖ i hi g
  have e2 := h'.2.2 ϖ hϖ i hi g
  rw [hecke_sum v ϖ hϖ hi] at e1 e2 ⊢
  simp only [Pi.add_apply, Finset.sum_add_distrib, e1, e2]
  ring

theorem sat_smul {v : RamanujanSelberg.Pl F} {f : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ} (c : ℂ) (h : RamanujanSelberg.Sat v f a) :
    RamanujanSelberg.Sat v (c • f) a := by
  refine ⟨h.1, fun k hk g => by simp [h.2.1 k hk g], fun ϖ hϖ i hi g => ?_⟩
  have e1 := h.2.2 ϖ hϖ i hi g
  rw [hecke_sum v ϖ hϖ hi] at e1 ⊢
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, e1]
  ring

theorem sat_zero {v : RamanujanSelberg.Pl F} {f : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v f a) :
    RamanujanSelberg.Sat v (0 : RamanujanSelberg.G F n → ℂ) a := by
  have := sat_smul 0 h
  simpa using this

theorem sat_span {φ ψ : RamanujanSelberg.G F n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) :
    ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a := by
  induction hψ using Submodule.span_induction with
  | mem x hx => exact hx.2.2
  | zero => exact Eventually.of_forall fun u a h => sat_zero h
  | add x y _ _ hx hy => exact (hx.and hy).mono fun u h a ha => sat_add (h.1 a ha) (h.2 a ha)
  | smul c x _ hx => exact hx.mono fun u h a ha => sat_smul c (h a ha)
end gen

variable {F : Fld} [NumberField F] {n : ℕ}

theorem sat_fwd (hn : 0 < n) {φ : RamanujanSelberg.G F n → ℂ} (hφ : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ)
    (hSm : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 → ArtinGalois.Fam.IsAlmostSphericalCuspForm ψ) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (hLk : RamanujanSelberg.Link φ π)
    (w : RamanujanSelberg.Pl F) (a : Multiset ℂ) (h : ArtinGalois.Fam.SatAt w φ a) : (π.loc w).Sph ∧ RamanujanSelberg.satR π w = a := by
  obtain ⟨ψ, hψ, hψ0, hsw⟩ := h
  have hcu := hSm ψ hψ hψ0
  obtain ⟨π', -, hL'⟩ : ∃ π' : AutomorphicRepresentationsGL.Cusp F (Fin n), π'.Unitary ∧ RamanujanSelberg.Link ψ π' := RamanujanSelberg.down F (mkF hn ψ hcu.1)
  have d' := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n ψ π' w hL').1 a hsw
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π u = RamanujanSelberg.satR π' u := by
    filter_upwards [hφ.2, sat_span hψ] with u hb h2
    obtain ⟨b, hb⟩ := hb
    exact ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n φ π u hLk).1 b hb).2.trans
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n ψ π' u hL').1 b (h2 b hb)).2.symm
  have sm := RamanujanSelberg.strongMultiplicityOneSatake_holds F n π π' hn hsat w
  exact ⟨sm.2.1.2 d'.1, sm.2.2.trans d'.2⟩

theorem satakeAt_of_spherical_component (hn : 0 < n) {φ : RamanujanSelberg.G F n → ℂ} (hφ : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (hLk : RamanujanSelberg.Link φ π)
    (w : RamanujanSelberg.Pl F) (hw : (π.loc w).Sph) : ArtinGalois.Fam.SatAt w φ (RamanujanSelberg.satR π w) := by
  obtain ⟨σ, hσ⟩ := loc_ex hn φ hφ.1 hφ.2 w
  obtain ⟨e0, he0⟩ := RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds hn hφ.2 hσ.2 π hLk
  let e : σ.V ≃ₗ[ℂ] (π.loc w).Y := e0
  have he : ∀ g (y : σ.V), e (σ.π g y) = (π.loc w).π g (e y) := he0
  obtain ⟨α, hα⟩ := ((RamanujanSelberg.satakeLocalComponentProperties_holds F n π w).2.2.1).1 hw
  have hsat := (RamanujanSelberg.satakeLocalComponentProperties_holds F n π w).2.2.2 α hα
  obtain ⟨y', hy'0, hy'⟩ := hα.1
  have hK := RamanujanSelberg.hkL F n w
  have hy'K : ∀ k ∈ RamanujanSelberg.KO w n, (π.loc w).π k y' = y' := fun k hk => hy' k (hK.1 ▸ hk)
  set y : σ.V := e.symm y' with hy
  have fix : ∀ k ∈ RamanujanSelberg.KO w n, σ.π k y = y := fun k hk => by
    apply e.injective
    rw [he, hy, e.apply_symm_apply]
    exact hy'K k hk
  obtain ⟨T, hT0, hTe, hTc⟩ := hσ.2
  have hker : LinearMap.ker T = ⊥ := by
    refine ((RegularReciprocity.WeilDeligneComparison₂.irred_of σ).2 (LinearMap.ker T) fun g ξ hξ => ?_).resolve_right fun h => hT0 ?_
    · rw [LinearMap.mem_ker] at hξ ⊢
      funext x
      rw [hTe, hξ]
      rfl
    · exact LinearMap.ext fun z => LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
  have hy0 : y ≠ 0 := fun h => hy'0 (by simpa [hy] using congrArg e h)
  have hψ0 : T y ≠ 0 := fun h => hy0 (by
    have : y ∈ LinearMap.ker T := h
    rw [hker] at this
    exact (Submodule.mem_bot ℂ).1 this)
  obtain ⟨hcusp, hae⟩ := hTc _ hψ0
  refine ⟨T y, Submodule.subset_span ⟨hφ.2, hcusp, hae⟩, hψ0, ?_⟩
  rw [hsat]
  refine ⟨by simp [AutomorphicRepresentationsGL.ms], fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [← hTe, fix k hk]
  · have hfin := (hK.2.2.2 ϖ hϖ i hi).1
    have hH := (hK.2.2.2 ϖ hϖ i hi).2 (π.loc w) α y' hα hy'K
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hH
    have hσH : ∑ h ∈ hfin.toFinset, σ.π h.out y =
        (((Real.sqrt (RamanujanSelberg.q w) : ℂ)) ^ (i * (n - i)) * (AutomorphicRepresentationsGL.ms α).esymm i) • y := by
      apply e.injective
      rw [map_sum, map_smul, hy, e.apply_symm_apply, ← hH]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [he, e.apply_symm_apply]
    rw [hecke_sum w ϖ hϖ hi]
    simp_rw [← hTe]
    rw [← Finset.sum_apply, ← map_sum, hσH, map_smul, Pi.smul_apply, smul_eq_mul]

end ArtinGaloisProofs.StrongMultiplicityOneSatake₂
