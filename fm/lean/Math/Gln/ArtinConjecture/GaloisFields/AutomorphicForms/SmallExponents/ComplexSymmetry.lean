import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.ComplexPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.InfinitesimalCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.HeckeOperatorsAndLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
set_option autoImplicit false
open NumberField
open scoped Classical

namespace ArtinGaloisProofs.e_small
open AutomorphicRepresentationsGL

theorem complex_place_congr {k : CharactersWithLocalConditions.Fld} [NumberField k] (P : CP k → Prop) {w w' : InfinitePlace k} (e : w = w')
    (h : w.IsComplex) (h' : w'.IsComplex) : P ⟨w, h⟩ ↔ P ⟨w', h'⟩ := by
  subst e; rfl

theorem finite_under_star₂ {H : Type} [Group H] {S : Set H} {f : H → ℂ} (a : AutomorphicRepresentationsGL.IsRightTranslationFinite S f) : AutomorphicRepresentationsGL.IsRightTranslationFinite S (star f) := by
  let L : (H → ℂ) →ₛₗ[starRingEnd ℂ] (H → ℂ) := (starLinearEquiv ℂ).toLinearMap
  have : FiniteDimensional ℂ ((Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' S)).map L) :=
    Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 a).map L)
  unfold AutomorphicRepresentationsGL.IsRightTranslationFinite
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' S)).map L) ?_
  rw [Submodule.span_le]
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.mem_map.2 ⟨SymplecticTransfer.rt k f, Submodule.subset_span ⟨k, hk, rfl⟩, rfl⟩

theorem complexExponentSymmetry_of_correspondence (hpq : CyclicBaseChange.C.SmallParametersDetermined) (S : SupercuspidalCorrespondenceExists) : ComplexExponentSymmetry := by
  intro k _ n π hn u w
  obtain ⟨w, hw⟩ := w
  have e0 := InfinitePlace.mk_embedding w
  generalize hτ : w.embedding = τ0 at e0
  subst e0
  set τ1 := ComplexEmbedding.conjugate τ0 with hτ1
  have e1 : InfinitePlace.mk τ1 = InfinitePlace.mk τ0 := InfinitePlace.mk_conjugate_eq τ0
  have hr0 : ¬ (InfinitePlace.mk τ0).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hw
  have hr1 : ¬ (InfinitePlace.mk τ1).IsReal := by rwa [e1]
  have he0 : τ0 = (InfinitePlace.mk τ0).embedding := hτ.symm
  have he1 : τ1 ≠ (InfinitePlace.mk τ1).embedding := by
    rw [e1, hτ]; intro h; exact hr0 (InfinitePlace.isReal_mk_iff.2 h)
  let W : CP k := ⟨InfinitePlace.mk τ0, hw⟩
  have i0 : ∀ ρ : Cusp k (Fin n), ρ.inf τ0 = pz (ρ.parC W) := by
    intro ρ; unfold Cusp.inf; rw [dif_neg hr0, if_pos he0]
  have i1 : ∀ ρ : Cusp k (Fin n), ρ.inf τ1 = antiholomorphicExponents (ρ.parC W) := by
    intro ρ; unfold Cusp.inf; rw [dif_neg hr1, if_neg he1]
    exact congrArg antiholomorphicExponents ((complex_place_congr (fun V => ρ.parC V = ρ.parC W) e1 _ hw).2 rfl)
  have a0 : ∀ (f : RamanujanSelberg.GK k n → ℂ) l, RamanujanSelberg.HasInfCharProductModel τ0 f l → RamanujanSelberg.InfAt (jC W) f l := by
    intro f l h; unfold RamanujanSelberg.HasInfCharProductModel at h; rwa [dif_neg hr0, if_pos he0] at h
  have a1 : ∀ (f : RamanujanSelberg.GK k n → ℂ) l, RamanujanSelberg.HasInfCharProductModel τ1 f l → RamanujanSelberg.InfAt ((jC W).comp (RamanujanSelberg.cj n)) f l := by
    intro f l h; unfold RamanujanSelberg.HasInfCharProductModel at h; rw [dif_neg hr1, if_neg he1] at h
    exact (complex_place_congr (fun V => RamanujanSelberg.InfAt ((jC V).comp (RamanujanSelberg.cj n)) f l) e1 _ hw).1 h
  obtain ⟨ψ, hψ, h0⟩ := (LocalHarmonicAnalysis.flathAll k n π).ne
  have hbar := dual_eq_conj_of_unitary (TotallyRealFunctoriality.ArtinLocalParameters₃.bas S) (LocalCoefficients.Det.locP S) BaseChangeAndInduction.Main.strongMultiplicityOne_holds₃ π u
  have hψ' : star ψ ∈ π.dual.fin := ⟨by rw [hbar]; exact Submodule.subset_span ⟨ψ, hψ.1, rfl⟩, finite_under_star₂ hψ.2⟩
  have h0' : star ψ ≠ 0 := fun h => h0 (by simpa using congrArg star h)
  have A0 := a0 _ _ (TotallyRealModularity.EllipticConductor.IntertwinerStabilizers.infA_of_mem_fin n π ψ hψ τ0)
  have A1 := a1 _ _ (TotallyRealModularity.EllipticConductor.IntertwinerStabilizers.infA_of_mem_fin n π ψ hψ τ1)
  have B0 := a0 _ _ (TotallyRealModularity.EllipticConductor.IntertwinerStabilizers.infA_of_mem_fin n π.dual (star ψ) hψ' τ0)
  have B1 := a1 _ _ (TotallyRealModularity.EllipticConductor.IntertwinerStabilizers.infA_of_mem_fin n π.dual (star ψ) hψ' τ1)
  have c0 := infAt_unique _ B0 (infAt_star _ A1) h0'
  have c1 := infAt_unique _ B1 (infAt_star' _ A0) h0'
  have hd : π.dual.parC W = (π.parC W).map (fun a => (-a.1, -a.2)) := ((LocalCoefficients.locInf k n π).2 W).2.1
  rw [i0, i1, hd] at c0
  rw [i1, i0, hd] at c1
  have sm := unitary_exponents_small_complex π hn u W
  refine hpq.1 _ _ (fun x hx => ?_) ?_ ?_
  · rcases Multiset.mem_add.1 hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      simpa using sm a ha
    · exact sm x hx
  · calc pz ((π.parC W).map fun a => (a.1, -star a.2))
          = (π.parC W).map (fun a => -star (a.2 - (a.1 : ℂ) / 2)) := by
            rw [pz, Multiset.map_map]
            exact Multiset.map_congr rfl (fun a _ => by simp; ring)
      _ = ((antiholomorphicExponents (π.parC W)).map star).map (fun z => -z) := by rw [antiholomorphicExponents, Multiset.map_map, Multiset.map_map]; rfl
      _ = (pz ((π.parC W).map fun a => (-a.1, -a.2))).map (fun z => -z) := by rw [c0]
      _ = pz (π.parC W) := by
            rw [pz, pz, Multiset.map_map, Multiset.map_map]
            exact Multiset.map_congr rfl (fun a _ => by simp; ring)
  · calc antiholomorphicExponents ((π.parC W).map fun a => (a.1, -star a.2))
          = (π.parC W).map (fun a => -star (a.2 + (a.1 : ℂ) / 2)) := by
            rw [antiholomorphicExponents, Multiset.map_map]
            exact Multiset.map_congr rfl (fun a _ => by simp; ring)
      _ = ((pz (π.parC W)).map star).map (fun z => -z) := by rw [pz, Multiset.map_map, Multiset.map_map]; rfl
      _ = (antiholomorphicExponents ((π.parC W).map fun a => (-a.1, -a.2))).map (fun z => -z) := by rw [c1]
      _ = antiholomorphicExponents (π.parC W) := by
            rw [antiholomorphicExponents, antiholomorphicExponents, Multiset.map_map, Multiset.map_map]
            exact Multiset.map_congr rfl (fun a _ => by simp; ring)
end ArtinGaloisProofs.e_small
