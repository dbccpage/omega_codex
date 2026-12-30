import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IntegralShift
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.ComplexSymmetry
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.FormAndRepresentation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CuspFormShiftPurity
open AutomorphicRepresentationsGL ArtinGaloisProofs.e_small

theorem inf_pair {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (π : Cusp k (Fin n)) (u : π.Unitary) (W : CP k) :
    (π.inf (ComplexEmbedding.conjugate W.1.embedding)).map star = (π.inf W.1.embedding).map (fun z => -z) := by
  obtain ⟨w, hw⟩ := W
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
  have a0 : ∀ (f : RamanujanSelberg.GK k n → ℂ) l, RamanujanSelberg.HasInfCharProductModel τ0 f l → RamanujanSelberg.InfAt (jC W) f l := by
    intro f l h; unfold RamanujanSelberg.HasInfCharProductModel at h; rwa [dif_neg hr0, if_pos he0] at h
  have a1 : ∀ (f : RamanujanSelberg.GK k n → ℂ) l, RamanujanSelberg.HasInfCharProductModel τ1 f l → RamanujanSelberg.InfAt ((jC W).comp (RamanujanSelberg.cj n)) f l := by
    intro f l h; unfold RamanujanSelberg.HasInfCharProductModel at h; rw [dif_neg hr1, if_neg he1] at h
    exact (complex_place_congr (fun V => RamanujanSelberg.InfAt ((jC V).comp (RamanujanSelberg.cj n)) f l) e1 _ hw).1 h
  obtain ⟨ψ, hψ, h0⟩ := (LocalHarmonicAnalysis.flathAll k n π).ne
  have hbar := dual_eq_conj_of_unitary (TotallyRealFunctoriality.ArtinLocalParameters₃.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) BaseChangeAndInduction.Main.strongMultiplicityOne_holds₃ π u
  have hψ' : star ψ ∈ π.dual.fin := ⟨by rw [hbar]; exact Submodule.subset_span ⟨ψ, hψ.1, rfl⟩, finite_under_star₂ hψ.2⟩
  have h0' : star ψ ≠ 0 := fun h => h0 (by simpa using congrArg star h)
  have A1 := a1 _ _ (TotallyRealModularity.EllipticConductor.IntertwinerStabilizers.infA_of_mem_fin n π ψ hψ τ1)
  have B0 := a0 _ _ (TotallyRealModularity.EllipticConductor.IntertwinerStabilizers.infA_of_mem_fin n π.dual (star ψ) hψ' τ0)
  have c0 := infAt_unique _ B0 (infAt_star _ A1) h0'
  have hd : π.dual.parC W = (π.parC W).map (fun a => (-a.1, -a.2)) := ((LocalCoefficients.locInf k n π).2 W).2.1
  have i0 : ∀ ρ : Cusp k (Fin n), ρ.inf τ0 = pz (ρ.parC W) := by
    intro ρ; unfold Cusp.inf; rw [dif_neg hr0, if_pos he0]
  rw [← c0, i0, i0, hd, pz, pz, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl (fun a _ => by simp; ring)

theorem two_x {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsTotallyComplex k] (f : RamanujanSelberg.Form k) (x : ℝ)
    (hR : ∀ τ : k →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l ∧ l.Nodup ∧
      ∀ z ∈ l, ∃ m : ℤ, z + (x : ℂ) = m + ((f.n : ℂ) - 1) / 2) : ∃ m : ℤ, 2 * x = m := by
  obtain ⟨⟨⟨N, π⟩, hN, hU⟩, hn, -, hi, -, -⟩ := CyclicBaseChange.FormCuspidalModel.dnG f
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace k))
  let W : AutomorphicRepresentationsGL.CP k := ⟨w, IsTotallyComplex.isComplex w⟩
  obtain ⟨l, hl, -, hz⟩ := hR W.1.embedding
  obtain ⟨l', hl', -, hz'⟩ := hR (ComplexEmbedding.conjugate W.1.embedding)
  have e : π.inf W.1.embedding = l := hi _ _ hl
  have e' : π.inf (ComplexEmbedding.conjugate W.1.embedding) = l' := hi _ _ hl'
  have hp := inf_pair π hU W
  rw [e, e'] at hp
  have hc : Multiset.card l = f.n := by
    have hW : (InfinitePlace.mk W.1.embedding).IsComplex := by
      rw [InfinitePlace.mk_embedding]; exact W.2
    refine (hl.2 (InfinitePlace.Completion.ringEquivComplexOfIsComplex hW) ?_ ?_).1
    · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hW).continuous
    · intro y
      refine (InfinitePlace.Completion.extensionEmbedding_coe _ (WithAbs.toAbs _ y)).trans ?_
      simp [InfinitePlace.mk_embedding]
  obtain ⟨z, hzl⟩ := Multiset.card_pos_iff_exists_mem.1 (hc.symm ▸ f.pos : 0 < Multiset.card l)
  obtain ⟨z', hz'l, hzz⟩ := Multiset.mem_map.1 (hp ▸ Multiset.mem_map_of_mem (fun z => -z) hzl :
    -z ∈ l'.map star)
  obtain ⟨m, hm⟩ := hz z hzl
  obtain ⟨m', hm'⟩ := hz' z' hz'l
  refine ⟨m + m' + f.n - 1, ?_⟩
  have h1 := congrArg Complex.re hm
  have h2 := congrArg Complex.re hm'
  have h3 := congrArg Complex.re hzz
  simp at h1 h2 h3
  push_cast
  linarith

end ArtinGaloisProofs.CuspFormShiftPurity

theorem ArtinGalois.ZCoh.clozelPurityShift_holds : ArtinGalois.ZCoh.ClozelPurityShift := by
  unfold ArtinGalois.ZCoh.ClozelPurityShift
  intro L _ f x _ _ hR
  exact ArtinGaloisProofs.CuspFormShiftPurity.two_x f x hR
