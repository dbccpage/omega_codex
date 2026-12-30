import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.FormAndRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.ComplexSymmetry
import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IntegralShift
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftCharacter
open AutomorphicRepresentationsGL

example : DworkFamily.St.Fld = CharactersWithLocalConditions.Fld := rfl

theorem inf_symm {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (π : Cusp k (Fin n)) (u : π.Unitary)
    (w : InfinitePlace k) (hw : w.IsComplex) :
    (π.inf w.embedding).map (fun z => -z) = (π.inf (ComplexEmbedding.conjugate w.embedding)).map star := by
  have e0 := InfinitePlace.mk_embedding w
  generalize hτ : w.embedding = τ0 at e0 ⊢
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
  have a0 : ∀ (f : RamanujanSelberg.GK k n → ℂ) l, RamanujanSelberg.HasInfCharProductModel τ0 f l → RamanujanSelberg.InfAt (jC W) f l := by
    intro f l h; unfold RamanujanSelberg.HasInfCharProductModel at h; rwa [dif_neg hr0, if_pos he0] at h
  have a1 : ∀ (f : RamanujanSelberg.GK k n → ℂ) l, RamanujanSelberg.HasInfCharProductModel τ1 f l → RamanujanSelberg.InfAt ((jC W).comp (RamanujanSelberg.cj n)) f l := by
    intro f l h; unfold RamanujanSelberg.HasInfCharProductModel at h; rw [dif_neg hr1, if_neg he1] at h
    exact (ArtinGaloisProofs.e_small.complex_place_congr (fun V => RamanujanSelberg.InfAt ((jC V).comp (RamanujanSelberg.cj n)) f l) e1 _ hw).1 h
  obtain ⟨ψ, hψ, h0⟩ := (LocalHarmonicAnalysis.flathAll k n π).ne
  have hbar := ArtinGaloisProofs.e_small.dual_eq_conj_of_unitary (TotallyRealFunctoriality.ArtinLocalParameters₃.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) BaseChangeAndInduction.Main.strongMultiplicityOne_holds₃ π u
  have hψ' : star ψ ∈ π.dual.fin :=
    ⟨by rw [hbar]; exact Submodule.subset_span ⟨ψ, hψ.1, rfl⟩, ArtinGaloisProofs.e_small.finite_under_star₂ hψ.2⟩
  have h0' : star ψ ≠ 0 := fun h => h0 (by simpa using congrArg star h)
  have A1 := a1 _ _ (TotallyRealModularity.EllipticConductor.IntertwinerStabilizers.infA_of_mem_fin n π ψ hψ τ1)
  have B0 := a0 _ _ (TotallyRealModularity.EllipticConductor.IntertwinerStabilizers.infA_of_mem_fin n π.dual (star ψ) hψ' τ0)
  have c0 := ArtinGaloisProofs.e_small.infAt_unique _ B0 (ArtinGaloisProofs.e_small.infAt_star _ A1) h0'
  have hd : π.dual.parC W = (π.parC W).map (fun a => (-a.1, -a.2)) := ((LocalCoefficients.locInf k n π).2 W).2.1
  rw [← c0, i0, i0, hd, pz, pz, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl (fun a _ => by simp; ring)

theorem rel_neg {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (π : Cusp k (Fin n)) (u : π.Unitary)
    (w : InfinitePlace k) (hw : w.IsComplex) {z : ℂ} (hz : z ∈ π.inf w.embedding) :
    -star z ∈ π.inf (ComplexEmbedding.conjugate w.embedding) := by
  have h : -z ∈ (π.inf (ComplexEmbedding.conjugate w.embedding)).map star := by
    rw [← inf_symm π u w hw]; exact Multiset.mem_map_of_mem _ hz
  obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 h
  have : y = -star z := by
    have := congrArg star e; simpa using this
  exact this ▸ hy

theorem exists_two_mul_twist_eq_int_of_regAlg (L : ArtinGalois.ZCoh.NumberFieldOddRank) [IsTotallyComplex L.K] (f : RamanujanSelberg.Form L.K) (x : ℝ) (hn : f.n = L.N)
    (hR : ArtinGalois.ZCoh.RegAlgX L f x) : ∃ m : ℤ, 2 * x = m := by
  obtain ⟨⟨⟨N, π⟩, hN, hU⟩, e, -, hI, -, -⟩ := CyclicBaseChange.FormCuspidalModel.dnG f
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace L.K))
  obtain ⟨l0, h0, -, hz0⟩ := hR w.embedding
  obtain ⟨l1, h1, -, hz1⟩ := hR (ComplexEmbedding.conjugate w.embedding)
  have c0 : 0 < l0.card := by
    rw [RamanujanSelberg.ParameterCardinality.inf_card h0]; exact f.pos
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 c0
  have hzπ : z ∈ π.inf w.embedding := by
    have := hI _ _ h0; show z ∈ RamanujanSelberg.inf (⟨⟨N, π⟩, hN, hU⟩ : UC L.K) w.embedding; rw [this]; exact hz
  have hm : -star z ∈ l1 := by
    have := rel_neg π hU w (IsTotallyComplex.isComplex w) hzπ
    rw [← hI _ _ h1]; exact this
  obtain ⟨m0, e0⟩ := hz0 z hz
  obtain ⟨m1, e1⟩ := hz1 _ hm
  obtain ⟨a, ha⟩ := L.odd
  rw [hn, ha] at e0 e1
  refine ⟨m0 + m1 + 2 * a, ?_⟩
  have r0 := congrArg Complex.re e0
  have r1 := congrArg Complex.re e1
  simp at r0 r1
  push_cast
  linarith

end ArtinGaloisProofs.HalfIntegralShiftCharacter
