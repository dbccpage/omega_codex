import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.Formal
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card good_cl IsQuotientOfProduct₂)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso gm pψ gm_gm gm_surj)
variable {x y : Pt} {ι : Type} [Fintype ι] [DecidableEq ι] {c : y.K ≃+* x.K}
theorem pullbackRep_eq_pull (ρ : Rp (GLv ι x.v)) : pR c.toRingHom ρ = AutomorphicRepresentationsGL.Ld.pull c ρ := rfl
theorem pull_pull_symm (ρ : Rp (GLv ι x.v)) : AutomorphicRepresentationsGL.Ld.pull c.symm (AutomorphicRepresentationsGL.Ld.pull c ρ) = ρ := by
  show (⟨ρ.Y, ρ.π.comp ((gm c).comp (gm c.symm))⟩ : Rp (GLv ι x.v)) = ρ
  have e : ρ.π.comp ((gm c).comp (gm c.symm)) = ρ.π := by ext g u; simp [gm_gm]
  rw [e]
theorem good_pull_iff (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv ι x.v)} : (AutomorphicRepresentationsGL.Ld.pull c ρ).Good ↔ ρ.Good :=
  ⟨fun g => pull_pull_symm (c := c) ρ ▸ h.symm.good g, h.good⟩
theorem rank_pull_class (h : IsNormPreservingLocalIso c) (a : Cl x) : dm (pull c.toRingHom a) = dm a := by
  rw [pull_def, pullbackRep_eq_pull]
  by_cases g : a.out.2.Good
  · rw [dm_class_eq_card (h.good g), LocalHarmonicAnalysis.LinkedSegments.dm, if_pos g, Fintype.card_fin]
  · have e0 : dm a = 0 := by unfold LocalHarmonicAnalysis.LinkedSegments.dm; exact if_neg g
    rw [e0]; unfold LocalHarmonicAnalysis.LinkedSegments.dm; refine if_neg fun g' => g ?_
    exact (good_pull_iff h).1 (good_cl (cl_out _) g')
theorem cuspidal_pull_class (h : IsNormPreservingLocalIso c) {a : Cl x} : Cu a → Cu (pull c.toRingHom a) := fun ⟨n, σ, s, e⟩ =>
  ⟨n, AutomorphicRepresentationsGL.Ld.pull c σ, h.sc s, by rw [← e, pull_cl]; rfl⟩
theorem cuspidal_pull_class_iff (h : IsNormPreservingLocalIso c) {a : Cl x} : Cu (pull c.toRingHom a) ↔ Cu a :=
  ⟨fun k => pull_symm c a ▸ cuspidal_pull_class h.symm k, cuspidal_pull_class h⟩
theorem QL_pull_map_pull (h : IsNormPreservingLocalIso c) {a : Cl x} {L : List (Cl x)} : IsQuotientOfProduct₂ a L → IsQuotientOfProduct₂ (pull c.toRingHom a) (L.map (pull c.toRingHom)) :=
  fun ⟨n, ρ, β, π, g, e, d, q⟩ => ⟨n, AutomorphicRepresentationsGL.Ld.pull c ρ, β, fun i => AutomorphicRepresentationsGL.Ld.pull c (π i), h.good g, by rw [← e, pull_cl]; rfl,
    ⟨fun i => h.good (d.1 i), by rw [← d.2, List.map_ofFn]; exact congrArg _ (funext fun i => (pull_cl _ _).symm)⟩,
    h.quo q⟩
theorem supp_pull (h : IsNormPreservingLocalIso c) {a : Cl x} (ha : 0 < dm a) : supp (pull c.toRingHom a) = (supp a).map (pull c.toRingHom) := by
  obtain ⟨M, hc, q⟩ := exists_cuspidal_multiset_of_dim_pos ha
  rw [q.sq.supp_eq_of_subquotient_supercuspidal hc, (QL_pull_map_pull h q).sq.supp_eq_of_subquotient_supercuspidal (List.forall_mem_map.2 fun b hb => cuspidal_pull_class h (hc b hb)), Multiset.map_coe]
theorem generic_pull_class (h : IsNormPreservingLocalIso c) {ψ : AddChar x.K Circle} {a : Cl x} : IsGenericClass ψ a → IsGenericClass (pψ c ψ) (pull c.toRingHom a) :=
  fun ⟨n, ρ, g, e, gn⟩ => by
    have G0 : Generic ρ ψ := (generic_class_iff_generic g).1 ⟨n, ρ, g, rfl, gn⟩
    have G1 : Generic (AutomorphicRepresentationsGL.Ld.pull c ρ) (pψ c ψ) := by
      obtain ⟨W, hW, ne⟩ := G0
      refine ⟨W ∘ gm c, by rw [AutomorphicRepresentationsGL.Ld.whittakerModel_pullback]; exact ⟨W, hW, rfl⟩, fun e => ne (funext fun g => ?_)⟩
      rw [← gm_gm (c := c) g]; exact congrFun e _
    rw [← e, pull_cl]
    exact (generic_class_iff_generic (h.good g)).2 G1
end BaseChangeAndInduction
