import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.CapelliEigenvalueUnique
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliEigenvalueMeasurable
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

def E (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (pl : InfinitePlace k) (cj : Bool) (u : ℂ) (x : Dat k) : ℂ :=
  if h : ∃ S, IsDatumOfIsobaricSum Sg r S x then ArtinGalois.AutomorphicHeckeAnalysis.L4.capEig h.choose pl cj u else 0

theorem E_eq (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hnp : ArtinGalois.BaseChangeIntermediate.NearPar) {Sg : Finset (RamanujanSelberg.Pl k)} {r : ℕ} {S : RamanujanSelberg.RealIsobaricSum k}
    {x : Dat k} (h : IsDatumOfIsobaricSum Sg r S x) (pl : InfinitePlace k) (cj : Bool) (u : ℂ) :
    E Sg r pl cj u x = ArtinGalois.AutomorphicHeckeAnalysis.L4.capEig S pl cj u := by
  have hx : ∃ S, IsDatumOfIsobaricSum Sg r S x := ⟨S, h⟩
  rw [E, dif_pos hx]
  exact capEig_eq_of_isX hT hnp hx.choose_spec h pl cj u

theorem E_D (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hnp : ArtinGalois.BaseChangeIntermediate.NearPar) (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) {m : ℕ}
    (p : Fin m → ArtinGaloisProofs.SatakeRangeMeasurable.CuspidalTwistClassIndex k) (t : Fin m → ℝ) (hr : ∑ i, (p i).n = r)
    (hsph : ∀ v ∉ Sg, ∀ i, ((p i).c.loc v).Sph) (pl : InfinitePlace k) (cj : Bool) (u : ℂ) :
    E Sg r pl cj u (ArtinGaloisProofs.SatakeRangeMeasurable.D Sg p t 0) = G p (emb pl cj) u t := by
  obtain ⟨S, hS, he⟩ := exists_isobaric_capelliEigenvalue_eq hT Sg r p t hr hsph pl cj u
  rw [E_eq hT hnp hS, he]

theorem pre (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hnp : ArtinGalois.BaseChangeIntermediate.NearPar) (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (pl : InfinitePlace k)
    (cj : Bool) (u : ℂ) (F : Set ℂ) : E Sg r pl cj u ⁻¹' F =
    ({x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x}ᶜ ∩ {_x | (0 : ℂ) ∈ F}) ∪
    ⋃ j : (Σ m : ℕ, Fin m → ArtinGaloisProofs.SatakeRangeMeasurable.CuspidalTwistClassIndex k),
      {_x : Dat k | ∑ i, (j.2 i).n = r ∧ ∀ v ∉ Sg, ∀ i, ((j.2 i).c.loc v).Sph} ∩
      ⋃ n : ℕ, (fun t => ArtinGaloisProofs.SatakeRangeMeasurable.D Sg j.2 t 0) ''
        ({t | G j.2 (emb pl cj) u t ∈ F} ∩ compactCovering (Fin j.1 → ℝ) n) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
    Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hx
    by_cases h : ∃ S, IsDatumOfIsobaricSum Sg r S x
    · right
      have hm : x ∈ {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x} := h
      rw [ArtinGaloisProofs.SatakeRangeMeasurable.eq1 Sg r] at hm
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range] at hm
      obtain ⟨j, ⟨hr, hs⟩, t, rfl⟩ := hm
      have ht : t ∈ ⋃ n, compactCovering (Fin j.1 → ℝ) n := by
        rw [iUnion_compactCovering]
        trivial
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ht
      refine ⟨j, ⟨hr, hs⟩, n, t, ⟨?_, hn⟩, rfl⟩
      rwa [← E_D hT hnp Sg r j.2 t hr hs]
    · left
      refine ⟨h, ?_⟩
      rwa [E, dif_neg h] at hx
  · rintro (⟨h, h0⟩ | ⟨j, ⟨hr, hs⟩, n, t, ⟨ht, -⟩, rfl⟩)
    · rwa [E, dif_neg h]
    · rwa [E_D hT hnp Sg r j.2 t hr hs]

theorem E_meas (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hnp : ArtinGalois.BaseChangeIntermediate.NearPar) (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ)
    (pl : InfinitePlace k) (cj : Bool) (u : ℂ) : Measurable (E Sg r pl cj u) := by
  refine measurable_of_isClosed fun F hF => ?_
  rw [pre hT hnp Sg r pl cj u F]
  refine MeasurableSet.union ((ArtinGaloisProofs.SatakeRangeMeasurable.meas Sg r).1.compl.inter (MeasurableSet.const _)) ?_
  refine MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (MeasurableSet.iUnion fun n => ?_)
  have hc0 : Continuous fun t : Fin j.1 → ℝ => ((t, (0 : Fin j.1 → ℝ)) : (Fin j.1 → ℝ) × (Fin j.1 → ℝ)) :=
    continuous_id.prodMk continuous_const
  have hc : Continuous fun t : Fin j.1 → ℝ => ArtinGaloisProofs.SatakeRangeMeasurable.D Sg j.2 t 0 := by
    simpa only [Function.comp_def] using (ArtinGaloisProofs.SatakeRangeMeasurable.D_cont Sg j.2).comp hc0
  have hK : IsCompact ({t | G j.2 (emb pl cj) u t ∈ F} ∩ compactCovering (Fin j.1 → ℝ) n) :=
    (isCompact_compactCovering _ n).inter_left (hF.preimage (G_cont j.2 _ u))
  exact (hK.image hc).measurableSet

end ArtinGaloisProofs.CapelliEigenvalueMeasurable
