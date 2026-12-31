import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.CapelliEigenvalueParameters
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliEigenvalueMeasurable
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

def emb (pl : InfinitePlace k) (cj : Bool) : k →+* ℂ :=
  if cj then ComplexEmbedding.conjugate pl.embedding else pl.embedding

theorem exists_isobaric_capelliEigenvalue_eq (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) {m : ℕ} (p : Fin m → ArtinGaloisProofs.SatakeRangeMeasurable.CuspidalTwistClassIndex k)
    (t : Fin m → ℝ) (hr : ∑ i, (p i).n = r) (hsph : ∀ v ∉ Sg, ∀ i, ((p i).c.loc v).Sph) (pl : InfinitePlace k)
    (cj : Bool) (u : ℂ) : ∃ S : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum Sg r S (ArtinGaloisProofs.SatakeRangeMeasurable.D Sg p t 0) ∧
      ArtinGalois.AutomorphicHeckeAnalysis.L4.capEig S pl cj u = G p (emb pl cj) u t := by
  choose f hn hfs hA hI using fun i => exists_spherical_form_twist_infChar hT (p i) (t i)
  refine ⟨⟨m, f, 0⟩, ⟨⟨fun i => rfl, hfs⟩, (Finset.sum_congr rfl fun i _ => hn i).trans hr,
    fun v hv => by simp only [ArtinGaloisProofs.SatakeRangeMeasurable.D, if_pos hv], fun v hv => ⟨_, ⟨fun i => ArtinGaloisProofs.SatakeRangeMeasurable.tw (p i) v (t i),
      fun i => hA i v (hsph v hv i), rfl⟩, fun n => by simp only [ArtinGaloisProofs.SatakeRangeMeasurable.D, if_neg hv]⟩⟩, ?_⟩
  show ∏ i, ((ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter (f i) _).map (u - ·)).prod = _
  simp only [hI, G, emb, Multiset.map_map, Function.comp_def]

theorem eventually_eq_satake (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) :
    ∀ᶠ v in cofinite, ∀ b, ArtinGaloisProofs.SatakeRangeMeasurable.A f v b → b = sat f.φ v := by
  obtain ⟨π, hU, hL⟩ := ArtinGaloisProofs.b1_b91.link f
  filter_upwards [hf] with v ⟨a, ha⟩
  intro b hb
  have h1 := (ArtinGaloisProofs.SatakeRangeMeasurable.a_iff hf hU hL v b).1 hb
  have h2 := (ArtinGaloisProofs.SatakeRangeMeasurable.a_iff hf hU hL v a).1
    ⟨f.φ, Submodule.subset_span ⟨hf, f.cusp, Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, ha⟩
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha, ← h1.2, h2.2]

theorem dat_ae {Sg : Finset (RamanujanSelberg.Pl k)} {r : ℕ} {S : RamanujanSelberg.RealIsobaricSum k} {x : Dat k} (h : IsDatumOfIsobaricSum Sg r S x) :
    EqAtAlmostAllPlaces (isobaricSumDatum S) x := by
  filter_upwards [Sg.finite_toSet.compl_mem_cofinite,
    eventually_all.2 fun i => eventually_eq_satake (S.f i) (h.1.2 i)] with v hv hb
  intro m _
  obtain ⟨a, ⟨b, hbA, rfl⟩, hx⟩ := h.2.2.2 v hv
  rw [hx m, ← ArtinGaloisProofs.RealExponentMultiplicityOne.ps_tot]
  congr 1
  unfold ArtinGaloisProofs.RealExponentMultiplicityOne.tot
  exact Finset.sum_congr rfl fun i _ => by rw [hb i (b i) (hbA i)]

theorem capEig_eq_of_isX (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hnp : ArtinGalois.BaseChangeIntermediate.NearPar) {Sg : Finset (RamanujanSelberg.Pl k)} {r : ℕ} {S S' : RamanujanSelberg.RealIsobaricSum k}
    {x : Dat k} (h : IsDatumOfIsobaricSum Sg r S x) (h' : IsDatumOfIsobaricSum Sg r S' x) (pl : InfinitePlace k) (cj : Bool) (u : ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.L4.capEig S pl cj u = ArtinGalois.AutomorphicHeckeAnalysis.L4.capEig S' pl cj u := by
  have H : EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum S') := by
    filter_upwards [dat_ae h, dat_ae h'] with v h1 h2 m hm
    rw [h1 m hm, h2 m hm]
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.RealExponentMultiplicityOne.strong_multiplicity_one_isobaric S S' h.1.2 h'.1.2 H
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L4.capEig
  rw [← σ.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ArtinGaloisProofs.a12_b41.infinitesimalCharacter_eq_of_near hT hnp _ _ (h.1.2 i) (h'.1.2 (σ i)) (hσ i).2]

end ArtinGaloisProofs.CapelliEigenvalueMeasurable
