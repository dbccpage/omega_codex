import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.TwistedSumData
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
set_option autoImplicit false
open NumberField Filter MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeRangeMeasurable
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k]

theorem fwd {Sg : Finset (RamanujanSelberg.Pl k)} {x : ArtinGalois.Pair.Dat k} (h0 : ∀ v ∈ Sg, x v = 0) (S : RamanujanSelberg.RealIsobaricSum k)
    (hsph : ∀ i, Sph (S.f i).φ) (hsat : ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m) :
    ∃ (p : Fin S.r → CuspidalTwistClassIndex k) (t : Fin S.r → ℝ), ∑ i, (p i).n = S.rank ∧
      (∀ v ∉ Sg, ∀ i, ((p i).c.loc v).Sph) ∧ x = D Sg p t S.x := by
  choose p t hn hA using fun i => core_fwd (S.f i) (hsph i)
  refine ⟨p, t, Finset.sum_congr rfl fun i _ => hn i, fun v hv i => ?_, ?_⟩
  · obtain ⟨a, ⟨b, hb, -⟩, -⟩ := hsat v hv
    exact (hA i v (b i) (hb i)).1
  · funext v
    by_cases hv : v ∈ Sg
    · simp only [D, if_pos hv]
      exact h0 v hv
    · obtain ⟨a, ⟨b, hb, rfl⟩, hx⟩ := hsat v hv
      have hbv : ∀ i, b i = tw (p i) v (t i) := fun i => (hA i v (b i) (hb i)).2
      funext n
      simp only [D, if_neg hv, hx n, hbv]

theorem bwd (Sg : Finset (RamanujanSelberg.Pl k)) {m : ℕ} (p : Fin m → CuspidalTwistClassIndex k) (t y : Fin m → ℝ)
    (hsph : ∀ v ∉ Sg, ∀ i, ((p i).c.loc v).Sph) : ∃ S : RamanujanSelberg.RealIsobaricSum k, (∀ i, Sph (S.f i).φ) ∧
      S.rank = ∑ i, (p i).n ∧ (y = 0 → S.Unitary) ∧ (∀ v ∈ Sg, D Sg p t y v = 0) ∧
      ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ n, D Sg p t y v n = ps a n := by
  choose f hn hfs hA using fun i => exists_spherical_form_of_index (p i) (t i)
  refine ⟨⟨m, f, y⟩, hfs, Finset.sum_congr rfl fun i _ => hn i, fun h i => congrFun h i,
    fun v hv => by simp only [D, if_pos hv], fun v hv => ⟨_, ⟨fun i => tw (p i) v (t i),
      fun i => hA i v (hsph v hv i), rfl⟩, fun n => by simp only [D, if_neg hv]⟩⟩

theorem eq2 (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) :
    {x : ArtinGalois.Pair.Dat k | (∀ v ∈ Sg, x v = 0) ∧ ∃ S : RamanujanSelberg.RealIsobaricSum k, (∀ i, Sph (S.f i).φ) ∧ S.rank = r ∧
      ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m} =
    ⋃ j : (Σ m : ℕ, Fin m → CuspidalTwistClassIndex k), {_x : ArtinGalois.Pair.Dat k | ∑ i, (j.2 i).n = r ∧ ∀ v ∉ Sg, ∀ i, ((j.2 i).c.loc v).Sph} ∩
      Set.range (fun ty : (Fin j.1 → ℝ) × (Fin j.1 → ℝ) => D Sg j.2 ty.1 ty.2) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨h0, S, hsph, hr, hsat⟩
    obtain ⟨p, t, hn, hs, rfl⟩ := fwd h0 S hsph hsat
    exact ⟨⟨S.r, p⟩, ⟨hn.trans hr, hs⟩, ⟨(t, S.x), rfl⟩⟩
  · rintro ⟨⟨m, p⟩, ⟨hr, hsph⟩, ⟨⟨t, y⟩, rfl⟩⟩
    obtain ⟨S, hs, hn, -, h0, hsat⟩ := bwd Sg p t y hsph
    exact ⟨h0, S, hs, hn.trans hr, hsat⟩

theorem eq1 (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) :
    {x : ArtinGalois.Pair.Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x} =
    ⋃ j : (Σ m : ℕ, Fin m → CuspidalTwistClassIndex k), {_x : ArtinGalois.Pair.Dat k | ∑ i, (j.2 i).n = r ∧ ∀ v ∉ Sg, ∀ i, ((j.2 i).c.loc v).Sph} ∩
      Set.range (fun t : Fin j.1 → ℝ => D Sg j.2 t 0) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨S, ⟨hU, hsph⟩, hr, h0, hsat⟩
    obtain ⟨p, t, hn, hs, rfl⟩ := fwd h0 S hsph hsat
    have e : S.x = 0 := funext hU
    exact ⟨⟨S.r, p⟩, ⟨hn.trans hr, hs⟩, ⟨t, by rw [e]⟩⟩
  · rintro ⟨⟨m, p⟩, ⟨hr, hsph⟩, ⟨t, rfl⟩⟩
    obtain ⟨S, hs, hn, hU, h0, hsat⟩ := bwd Sg p t 0 hsph
    exact ⟨S, ⟨hU rfl, hs⟩, hn.trans hr, h0, hsat⟩

theorem mu2 (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : MeasurableSet (⋃ j : (Σ m : ℕ, Fin m → CuspidalTwistClassIndex k),
    {_x : ArtinGalois.Pair.Dat k | ∑ i, (j.2 i).n = r ∧ ∀ v ∉ Sg, ∀ i, ((j.2 i).c.loc v).Sph} ∩
      Set.range (fun ty : (Fin j.1 → ℝ) × (Fin j.1 → ℝ) => D Sg j.2 ty.1 ty.2)) := by
  refine MeasurableSet.iUnion fun j => ?_
  refine MeasurableSet.inter (MeasurableSet.const _) ?_
  exact measurableSet_range_of_sigmaCompact (D_cont Sg j.2)

theorem mu1 (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : MeasurableSet (⋃ j : (Σ m : ℕ, Fin m → CuspidalTwistClassIndex k),
    {_x : ArtinGalois.Pair.Dat k | ∑ i, (j.2 i).n = r ∧ ∀ v ∉ Sg, ∀ i, ((j.2 i).c.loc v).Sph} ∩
      Set.range (fun t : Fin j.1 → ℝ => D Sg j.2 t 0)) := by
  refine MeasurableSet.iUnion fun j => ?_
  refine MeasurableSet.inter (MeasurableSet.const _) ?_
  have hc : Continuous fun t : Fin j.1 → ℝ => ((t, (0 : Fin j.1 → ℝ)) : (Fin j.1 → ℝ) × (Fin j.1 → ℝ)) :=
    continuous_id.prodMk continuous_const
  have h2 : Continuous fun t : Fin j.1 → ℝ => D Sg j.2 t 0 := by
    simpa only [Function.comp_def] using (D_cont Sg j.2).comp hc
  exact measurableSet_range_of_sigmaCompact h2

theorem meas (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) :
    MeasurableSet {x : ArtinGalois.Pair.Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x} ∧
    MeasurableSet {x : ArtinGalois.Pair.Dat k | (∀ v ∈ Sg, x v = 0) ∧ ∃ S : RamanujanSelberg.RealIsobaricSum k, (∀ i, Sph (S.f i).φ) ∧ S.rank = r ∧
      ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m} :=
  ⟨(eq1 Sg r) ▸ mu1 Sg r, (eq2 Sg r) ▸ mu2 Sg r⟩

end ArtinGaloisProofs.SatakeRangeMeasurable

theorem ArtinGalois.BaseChangeLemmaOfInputs.cXMeas_holds : ArtinGalois.BaseChangeLemmaOfInputs.CXMeas := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.CXMeas ArtinGalois.AdelicMeasuresSpectralDensities.IsobaricDataBorel
  intro _ k _ _ r Sg
  exact ArtinGaloisProofs.SatakeRangeMeasurable.meas Sg r
