import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConfigurationCount.ConductorTwistInvariance
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LevelAndConductorCount
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistConductorCount
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs

variable {k : DworkFamily.St.Fld} [NumberField k]

theorem ps_sum {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (m : ℕ) : ps (∑ i ∈ s, a i) m = ∑ i ∈ s, ps (a i) m := by
  classical
  refine Finset.induction_on s (by simp [ps]) ?_
  intro j s hj ih
  rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
  simp [ps, Multiset.map_add]

theorem eventually_datum_eq_sum_data {Sg : Finset (RamanujanSelberg.Pl k)} {r : ℕ} {S : RamanujanSelberg.RealIsobaricSum k} {x : Dat k} (hX : ArtinGalois.AdelicMeasuresSpectralDensities.IsDatumOfIsobaricSum Sg r S x) :
    ∀ᶠ v in cofinite, v ∉ Sg ∧ ∀ m, x v m = isobaricSumDatum S v m := by
  obtain ⟨⟨hU, hsph⟩, -, -, hsat⟩ := hX
  have hL : ∀ i, ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin (S.f i).n), π.Unitary ∧
      ∀ (v : RamanujanSelberg.Pl k) (a : Multiset ℂ), RamanujanSelberg.Sat v (S.f i).φ a → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = a :=
    fun i => ArtinGaloisProofs.b1_b91.link (S.f i)
  choose π hπU hπL using hL
  have hev : ∀ᶠ v in cofinite, ∀ i, ∃ a, RamanujanSelberg.Sat v (S.f i).φ a := Filter.eventually_all.2 hsph
  filter_upwards [hev, Sg.eventually_cofinite_notMem] with v hv hvS
  refine ⟨hvS, fun m => ?_⟩
  obtain ⟨a, ⟨b, hb, rfl⟩, hx⟩ := hsat v hvS
  have hbi : ∀ i, b i = sat (S.f i).φ v := fun i => by
    obtain ⟨c, hc⟩ := hv i
    have h1 := ((ArtinGaloisProofs.SatakeRangeMeasurable.a_iff (hsph i) (hπU i) (hπL i) v (b i)).1 (hb i)).2
    rw [← h1, (hπL i v c hc).2, ArtinGaloisProofs.e_tw.sat_eq (S.f i).cusp.ne hc]
  rw [hx m, ps_sum]
  unfold isobaricSumDatum
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hU i, hbi i, cuspFormDatum]

theorem exists_equiv_twist_members (hT : Tree) (hF : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) {Sg : Finset (RamanujanSelberg.Pl k)} {r : ℕ} {S : RamanujanSelberg.RealIsobaricSum k} {x : Dat k}
    (hX : ArtinGalois.AdelicMeasuresSpectralDensities.IsDatumOfIsobaricSum Sg r S x) {m : ℕ} (π : Fin m → ArtinGalois.PW.Form k) (t : Fin m → ℝ)
    (ht : t ∈ ArtinGalois.AutomorphicHeckeAnalysis.L4.LiftSummationSet Sg π x) : ∃ e : Fin m ≃ Fin S.r, ∀ a, Tw (π a).out.1 (S.f (e a)) (t a) := by
  have hs : ∀ a, Sph (π a).out.1.φ := fun a => (π a).out.2.1
  have hg : ∀ a, ∃ g : RamanujanSelberg.Form k, Sph g.φ ∧ g.n = (π a).out.1.n ∧ EqAtAlmostAllPlaces (cuspFormDatum g) fun v j =>
      cuspFormDatum (π a).out.1 v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-t a : ℝ) : ℂ) * Complex.I * j) :=
    fun a => (hF k (π a).out.1 (hs a)).2 (-t a)
  choose g hgs hgn hgd using hg
  let S' : RamanujanSelberg.RealIsobaricSum k := ⟨m, g, fun _ => 0⟩
  have ht' : ∀ v ∉ Sg, (∀ a, ArtinGalois.Aut.Unr v (π a).out.1.φ) ∧ ∀ j, 0 < j → x v j =
      ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * Complex.I * j)) * ps (ArtinGalois.PW.roots (π a).out.1 v) j := ht
  have hae : EqAtAlmostAllPlaces (isobaricSumDatum S') (isobaricSumDatum S) := by
    have e1 : ∀ᶠ v in cofinite, ∀ a, ∃ b, RamanujanSelberg.Sat v (π a).out.1.φ b := Filter.eventually_all.2 hs
    have e2 := Filter.eventually_all.2 hgd
    filter_upwards [e1, e2, eventually_datum_eq_sum_data hX] with v h1 h2 h3 j hj
    rw [← h3.2 j, (ht' v h3.1).2 j hj]
    unfold isobaricSumDatum
    refine Finset.sum_congr rfl fun a _ => ?_
    have hr : ArtinGalois.PW.roots (π a).out.1 v = sat (π a).out.1.φ v := by
      simp only [ArtinGalois.PW.roots, sat, dif_pos (h1 a)]
    have h2' := h2 a j hj
    show ((RamanujanSelberg.q v ^ (-((0 : ℝ) * (j : ℝ))) : ℝ) : ℂ) * cuspFormDatum (g a) v j = _
    rw [h2', hr]
    simp only [zero_mul, neg_zero, Real.rpow_zero, Complex.ofReal_one, one_mul, cuspFormDatum]
    push_cast
    ring_nf
  obtain ⟨e, he⟩ := hT.smo k S' S (fun a => hgs a) (fun i => hX.1.2 i) hae
  refine ⟨e, fun a => ?_⟩
  filter_upwards [(he a).2, hgd a] with v h1 h2 j hj
  rw [← h1 j hj, h2 j hj]
  push_cast
  ring_nf

end ArtinGaloisProofs.TwistConductorCount
