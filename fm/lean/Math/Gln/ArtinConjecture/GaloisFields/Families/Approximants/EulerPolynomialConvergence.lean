import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.Approximants
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.TestElement
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.LimitCharacterUnramified
import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.ConstantSequenceOfPlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerPolynomials.SatakeParameters
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField Filter Topology Polynomial ArtinSoluble.Ultra
namespace ArtinGaloisProofs.ZApU_f
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B}

theorem norm_alg {p : ℕ} [Fact p.Prime] (z : DworkFamily.St.Ql p) : ‖algebraMap (DworkFamily.St.Ql p) ℂ_[p] z‖ = ‖z‖ :=
  PadicComplex.norm_extends p z

theorem hasLim_algebraMap_cstQ_of_tendsto {p : ℕ} [Fact p.Prime] {a : ℕ → DworkFamily.St.Ql p} {z : DworkFamily.St.Ql p}
    (h : Tendsto a (Filter.hyperfilter ℕ) (𝓝 z)) :
    HasLim (fun n => algebraMap (DworkFamily.St.Ql p) ℂ_[p] (a n)) (cstQ p z) := by
  refine (HasLim.const (algebraMap (DworkFamily.St.Ql p) ℂ_[p] z)).of_sub ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [← map_sub, norm_alg] using tendsto_iff_norm_sub_tendsto_zero.1 h

theorem off_seq {v : ℕ → ArtinSoluble.QPlace} {w : ℕ → RamanujanSelberg.Pl D.K} (hv : ArtinSoluble.Place.ofSeq B.p v ∉ FamilyThroughAnchor.SR D)
    (hl : ∀ n, Lies (v n).ideal (w n)) : ∀ᶠ n in Filter.hyperfilter ℕ, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) := by
  filter_upwards [ArtinGaloisProofs.F8c_lim.eventually_not_lies_of_notMem_ramifiedPlaces D v hv] with n hn
  rintro ⟨u, hu, hov⟩
  have hlu := ArtinGaloisProofs.ModelBaseChange.lies_of_lies_of_liesOver_datum D (hl n) hov
  rcases hu with hu | hu
  · exact hn.1 u hu hlu
  · unfold Datum.AuxiliaryPlaceSet₂ at hu
    split_ifs at hu with h0
    · exact hu
    · obtain ⟨i, rfl⟩ := hu
      exact hn.2 i hlu

theorem at_n {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p}
    (hF : IsForm n χ φ) (hf : EvF n χ φ f) {π : ArtinSoluble.Z.Form} (hπ : ArtinGalois.ZW.IsOf π φ) {v : ArtinSoluble.QPlace}
    {w : RamanujanSelberg.Pl D.K} (hl : Lies v.ideal w) (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (ι : ℂ →+* ℂ_[B.p])
    (hι : ∀ z, ι z = algebraMap (DworkFamily.St.Ql B.p) ℂ_[B.p] (B.iC.symm z)) :
    π.Unr v ∧ ∀ i, (π.H ι v).coeff i = algebraMap (DworkFamily.St.Ql B.p) ℂ_[B.p] (f ((LevelHeckePolynomial D c n ⟨w, hw⟩).coeff i)) := by
  obtain ⟨pos, cu, odd, sp, k, inf, rfl⟩ := hπ
  have e : ArtinSoluble.Z.Form.pl ⟨D.K, ⟨D.N, pos, φ, cu⟩, 0, odd, sp, k, inf⟩ v = w :=
    IsDedekindDomain.HeightOneSpectrum.ext hl.2
  obtain ⟨-, ψ, hψ, h0, a, hs⟩ := hF.2.2.2.1 w hw
  have ha : SatAt w φ a := ⟨ψ, hψ, h0, hs⟩
  obtain ⟨u, eu, -, -⟩ := ArtinGaloisProofs.EulerPolynomialBaseChange.euler_satAt (π := ⟨D.K, ⟨D.N, pos, φ, cu⟩, 0, odd, sp, k, inf⟩) (w := w) rfl ha
  have hpoly : (ArtinSoluble.Z.ofRoots a).map ι = (hp B a).map (algebraMap (DworkFamily.St.Ql B.p) ℂ_[B.p]) := by
    simp only [ArtinSoluble.Z.ofRoots, hp, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hι]
  have hn := ArtinGaloisProofs.F9_one.map_heckePolynomial_eq_eulerFactor hf ⟨w, hw⟩ ha
  refine ⟨?_, fun i => ?_⟩
  · unfold ArtinSoluble.Z.Form.Unr
    rw [e]
    exact u
  · unfold ArtinSoluble.Z.Form.H
    rw [e, eu, hpoly, Polynomial.coeff_map, ← hn, Polynomial.coeff_map]

theorem conv [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (ι : ℂ →+* ℂ_[B.p])
    (hι : ∀ z, ι z = algebraMap (DworkFamily.St.Ql B.p) ℂ_[B.p] (B.iC.symm z))
    {χ : Arith D} {x : 𝓕.TT →+* DworkFamily.St.Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (hA : 𝓕.Appr χ x Fs)
    (π : ℕ → ArtinSoluble.Z.Form) (X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p) (hE : 𝓕.Ext x X)
    (hπ : ∀ᶠ n in Filter.hyperfilter ℕ, ArtinGalois.ZW.IsOf (π n) (Fs n))
    (v : ℕ → ArtinSoluble.QPlace) (w : ℕ → RamanujanSelberg.Pl D.K) (hv : ArtinSoluble.Place.ofSeq B.p v ∉ FamilyThroughAnchor.SR D)
    (hl : ∀ n, Lies (v n).ideal (w n)) :
    (∀ᶠ n in Filter.hyperfilter ℕ, (π n).Unr (v n)) ∧
      ∀ i, HasLim (fun n => ((π n).H ι (v n)).coeff i) (X (𝓕.toW ((𝓕.FamilyHeckePolynomial w).coeff i))) := by
  obtain ⟨f, hf, hlim⟩ := hA.2.1
  have key : ∀ᶠ n in Filter.hyperfilter ℕ, ∃ h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n), (π n).Unr (v n) ∧ ∀ i,
      ((π n).H ι (v n)).coeff i = algebraMap (DworkFamily.St.Ql B.p) ℂ_[B.p] (f n ((LevelHeckePolynomial D c n ⟨w n, h⟩).coeff i)) := by
    filter_upwards [hf, hπ, off_seq hv hl] with n h1 h2 h3
    exact ⟨h3, at_n h1.1 h1.2 h2 (hl n) h3 ι hι⟩
  refine ⟨key.mono fun n hn => hn.2.1, fun i => ?_⟩
  have hX : X (𝓕.toW ((𝓕.FamilyHeckePolynomial w).coeff i)) = cstQ B.p ((x.comp 𝓕.πT) ((LimitHeckePolynomial₂ D c w).coeff i)) := by
    rw [hE.1, FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.coeff_map]
    rfl
  rw [hX]
  refine (hasLim_algebraMap_cstQ_of_tendsto (hlim _)).congr ?_
  filter_upwards [key] with n hn
  obtain ⟨h, -, e⟩ := hn
  rw [e i, ArtinGaloisProofs.F9_one.heckePolynomial_coeff_apply w n i h]

end ArtinGaloisProofs.ZApU_f
