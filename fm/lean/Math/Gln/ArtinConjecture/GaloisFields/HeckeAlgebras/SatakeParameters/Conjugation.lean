import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeParameters.AnnulusBound
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.TransposeInverse
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.SatakeUnitarity
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeDataUniqueness
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

theorem enum (a : Multiset ℂ) {n : ℕ} (h : Multiset.card a = n) :
    ∃ t : Fin n → ℂ, Finset.univ.val.map t = a := by
  have hl : a.toList.length = n := by rw [Multiset.length_toList, h]
  refine ⟨fun i => a.toList.get (i.cast hl.symm), ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList a]
  congr 1
  apply List.ext_get (by simp [hl])
  intro m h1 h2
  simp

section data
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem lamG_star_param (v : RamanujanSelberg.Pl k) (t : Fin r → ℂ) (g : GL (Fin r) (v.adicCompletion k)) :
    sphericalHeckeEigenvalue₂ v (fun i => star (t i)) g = star (sphericalHeckeEigenvalue₂ v t g) := by
  obtain ⟨S, hS⟩ := ArtinGaloisProofs.HeckeSpectralMeasurePair.exists_finset_heckeEigenvalue_eq_sum v g
  rw [hS, hS, star_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [star_mul', star_prod]
  congr 1
  · unfold dl; simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [star_zpow₀]

theorem satake_card_annulus_map_star_eq_map_inv (hU : ArtinGalois.AutomorphicHeckeAnalysis.SatakeUnitarityUniqueness.SatUnit) {S : RamanujanSelberg.RealIsobaricSum k} (hS : ArtinGalois.Pair.IsSum S) (hr : S.rank = r)
    {v : RamanujanSelberg.Pl k} {a : Multiset ℂ} (ha : IsobaricHasSatakeParameter S v a) :
    Multiset.card a = r ∧ (∀ z ∈ a, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖z‖ ∧ ‖z‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧
      a.map star = a.map (·⁻¹) := by
  obtain ⟨b, hb, rfl⟩ := ha
  have hx : ∀ i, (b i).map (fun z : ℂ => z * ((RamanujanSelberg.q v ^ (-S.x i) : ℝ) : ℂ)) = b i := fun i => by
    rw [hS.1 i, neg_zero, Real.rpow_zero, Complex.ofReal_one]; simp
  simp only [hx]
  have hq : 1 ≤ RamanujanSelberg.q v := (ArtinGaloisProofs.HeckeSpectralMeasurePair.q_gt v).le
  refine ⟨?_, fun z hz => ?_, ?_⟩
  · rw [Multiset.card_sum, ← hr]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨ψ, -, -, hs⟩ := hb i
    exact hs.1
  · obtain ⟨i, -, hzi⟩ := Multiset.mem_sum.1 hz
    obtain ⟨ψ, hψ, h0, hs⟩ := hb i
    obtain ⟨t, ht⟩ := enum (b i) hs.1
    rw [← ht] at hs hzi
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hzi
    have hnr : ((S.f i).n : ℝ) ≤ r := by
      rw [← hr]; exact_mod_cast Finset.single_le_sum (f := fun i => (S.f i).n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    obtain ⟨l1, l2⟩ := sat_ann (exists_norm_le_of_mem_sp hψ) h0 (S.f i).pos hs j
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg hnr)).trans l1,
      l2.trans (Real.rpow_le_rpow_of_exponent_le hq hnr)⟩
  · have e : ∀ f : ℂ → ℂ, Multiset.map f (∑ i, b i) = ∑ i, (b i).map f := fun f =>
      map_sum (Multiset.mapAddMonoidHom f) b Finset.univ
    rw [e, e]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨ψ, hψ, h0, hs⟩ := hb i
    exact hU k (S.f i) v ψ (b i) hψ h0 hs

theorem mem_carrier_and_star_evX_inv_of_isX (hU : ArtinGalois.AutomorphicHeckeAnalysis.SatakeUnitarityUniqueness.SatUnit) {Sg : Finset (RamanujanSelberg.Pl k)} {S : RamanujanSelberg.RealIsobaricSum k} {x : ArtinGalois.Pair.Dat k}
    (hX : IsDatumOfIsobaricSum Sg r S x) : x ∈ ArtinGaloisProofs.HeckeSpectralMeasurePair.SpectralCarrier Sg r ∧
      ∀ v ∉ Sg, ∀ g : GL (Fin r) (v.adicCompletion k), star (evX x v g⁻¹) = evX x v g := by
  obtain ⟨hS, hr, h0, hv⟩ := hX
  have per : ∀ v ∉ Sg, ∃ t : Fin r → ℂ, (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧
      (∀ m, x v m = ∑ i, t i ^ m) ∧ ∀ g : GL (Fin r) (v.adicCompletion k), star (evX x v g⁻¹) = evX x v g := by
    intro v hvS
    obtain ⟨a, ha, hxa⟩ := hv v hvS
    obtain ⟨hc, hann, hst⟩ := satake_card_annulus_map_star_eq_map_inv hU hS hr ha
    obtain ⟨t, rfl⟩ := enum a hc
    have hA : ∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ) := fun i =>
      hann _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
    have hps : ∀ m, x v m = ∑ i, t i ^ m := fun m => by
      rw [hxa m, ArtinGalois.Pair.ps, Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl
    have ht : ∀ i, t i ≠ 0 := fun i => ArtinGaloisProofs.HeckeSpectralMeasurePair.ann_ne (v := v) hA i
    refine ⟨t, hA, hps, fun g => ?_⟩
    rw [Multiset.map_map, Multiset.map_map] at hst
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin r), (fun i => star (t i)) = (fun i => (t i)⁻¹) ∘ σ :=
      ArtinGaloisProofs.HeckeSpectralMeasurePair.perm_of_map hst.symm
    rw [ArtinGaloisProofs.HeckeSpectralMeasurePair.evalDatum_eq_heckeEigenvalue ht hps, ArtinGaloisProofs.HeckeSpectralMeasurePair.evalDatum_eq_heckeEigenvalue ht hps, ← lamG_star_param, hσ,
      ArtinGaloisProofs.a12_satake.lamG_comp_perm v (fun i => inv_ne_zero (ht i)) σ, ArtinGaloisProofs.SphericalEigenvalueInverseRoots.sphericalEigenvalue_inv_inv v ht g]
  refine ⟨⟨h0, fun v hvS => ?_⟩, fun v hvS => (per v hvS).choose_spec.2.2⟩
  obtain ⟨t, hA, hps, -⟩ := per v hvS
  exact ⟨t, hA, hps⟩

theorem star_evW_eq_evW_map_inv (hU : ArtinGalois.AutomorphicHeckeAnalysis.SatakeUnitarityUniqueness.SatUnit) {Sg : Finset (RamanujanSelberg.Pl k)} {S : RamanujanSelberg.RealIsobaricSum k} {x : ArtinGalois.Pair.Dat k}
    (hX : IsDatumOfIsobaricSum Sg r S x) (l : ArtinGalois.AdelicMeasuresSpectralDensities.LocalElementWord k r) (hl : ∀ p ∈ l, p.1 ∉ Sg) :
    star (ArtinGalois.AdelicMeasuresSpectralDensities.evW l x) = ArtinGalois.AdelicMeasuresSpectralDensities.evW (l.map fun p => ⟨p.1, p.2⁻¹⟩) x := by
  unfold ArtinGalois.AdelicMeasuresSpectralDensities.evW
  rw [show star ((l.map fun p => evX x p.1 p.2⁻¹).prod) =
    (starRingEnd ℂ) ((l.map fun p => evX x p.1 p.2⁻¹).prod) from rfl, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply, inv_inv]
  exact (mem_carrier_and_star_evX_inv_of_isX hU hX).2 p.1 (hl p hp) p.2

end data
end ArtinGaloisProofs.SatakeDataUniqueness
