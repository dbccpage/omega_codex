import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.JointSpectrum
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section inst
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) [Z.μ.IsMulRightInvariant]

abbrev PlaceCartanIndex (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : Type := {p : RamanujanSelberg.Pl k × (Fin r → ℤ) // p.1 ∉ Sg}

instance : Countable (PlaceCartanIndex Sg r) := inferInstance

def CartanHeckeOperator (p : PlaceCartanIndex Sg r) : HS Z Sg →L[ℂ] HS Z Sg := Top Z Sg p.2 (tμ r p.1.1 p.1.2)

theorem cartan' (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) :
    ∃ μ : Fin r → ℤ, ∃ k1 ∈ RamanujanSelberg.KO v r, ∃ k2 ∈ RamanujanSelberg.KO v r, y = k1 * tμ r v μ * k2 := by
  obtain ⟨k1, h1, μ, k2, h2, e⟩ := cartan_dom y
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at h1 h2
  exact ⟨μ, k1, h1, k2, h2, e⟩

def cμ (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) : Fin r → ℤ := (cartan' v y).choose

theorem cμ_spec (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) :
    ∃ k1 ∈ RamanujanSelberg.KO v r, ∃ k2 ∈ RamanujanSelberg.KO v r, y = k1 * tμ r v (cμ v y) * k2 := (cartan' v y).choose_spec

def ix {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (y : GL (Fin r) (v.adicCompletion k)) : PlaceCartanIndex Sg r := ⟨(v, cμ v y), hv⟩

theorem heckeOperator_eq_cartanHeckeOperator {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (y : GL (Fin r) (v.adicCompletion k)) :
    Top Z Sg hv y = CartanHeckeOperator Z Sg (ix Sg hv y) := by
  obtain ⟨k1, h1, k2, h2, e⟩ := cμ_spec v y
  show Top Z Sg hv y = Top Z Sg hv (tμ r v (cμ v y))
  conv_lhs => rw [e]
  exact heckeOperator_doubleCoset_invariant Z Sg hv _ h1 h2

theorem commute_Tg_and_commute_star (p q : PlaceCartanIndex Sg r) : Commute (CartanHeckeOperator Z Sg p) (CartanHeckeOperator Z Sg q) ∧ Commute (CartanHeckeOperator Z Sg p) (star (CartanHeckeOperator Z Sg q)) := by
  refine ⟨Top_commute Z Sg p.2 q.2 _ _, ?_⟩
  show Commute (Top Z Sg p.2 _) (star (Top Z Sg q.2 _))
  rw [Top_star]
  exact Top_commute Z Sg p.2 q.2 _ _

end inst

section rel
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) [Z.μ.IsMulRightInvariant]
  {Φ : ((PlaceCartanIndex Sg r → ℂ) → ℂ) → HS Z Sg →L[ℂ] HS Z Sg} {μ : HS Z Sg → Measure (PlaceCartanIndex Sg r → ℂ)}

theorem Φ_zero (hS : SpecOut (CartanHeckeOperator Z Sg) Φ μ) : Φ 0 = 0 := by
  have := Φ_smul hS boundedMeasurable_one₂ 0
  simpa using this

theorem Φ_sum (hS : SpecOut (CartanHeckeOperator Z Sg) Φ μ) {α : Type} (s : Finset α) (f : α → (PlaceCartanIndex Sg r → ℂ) → ℂ) (hf : ∀ a, IsBoundedMeasurable₃ (f a)) :
    IsBoundedMeasurable₃ (∑ a ∈ s, f a) ∧ Φ (∑ a ∈ s, f a) = ∑ a ∈ s, Φ (f a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using (boundedMeasurable_smul₂ 0 boundedMeasurable_one₂), by simp [Φ_zero Z Sg hS]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨boundedMeasurable_add₂ (hf a) ih.1, by rw [Φ_add hS (hf a) ih.1, ih.2]⟩

theorem rel_eq (hS : SpecOut (CartanHeckeOperator Z Sg) Φ μ) {m m' : (PlaceCartanIndex Sg r → ℂ) → ℂ} (hm : IsBoundedMeasurable₃ m) (hm' : IsBoundedMeasurable₃ m') (h : Φ m = Φ m')
    (w : HS Z Sg) : ∀ᵐ x ∂μ w, m x = m' x := by
  have hb := boundedMeasurable_add₂ hm (boundedMeasurable_smul₂ (-1) hm')
  have h0 : Φ (m + (-1 : ℂ) • m') = 0 := by
    rw [Φ_add hS hm (boundedMeasurable_smul₂ _ hm'), Φ_smul hS hm', h]; simp
  filter_upwards [ker_ae hS hb h0 w] with x hx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
  linear_combination hx

end rel

section ops2
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) [Z.μ.IsMulRightInvariant]

theorem isReps_topHeckeGenerator_inv_singleton (v : RamanujanSelberg.Pl k) : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) (gi v r r)⁻¹ {(gi v r r)⁻¹} := by
  have hz : ∀ y, (gi v r r)⁻¹ * y = y * (gi v r r)⁻¹ := fun y => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, topHeckeGenerator_mul_comm v y, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨fun j hj => ⟨1, one_mem _, 1, one_mem _, by rw [Finset.mem_singleton.1 hj]; group⟩, fun u hu w hw => ?_⟩
  have e : ((gi v r r)⁻¹)⁻¹ * (u * (gi v r r)⁻¹ * w) = u * w := by
    rw [inv_inv, ← mul_assoc, ← mul_assoc, topHeckeGenerator_mul_comm v u]; group
  refine ⟨(gi v r r)⁻¹, ⟨Finset.mem_singleton_self _, by rw [e]; exact mul_mem hu hw⟩,
    fun j hj => Finset.mem_singleton.1 hj.1⟩

theorem Top_central {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) : Top Z Sg hv (gi v r r) * Top Z Sg hv (gi v r r)⁻¹ = 1 := by
  refine H_ext Z Sg fun f => ?_
  have hf : Z.L2 Sg f.1 := f.2
  have kf := hf.2.2.1 v hv
  rw [ContinuousLinearMap.mul_apply, Top_eq, Top_eq, ContinuousLinearMap.one_apply]
  congr 1
  refine Subtype.ext (funext fun x => ?_)
  simp only [val_sphericalHeckeMap]
  rw [ArtinGaloisProofs.a12_satake.hecke_J (hecke_right_invariant v _ kf) (one_mem _) (one_mem _) (show gi v r r = 1 * gi v r r * 1 by group)
    (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact reps_z v) x, Finset.sum_singleton,
    ArtinGaloisProofs.a12_satake.hecke_J kf (one_mem _) (one_mem _) (show (gi v r r)⁻¹ = 1 * (gi v r r)⁻¹ * 1 by group)
    (isReps_topHeckeGenerator_inv_singleton v) _, Finset.sum_singleton, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]


end ops2
end ArtinGaloisProofs.HeckeSpectralMeasurePair
