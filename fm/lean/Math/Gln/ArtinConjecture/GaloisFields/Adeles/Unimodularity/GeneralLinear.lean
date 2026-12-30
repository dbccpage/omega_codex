import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.a12_unimod
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

instance borelG : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
instance borelU : BorelSpace (AdelicUpperUnipotent k r) := ⟨rfl⟩

theorem lcG : LocallyCompactSpace (RamanujanSelberg.G k r) :=
  (RamanujanSelberg.AdelicModelIsomorphism.e : RamanujanSelberg.G k r ≃ₜ* RamanujanSelberg.GK k r).toHomeomorph.isOpenEmbedding.locallyCompactSpace

theorem scG : SecondCountableTopology (RamanujanSelberg.G k r) :=
  (RamanujanSelberg.AdelicModelIsomorphism.e : RamanujanSelberg.G k r ≃ₜ* RamanujanSelberg.GK k r).toHomeomorph.secondCountableTopology

theorem g_right (μ : Measure (RamanujanSelberg.G k r)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  let e : RamanujanSelberg.G k r ≃ₜ* RamanujanSelberg.GK k r := RamanujanSelberg.AdelicModelIsomorphism.e
  have : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have : (μ.map e).IsMulRightInvariant := RankinSelbergTheory.L2.haar_right (K := k) (n := r) (μ.map e)
  have hm : Measurable e := e.continuous.measurable
  have hs : Measurable e.symm := e.symm.continuous.measurable
  have h1 : μ = (μ.map e).map e.symm := by
    rw [Measure.map_map hs hm]
    have : (e.symm ∘ e : RamanujanSelberg.G k r → RamanujanSelberg.G k r) = id := funext fun x => e.symm_apply_apply x
    rw [this, Measure.map_id]
  refine ⟨fun g => ?_⟩
  have hc : ((· * g) ∘ e.symm : RamanujanSelberg.GK k r → RamanujanSelberg.G k r) = e.symm ∘ (· * e g) := by
    funext y; simp [map_mul]
  rw [h1, Measure.map_map (measurable_mul_const g) hs, hc, ← Measure.map_map hs (measurable_mul_const (e g)),
    map_mul_right_eq_self]

theorem g_inv (μ : Measure (RamanujanSelberg.G k r)) [μ.IsHaarMeasure] : μ.IsInvInvariant := by
  have := lcG (k := k) (r := r)
  have := scG (k := k) (r := r)
  have := g_right μ
  exact SymplecticTransfer.haar_inv_of_right μ

end ArtinGaloisProofs.a12_unimod
