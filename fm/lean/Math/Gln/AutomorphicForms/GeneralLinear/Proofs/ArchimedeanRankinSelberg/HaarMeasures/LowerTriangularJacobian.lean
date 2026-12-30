import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Unfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.BorelTranslates

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LowerTriangularIntegration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure (UpperEntryIndex)

variable {r : ℕ}

def s0 : UpperEntryIndex r ⊕ Fin r → Tri r
  | Sum.inl p => ⟨(Fin.rev p.1.2, Fin.rev p.1.1), (Fin.rev_lt_rev.2 p.2).le⟩
  | Sum.inr i => dgT (Fin.rev i)

theorem s0_bij : Function.Bijective (s0 : UpperEntryIndex r ⊕ Fin r → Tri r) := by
  constructor
  · rintro (p | i) (q | j) h
    · have h1 := congrArg (fun z : Tri r => z.1.1) h
      have h2 := congrArg (fun z : Tri r => z.1.2) h
      simp only [s0, Fin.rev_inj] at h1 h2
      exact congrArg Sum.inl (Subtype.ext (Prod.ext h2 h1))
    · have h1 := congrArg (fun z : Tri r => z.1.1) h
      have h2 := congrArg (fun z : Tri r => z.1.2) h
      simp only [s0, dgT, Fin.rev_inj] at h1 h2
      exact absurd p.2 (by rw [h1, h2]; exact lt_irrefl _)
    · have h1 := congrArg (fun z : Tri r => z.1.1) h
      have h2 := congrArg (fun z : Tri r => z.1.2) h
      simp only [s0, dgT, Fin.rev_inj] at h1 h2
      exact absurd q.2 (by rw [← h1, ← h2]; exact lt_irrefl _)
    · have h1 := congrArg (fun z : Tri r => z.1.1) h
      simp only [s0, dgT, Fin.rev_inj] at h1
      rw [h1]
  · rintro ⟨⟨a, c⟩, h⟩
    rcases lt_or_eq_of_le (show a ≤ c from h) with h' | h'
    · exact ⟨Sum.inl ⟨(Fin.rev c, Fin.rev a), Fin.rev_lt_rev.2 h'⟩, Subtype.ext (by simp [s0])⟩
    · subst h'
      exact ⟨Sum.inr (Fin.rev a), Subtype.ext (by simp [s0, dgT])⟩

def sE : UpperEntryIndex r ⊕ Fin r ≃ Tri r := Equiv.ofBijective s0 s0_bij

variable {𝕜 : Type} [MeasurableSpace 𝕜]

def TriangularCoordinateJoin (x : (UpperEntryIndex r → 𝕜) × (Fin r → 𝕜)) : Tri r → 𝕜 :=
  MeasurableEquiv.piCongrLeft (fun _ : Tri r => 𝕜) sE ((MeasurableEquiv.sumPiEquivProdPi (fun _ : UpperEntryIndex r ⊕ Fin r => 𝕜)).symm x)

theorem Ps_mp (μ : Measure 𝕜) [SigmaFinite μ] : MeasurePreserving (TriangularCoordinateJoin : (UpperEntryIndex r → 𝕜) × (Fin r → 𝕜) → Tri r → 𝕜)
    ((Measure.pi fun _ : UpperEntryIndex r => μ).prod (Measure.pi fun _ : Fin r => μ)) (Measure.pi fun _ : Tri r => μ) :=
  (measurePreserving_piCongrLeft (fun _ : Tri r => μ) sE).comp (measurePreserving_sumPiEquivProdPi_symm (fun _ : UpperEntryIndex r ⊕ Fin r => μ))

theorem Ps_app (x : (UpperEntryIndex r → 𝕜) × (Fin r → 𝕜)) (s : UpperEntryIndex r ⊕ Fin r) : TriangularCoordinateJoin x (s0 s) = (MeasurableEquiv.sumPiEquivProdPi (fun _ : UpperEntryIndex r ⊕ Fin r => 𝕜)).symm x s :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Tri r => 𝕜) sE _ s

theorem Ps_lt (x : (UpperEntryIndex r → 𝕜) × (Fin r → 𝕜)) {c a : Fin r} (h : c < a) : TriangularCoordinateJoin x ⟨(c, a), h.le⟩ = x.1 ⟨(Fin.rev a, Fin.rev c), Fin.rev_lt_rev.2 h⟩ := by
  have := Ps_app x (Sum.inl ⟨(Fin.rev a, Fin.rev c), Fin.rev_lt_rev.2 h⟩)
  simp only [s0, Fin.rev_rev] at this
  exact this

theorem triangularCoordinateJoin_diag (x : (UpperEntryIndex r → 𝕜) × (Fin r → 𝕜)) (a : Fin r) : TriangularCoordinateJoin x (dgT a) = x.2 (Fin.rev a) := by
  have := Ps_app x (Sum.inr (Fin.rev a))
  simp only [s0, Fin.rev_rev] at this
  exact this

theorem prod_rpow_mul_prod_inv_eq_prod_rev (x : Fin r → ℝ) (hx : ∀ i, 0 < x i) :
    (∏ i : Fin r, x i ^ (2 * (i.val : ℝ) - r)) * ∏ p : UpperEntryIndex r, (x p.1.2)⁻¹ = ∏ a : Fin r, x (Fin.rev a) ^ (-(a.val : ℝ) - 1) := by
  have h1 : ∏ p : UpperEntryIndex r, (x p.1.2)⁻¹ = ∏ b : Fin r, ∏ a : Fin r, if a < b then (x b)⁻¹ else 1 := by
    rw [← Finset.prod_subtype (p := fun q : Fin r × Fin r => q.1 < q.2) (Finset.univ.filter fun q : Fin r × Fin r => q.1 < q.2) (fun q => by simp) (fun q => (x q.2)⁻¹),
      Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product_right]
  have h2 : ∀ b : Fin r, (∏ a : Fin r, if a < b then (x b)⁻¹ else 1) = x b ^ (-(b.val : ℝ)) := fun b => by
    rw [← Finset.prod_filter, Finset.prod_const]
    have : (Finset.univ.filter fun a : Fin r => a < b).card = b.val := by
      rw [show (Finset.univ.filter fun a : Fin r => a < b) = Finset.Iio b by ext; simp, Fin.card_Iio]
    rw [this, Real.rpow_neg (hx b).le, Real.rpow_natCast, inv_pow]
  rw [h1, Finset.prod_congr rfl fun b _ => h2 b, ← Finset.prod_mul_distrib, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Real.rpow_add (hx _)]
  simp only [Fin.revPerm_apply]
  congr 1
  have : ((Fin.rev a).val : ℝ) = (r : ℝ) - 1 - a.val := by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]; ring

end GeneralLinearForms.Proofs₂.LowerTriangularIntegration
