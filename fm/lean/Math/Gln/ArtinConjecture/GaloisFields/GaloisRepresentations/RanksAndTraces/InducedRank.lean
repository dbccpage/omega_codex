import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_ranks
open ArtinGalois.Par
open LocalCorrespondence (WD)

theorem sum_map_finset_sum_multiset₂ {ι α : Type} [Fintype ι] (m : ι → Multiset α) (f : α → ℕ) :
    ((∑ i, m i).map f).sum = ∑ i, ((m i).map f).sum :=
  map_sum ({ toFun := fun s => (s.map f).sum, map_zero' := by simp, map_add' := fun a b => by simp } : Multiset α →+ ℕ) m _

theorem sum_dim_induced_eq_two (k : ℕ) (t : ℝ) : ((SymmetricPowerDeduction.RI.D k t).map SymmetricPowerDeduction.RI.dim).sum = 2 := by
  unfold SymmetricPowerDeduction.RI.D SymmetricPowerDeduction.RI.dim
  split_ifs <;> simp

theorem dimInd (P : ComplexParameter₅) : ((AutomorphicRepresentationsGL.weilInductionComplexReal P).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = 2 * P.card := by
  induction P using Multiset.induction_on with
  | empty => simp [AutomorphicRepresentationsGL.weilInductionComplexReal]
  | cons a P ih =>
    have : AutomorphicRepresentationsGL.weilInductionComplexReal (a ::ₘ P) = ((SymmetricPowerDeduction.RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re)) + AutomorphicRepresentationsGL.weilInductionComplexReal P := by
      simp [AutomorphicRepresentationsGL.weilInductionComplexReal]
    rw [this, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_map, Multiset.card_cons]
    simp [Function.comp_def, sum_dim_induced_eq_two]
    ring

theorem orient_card {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (v : InfinitePlace F) (w : InfinitePlace K) (P : ComplexParameter₅) : (ArtinGalois.Aut.orient v w P).card = P.card := by
  unfold ArtinGalois.Aut.orient
  split_ifs <;> simp

theorem ind_n {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (φ' : Fam K) (φ : Fam F) (h : Ind φ' φ) : φ.n = Module.finrank F K * φ'.n := by
  obtain ⟨-, hr, hc⟩ := h
  have key : ∀ v : InfinitePlace F, v.mult * φ.n =
      ∑ w : InfinitePlace K with w.comap (algebraMap F K) = v, w.mult * φ'.n := by
    intro v
    rw [Finset.sum_subtype (p := fun w => w.comap (algebraMap F K) = v) _ (fun w => by simp)]
    by_cases hv : v.IsReal
    · rw [show v.mult = 1 from by simp [InfinitePlace.mult, hv], one_mul, ← φ.dimR v hv, hr v hv, sum_map_finset_sum_multiset₂]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with hw
      · rw [φ'.dimR, show w.1.mult = 1 from by simp [InfinitePlace.mult, hw], one_mul]
      · rw [dimInd, φ'.dimC, show w.1.mult = 2 from by simp [InfinitePlace.mult, hw]]
    · have hv' : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hv
      rw [show v.mult = 2 from by simp [InfinitePlace.mult, hv], ← φ.dimC v hv', hc v hv', Multiset.card_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hw : w.1.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1
        fun hw => hv (w.2 ▸ hw.comap (algebraMap F K))
      rw [dif_pos hw, orient_card, φ'.dimC,
        show w.1.mult = 2 from by simp [InfinitePlace.mult, InfinitePlace.not_isReal_iff_isComplex.2 hw]]
  have hs : (∑ v : InfinitePlace F, v.mult) * φ.n = (∑ w : InfinitePlace K, w.mult) * φ'.n := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_fiberwise Finset.univ (fun w : InfinitePlace K => w.comap (algebraMap F K))]
    exact Finset.sum_congr rfl fun v _ => key v
  rw [InfinitePlace.sum_mult_eq, InfinitePlace.sum_mult_eq, ← Module.finrank_mul_finrank ℚ F K, mul_assoc] at hs
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hs

end ArtinGaloisProofs.e_ranks
