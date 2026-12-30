import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Unfolding.ColumnMeanKernel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal

namespace GeneralLinearForms.Proofs₂.UnfoldingColumnMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def ColumnParabolicSubgroup {R : Type} [CommRing R] {n : ℕ} (h : MatApi R n) (p : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | IsUnipotentFromRow p g}
  mul_mem' := fun {a b} ha hb => (h.qs p).2.1 a b ha hb
  one_mem' := (h.qs p).1
  inv_mem' := fun {a} ha => (h.qs p).2.2 a ha
def ColumnAuxiliarySubgroup {R : Type} [CommRing R] {n : ℕ} (h : MatApi R n) (p : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | IsUnipotentTrivialColumns₂ p g}
  mul_mem' := fun {a b} ha hb => (h.zs p).2.1 a b ha hb
  one_mem' := (h.zs p).1
  inv_mem' := fun {a} ha => (h.zs p).2.2 a ha

variable {k : Type} [Field k] [NumberField k]
theorem cont_uni {n i : ℕ} : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have : Continuous (blk : (Blk n i → Ad k) → _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩
theorem cont_col {n l : ℕ} : Continuous (col l : (Fin l → Ad k) → G k n) :=
  cont_uni.comp (continuous_pi fun p => by split_ifs <;> fun_prop)

theorem main : AdelicAnalysis.St_avg → St_mat → ReductionTheoryDef4 → St_uni → ReductionTheoryDef1 := by
  intro _ hM hQ hU k _ _ _ n p F hp mF iQ iZ iF
  obtain ⟨cQ, sQ, hq, D, mD, eD, hD⟩ := hQ k n p
  obtain ⟨ν, B, sν, hν, htr, hinv, hconj, -, mB, hB1, -, hB, hcol⟩ := hU k n p
  have Mk := hM k n
  have MA := hM (Ad k) n
  have mapQ : ∀ γ : GL (Fin n) k, IsUnipotentFromRow p γ → IsUnipotentFromRow p (rat γ : G k n) := fun γ h =>
    (((Mk.map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.1 p h)
  have mapZ : ∀ γ : GL (Fin n) k, IsUnipotentTrivialColumns₂ p γ → IsUnipotentTrivialColumns₂ p (rat γ : G k n) := fun γ h =>
    (((Mk.map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.2 p h)
  have hle : ColumnAuxiliarySubgroup Mk p ≤ ColumnParabolicSubgroup Mk p := fun γ h => (Mk.qz p hp.le γ).2 ⟨γ, 1, h, by simp⟩
  have : Countable (ColumnParabolicSubgroup Mk p) := cQ
  have : Countable (ColumnAuxiliarySubgroup Mk p) := (Subgroup.inclusion_injective hle).countable
  have mcol : Measurable (col p : (Fin p → Ad k) → G k n) := cont_col.measurable
  have key : ∀ f : G k n → ℝ≥0∞, Measurable f → IsInvariantRationalUnipotentFromRow p f →
      ∫⁻ g, ∫⁻ y in B, f (y * g) ∂ν ∂qm k n p = ∫⁻ g, f g ∂qm k n p := by
    intro f mf hf
    rw [eD]
    refine core (rat : GL (Fin n) k →* G k n) (ColumnParabolicSubgroup Mk p) (ColumnAuxiliarySubgroup Mk p) hle ?_ {y | IsUnipotentTrivialColumns₂ p y} (fun y hy => (MA.zs p).2.2 y hy) ?_ ν hν
      (fun δ hδ => (htr _ (mapZ δ hδ)).2) hinv (fun γ hγ => hconj γ hγ) B D mB mD hB hD Measure.haar ?_ hB1 f mf
      (fun γ hγ g => hf γ g hγ)
    · intro γ hγ δ hδ
      have := (Mk.nor p p γ⁻¹ δ le_rfl ((Mk.qs p).2.2 γ hγ) hδ).1
      rw [inv_inv] at this
      exact this
    · intro γ hγ y hy
      have := (MA.nor p p (rat γ)⁻¹ y le_rfl ((MA.qs p).2.2 _ (mapQ γ hγ)) hy).1
      rw [inv_inv] at this
      exact this
    · intro f mf
      rw [← eD]
      exact hq f mf
  have e1 : ∀ g, avg (fun x : Fin p → Ad k => F (col p x * g)) = ∫ y in B, F (y * g) ∂ν := by
    intro g
    refine (map_eq_and_integral_eq_of_lintegral_indicator _ _ _ _ (mF.comp (mcol.mul_const g)) (mF.comp (measurable_mul_const g)) fun s hs => ?_).2
    exact (hcol hp (fun y => s.indicator 1 (F (y * g))) ((measurable_one.indicator hs).comp (mF.comp (measurable_mul_const g)))
      (fun z y hz => by simp only [mul_assoc, iZ z (y * g) hz])).symm
  simp_rw [e1]
  refine (cplx (qm k n p) (ν.restrict B) F (fun g y => F (y * g)) mF ?_ (fun s hs => ?_) iF).symm
  · exact mF.comp (measurable_snd.mul measurable_fst)
  · exact key (fun g => s.indicator 1 (F g)) ((measurable_one.indicator hs).comp mF) (fun γ g hγ => by simp only [iQ γ g hγ])

end GeneralLinearForms.Proofs₂.UnfoldingColumnMean
