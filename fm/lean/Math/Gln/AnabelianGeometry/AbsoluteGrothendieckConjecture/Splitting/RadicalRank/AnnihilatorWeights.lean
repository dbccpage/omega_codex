import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.FormAtTorsionPoint

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det2
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))

theorem row_dotProduct_eq_zero_of_mem_Jz {ζ : Fin A.h → ℂ_[p]} {m : ℕ} (a : Fin m → Fin A.R → ℂ_[p]) (I : Finset (Fin m))
    (hI : ∀ x, (∃ (c : Fin m → ℂ_[p]) (e : ℂ_[p]), (∀ i ∉ I, c i = 0) ∧ x = ∑ i, c i • a i + e • A.dz ζ) →
      ∀ z ∈ A.SpanOfValuesAt ζ, x ⬝ᵥ z = 0) {i : Fin m} (hi : i ∈ I) : ∀ z ∈ A.SpanOfValuesAt ζ, a i ⬝ᵥ z = 0 :=
  hI _ ⟨Pi.single i 1, 0, fun j hj => by
    rw [Pi.single_apply, if_neg (fun e : j = i => hj (e ▸ hi))], by simp [Pi.single_apply, ite_smul]⟩

theorem dz_dotProduct_eq_zero_of_mulVec_eq (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) {v x : Fin A.R → ℂ_[p]}
    (hv : A.B.map (ev p ζ) *ᵥ v = x) (hx : x ⬝ᵥ A.ρz ζ⁻¹ = 0) : A.dz ζ ⬝ᵥ v = 0 := by
  have := rhoz_inv_dotProduct_B_mulVec A hA hζ v
  rw [hv, dotProduct_comm, hx] at this
  exact neg_eq_zero.1 this.symm

theorem weight_le_one_of_mem_annihilator_rows (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (hζ1 : ζ ≠ 1)
    (hr : Module.finrank ℂ_[p] (A.radicalAt ζ) = 1)
    (hP1 : ∀ (k k' : ℤ) (x x' v : Fin A.R → ℂ_[p]), A.EigR act U ζ k x → A.EigR act U ζ⁻¹ k' x' →
      k + k' ≠ 1 → A.B.map (ev p ζ) *ᵥ v = x' → x ⬝ᵥ v = 0)
    {m : ℕ} (a : Fin m → Fin A.R → ℂ_[p]) (k : Fin m → ℤ) (I : Finset (Fin m))
    (hE : ∀ i, A.EigR act U ζ (k i) (a i))
    (hIz : ∀ x, (∀ z ∈ A.SpanOfValuesAt ζ, x ⬝ᵥ z = 0) → ∃ (c : Fin m → ℂ_[p]) (e : ℂ_[p]),
      (∀ i ∉ I, c i = 0) ∧ x = ∑ i, c i • a i + e • A.dz ζ)
    (hpos : ∀ i ∈ I, 0 ≤ k i)
    {m' : ℕ} (a' : Fin m' → Fin A.R → ℂ_[p]) (k' : Fin m' → ℤ) (I' : Finset (Fin m'))
    (hE' : ∀ i, A.EigR act U ζ⁻¹ (k' i) (a' i))
    (hind' : ∀ (c : Fin m' → ℂ_[p]) (e : ℂ_[p]), ∑ i, c i • a' i = e • A.dz ζ⁻¹ → c = 0)
    (hIz' : ∀ x, (∃ (c : Fin m' → ℂ_[p]) (e : ℂ_[p]), (∀ i ∉ I', c i = 0) ∧ x = ∑ i, c i • a' i + e • A.dz ζ⁻¹) →
      ∀ z ∈ A.SpanOfValuesAt ζ⁻¹, x ⬝ᵥ z = 0) :
    ∀ i ∈ I', k' i ≤ 1 := by
  intro i hi
  by_contra hk
  have hx' := row_dotProduct_eq_zero_of_mem_Jz A a' I' hIz' hi
  obtain ⟨v, hv⟩ := exists_B_map_ev_mulVec_eq A hA hζ (a' i)
  have hdv := dz_dotProduct_eq_zero_of_mulVec_eq A hA hζ hv (hE' i).1
  have hvJ : v ∈ A.SpanOfValuesAt ζ := mem_of_ann _ v fun y hy => by
    obtain ⟨c, e, hc, rfl⟩ := hIz y hy
    rw [add_dotProduct, smul_dotProduct, hdv, smul_zero, add_zero, sum_dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ I
    · have h0 := hpos j hj
      rw [smul_dotProduct, hP1 (k j) (k' i) (a j) (a' i) v (hE j) (hE' i) (by omega) hv, smul_zero]
    · rw [hc j hj, zero_smul, zero_dotProduct]
  have hvP : v ∈ A.orthogonalComplementAt ζ := (mem_orthogonalComplementAt A).2 fun w hw => by
    rw [ChainFormData.bz, hv, dotProduct_comm]; exact hx' w hw
  obtain ⟨t, ht⟩ := rad_line A hA hζ hζ1 hr (Submodule.mem_inf.2 ⟨hvJ, hvP⟩)
  have hs : ∑ j, (Pi.single i 1 : Fin m' → ℂ_[p]) j • a' j = t • A.dz ζ⁻¹ := by
    rw [← B_map_ev_mulVec_rhoz A hA hζ, ← mulVec_smul, ← ht, hv]; simp [Pi.single_apply, ite_smul]
  have h0 := congrFun (hind' _ t hs) i
  simp at h0

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det2
