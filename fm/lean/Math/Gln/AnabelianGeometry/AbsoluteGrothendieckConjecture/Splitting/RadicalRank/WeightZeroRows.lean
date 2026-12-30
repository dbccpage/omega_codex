import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.AnnihilatorWeights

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

theorem mem_annihilator_rows_of_weight_zero (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (hζ1 : ζ ≠ 1)
    (hr : Module.finrank ℂ_[p] (A.radicalAt ζ) = 1)
    (hP1 : ∀ (k k' : ℤ) (x x' v : Fin A.R → ℂ_[p]), A.EigR act U ζ k x → A.EigR act U ζ⁻¹ k' x' →
      k + k' ≠ 1 → A.B.map (ev p ζ) *ᵥ v = x' → x ⬝ᵥ v = 0)
    {m : ℕ} (a : Fin m → Fin A.R → ℂ_[p]) (k : Fin m → ℤ) (I : Finset (Fin m))
    (hE : ∀ i, A.EigR act U ζ (k i) (a i))
    (hspan : ∀ x, x ⬝ᵥ A.ρz ζ = 0 → ∃ (c : Fin m → ℂ_[p]) (e : ℂ_[p]), x = ∑ i, c i • a i + e • A.dz ζ)
    (hIz : ∀ x, (∀ z ∈ A.SpanOfValuesAt ζ, x ⬝ᵥ z = 0) → ∃ (c : Fin m → ℂ_[p]) (e : ℂ_[p]),
      (∀ i ∉ I, c i = 0) ∧ x = ∑ i, c i • a i + e • A.dz ζ)
    {m' : ℕ} (a' : Fin m' → Fin A.R → ℂ_[p]) (k' : Fin m' → ℤ) (I' : Finset (Fin m'))
    (hE' : ∀ i, A.EigR act U ζ⁻¹ (k' i) (a' i))
    (hind' : ∀ (c : Fin m' → ℂ_[p]) (e : ℂ_[p]), ∑ i, c i • a' i = e • A.dz ζ⁻¹ → c = 0)
    (hIz' : ∀ x, (∃ (c : Fin m' → ℂ_[p]) (e : ℂ_[p]), (∀ i ∉ I', c i = 0) ∧ x = ∑ i, c i • a' i + e • A.dz ζ⁻¹) →
      ∀ z ∈ A.SpanOfValuesAt ζ⁻¹, x ⬝ᵥ z = 0)
    (hone' : ∀ l, k' l = 1 → l ∈ I')
    (hcard : Fintype.card {l // k' l = 1} = Fintype.card {j // k j = 0}) :
    ∀ j, k j = 0 → j ∈ I := by
  classical
  intro j0 hk0
  by_contra hj0
  choose vv hvv using fun l : Fin m' => exists_B_map_ev_mulVec_eq A hA hζ (a' l)
  have hdz : ∀ l, A.dz ζ ⬝ᵥ vv l = 0 := fun l => dz_dotProduct_eq_zero_of_mulVec_eq A hA hζ (hvv l) (hE' l).1
  have hoff : ∀ j (l : {l // k' l = 1}), k j ≠ 0 → a j ⬝ᵥ vv l = 0 := fun j l hj =>
    hP1 (k j) (k' l) (a j) (a' l) (vv l) (hE j) (hE' l) (by rw [l.2]; omega) (hvv l)
  let Mx : Matrix {j // k j = 0} {l // k' l = 1} ℂ_[p] := Matrix.of fun j l => a j ⬝ᵥ vv l
  have hMx : ∀ (c : {l // k' l = 1} → ℂ_[p]) (j : Fin m),
      a j ⬝ᵥ (∑ l, c l • vv l) = ∑ l, c l * (a j ⬝ᵥ vv l) := by
    intro c j
    rw [dotProduct_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [dotProduct_smul, smul_eq_mul]
  have hMv : ∀ (c : {l // k' l = 1} → ℂ_[p]) (j : {j // k j = 0}),
      (Mx *ᵥ c) j = a j ⬝ᵥ (∑ l, c l • vv l) := by
    intro c j
    rw [hMx]
    simp only [Mx, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hBv : ∀ c : {l // k' l = 1} → ℂ_[p], A.B.map (ev p ζ) *ᵥ (∑ l, c l • vv l) = ∑ l, c l • a' l := by
    intro c; rw [mulVec_sum]; exact Finset.sum_congr rfl fun l _ => by rw [mulVec_smul, hvv]
  have hdzv : ∀ c : {l // k' l = 1} → ℂ_[p], A.dz ζ ⬝ᵥ (∑ l, c l • vv l) = 0 := by
    intro c; rw [dotProduct_sum]; exact Finset.sum_eq_zero fun l _ => by rw [dotProduct_smul, hdz, smul_zero]
  have hext : ∀ c : {l // k' l = 1} → ℂ_[p], ∑ l, c l • a' l =
      ∑ l : Fin m', (if h : k' l = 1 then c ⟨l, h⟩ else 0) • a' l := by
    intro c
    have hs := Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun l => k' l = 1))
      (f := fun l : Fin m' => (if h : k' l = 1 then c ⟨l, h⟩ else 0) • a' l) (fun l _ hl => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl; simp [hl])
    rw [← hs, Finset.sum_subtype _ (p := fun l => k' l = 1) (fun l => by simp)]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  have hinj : Function.Injective Mx.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hcj : ∀ j, a j ⬝ᵥ (∑ l, c l • vv l) = 0 := by
      intro j
      by_cases hj : k j = 0
      · rw [← hMv c ⟨j, hj⟩]
        have := congrFun hc ⟨j, hj⟩
        rwa [Matrix.mulVecLin_apply] at this
      · rw [hMx]; exact Finset.sum_eq_zero fun l _ => by rw [hoff j l hj, mul_zero]
    obtain ⟨t, ht⟩ := exists_eq_smul_of_dotProduct_eq_zero₂ (A.ρz ζ) _ fun y hy => by
      obtain ⟨c', e, rfl⟩ := hspan y hy
      rw [add_dotProduct, sum_dotProduct, smul_dotProduct, hdzv, smul_zero, add_zero]
      exact Finset.sum_eq_zero fun j _ => by rw [smul_dotProduct, hcj, smul_zero]
    have hs := hBv c
    rw [ht, mulVec_smul, B_map_ev_mulVec_rhoz A hA hζ, hext] at hs
    have h0 := hind' _ t hs.symm
    funext l
    have := congrFun h0 l.1
    simpa [l.2] using this
  have hfr : Module.finrank ℂ_[p] ({l // k' l = 1} → ℂ_[p]) =
      Module.finrank ℂ_[p] ({j // k j = 0} → ℂ_[p]) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hcard]
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj
    (Pi.single ⟨j0, hk0⟩ 1)
  obtain ⟨v, hvdef⟩ : ∃ v, v = ∑ l, c l • vv l := ⟨_, rfl⟩
  have hav : ∀ j, a j ⬝ᵥ v = if j = j0 then 1 else 0 := by
    intro j
    by_cases hj : k j = 0
    · rw [hvdef, ← hMv c ⟨j, hj⟩, ← Matrix.mulVecLin_apply, hc]
      simp [Pi.single_apply, Subtype.ext_iff]
    · have hne : j ≠ j0 := fun e => hj (e ▸ hk0)
      rw [if_neg hne, hvdef, hMx]
      exact Finset.sum_eq_zero fun l _ => by rw [hoff j l hj, mul_zero]
  have hvJ : v ∈ A.SpanOfValuesAt ζ := mem_of_ann _ v fun y hy => by
    obtain ⟨c', e, hc', rfl⟩ := hIz y hy
    rw [add_dotProduct, sum_dotProduct, smul_dotProduct, hvdef, hdzv, smul_zero, add_zero, ← hvdef]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_dotProduct, hav]
    by_cases hj : j = j0
    · subst hj; rw [hc' _ hj0, zero_smul]
    · rw [if_neg hj, smul_zero]
  have hvP : v ∈ A.orthogonalComplementAt ζ := (mem_orthogonalComplementAt A).2 fun w hw => by
    rw [ChainFormData.bz, hvdef, hBv, dotProduct_comm, sum_dotProduct]
    exact Finset.sum_eq_zero fun l _ => by
      rw [smul_dotProduct, row_dotProduct_eq_zero_of_mem_Jz A a' I' hIz' (hone' l l.2) w hw, smul_zero]
  obtain ⟨t, ht⟩ := rad_line A hA hζ hζ1 hr (Submodule.mem_inf.2 ⟨hvJ, hvP⟩)
  have h1 := hav j0
  rw [if_pos rfl, ht, dotProduct_smul, (hE j0).1, smul_zero] at h1
  exact zero_ne_one h1

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det2
