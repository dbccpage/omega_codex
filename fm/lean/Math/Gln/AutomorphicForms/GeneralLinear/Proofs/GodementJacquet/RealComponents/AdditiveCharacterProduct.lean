import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealComponents.SuperdiagonalSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerCharacterFactorisation
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem tr_pi (ι : Type) [Fintype ι] (x : ι → ℝ) : Algebra.trace ℝ (ι → ℝ) x = ∑ i, x i := by
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun ℝ ι)]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem trace_mixedSpace_eq_sum [IsTotallyReal k] (x : EE k) : Algebra.trace ℝ (EE k) x = ∑ w, x.1 w := by
  have : IsEmpty {w : InfinitePlace k // w.IsComplex} :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal _)⟩
  rw [Algebra.trace_prod_apply, tr_pi, Subsingleton.elim x.2 0, map_zero, add_zero]

theorem sum_tau [IsTotallyReal k] (F : {w : InfinitePlace k // w.IsReal} → ℝ) :
    ∑ w, F w = ∑ τ : k →+* ℂ, F ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ := by
  symm
  refine Fintype.sum_bijective
    (fun τ : k →+* ℂ => (⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ : {w : InfinitePlace k // w.IsReal}))
    ⟨fun τ τ' h => ?_, fun w => ⟨w.1.embedding, Subtype.ext (InfinitePlace.mk_embedding _)⟩⟩ _ _ fun _ => rfl
  rcases InfinitePlace.mk_eq_iff.1 (congrArg Subtype.val h) with h' | h'
  · exact h'
  · rw [← h', ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal τ)]

theorem additiveCharacter_eq_prod_exp [IsTotallyReal k] (x : EE k) :
    ee x = ∏ τ : k →+* ℂ, exp (2 * Real.pi * I * ((x.1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ : ℝ) : ℂ)) := by
  rw [ee, trace_mixedSpace_eq_sum, sum_tau, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]

theorem gr_eq [IsTotallyReal k] (τ : k →+* ℂ) {g h : G k n} (e : glInfiniteComponent g = glInfiniteComponent h) : gr τ g = gr τ h := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  have := congrArg (fun u : GL (Fin n) (EE k) => u.val i j) e
  change pinf (g.val i j) = pinf (h.val i j) at this
  change (pinf (g.val i j)).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ =
    (pinf (h.val i j)).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩
  rw [this]

theorem psi_zero' (P : St_psi) : psi (0 : Ad k) = 1 := by
  rw [(P k).2.2.2.2 0 (fun v => by rw [map_zero, norm_zero]; exact zero_le_one), map_zero, AdelicAdditiveCharacter₃.archAddChar_zero]

theorem psi_sum (P : St_psi) {ι : Type} (U : Finset ι) (f : ι → Ad k) :
    psi (∑ i ∈ U, f i) = ∏ i ∈ U, psi (f i) := by
  refine Finset.induction_on U ?_ ?_
  · simp [psi_zero' P]
  · intro a U ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, (P k).1, ih]

theorem integral_adele_single_of_norm_le_one (B : AdeleComponentProperties k) (v : Pl k) {x : v.adicCompletion k} (hx : ‖x‖ ≤ 1) : IsIntegralAdele₂ (ev v x) := fun w => by
  by_cases h : w = v
  · subst h; rw [(B.ev w x).2.1]; exact hx
  · rw [(B.ev v x).2.2 w h, norm_zero]; exact zero_le_one

theorem psi_ev (B : AdeleComponentProperties k) (P : St_psi) (v : Pl k) {x : v.adicCompletion k} (hx : ‖x‖ ≤ 1) :
    psi (ev v x) = 1 := by
  rw [(P k).2.2.2.2 _ (integral_adele_single_of_norm_le_one B v hx), (B.ev v x).1, AdelicAdditiveCharacter₃.archAddChar_zero]

theorem psi_prod (B : AdeleComponentProperties k) (P : St_psi) (T : Finset (Pl k)) (s : Ad k) (hT : ∀ v ∈ T, pv v s = 0) :
    psi s = ee (pinf s) * ∏ᶠ v : {v // v ∉ T}, psi (ev v.1 (pv v.1 s)) := by
  have hfin : {v : Pl k | ¬ ‖pv v s‖ ≤ 1}.Finite := Filter.eventually_cofinite.1 (B.ae s)
  have hfin' : ((Subtype.val : {v : Pl k // v ∉ T} → Pl k) ⁻¹' {v : Pl k | ¬ ‖pv v s‖ ≤ 1}).Finite :=
    hfin.preimage Subtype.val_injective.injOn
  obtain ⟨U, hmem⟩ : ∃ U : Finset {v : Pl k // v ∉ T}, ∀ v, v ∈ U ↔ ¬ ‖pv v.1 s‖ ≤ 1 :=
    ⟨hfin'.toFinset, fun v => by simp⟩
  have h1 : ∏ᶠ v : {v // v ∉ T}, psi (ev v.1 (pv v.1 s)) = ∏ v ∈ U, psi (ev v.1 (pv v.1 s)) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    by_contra h
    exact hv (psi_ev B P v.1 (not_not.1 ((hmem v).not.1 h)))
  have hr : IsIntegralAdele₂ (s - infiniteInclusion (pinf s) - ∑ v ∈ U, ev v.1 (pv v.1 s)) := fun w => by
    rw [map_sub, map_sub, map_sum, (B.infiniteEmbeddingComponents _).2 w, sub_zero]
    by_cases hw : w ∈ T
    · rw [hT w hw, Finset.sum_eq_zero fun v _ => (B.ev v.1 _).2.2 w (fun e => v.2 (e ▸ hw)), sub_zero, norm_zero]
      exact zero_le_one
    · by_cases hu : (⟨w, hw⟩ : {v // v ∉ T}) ∈ U
      · rw [Finset.sum_eq_single_of_mem _ hu fun v _ hv => (B.ev v.1 _).2.2 w (fun e => hv (Subtype.ext e.symm)),
          (B.ev w _).2.1, sub_self, norm_zero]
        exact zero_le_one
      · rw [Finset.sum_eq_zero fun v hv => (B.ev v.1 _).2.2 w (fun e => hu (by
          have : v = ⟨w, hw⟩ := Subtype.ext e.symm
          rw [← this]; exact hv)), sub_zero]
        have h2 := (hmem ⟨w, hw⟩).not.1 hu
        exact not_not.1 h2
  have hr0 : pinf (s - infiniteInclusion (pinf s) - ∑ v ∈ U, ev v.1 (pv v.1 s)) = 0 := by
    rw [map_sub, map_sub, map_sum, (B.infiniteEmbeddingComponents _).1, sub_self, Finset.sum_eq_zero fun v _ => (B.ev v.1 _).1, sub_zero]
  have hs : s = infiniteInclusion (pinf s) + (∑ v ∈ U, ev v.1 (pv v.1 s)) + (s - infiniteInclusion (pinf s) - ∑ v ∈ U, ev v.1 (pv v.1 s)) := by
    abel
  have hA : IsIntegralAdele₂ (infiniteInclusion (pinf s)) := fun w => by rw [(B.infiniteEmbeddingComponents _).2 w, norm_zero]; exact zero_le_one
  rw [h1]
  conv_lhs => rw [hs]
  rw [(P k).1, (P k).1, (P k).2.2.2.2 _ hr, hr0, AdelicAdditiveCharacter₃.archAddChar_zero, mul_one, psi_sum P, (P k).2.2.2.2 _ hA, (B.infiniteEmbeddingComponents _).1]
end
