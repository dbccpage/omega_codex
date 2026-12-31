import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.LevelInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.LastEntryCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerGrowthCommutation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ GeneralLinearForms.Proofs₂.WhittakerLevelInvariance

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

theorem vin (hb : St_bas) {H : Matrix (Fin J) (Fin J) (u.adicCompletion k)} (hH : In H) {s : Fin J → u.adicCompletion k}
    (hs : ∀ a, ‖s a‖ ≤ 1) (a : Fin J) : ‖(H *ᵥ s) a‖ ≤ 1 := by
  simpa using GeneralLinearForms.Proofs₂.WhittakerTranslateBound.bd_vec hb zero_le_one zero_le_one a (hH a) hs

theorem lt_sub (hb : St_bas) {x y : u.adicCompletion k} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x - y‖ < 1 := by
  rw [sub_eq_add_neg]
  exact ((((hb k).nrm u x).2.2 (-y)).2).trans_lt (max_lt hx (by rwa [norm_neg]))

theorem perm (K : AdelicBasicFacts) [Fintype (Fin J → 𝓞 k ⧸ u.asIdeal)] {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) (f : (Fin J → u.adicCompletion k) → ℂ)
    (hf : ∀ t s, (∀ a, ‖s a‖ ≤ 1) → f (t + ϖ.val • s) = f t) (b : Fin J → u.adicCompletion k) (hb : ∀ a, ‖b a‖ ≤ 1) :
    ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, f (lf u c + b) = ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, f (lf u c) := by
  have h1 : ∀ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∃ c' : Fin J → 𝓞 k ⧸ u.asIdeal, ∀ a, ‖(lf u c + b) a - lf u c' a‖ < 1 := by
    intro c
    have := fun a => res_ex K.bas K.sa ((lf u c + b) a) (norm_add_le_of_le₇ K.bas (norm_residueLift_le_one K.bas c a) (hb a))
    choose c' hc' using this
    exact ⟨c', hc'⟩
  choose π hπ using h1
  have inj : Function.Injective π := by
    intro c₁ c₂ e
    funext a
    apply res_inj K.bas
    have := lt_sub K.bas (hπ c₁ a) (e ▸ hπ c₂ a)
    have e2 : (lf u c₁ + b) a - lf u (π c₁) a - ((lf u c₂ + b) a - lf u (π c₁) a) = lf u c₁ a - lf u c₂ a := by
      simp only [Pi.add_apply]; ring
    rw [e2] at this
    exact this
  have bij := Finite.injective_iff_bijective.1 inj
  rw [← Equiv.sum_comp (Equiv.ofBijective π bij) fun c => f (lf u c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : lf u c + b = lf u (π c) + ϖ.val • (fun a => (ϖ⁻¹).val * ((lf u c + b) a - lf u (π c) a)) := by
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ϖ.mul_inv, one_mul]; ring
  rw [e]
  refine hf _ _ fun a => ?_
  have h0 : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ h0, mul_one]
  exact disc K.bas hϖ (hπ c a)

theorem claim (K : AdelicBasicFacts) [Fintype (Fin J → 𝓞 k ⧸ u.asIdeal)] {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ)
    {H H' : Matrix (Fin J) (Fin J) (u.adicCompletion k)} (hH : In H) (hH' : In H') (hHH : H * H' = ϖ.val • 1)
    (Φ : (Fin J → u.adicCompletion k) → ℂ) (hΦ : ∀ b s, (∀ a, ‖s a‖ ≤ 1) → Φ (b + (ϖ.val • H) *ᵥ s) = Φ b) :
    ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal, Φ (lf u c + H *ᵥ lf u c')
      = ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal, Φ (lf u c + ϖ.val • lf u c') := by
  have hsm : ∀ s : Fin J → u.adicCompletion k, ϖ.val • s = H *ᵥ (H' *ᵥ s) := fun s => by
    rw [Matrix.mulVec_mulVec, hHH, Matrix.smul_mulVec, Matrix.one_mulVec]
  have σi : ∀ b w, (∀ a, ‖w a‖ ≤ 1) → ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal, Φ (b + H *ᵥ w + H *ᵥ lf u c')
      = ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal, Φ (b + H *ᵥ lf u c') := by
    intro b w hw
    rw [← perm K hϖ (fun t => Φ (b + H *ᵥ t)) (fun t s hs => by
      show Φ (b + H *ᵥ (t + ϖ.val • s)) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.smul_mulVec, ← add_assoc, hΦ _ s hs]) w hw]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Matrix.mulVec_add]; congr 1; abel
  have gi : ∀ a s, (∀ i, ‖s i‖ ≤ 1) → ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal, Φ (a + ϖ.val • s + ϖ.val • lf u c')
      = ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal, Φ (a + ϖ.val • lf u c') := by
    intro a s hs
    rw [← perm K hϖ (fun t => Φ (a + ϖ.val • t)) (fun t s hs => by
      show Φ (a + ϖ.val • (t + ϖ.val • s)) = _
      rw [smul_add, hsm s, ← Matrix.smul_mulVec, ← add_assoc, hΦ _ _ (vin K.bas hH' hs)]) s hs]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [smul_add]; congr 1; abel
  have w1 : ∑ c'' : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal,
      Φ (lf u c + ϖ.val • lf u c'' + H *ᵥ lf u c') = (Fintype.card (Fin J → 𝓞 k ⧸ u.asIdeal) : ℂ) *
      ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal, Φ (lf u c + H *ᵥ lf u c') := by
    rw [Finset.sum_congr rfl fun c'' _ => Finset.sum_congr rfl fun c _ => by
      rw [hsm, σi _ _ (vin K.bas hH' (norm_residueLift_le_one K.bas c''))]]
    simp
  have w2 : ∑ c'' : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal,
      Φ (lf u c + ϖ.val • lf u c'' + H *ᵥ lf u c') = (Fintype.card (Fin J → 𝓞 k ⧸ u.asIdeal) : ℂ) *
      ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal, Φ (lf u c + ϖ.val • lf u c') := by
    have e : ∀ c' : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c'' : Fin J → 𝓞 k ⧸ u.asIdeal,
        Φ (lf u c + H *ᵥ lf u c' + ϖ.val • lf u c'') = ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c'' : Fin J → 𝓞 k ⧸ u.asIdeal, Φ (lf u c + ϖ.val • lf u c'') :=
      fun c' => perm K hϖ (fun t => ∑ c'' : Fin J → 𝓞 k ⧸ u.asIdeal, Φ (t + ϖ.val • lf u c'')) (fun t s hs => gi t s hs) _
        (vin K.bas hH (norm_residueLift_le_one K.bas c'))
    have e3 : ∑ c'' : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal,
        Φ (lf u c + ϖ.val • lf u c'' + H *ᵥ lf u c') = ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c'' : Fin J → 𝓞 k ⧸ u.asIdeal,
        Φ (lf u c + H *ᵥ lf u c' + ϖ.val • lf u c'') := by
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c'' _ => ?_
      rw [add_right_comm]
    rw [e3, Finset.sum_congr rfl fun c' _ => e c']
    simp
  have hne : (Fintype.card (Fin J → 𝓞 k ⧸ u.asIdeal) : ℂ) ≠ 0 := by
    have : Nonempty (Fin J → 𝓞 k ⧸ u.asIdeal) := ⟨fun _ => 0⟩
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact mul_left_cancel₀ hne (w1.symm.trans w2)

end GeneralLinearForms.Proofs₂.WhittakerGrowthCommutation
