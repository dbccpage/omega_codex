import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Hypotheses
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Minors
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.WhittakerLaws
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.SUnitCharacters
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KernelLocalCharacters
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
open UnitaryLift (UnramifiedTraceCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem chi_int (ψ : UnramifiedTraceCharacter E) (r : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (hr : ∀ w, ‖AutomorphicRepresentationsGL.ev w r‖ ≤ 1) : ψ.χ (0, r) = 1 := by
  have hc : Continuous fun y : AutomorphicRepresentationsGL.FiniteAdeles₄ E => ψ.χ ((0 : ArchimedeanCompletionProduct E), y) := ψ.ps.cont.comp (Continuous.prodMk_right 0)
  have t := (hc.tendsto r).comp (hasSum_upd_ev r)
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr fun s => ?_)
  classical
  induction s using Finset.induction_on with
  | empty => simp [Prod.mk_zero_zero]
  | insert v t hv ih =>
    simp only [Function.comp] at ih ⊢
    rw [Finset.sum_insert hv, show ((0 : ArchimedeanCompletionProduct E), AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v r) + ∑ x ∈ t, AutomorphicRepresentationsGL.upd x 0 (AutomorphicRepresentationsGL.ev x r)) =
      ((0 : ArchimedeanCompletionProduct E), AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v r)) + ((0 : ArchimedeanCompletionProduct E), ∑ x ∈ t, AutomorphicRepresentationsGL.upd x 0 (AutomorphicRepresentationsGL.ev x r)) by simp,
      AddChar.map_add_eq_mul, ← ih, ψ.loc_eq, ψ.triv v _ (hr v)]
    simp
theorem semilocalChar_mul_complement_eq_one (ψ : UnramifiedTraceCharacter E) (S : Finset (Pl E)) (q : E) :
    semilocalAddCharRational S ψ.χ q * ψ.χ (0, algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) q - ∑ v ∈ S, AutomorphicRepresentationsGL.upd v 0 (toV v q)) = 1 := by
  rw [← ψ.ps.rat q]
  unfold semilocalAddCharRational semilocalAddChar
  rw [← AddChar.map_add_eq_mul]
  congr 1
  refine Prod.ext (by simp) ?_
  simp only [Prod.snd_add]
  rw [Finset.sum_coe_sort S (fun v => AutomorphicRepresentationsGL.upd v 0 (toV v q)), add_sub_cancel]
  rfl
theorem loc_ne (ψ : UnramifiedTraceCharacter E) (v : Pl E) : ψ.loc v ≠ 1 := by
  intro h
  have h0 := ψ.ps.nd ((0 : ArchimedeanCompletionProduct E), AutomorphicRepresentationsGL.upd v 0 1) fun y => by
    have e : y * ((0 : ArchimedeanCompletionProduct E), AutomorphicRepresentationsGL.upd v 0 1) = (0, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v y.2)) :=
      Prod.ext (by simp) (AutomorphicRepresentationsGL.ext_ev fun w => by
        by_cases hw : w = v
        · subst hw; simp [AutomorphicRepresentationsGL.ev_update_self]
        · simp [AutomorphicRepresentationsGL.ev_update_ne hw])
    rw [e, ψ.loc_eq, h]; simp
  have := congrArg (fun x : AdeleRingProduct E => AutomorphicRepresentationsGL.ev v x.2) h0
  simp [AutomorphicRepresentationsGL.ev_update_self] at this
theorem ann {v : Pl E} {χ : AddChar (Fv E v) Circle} (h : χ ≠ 1) : ∃ B : ℝ, (SymplecticTransfer.Unram v χ → B ≤ 1) ∧
    ∀ x, (∀ z, ‖z‖ ≤ 1 → χ (x * z) = 1) → ‖x‖ ≤ B := by
  have key : ∀ y x, χ y ≠ 1 → (∀ z, ‖z‖ ≤ 1 → χ (x * z) = 1) → ‖x‖ < ‖y‖ := fun y x hy hx => by
    by_contra! e
    have y0 : y ≠ 0 := by rintro rfl; simp at hy
    have x0 : x ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 y0).trans_le e)
    exact hy (by
      simpa [mul_div_cancel₀ _ x0] using hx (y / x) (by
        rw [norm_div]; exact div_le_one_of_le₀ e (norm_nonneg _)))
  by_cases hu : SymplecticTransfer.Unram v χ
  · obtain ⟨y, hy, hy'⟩ := hu.2
    exact ⟨1, fun _ => le_rfl, fun x hx => by
      by_contra! e
      exact absurd (((SymplecticTransfer.one_lt_norm_iff x).1 e).trans_lt (key y x hy' hx)) (not_lt.2 hy)⟩
  · obtain ⟨y, hy⟩ : ∃ y, χ y ≠ 1 := by
      by_contra! e; exact h (AddChar.ext _ _ e)
    exact ⟨‖y‖, fun h => absurd h hu, fun x hx => (key y x hy hx).le⟩
theorem approx_int (T : Finset (Pl E)) (x : ∀ v : Pl E, Fv E v) (hx : ∀ v ∈ T, ‖x v‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) : ∃ a : 𝓞 E, ∀ v ∈ T, ‖toV v (a : E) - x v‖ ≤ η := by
  obtain ⟨ζ, h1, h2⟩ := CellEstimates.exists_sInteger_div_approx_completions (S := T) CellEstimates.primeTo_one (fun v => x v.1) hη
  simp only [map_one, div_one] at h2
  obtain ⟨a, ha⟩ := CellEstimates.exists_integer_of_absValue_le_one (x := ζ) fun v => by
    rw [← norm_toV_eq_absv]
    by_cases hv : v ∈ T
    · have := SymplecticTransfer.norm_add_le_of_le_local ((h2 ⟨v, hv⟩).trans hη1) (hx v hv); rwa [sub_add_cancel] at this
    · rw [norm_toV_eq_absv]; exact (CellEstimates.mem_sIntegerRing_iff_finitePlaceAbs_le_one ζ).1 h1 v hv
  exact ⟨a, fun v hv => ha ▸ h2 ⟨v, hv⟩⟩
theorem ann_y (ψ : UnramifiedTraceCharacter E) (S : Finset (Pl E)) {y : E} (hy : ∀ x : 𝓞 E, semilocalAddCharRational S ψ.χ (y * x) = 1) {v : Pl E}
    (hv : v ∉ S) (z : Fv E v) (hz : ‖z‖ ≤ 1) : ψ.loc v (toV v y * z) = 1 := by
  classical
  by_cases y0 : y = 0
  · simp [y0]
  let T : Finset (Pl E) := insert v (hasFiniteMulSupport_norm_toCompletion y0).toFinset
  obtain ⟨C, hC⟩ : ∃ C, ∀ w ∈ T, ‖toV w y‖ ≤ C :=
    ⟨∑ w ∈ T, ‖toV w y‖, fun w hw => Finset.single_le_sum (f := fun w => ‖toV w y‖) (fun _ _ => norm_nonneg _) hw⟩
  have hM : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨a, ha⟩ := approx_int T (Pi.single v z) (fun w _ => by
    by_cases e : w = v
    · subst e; simpa using hz
    · simp [e]) (inv_pos.2 hM) (inv_le_one_of_one_le₀ (le_max_right _ _))
  have bnd : ∀ w ∈ T, ‖toV w y‖ * ‖toV w (a : E) - Pi.single v z w‖ ≤ 1 := fun w hw =>
    (mul_le_mul ((hC w hw).trans (le_max_left _ _)) (ha w hw) (norm_nonneg _) hM.le).trans_eq
      (mul_inv_cancel₀ hM.ne')
  have key := semilocalChar_mul_complement_eq_one ψ S (y * a)
  rw [hy a, one_mul] at key
  set R := algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (y * a) - ∑ w ∈ S, AutomorphicRepresentationsGL.upd w 0 (toV w (y * a)) with hRd
  have hint : ∀ w, ‖AutomorphicRepresentationsGL.ev w (R - AutomorphicRepresentationsGL.upd v 0 (toV v y * z))‖ ≤ 1 := fun w => by
    rw [hRd, map_sub, map_sub, ev_sum]
    change ‖toV w (y * a) - _ - _‖ ≤ 1
    by_cases hwS : w ∈ S
    · have hwv : w ≠ v := fun e => hv (e ▸ hwS)
      rw [if_pos hwS, AutomorphicRepresentationsGL.ev_update_ne hwv]; simp
    rw [if_neg hwS, sub_zero]
    by_cases hwv : w = v
    · subst hwv
      rw [AutomorphicRepresentationsGL.ev_update_self, map_mul, ← mul_sub, norm_mul]
      simpa using bnd w (Finset.mem_insert_self _ _)
    rw [AutomorphicRepresentationsGL.ev_update_ne hwv, map_zero, sub_zero, map_mul, norm_mul]
    by_cases hwT : w ∈ T
    · simpa [Pi.single_eq_of_ne hwv] using bnd w hwT
    · have h1 : ‖toV w y‖ = 1 := by
        by_contra e
        exact hwT (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 e))
      rw [h1, one_mul]; exact SymplecticTransfer.norm_toCompletion_integer_le_one a
  have e : ((0 : ArchimedeanCompletionProduct E), R) = ((0 : ArchimedeanCompletionProduct E), AutomorphicRepresentationsGL.upd v 0 (toV v y * z)) + ((0 : ArchimedeanCompletionProduct E), R - AutomorphicRepresentationsGL.upd v 0 (toV v y * z)) := by
    simp
  rw [e, AddChar.map_add_eq_mul, chi_int ψ _ hint, mul_one, ψ.loc_eq] at key
  exact Circle.ext key
theorem exists_conductor_mul_mem_sIntegers (ψ : UnramifiedTraceCharacter E) (S : Finset (Pl E)) : ∃ e : ℕ, 1 ≤ e ∧ ∀ y : E,
    (∀ x : 𝓞 E, semilocalAddCharRational S ψ.χ (y * x) = 1) → (e : E) * y ∈ CellEstimates.SIntegerRing₂ S := by
  classical
  choose B hB1 hB2 using fun v => ann (loc_ne ψ v)
  obtain ⟨T, hT⟩ : ∃ T : Finset (Pl E), ∀ v ∉ T, B v ≤ 1 :=
    ⟨(Filter.eventually_cofinite.1 (ψ.unram.mono hB1)).toFinset, fun v hv => by simpa using hv⟩
  choose d hd0 hd using fun v : Pl E => SymplecticTransfer.exists_small v (B v)
  have he' : (∏ v ∈ T, d v) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hd0 v
  have hI : Ideal.absNorm (Ideal.span {∏ v ∈ T, d v}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact he'
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {∏ v ∈ T, d v}))
  refine ⟨Ideal.absNorm (Ideal.span {∏ v ∈ T, d v}), Nat.one_le_iff_ne_zero.2 hI, fun y hy => ?_⟩
  rw [CellEstimates.mem_sIntegerRing_iff_finitePlaceAbs_le_one]
  intro w hw
  rw [← norm_toV_eq_absv]
  have hy' := hB2 w (toV w y) fun z hz => ann_y ψ S hy hw z hz
  have hN : ((Ideal.absNorm (Ideal.span {∏ v ∈ T, d v}) : ℕ) : E) = (c : E) * ∏ v ∈ T, (d v : E) := by
    rw [← map_natCast (algebraMap (𝓞 E) E), ← hc]; simp
  rw [hN, map_mul, map_mul, norm_mul, norm_mul]
  by_cases hwT : w ∈ T
  · rw [← Finset.mul_prod_erase T (fun v => (d v : E)) hwT, map_mul, norm_mul]
    have h1 : ‖toV w (c : E)‖ * ‖toV w (∏ v ∈ T.erase w, (d v : E))‖ ≤ 1 := by
      rw [← norm_mul, ← map_mul]
      have := SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) (c * ∏ v ∈ T.erase w, d v)
      simpa using this
    calc ‖toV w (c : E)‖ * (‖toV w (d w : E)‖ * ‖toV w (∏ v ∈ T.erase w, (d v : E))‖) * ‖toV w y‖
        = (‖toV w (c : E)‖ * ‖toV w (∏ v ∈ T.erase w, (d v : E))‖) * (‖toV w (d w : E)‖ * ‖toV w y‖) := by ring
      _ ≤ 1 * (‖toV w (d w : E)‖ * B w) := by gcongr
      _ ≤ 1 := by rw [one_mul]; exact hd w
  · have h1 : ‖toV w (c : E)‖ * ‖toV w (∏ v ∈ T, (d v : E))‖ ≤ 1 := by
      rw [← norm_mul, ← map_mul]
      have := SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) (c * ∏ v ∈ T, d v)
      simpa using this
    calc ‖toV w (c : E)‖ * ‖toV w (∏ v ∈ T, (d v : E))‖ * ‖toV w y‖ ≤ 1 * ‖toV w y‖ := by gcongr
      _ ≤ 1 := by rw [one_mul]; exact hy'.trans (hT w hwT)
end KernelLocalCharacters
end UnitaryConverseTheorem
