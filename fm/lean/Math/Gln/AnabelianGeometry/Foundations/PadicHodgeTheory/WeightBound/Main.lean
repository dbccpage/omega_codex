import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.WeightBound.AdaptedFamily
noncomputable section
open Classical
namespace PadicSections.G.LtL_Bd_Z
open PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels PadicSections.G.LtL_Bd_F PadicSections.G.LtL_Bd_M

variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)
variable {M : Type} [AddCommGroup M] [Module ℚ_[l] M]

theorem bound_of (hAx : AxLemma₄) (hT : Tate) [FiniteDimensional ℚ_[l] M] {I : Type} [Fintype I] (w : I → M →+ R)
    (g : Au l → M →ₗ[ℚ_[l]] M) (hP : ∀ i, P.IsPeriod₂ g (w i)) (hli : P.PeriodsIndependent w) :
    Fintype.card I ≤ Module.finrank ℚ_[l] M := by
  obtain ⟨ι, _, ℓ, wt, hi, -, hc, -, -⟩ := leads P w hAx hT g hP hli
  rw [← hc]
  exact PadicSections.G.LtL_Bd_A.card_le ℓ hi

theorem mem_span (hAx : AxLemma₄) (hT : Tate) [FiniteDimensional ℚ_[l] M] {I : Type} [Fintype I] (w : I → M →+ R)
    (g : Au l → M →ₗ[ℚ_[l]] M) (hP : ∀ i, P.IsPeriod₂ g (w i)) (hli : P.PeriodsIndependent w)
    (hn : Fintype.card I = Module.finrank ℚ_[l] M) (v : M →+ R) (hv : P.IsPeriod₂ g v) :
    ∃ c : I → k.1, ∀ x, v x = vv P w c x := by
  by_contra hno
  push Not at hno
  let W : Option I → M →+ R := fun o => o.elim v w
  have hPW : ∀ o, P.IsPeriod₂ g (W o) := by
    intro o
    cases o with
    | none => exact hv
    | some i => exact hP i
  have hliW : P.PeriodsIndependent W := by
    intro a ha
    have hnone : a none = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := hno (fun i => -(a none)⁻¹ * a (some i))
      apply hx
      have h := ha x
      rw [Fintype.sum_option] at h
      have h' : P.al (a none) * v x + ∑ i, P.al (a (some i)) * w i x = 0 := h
      unfold vv
      have hs : ∑ i, P.al (-(a none)⁻¹ * a (some i)) * w i x =
          -P.al (a none)⁻¹ * ∑ i, P.al (a (some i)) * w i x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_neg]; ring
      rw [hs, eq_neg_of_add_eq_zero_right h']
      have h1 : P.al (a none)⁻¹ * P.al (a none) = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
      linear_combination (-(v x)) * h1
    have hsome : (fun i => a (some i)) = 0 := hli _ (fun x => by
      have h := ha x
      rw [Fintype.sum_option, hnone, map_zero, zero_mul, zero_add] at h
      exact h)
    funext o
    cases o with
    | none => exact hnone
    | some i => exact congrFun hsome i
  have := bound_of P hAx hT W g hPW hliW
  rw [Fintype.card_option] at this
  omega

end PadicSections.G.LtL_Bd_Z

namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory PadicSections.G.LtL_Bd_F PadicSections.G.LtL_Bd_M PadicSections.G.LtL_Bd_Z

theorem Bd_holds (hAx : AxLemma₄) (hT : Tate) : Bd := by
  intro l f _ k ρ R M I _ P _ _ _ _ g w _ hP hli
  refine ⟨bound_of P hAx hT w g hP hli, fun d hn hd => ?_⟩
  obtain ⟨ι, _, ℓ, wt, hi, hw, hc, hspan, hF1⟩ := leads P w hAx hT g hP hli
  have hsum : ∑ i, wt i = d := PadicSections.G.LtL_Bd_A.sum_weight_eq_det_exponent hT ℓ wt g hi hw (hc.trans hn) d hd
  have hne : Fintype.card {i // ¬ wt i = 0} ≤ ∑ i, wt i := by
    rw [Fintype.card_subtype]
    calc (Finset.univ.filter fun i => ¬ wt i = 0).card
        = ∑ i ∈ Finset.univ.filter (fun i => ¬ wt i = 0), 1 := by simp
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ wt i = 0), wt i :=
          Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hi).2
      _ ≤ ∑ i, wt i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  refine ⟨?_, ?_⟩
  · set Sp := Submodule.span ℂ_[l] (Set.range fun i x => P.θ (w i x)) with hSp
    have : FiniteDimensional ℂ_[l] Sp := FiniteDimensional.span_of_finite _ (Set.finite_range _)
    have hLI : LinearIndependent ℂ_[l] (fun i => (⇑(ℓ i) : M → ℂ_[l])) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc0 i
      have h0 := hi c (fun x => by
        have := congrFun hc0 x
        simpa [Finset.sum_apply] using this)
      exact congrFun h0 i
    let v : {i // wt i = 0} → Sp := fun i => ⟨ℓ i.1, hspan i.1 i.2⟩
    have hv : LinearIndependent ℂ_[l] v :=
      LinearIndependent.of_comp Sp.subtype (hLI.comp (Subtype.val : {i // wt i = 0} → ι) Subtype.val_injective)
    have h0 := hv.fintype_card_le_finrank
    have htot := Fintype.card_subtype_compl (fun i => wt i = 0)
    have hle := Fintype.card_subtype_le (fun i => wt i = 0)
    omega
  · intro J _ w' hw' hli'
    have hin : ∀ j, ∃ c : I → k.1, ∀ x, w' j x = vv P w c x :=
      fun j => mem_span P hAx hT w g hP hli hn (w' j) (hw' j).1
    choose c hcw using hin
    have hmem : ∀ j, c j ∈ PowerFiltration₃ P w 1 := by
      intro j
      rw [mem_Fs]
      intro x
      rw [← hcw, pow_one]
      exact (P.nm.1 _).2.2.2.2.1.1 ((hw' j).2 x)
    let cv : J → PowerFiltration₃ P w 1 := fun j => ⟨c j, hmem j⟩
    have hcv : LinearIndependent k.1 cv := by
      rw [Fintype.linearIndependent_iff]
      intro b hb
      have hb' : ∑ j, b j • c j = 0 := by
        have := congrArg Subtype.val hb
        simpa [cv] using this
      have hb0 : b = 0 := hli' b (fun x => by
        simp only [hcw]
        have hvs : ∑ j, P.al (b j) * vv P w (c j) x = vv P w (∑ j, b j • c j) x := by
          unfold vv
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hvs, hb']
        simp [vv])
      exact fun j => congrFun hb0 j
    have := hcv.fintype_card_le_finrank
    omega

end PadicSections.G.LocalCurveModels
