import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.WeightBound.GradedDimensions
noncomputable section
open Classical
namespace PadicSections.G.LtL_Bd_L
open PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels PadicSections.G.LtL_Bd_F PadicSections.G.LtL_Bd_C

variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)
variable {M I : Type} [AddCommGroup M] [Module ℚ_[l] M] [Fintype I] (w : I → M →+ R)

theorem lam_mem_span_of_eq_zero {s : ℕ} (hs : s = 0) (c : PowerFiltration₃ P w s) :
    (lam P w s c : M → ℂ_[l]) ∈ Submodule.span ℂ_[l] (Set.range fun i x => P.θ (w i x)) := by
  subst hs
  have h : (lam P w 0 c : M → ℂ_[l]) = ∑ i, (c.1 i : ℂ_[l]) • (fun x => P.θ (w i x)) := by
    funext x
    rw [lam_zero_eq_sum]
    simp [Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

instance freeRangeLeadingTerm (s : ℕ) : Module.Free k.1 (LinearMap.range (lam P w s)) := Module.Free.of_divisionRing _ _
instance finiteRangeLeadingTerm (s : ℕ) : Module.Finite k.1 (LinearMap.range (lam P w s)) := Module.Finite.range _

def bs (s : ℕ) : Module.Basis (Fin (dd P w s)) k.1 (LinearMap.range (lam P w s)) := Module.finBasis _ _

abbrev LeadingTermIndex (N : ℕ) := Σ s : Fin N, Fin (dd P w s)

def lf {N : ℕ} (i : LeadingTermIndex P w N) : M → ℂ_[l] := ((bs P w i.1 i.2 : LinearMap.range (lam P w i.1)) : M → ℂ_[l])

theorem exists_lam_eq_lf {N : ℕ} (i : LeadingTermIndex P w N) : ∃ c : PowerFiltration₃ P w i.1, lam P w i.1 c = lf P w i :=
  LinearMap.mem_range.1 (bs P w i.1 i.2).2

variable (g : Au l → M →ₗ[ℚ_[l]] M) (hP : ∀ i, P.IsPeriod₂ g (w i))

def lL {N : ℕ} (i : LeadingTermIndex P w N) : M →ₗ[ℚ_[l]] ℂ_[l] where
  toFun := lf P w i
  map_add' x y := by
    obtain ⟨c, hc⟩ := exists_lam_eq_lf P w i
    rw [← hc]
    exact lam_add_right P w c x y
  map_smul' q x := by
    obtain ⟨c, hc⟩ := exists_lam_eq_lf P w i
    rw [← hc, RingHom.id_apply, Algebra.smul_def]
    exact lam_smul P w g hP c q x

theorem lL_apply_eq_lf {N : ℕ} (i : LeadingTermIndex P w N) (x : M) : lL P w g hP i x = lf P w i x := rfl

theorem lL_galois_eq_chi_pow_mul {N : ℕ} (i : LeadingTermIndex P w N) (σ : Au l) (x : M) (hσ : IsIsometryFixingField k σ) :
    lL P w g hP i (g σ x) = chi σ ^ (i.1 : ℕ) * σ (lL P w g hP i x) := by
  obtain ⟨c, hc⟩ := exists_lam_eq_lf P w i
  rw [lL_apply_eq_lf, lL_apply_eq_lf, ← hc]
  exact lam_wt P w g hP c σ hσ x

theorem eq_zero_of_sum_mul_lf_eq_zero {N : ℕ} (s0 : ℕ) (a : LeadingTermIndex P w N → k.1) (ha : ∀ i : LeadingTermIndex P w N, (i.1 : ℕ) ≠ s0 → a i = 0)
    (hx : ∀ x, ∑ i, (a i : ℂ_[l]) * lf P w i x = 0) : a = 0 := by
  funext i
  obtain ⟨t, j⟩ := i
  by_cases hts : (t : ℕ) = s0
  swap
  · exact ha ⟨t, j⟩ hts
  have hsum : ∀ x, ∑ j' : Fin (dd P w t), (a ⟨t, j'⟩ : ℂ_[l]) * lf P w (⟨t, j'⟩ : LeadingTermIndex P w N) x = 0 := by
    intro x
    have h := hx x
    rw [Fintype.sum_sigma, Finset.sum_eq_single t] at h
    · exact h
    · intro t' _ ht'
      apply Finset.sum_eq_zero
      intro j' _
      rw [ha ⟨t', j'⟩ (fun h' => ht' (Fin.ext (h'.trans hts.symm)))]
      simp
    · intro h'
      exact absurd (Finset.mem_univ t) h'
  have h0 : ∑ j', a ⟨t, j'⟩ • bs P w t j' = 0 := by
    apply Subtype.ext
    funext x
    have := hsum x
    have hsm : ∀ (b : k.1) (z : ℂ_[l]), b • z = (b : ℂ_[l]) * z := fun b z => rfl
    simpa [Finset.sum_apply, hsm, lf] using this
  have hL := (bs P w t).linearIndependent
  rw [Fintype.linearIndependent_iff] at hL
  exact hL _ h0 j
