import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.TeichmullerAndThetaLemmas
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

section S3
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)

theorem norm_map_le_of_continuous_ringHom (F : R →+* R) (hc : Continuous F) (hal : ∀ c, F (D.al c) = D.al c)
    (hA : ∀ a : D.A, ‖F a‖ ≤ ‖(a : R)‖) : ∀ y, ‖F y‖ ≤ ‖y‖ := by
  have := D.uf.2.2.2
  intro y
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨η, hη, hF⟩ := Metric.continuous_iff.1 hc 0 δ hδ
  obtain ⟨a, ha, c, hyc⟩ := (D.nr y).2.2 (min (η / 2) (δ / 2)) (by positivity)
  set z := y - D.al c * a with hz
  have hz1 : ‖z‖ < η := lt_of_le_of_lt (hyc.trans (min_le_left _ _)) (by linarith)
  have hz2 : ‖z‖ ≤ δ / 2 := hyc.trans (min_le_right _ _)
  have hFz : ‖F z‖ < δ := by
    have := hF z (by simpa using hz1)
    simpa using this
  have hw : ‖D.al c * a‖ ≤ max ‖y‖ ‖z‖ := by
    have : D.al c * a = y - z := by rw [hz]; ring
    rw [this, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])
  have hFw : ‖F (D.al c * a)‖ ≤ ‖D.al c * a‖ := by
    rw [map_mul, hal, norm_scalar_mul_periodRing, norm_scalar_mul_periodRing]
    exact mul_le_mul_of_nonneg_left (hA ⟨a, ha⟩) (norm_nonneg _)
  have hy : y = D.al c * a + z := by rw [hz]; ring
  have := IsUltrametricDist.norm_add_le_max (F (D.al c * a)) (F z)
  rw [← map_add, ← hy] at this
  have hny := norm_nonneg y
  rcases le_max_iff.1 this with h | h
  · rcases le_max_iff.1 (hFw.trans hw) with h' | h' <;> linarith
  · linarith

theorem periodRing_continuous_ringHom_ext {S : Type} [CommRing S] [TopologicalSpace S] [T2Space S] (te : O →* D.A)
    (hte : ∀ b, D.pr (te b) = b) (F₁ F₂ : R →+* S) (h₁ : Continuous F₁) (h₂ : Continuous F₂)
    (hal : ∀ c, F₁ (D.al c) = F₂ (D.al c)) (ht : ∀ b, F₁ (te b) = F₂ (te b)) : F₁ = F₂ := by
  have hv := norm_uniformizer_pos_and_lt_one D
  let E : Subring R := F₁.eqLocus F₂
  have hE : ∀ x, x ∈ E ↔ F₁ x = F₂ x := fun x => Iff.rfl
  have hcl : IsClosed (E : Set R) := isClosed_eq h₁ h₂
  have hϖE : D.al ϖ ∈ E := (hE _).2 (hal ϖ)
  have step : ∀ (N : ℕ) (a : D.A), ∃ s ∈ E, ∃ b : D.A, (a : R) = s + D.al ϖ ^ N * b := by
    intro N
    induction N with
    | zero => intro a; exact ⟨0, E.zero_mem, a, by simp⟩
    | succ N ih =>
      intro a
      obtain ⟨s, hs, b, hab⟩ := ih a
      have hker : D.pr (b - te (D.pr b)) = 0 := by rw [map_sub, hte, sub_self]
      obtain ⟨b', hb', e⟩ := (D.str.2.1 _).1 hker
      refine ⟨s + D.al ϖ ^ N * (te (D.pr b) : R), E.add_mem hs (E.mul_mem (E.pow_mem hϖE N) ((hE _).2 (ht _))),
        ⟨b', hb'⟩, ?_⟩
      have e' : (b : R) = (te (D.pr b) : R) + D.al ϖ * b' := by
        have : ((b - te (D.pr b) : D.A) : R) = (b : R) - (te (D.pr b) : R) := rfl
        rw [this] at e; rw [← e]; ring
      rw [hab, e']; ring
  have hA : ∀ a : D.A, (a : R) ∈ E := by
    intro a
    show (a : R) ∈ (E : Set R)
    rw [← hcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hv.2
    obtain ⟨s, hs, b, hab⟩ := step N a
    refine ⟨s, hs, ?_⟩
    rw [dist_eq_norm, hab, add_sub_cancel_left, norm_uniformizer_pow_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg hv.1.le _) (periodRing_norm_coe_le_one D b)) hN
  have hall : ∀ y, y ∈ E := by
    intro y
    show y ∈ (E : Set R)
    rw [← hcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, ha, c, hyc⟩ := (D.nr y).2.2 (ε / 2) (by positivity)
    refine ⟨D.al c * a, E.mul_mem ((hE _).2 (hal c)) (hA ⟨a, ha⟩), ?_⟩
    rw [dist_eq_norm]; linarith
  exact RingHom.ext fun y => hall y

end S3
end PadicSections.G.HilbertFormsHodgeTate
