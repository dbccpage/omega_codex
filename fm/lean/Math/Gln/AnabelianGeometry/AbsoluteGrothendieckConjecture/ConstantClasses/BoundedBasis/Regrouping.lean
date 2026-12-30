import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.ConvergentFractions

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PB p h} {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])}

def bkξ (hΞ : D.IsLevelTransversal n Ξ) (a : Fin h → ℤ_[p]) : Fin h → ℤ_[p] := Classical.choose (hΞ.2 a).exists

theorem bkξ_mem (hΞ : D.IsLevelTransversal n Ξ) (a : Fin h → ℤ_[p]) : bkξ hΞ a ∈ Ξ ∧ D.InLevelSublattice n (a - bkξ hΞ a) :=
  Classical.choose_spec (hΞ.2 a).exists

theorem bkξ_uniq (hΞ : D.IsLevelTransversal n Ξ) {a b : Fin h → ℤ_[p]} (hb : b ∈ Ξ) (hab : D.InLevelSublattice n (a - b)) : bkξ hΞ a = b :=
  (hΞ.2 a).unique (bkξ_mem hΞ a) ⟨hb, hab⟩

theorem eq_of_mem_representatives (hΞ : D.IsLevelTransversal n Ξ) {a b : Fin h → ℤ_[p]} (ha : a ∈ Ξ) (hb : b ∈ Ξ) (hab : D.InLevelSublattice n (a - b)) : a = b :=
  (hΞ.2 a).unique ⟨ha, by rw [sub_self]; exact (D.Tn_zero_add_neg_act n).1⟩ ⟨hb, hab⟩

theorem convergent_action (σ : D.Γ) {f : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) : D.IsConvergentOverSubfield n (D.a2 σ f) := by
  refine ⟨(twoVarTate_coeffMapRescale_iff_and_gaussNorm (σ := MulSemiringAction.toRingHom D.Γ D.K σ) (fun a => D.isom σ a) (D.norm_ck_eq_one σ) f).1.2 hf.1,
    fun i j => ?_⟩
  unfold PB.a2
  rw [planeCoeff_coeffMapRescale]
  exact D.F.mul_mem (D.F.pow_mem (D.io_mem_field _) i) (D.F_stab σ _ (hf.2 i j))

theorem ga_a2 (σ : D.Γ) (f : IteratedPowerSeries D.K) : D.ga n (D.a2 σ f) = D.ga n f :=
  (twoVarTate_coeffMapRescale_iff_and_gaussNorm (σ := MulSemiringAction.toRingHom D.Γ D.K σ) (fun a => D.isom σ a) (D.norm_ck_eq_one σ) f).2

theorem bracketRepresentation_iff {f : IteratedPowerSeries D.K} {T : Finset (Fin h → ℤ_[p])} {g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} :
    D.IsLevelDecomposition₂ n D.F f T g ↔ f = ∑ a ∈ T, D.br a * g a ∧ ∀ a ∈ T, D.IsConvergentOverSubfield n (g a) := Iff.rfl

open Classical in
theorem bracket_component_of_fixed_class (hΞ : D.IsLevelTransversal n Ξ) {G : IteratedPowerSeries D.K} {g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hg : D.IsLevelDecomposition₂ n D.F G Ξ g)
    (σ : D.Γ) {x y z : IteratedPowerSeries D.K} (hx : D.IsConvergentOverSubfield n x) (hy : D.IsConvergentOverSubfield n y) (hz : D.IsConvergentOverSubfield n z)
    {a0 : Fin h → ℤ_[p]} (ha0 : a0 ∈ Ξ) (h0 : a0 ≠ 0) (hσ : D.InLevelSublattice n (D.act σ a0 - a0)) :
    ∃ u, D.IsLevelDecomposition₂ n D.F (x * D.a2 σ G - y * G - z) Ξ u ∧
      u a0 = x * (D.br (D.act σ a0 - a0) * D.a2 σ (g a0)) - y * g a0 := by
  obtain ⟨hG, hO⟩ := bracketRepresentation_iff.1 hg
  refine ⟨fun a => x * (∑ j ∈ Ξ.filter (fun j => bkξ hΞ (D.act σ j) = a), D.br (D.act σ j - a) * D.a2 σ (g j)) -
    y * g a - (if a = 0 then z else 0), bracketRepresentation_iff.2 ⟨?_, fun a ha => ?_⟩, ?_⟩
  · have e1 : D.a2 σ G = ∑ a ∈ Ξ, D.br a *
        ∑ j ∈ Ξ.filter (fun j => bkξ hΞ (D.act σ j) = a), D.br (D.act σ j - a) * D.a2 σ (g j) := by
      rw [hG, map_sum, ← Finset.sum_fiberwise_of_maps_to (s := Ξ) (t := Ξ) (g := fun j => bkξ hΞ (D.act σ j))
        (fun j _ => (bkξ_mem hΞ _).1)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, D.planeAction_bracket, ← mul_assoc, ← D.bracket_add₃, add_sub_cancel]
    have e2 : z = ∑ a ∈ Ξ, D.br a * (if a = 0 then z else 0) := by
      rw [Finset.sum_eq_single_of_mem 0 hΞ.1 (fun b _ hb => by rw [if_neg hb, mul_zero]), if_pos rfl, D.bracket_zero₂,
        one_mul]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← e2]
    congr 2
    · rw [e1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    · rw [hG, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
  · refine convergent_sub (convergent_sub (convergent_mul hx (convergent_sum _ _ fun j hj => ?_)) (convergent_mul hy (hO a ha))) ?_
    · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      refine convergent_mul (D.br_OP_and_ga_eq_one n ?_).1 (convergent_action σ (hO j hj1))
      rw [← hj2]
      exact (bkξ_mem hΞ _).2
    · split_ifs
      exacts [hz, convergent_zero₂]
  · have e : Ξ.filter (fun j => bkξ hΞ (D.act σ j) = a0) = {a0} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hj2⟩
        have h1 := (bkξ_mem hΞ (D.act σ j)).2
        rw [hj2] at h1
        obtain ⟨-, hadd, hneg, hact⟩ := D.Tn_zero_add_neg_act n
        have h2 := hadd _ _ h1 (hneg _ hσ)
        rw [show D.act σ j - a0 + -(D.act σ a0 - a0) = D.act σ (j - a0) by rw [map_sub]; abel] at h2
        exact eq_of_mem_representatives hΞ hj ha0 ((hact σ _).1 h2)
      · rintro rfl
        exact ⟨ha0, bkξ_uniq hΞ ha0 hσ⟩
    simp only [e, Finset.sum_singleton, if_neg h0, sub_zero]

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
