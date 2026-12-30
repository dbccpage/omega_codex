import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Reduction

noncomputable section
open Classical
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.LtL_D1_PtA
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
theorem ch_eq_t_or_eq_t_inv (w : M.SpecialFibrePlace) : M.ch w = M.t ∨ M.ch w = M.t⁻¹ := by
  unfold GaussModel.ch; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem mem_V_of_mem_It_ch (hM1 : M1) {w : M.SpecialFibrePlace} {a : F} (ha : a ∈ IntegralOverChart b (M.ch w)) (i : Fin M.n) : a ∈ M.V i :=
  (((hM1 l Ω κ F b M _ (ch_eq_t_or_eq_t_inv w)).1 a).1 ha).1 i
theorem exists_unique_place_isUnif_sub_key (hM1 : M1) (hM2 : M2) (hCn : ModelConstantsStatement) (w : M.SpecialFibrePlace) (hGd : M.Gd w)
    {ta : F} (hta : ta ∈ IntegralOverChart b (M.ch w)) (hU : IsUnif w.2 (M.red w.1 ta)) {z : Ω} (hz : ‖b.j z‖ < 1) :
    ∃ P : HPlace Ω F, (∀ P', P' = P ↔ M.PlaceReducesTo₂ P' w ∧ Val P' ta z) ∧ IsUnif P (ta - algebraMap Ω F z) := by
  have hzO := mem_O hz
  set g := ta - algebraMap Ω F z with hg
  have hgI : g ∈ IntegralOverChart b (M.ch w) := sub_algebraMap_mem_It hta hzO
  have hredg : M.red w.1 g = M.red w.1 ta := by
    rw [hg, red_sub (mem_V_of_mem_It_ch hM1 hta w.1) (const_mem.2 hzO), red_const hzO, r_zero hz, map_zero, sub_zero]
  have hta0 : M.red w.1 ta ≠ 0 := fun h => Voc_unif_ne_zero w.2 hU (by rw [h, map_zero])
  have hg0 : g ≠ 0 := by
    intro h; apply hta0; rw [← hredg, h, red_zero]
  have hc : ∀ i, ∃ c : Ω, (M.V i).valuation (algebraMap Ω F c * g) = 1 :=
    fun i => (hM1 l Ω κ F b M _ (ch_eq_t_or_eq_t_inv w)).2.1 i g hg0
  let c : Fin M.n → Ω := fun i => if i = w.1 then 1 else (hc i).choose
  have hvg : (M.V w.1).valuation g = 1 := val_one_of_red (mem_V_of_mem_It_ch hM1 hgI w.1) (by rw [hredg]; exact hta0)
  have hcv : ∀ i, (M.V i).valuation (algebraMap Ω F (c i) * g) = 1 := by
    intro i; by_cases hi : i = w.1
    · simp only [c, if_pos hi, map_one, one_mul]; rw [hi]; exact hvg
    · simp only [c, if_neg hi]; exact (hc i).choose_spec
  obtain ⟨E, hE⟩ := PadicSections.H.exists_divisor_of_ne_zero Ω F M.ff.1 g hg0
  have hE' : ∀ i, ∃ E' : HDiv κ (M.Fb i), IsPrincipalDivisorOf (M.red i (algebraMap Ω F (c i) * g)) E' := fun i => by
    obtain ⟨E', h⟩ := PadicSections.H.exists_divisor_of_ne_zero κ (M.Fb i) (M.rd i).1 _ (red_ne_zero_of_val (hcv i))
    exact ⟨E', red_ne_zero_of_val (hcv i), h⟩
  choose E' hE'' using hE'
  have hC := hCn l Ω κ F b M g E c E' w ⟨hg0, hE⟩ hE''
  have hm1 : E' w.1 w.2 = 1 := by
    have h := (hE'' w.1).2 w.2 _ hU
    simp only [c, if_pos rfl, map_one, one_mul, hredg] at h
    exact ((zpow_le_one_lt_one_eq_self_iff (Voc_unif_ne_zero w.2 hU) hU.1 _).2.2).1 h.symm
  have hsm : ∀ w', M.SameChartValues w w' ↔ w' = w := fun w' =>
    ⟨hGd.1 w', fun h => h ▸ (hM2 l Ω κ F b M).1.refl w⟩
  have hR : (∑ i, (E' i).sum fun W m => if M.SameChartValues w ⟨i, W⟩ then m else 0) = 1 := by
    rw [← hm1]
    obtain ⟨i0, W0⟩ := w
    simp only [hsm, Sigma.mk.inj_iff]
    rw [Finset.sum_eq_single i0]
    · simp only [true_and, heq_eq_eq]; exact Finsupp.sum_ite_self_eq' _ _
    · intro i _ hi; unfold Finsupp.sum; exact Finset.sum_eq_zero fun W _ => if_neg fun h => hi h.1
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR] at hC

  have hloc : ∀ Q : HPlace Ω F, M.PlaceReducesTo₂ Q w → 0 ≤ E Q ∧ (Q.1.valuation g < 1 ↔ 0 < E Q) ∧ (E Q = 1 → IsUnif Q g) := by
    intro Q hQ
    obtain ⟨t, ht⟩ := PadicSections.V.Sec4RUnifB_unif Ω F M.ff.1 Q
    have hv := hE Q t ht
    have hgm : g ∈ Q.1 := by
      obtain ⟨c', hc', -⟩ := hQ g hgI
      exact mem_of_val hc'
    have hle : Q.1.valuation g ≤ 1 := (Q.1.valuation_le_one_iff g).2 hgm
    obtain ⟨h1, h2, -⟩ := zpow_le_one_lt_one_eq_self_iff (Voc_unif_ne_zero Q ht) ht.1 (E Q)
    refine ⟨h1.1 (hv ▸ hle), by rw [hv]; exact h2, fun h => ?_⟩
    have hvt : Q.1.valuation g = Q.1.valuation t := by rw [hv, h, zpow_one]
    exact ⟨hvt ▸ ht.1, fun a ha => hvt ▸ ht.2 a ha⟩
  unfold Finsupp.sum at hC
  set f : HPlace Ω F → ℤ := fun Q => if M.PlaceReducesTo₂ Q w then E Q else 0 with hf
  have hf0 : ∀ Q, 0 ≤ f Q := fun Q => by
    simp only [hf]; split_ifs with h
    · exact (hloc Q h).1
    · exact le_rfl
  have hCs : ∑ Q ∈ E.support, f Q = 1 := hC
  obtain ⟨Q0, hQ0s, hQ0p⟩ : ∃ Q0 ∈ E.support, 0 < f Q0 := by
    by_contra h; simp only [not_exists, not_and, not_lt] at h
    have := Finset.sum_nonpos h; omega
  have hQ0o : M.PlaceReducesTo₂ Q0 w := by by_contra h; simp only [hf, if_neg h] at hQ0p; exact lt_irrefl _ hQ0p
  have hfQ0 : f Q0 = E Q0 := by simp only [hf, if_pos hQ0o]
  have hle2 : ∀ Q ∈ E.support, Q ≠ Q0 → f Q0 + f Q ≤ 1 := by
    intro Q hQ hne
    rw [← hCs, ← Finset.sum_pair (Ne.symm hne)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) (fun x _ _ => hf0 x)
  have hE1 : E Q0 = 1 := by
    have := Finset.single_le_sum (fun x _ => hf0 x) hQ0s
    rw [hCs] at this; omega
  have jumpPattern_of_ne : ∀ Q, M.PlaceReducesTo₂ Q w → Q ≠ Q0 → E Q = 0 := by
    intro Q hQ hne
    by_cases hs : Q ∈ E.support
    · have := hle2 Q hs hne
      have h2 : f Q = E Q := by simp only [hf, if_pos hQ]
      have := (hloc Q hQ).1; omega
    · exact Finsupp.notMem_support_iff.1 hs
  refine ⟨Q0, fun P' => ⟨fun h => h ▸ ⟨hQ0o, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩, (hloc Q0 hQ0o).2.2 hE1⟩
  · show Q0.1.valuation (ta - algebraMap Ω F z) < 1
    exact (hloc Q0 hQ0o).2.1.2 (by omega)
  · by_contra hne
    have h3 : P'.1.valuation g < 1 := h2
    have := (hloc P' h1).2.1.1 h3
    rw [jumpPattern_of_ne P' h1 hne] at this; exact lt_irrefl _ this
end ProPGrothendieck.PlaceModelReduction.L
