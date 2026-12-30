import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.MonomialSpan

namespace PadicSections.G.ReductionWithoutDefect
open _root_.PadicSections.B _root_.PadicSections.V IsLocalRing

variable {E L : Type} [Field E] [Field L] [Algebra E L] {T : Finset L}
variable {O : ValuationSubring E} {Fb : Type} [Field Fb] [Algebra (ResidueField O) Fb]

theorem val_one_of_res (G : GoodRed E O L Fb) (a : G.A) (h : G.res a ≠ 0) : G.A.valuation (a : L) = 1 :=
  le_antisymm (G.A.valuation_le_one a) (not_lt.1 fun hl => h ((G.res_eq_zero a).2 hl))

theorem sum_unit (D : DegreeOnePlaceMulTable E L T) (G : GoodRed E O L Fb) (hx : D.x ∈ G.A) (hom : ∀ i, D.om i ∈ G.A)
    (hli : LinearIndependent (ResidueField O) (fun a : ℕ × Fin (D.m + 1) => G.red D.x ^ a.1 * G.red (D.om a.2)))
    (c : ℕ × Fin (D.m + 1) →₀ E) (hc : ∀ a, c a ∈ O) (a0 : ℕ × Fin (D.m + 1)) (h0 : c a0 ≠ 0)
    (h0' : (c a0)⁻¹ ∈ O) :
    (c.sum fun a r => r • mono D a) ∈ G.A ∧ G.A.valuation (c.sum fun a r => r • mono D a) = 1 := by
  have hm : ∀ a : ℕ × Fin (D.m + 1), mono D a ∈ G.A := fun a => MulMemClass.mul_mem (pow_mem hx _) (hom _)
  let ca : ℕ × Fin (D.m + 1) → G.A := fun a => ⟨algebraMap E L (c a), (G.int_iff _).2 (hc a)⟩
  let ma : ℕ × Fin (D.m + 1) → G.A := fun a => ⟨mono D a, hm a⟩
  let s' : G.A := ∑ a ∈ c.support, ca a * ma a
  have hs : (s' : L) = c.sum fun a r => r • mono D a := by
    simp only [s', Finsupp.sum, Algebra.smul_def]
    push_cast [ca, ma]
    rfl
  have hres : G.res s' = ∑ a ∈ c.support, algebraMap (ResidueField O) Fb (residue O ⟨c a, hc a⟩) *
      (G.red D.x ^ a.1 * G.red (D.om a.2)) := by
    simp only [s', map_sum, map_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    · exact G.res_const (c a) (hc a)
    · have : ma a = ⟨D.x, hx⟩ ^ a.1 * ⟨D.om a.2, hom a.2⟩ := Subtype.ext (by simp [ma, mono])
      rw [this, map_mul, map_pow, Defs_red_mem G hx, Defs_red_mem G (hom a.2)]
  let g : ℕ × Fin (D.m + 1) → ResidueField O := fun a => residue O ⟨c a, hc a⟩
  have hg : ∀ a, g a ≠ 0 → a ∈ c.support := by
    intro a ha
    rw [Finsupp.mem_support_iff]
    intro hz
    apply ha
    have : (⟨c a, hc a⟩ : O) = 0 := Subtype.ext (by simpa using hz)
    simp [g, this]
  let l := Finsupp.onFinset c.support g hg
  have hl : Finsupp.linearCombination (ResidueField O)
      (fun a : ℕ × Fin (D.m + 1) => G.red D.x ^ a.1 * G.red (D.om a.2)) l = G.res s' := by
    rw [Finsupp.linearCombination_apply]
    show (Finsupp.onFinset c.support g hg).sum _ = _
    rw [Finsupp.onFinset_sum, hres]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Algebra.smul_def]
    · intro a; exact zero_smul _ _
  have hu : g a0 ≠ 0 := by
    intro hz
    have hmem := (residue_eq_zero_iff _).1 hz
    have hunit : IsUnit (⟨c a0, hc a0⟩ : O) :=
      isUnit_iff_exists_inv.2 ⟨⟨(c a0)⁻¹, h0'⟩, Subtype.ext (by simp [h0])⟩
    exact (mem_maximalIdeal _).1 hmem hunit
  have hne : G.res s' ≠ 0 := by
    intro hz
    rw [← hl] at hz
    have := (linearIndependent_iff.1 hli) l hz
    apply hu
    have h2 := congrArg (fun l' => l' a0) this
    simpa [l] using h2
  refine ⟨hs ▸ s'.2, ?_⟩
  rw [← hs]; exact val_one_of_res G s' hne

open Classical in
theorem unit_ae (D : DegreeOnePlaceMulTable E L T) (f : L) (hf : f ≠ 0) : ∃ Z : Finset E, ∀ u : ValuationSubring E, (∀ z ∈ Z, z ∈ u) →
    ∀ (Fb : Type) [Field Fb] [Algebra (ResidueField u) Fb] (G : GoodRed E u L Fb), D.x ∈ G.A → (∀ i, D.om i ∈ G.A) →
    LinearIndependent (ResidueField u) (fun a : ℕ × Fin (D.m + 1) => G.red D.x ^ a.1 * G.red (D.om a.2)) →
    f ∈ G.A ∧ G.A.valuation f = 1 := by
  obtain ⟨r, hr, s, hs, hfrs⟩ := quot D f
  obtain ⟨cr, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hr
  obtain ⟨cs, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hs
  have hs0 : (cs.sum fun a r => r • mono D a) ≠ 0 := by
    intro h; rw [h, div_zero] at hfrs; exact hf hfrs
  have hr0 : (cr.sum fun a r => r • mono D a) ≠ 0 := by
    intro h; rw [h, zero_div] at hfrs; exact hf hfrs
  obtain ⟨ar, har⟩ : ∃ a, cr a ≠ 0 := by
    by_contra h; push Not at h; apply hr0; rw [show cr = 0 from Finsupp.ext fun a => by simp [h a]]; simp
  obtain ⟨as, has⟩ : ∃ a, cs a ≠ 0 := by
    by_contra h; push Not at h; apply hs0; rw [show cs = 0 from Finsupp.ext fun a => by simp [h a]]; simp
  let Z0 : Finset E := cr.support.image cr ∪ cs.support.image cs
  refine ⟨Z0 ∪ Z0.image (·⁻¹), ?_⟩
  intro u hZ Fb _ _ G hx hom hli
  have hin : ∀ c : ℕ × Fin (D.m + 1) →₀ E, (∀ a ∈ c.support, c a ∈ Z0) → ∀ a, c a ∈ u ∧ (c a)⁻¹ ∈ u := by
    intro c hc a
    by_cases ha : a ∈ c.support
    · exact ⟨hZ _ (Finset.mem_union_left _ (hc a ha)),
        hZ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hc a ha)))⟩
    · rw [Finsupp.notMem_support_iff.1 ha]; simp
  have h1 := hin cr (fun a ha => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
  have h2 := hin cs (fun a ha => Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  obtain ⟨-, hrv⟩ := sum_unit D G hx hom hli cr (fun a => (h1 a).1) ar har (h1 ar).2
  obtain ⟨-, hsv⟩ := sum_unit D G hx hom hli cs (fun a => (h2 a).1) as has (h2 as).2
  have hv : G.A.valuation f = 1 := by rw [hfrs, map_div₀, hrv, hsv, div_one]
  exact ⟨(G.A.valuation_le_one_iff f).1 hv.le, hv⟩

end PadicSections.G.ReductionWithoutDefect
