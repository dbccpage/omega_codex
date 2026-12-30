import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.NonvanishingMinor
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sum_smul_sum_algebraMap_mul {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ι : Type} [Fintype ι]
    {n : ℕ} (v : ι → F) (c : Fin n → ι → Ω) (g : Fin n → Ω) :
    ∑ i, g i • ∑ x, algebraMap Ω F (c i x) * v x = ∑ x, algebraMap Ω F (∑ i, g i * c i x) * v x := by
  simp only [Algebra.smul_def, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem linearIndependent_rows_iff_combinations {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ι : Type} [Fintype ι]
    {n : ℕ} {v : ι → F} (hv : LinearIndependent Ω v) (c : Fin n → ι → Ω) :
    LinearIndependent Ω c ↔ LinearIndependent Ω (fun i => ∑ x, algebraMap Ω F (c i x) * v x) := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  have key : ∀ g : Fin n → Ω, ∑ i, g i • c i = 0 ↔
      ∑ i, g i • ∑ x, algebraMap Ω F (c i x) * v x = 0 := by
    intro g
    rw [sum_smul_sum_algebraMap_mul]
    constructor
    · intro h
      have hx : ∀ x, ∑ i, g i * c i x = 0 := fun x => by
        have := congrFun h x
        simpa [Finset.sum_apply, smul_eq_mul] using this
      simp [hx]
    · intro h
      have h' : ∑ x, (∑ i, g i * c i x) • v x = 0 := by simpa only [Algebra.smul_def] using h
      have hx := (Fintype.linearIndependent_iff.1 hv) _ h'
      funext x
      simpa [Finset.sum_apply, smul_eq_mul] using hx x
  constructor
  · intro h g hg; exact h g ((key g).2 hg)
  · intro h g hg; exact h g ((key g).1 hg)

theorem reduction_sum_const_mul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    {L1 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F}
    {rp : C.CurvePlace₂ → C.CurvePlace₂} (hRj : C.IsCurveReductionAlong L1 s u rd rp) {ι : Type} [Fintype ι] (v : ι → C.F)
    (hv : ∀ x, v x ∈ C.F₀) (a : ι → Ω) (ha : ∀ x, a x ∈ s.w) :
    ∃ h : (∑ x, algebraMap Ω C.F (a x) * v x) ∈ u,
      rd ⟨_, h⟩ = ∑ x, algebraMap Ω C.F (s.ρ ⟨a x, ha x⟩) * v x := by
  obtain ⟨-, -, h3, h4, -⟩ := hRj
  have hvF : ∀ x, v x ∈ C.FunctionSubfieldOver L1 := fun x => Subfield.subset_closure (Or.inl (hv x))
  choose hv1 hv2 using fun x => h4 (v x) (hvF x)
  choose ha1 ha2 using fun x => h3 (a x) (ha x)
  have hmem : (∑ x, algebraMap Ω C.F (a x) * v x) ∈ u :=
    sum_mem fun x _ => mul_mem (ha1 x) (hv1 x)
  refine ⟨hmem, ?_⟩
  have e : (⟨_, hmem⟩ : u) = ∑ x, ((⟨_, ha1 x⟩ : u) * ⟨_, hv1 x⟩) := by
    apply Subtype.ext; simp
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, ha2 x, hv2 x]

theorem linearIndependent_reduction_of_combinations {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    (L0 : IntermediateField K Ω) {ι : Type} [Fintype ι] (v : ι → C.F) (hv : ∀ x, v x ∈ C.F₀)
    (hvli : LinearIndependent Ω v) {n : ℕ} (c : Fin n → ι → Ω) (hc : ∀ i x, c i x ∈ L0) :
    ∃ S : Finset Ω, (0 : Ω) ∉ S ∧ (∀ a ∈ S, a ∈ L0) ∧
    ∀ (L1 : IntermediateField K Ω) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
      (rp : C.CurvePlace₂ → C.CurvePlace₂), C.IsCurveReductionAlong L1 s u rd rp → (∀ a ∈ S, s.w.valuation a = 1) →
      ∃ hw : ∀ i, (∑ x, algebraMap Ω C.F (c i x) * v x) ∈ u,
        LinearIndependent Ω (fun i => ∑ x, algebraMap Ω C.F (c i x) * v x) →
        LinearIndependent Ω (fun i => rd ⟨_, hw i⟩) := by
  let E : Finset Ω := (Finset.univ.image (fun q : Fin n × ι => c q.1 q.2)).filter (· ≠ 0)
  have hE : ∀ a ∈ E, a ≠ 0 ∧ a ∈ L0 := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ha1
    exact ⟨ha2, hc q.1 q.2⟩
  have hent : ∀ (s : Sp Ω) (T : Finset Ω), E ⊆ T → (∀ a ∈ T, s.w.valuation a = 1) →
      ∀ i x, c i x ∈ s.w := by
    intro s T hET hun i x
    by_cases h0 : c i x = 0
    · rw [h0]; exact zero_mem _
    · apply s.w.mem_of_valuation_le_one
      rw [hun _ (hET (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(i, x), Finset.mem_univ _, rfl⟩, h0⟩))]
  by_cases hLI : LinearIndependent Ω (fun i => ∑ x, algebraMap Ω C.F (c i x) * v x)
  · obtain ⟨σ, hσ⟩ := exists_minor_ne_zero_of_rows_independent c ((linearIndependent_rows_iff_combinations hvli c).2 hLI)
    have hdL : (Matrix.of fun i j => c i (σ j)).det ∈ L0 := by
      rw [Matrix.det_apply]
      refine L0.sum_mem fun τ _ => ?_
      rw [Units.smul_def]
      exact zsmul_mem (L0.prod_mem fun j _ => hc _ _) _
    refine ⟨insert (Matrix.of fun i j => c i (σ j)).det E, ?_, ?_, ?_⟩
    · rw [Finset.mem_insert, not_or]
      exact ⟨fun h => hσ h.symm, fun h => (hE 0 h).1 rfl⟩
    · intro a ha
      rcases Finset.mem_insert.1 ha with h | h
      · rw [h]; exact hdL
      · exact (hE a h).2
    · intro L1 s u rd rp hRj hun
      have hc' := hent s _ (Finset.subset_insert _ _) hun
      choose hw hrd using fun i => reduction_sum_const_mul hRj v hv (c i) (hc' i)
      refine ⟨hw, fun _ => ?_⟩
      let Mw : Matrix (Fin n) (Fin n) s.w := fun i j => ⟨c i (σ j), hc' i (σ j)⟩
      have hcoe : ((Mw.det : s.w) : Ω) = (Matrix.of fun i j => c i (σ j)).det := by
        have := RingHom.map_det (SubringClass.subtype s.w) Mw
        rw [show (SubringClass.subtype s.w) Mw.det = (Mw.det : Ω) from rfl] at this
        rw [this]; rfl
      have hunit : IsUnit Mw.det := by
        rw [ValuationSubring.valuation_eq_one_iff, hcoe]
        exact hun _ (Finset.mem_insert_self _ _)
      have hdet : (s.ρ.mapMatrix Mw).det ≠ 0 := by
        rw [← RingHom.map_det]; exact (hunit.map s.ρ).ne_zero
      have hrows : LinearIndependent Ω (fun i => s.ρ.mapMatrix Mw i) :=
        Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit)
      let c' : Fin n → ι → Ω := fun i x => s.ρ ⟨c i x, hc' i x⟩
      have hc'li : LinearIndependent Ω c' := by
        rw [Fintype.linearIndependent_iff] at hrows ⊢
        intro g hg
        apply hrows g
        funext j
        have := congrFun hg (σ j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        exact this
      have e : (fun i => rd ⟨_, hw i⟩) = fun i => ∑ x, algebraMap Ω C.F (c' i x) * v x :=
        funext hrd
      rw [e]
      exact (linearIndependent_rows_iff_combinations hvli c').1 hc'li
  · refine ⟨E, fun h => (hE 0 h).1 rfl, fun a ha => (hE a ha).2, fun L1 s u rd rp hRj hun => ?_⟩
    have hc' := hent s E (subset_refl _) hun
    exact ⟨fun i => (reduction_sum_const_mul hRj v hv (c i) (hc' i)).1, fun h => absurd h hLI⟩

end PadicSections.G.Mv
