import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Forms.PropertiesStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LinearDisjointness

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace LinearIndependenceOverConstants

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem rep (C : Cv K Ω) (hC : C.IsCurveModel) (E : IntermediateField K Ω) (hE : Algebra.IsAlgebraic K E)
    {x : C.F} (hx : x ∈ C.FunctionSubfieldOver E) :
    ∃ (m : ℕ) (s : Fin m → Ω) (f : Fin m → C.F), (∀ β, s β ∈ E) ∧ (∀ β, f β ∈ C.F₀) ∧
      x = ∑ β, algebraMap Ω C.F (s β) * f β := by
  set S : Subfield C.F := (E.toSubfield).map (algebraMap Ω C.F)
  have halg : ∀ y ∈ (S : Set C.F), IsAlgebraic C.F₀ y := by
    rintro _ ⟨e, he, rfl⟩
    have he' : IsAlgebraic K e := by
      have := hE.isAlgebraic ⟨e, he⟩
      exact (IsAlgebraic.algHom E.val this)
    let ψ : K →+* C.F₀ := (algebraMap K C.F).codRestrict C.F₀ hC.2.2.2.1
    refine PadicSections.G.LinearDisjointnessTransfer.alg_transfer (algebraMap Ω C.F) ψ ψ.injective ?_ he'
    intro r
    show algebraMap K C.F r = _
    rw [IsScalarTower.algebraMap_apply K Ω C.F]
  have hcl : C.FunctionSubfieldOver E = (IntermediateField.adjoin C.F₀ (S : Set C.F)).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    unfold Cv.FunctionSubfieldOver
    congr 1
    ext y
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨⟨y, h⟩, rfl⟩
      · exact Or.inr h
    · rintro (⟨⟨a, ha⟩, rfl⟩ | h)
      · exact Or.inl ha
      · exact Or.inr h
  rw [hcl] at hx
  have hx2 : x ∈ (IntermediateField.adjoin C.F₀ (S : Set C.F)).toSubalgebra := hx
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hx2
  have hx3 : x ∈ Submodule.span C.F₀ (Submonoid.closure (S : Set C.F) : Set C.F) := by
    rw [← Algebra.adjoin_eq_span]; exact hx2
  obtain ⟨m, ℓ, g, hg⟩ := Submodule.mem_span_set'.1 hx3
  have hgS : ∀ β, (g β : C.F) ∈ S := fun β =>
    (Submonoid.closure_le (S := S.toSubmonoid)).2 (fun z hz => hz) (g β).2
  choose s hs hse using fun β => hgS β
  refine ⟨m, s, fun β => (ℓ β : C.F), hs, fun β => (ℓ β).2, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun β _ => ?_
  show (ℓ β : C.F) * (g β : C.F) = _
  rw [← hse β, mul_comm]


theorem li (C : Cv K Ω) (hC : C.IsCurveModel) (E : IntermediateField K Ω) (hE : Algebra.IsAlgebraic K E)
    {n : ℕ} (x : Fin n → C.F) (hx : ∀ i, x i ∈ C.FunctionSubfieldOver E)
    (hfree : ∀ g : Fin n → E, ∑ i, algebraMap Ω C.F (g i) * x i = 0 → g = 0) :
    LinearIndependent Ω x := by
  choose m s f hs hf hxe using fun i => rep C hC E hE (hx i)
  set T : Set C.F := ⋃ i, Set.range (f i)
  have hT : T.Finite := Set.finite_iUnion fun i => Set.finite_range _
  set W : Submodule K C.F := Submodule.span K T
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K hT
  set b := Module.finBasis K W
  set r := Module.finrank K W
  set w : Fin r → C.F := fun ρ => (b ρ : C.F)
  have hW0 : ∀ y ∈ W, y ∈ C.F₀ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
      obtain ⟨β, rfl⟩ := hi
      exact hf i β
    | zero => exact C.F₀.zero_mem
    | add a c _ _ ha hc => exact C.F₀.add_mem ha hc
    | smul a c _ hc =>
      rw [Algebra.smul_def]
      exact C.F₀.mul_mem (hC.2.2.2.1 a) hc
  have hw0 : ∀ ρ, w ρ ∈ C.F₀ := fun ρ => hW0 _ (b ρ).2
  have hwK : LinearIndependent K w := b.linearIndependent.map' W.subtype (by
    rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective)
  have hwΩ : LinearIndependent Ω w := hC.2.2.2.2.2.1 r w hw0 hwK
  have hfW : ∀ i β, f i β ∈ W := fun i β =>
    Submodule.subset_span (Set.mem_iUnion.2 ⟨i, β, rfl⟩)
  set κ : ∀ i, Fin (m i) → Fin r → K := fun i β ρ => b.repr ⟨f i β, hfW i β⟩ ρ
  have hfexp : ∀ i β, f i β = ∑ ρ, κ i β ρ • w ρ := by
    intro i β
    have h2 := congrArg Subtype.val (b.sum_repr ⟨f i β, hfW i β⟩)
    rw [Submodule.coe_sum] at h2
    rw [show f i β = ((⟨f i β, hfW i β⟩ : W) : C.F) from rfl, ← h2]
    simp only [Submodule.coe_smul]
    rfl
  set ε : Fin n → Fin r → Ω := fun i ρ => ∑ β, s i β * algebraMap K Ω (κ i β ρ)
  have hεE : ∀ i ρ, ε i ρ ∈ E := fun i ρ =>
    E.sum_mem fun β _ => E.mul_mem (hs i β) (E.algebraMap_mem _)
  have hxexp : ∀ i, x i = ∑ ρ, ε i ρ • w ρ := by
    intro i
    rw [hxe i]
    simp_rw [hfexp, ε, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply K Ω C.F, map_mul,
      mul_assoc]
  have hcomb : ∀ a : Fin n → Ω, ∑ i, a i • x i = ∑ ρ, (∑ i, a i * ε i ρ) • w ρ := by
    intro a
    simp_rw [hxexp, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [Fintype.linearIndependent_iff]
  intro ω hω
  have hcoef : ∀ ρ, ∑ i, ω i * ε i ρ = 0 := by
    rw [hcomb] at hω
    exact Fintype.linearIndependent_iff.1 hwΩ _ hω
  let v : Fin n → Fin r → E := fun i ρ => ⟨ε i ρ, hεE i ρ⟩
  have hv : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgρ : ∀ ρ, ∑ i, (g i : Ω) * ε i ρ = 0 := by
      intro ρ
      have := congrFun hg ρ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
      have := congrArg Subtype.val this
      simpa using this
    have h0 := hfree g (by
      have := hcomb (fun i => (g i : Ω))
      simp_rw [hgρ, zero_smul, Finset.sum_const_zero] at this
      simpa [Algebra.smul_def] using this)
    exact congrFun h0
  have := PadicSections.G.LinearDisjointnessTransfer.eq_zero_of_linearIndependent_algebraMap v hv ω (fun ρ => by simpa [v] using hcoef ρ)
  exact congrFun this

end LinearIndependenceOverConstants

open LinearIndependenceOverConstants FormFreeSpanning in
theorem freeOverSeparableClosure_holds : FreeOverSeparableClosure := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC n x hx hc
  set Es := (separableClosure K k).map (IsScalarTower.toAlgHom K k Ω)
  have : IsAlgClosure K k := hU.2.1
  have hkK : Algebra.IsAlgebraic K k := IsAlgClosure.isAlgebraic
  have hE : Algebra.IsAlgebraic K Es := by
    constructor
    rintro ⟨e, s, _, rfl⟩
    rw [IntermediateField.isAlgebraic_iff]
    exact (hkK.isAlgebraic s).algHom (IsScalarTower.toAlgHom K k Ω)
  refine li C hC Es hE x hx ?_
  intro g hg
  have hgm : ∀ i, ∃ s : k, s ∈ (separableClosure K k).toSubfield ∧ algebraMap k Ω s = (g i : Ω) := by
    intro i
    obtain ⟨s, hs, hse⟩ := (g i).2
    exact ⟨s, hs, hse⟩
  choose c hcL hce using hgm
  have h0 := hc c hcL (by
    refine Eq.trans ?_ hg
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ← hce i]
    rfl)
  funext i
  apply Subtype.ext
  rw [← hce i, h0 i, map_zero]
  rfl

end PadicSections.G.Mv
