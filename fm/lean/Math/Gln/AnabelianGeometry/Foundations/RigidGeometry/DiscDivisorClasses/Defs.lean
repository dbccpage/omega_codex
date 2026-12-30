import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Defs
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
abbrev DiscPoint {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (r : ℕ) : Type :=
  {p : Fin (r + 1) × Ω // ‖b.j p.2‖ < 1}
def DiscPointPicClass {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {r : ℕ}
    (Q : Fin (r + 1) → Ω → HPlace Ω F) (p : DiscPoint b r) : Pic Ω F := df (Q p.1.1 p.1.2) (Q p.1.1 0)
def DiscLinearFactorClass {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)}
    {K : Type} [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K) (p : DiscPoint b r) : C.toCe.Q := C.toCe.cl (C.pt p.1.1 (b.j p.1.2))
def DiscClassesSpan : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      M.SameDiscClasses = AddSubgroup.closure {x | ∃ j z, ‖b.j z‖ < 1 ∧ x = df (Q j z) (Q j 0)}
def PrincipalDivisorClassZero : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ m : DiscPoint b r →₀ ℤ, Finsupp.linearCombination ℤ (DiscPointPicClass Q) m = 0 → Finsupp.linearCombination ℤ (DiscLinearFactorClass b C) m = 0
def ClassZeroPrincipal : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ m : DiscPoint b r →₀ ℤ, Finsupp.linearCombination ℤ (DiscLinearFactorClass b C) m = 0 → Finsupp.linearCombination ℤ (DiscPointPicClass Q) m = 0
namespace DiscClassHomomorphism
private def sup {l : ℕ} [Fact l.Prime] (a c : FinitePadicSubfield l) : FinitePadicSubfield l :=
  ⟨a.1 ⊔ c.1, by have := a.2; have := c.2; infer_instance⟩
private theorem build {ι G H : Type} [AddCommGroup G] [AddCommGroup H] (g : ι → G) (h : ι → H) (P : AddSubgroup G)
    (hP : P = AddSubgroup.closure (Set.range g))
    (hf : ∀ m : ι →₀ ℤ, Finsupp.linearCombination ℤ g m = 0 → Finsupp.linearCombination ℤ h m = 0)
    (hb : ∀ m : ι →₀ ℤ, Finsupp.linearCombination ℤ h m = 0 → Finsupp.linearCombination ℤ g m = 0) :
    ∃ io : P →+ H, (∀ i hi, io ⟨g i, hi⟩ = h i) ∧ Function.Injective io := by
  let f1 : (ι →₀ ℤ) →+ G := (Finsupp.linearCombination ℤ g).toAddMonoidHom
  let f2 : (ι →₀ ℤ) →+ H := (Finsupp.linearCombination ℤ h).toAddMonoidHom
  have hr : f1.range = P := by
    rw [hP]
    apply le_antisymm
    · rintro x ⟨m, rfl⟩
      show Finsupp.linearCombination ℤ g m ∈ _
      rw [Finsupp.linearCombination_apply]
      exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
    · rw [AddSubgroup.closure_le]
      rintro x ⟨i, rfl⟩
      exact AddMonoidHom.mem_range.2 ⟨Finsupp.single i 1, by simp [f1]⟩
  have hk : f1.ker ≤ f2.ker := fun m hm => hf m hm
  let q : (ι →₀ ℤ) ⧸ f1.ker →+ H := QuotientAddGroup.lift f1.ker f2 hk
  let e : (ι →₀ ℤ) ⧸ f1.ker ≃+ f1.range := QuotientAddGroup.quotientKerEquivRange f1
  let c : P ≃+ f1.range := AddEquiv.addSubgroupCongr hr.symm
  refine ⟨q.comp (e.symm.toAddMonoidHom.comp c.toAddMonoidHom), fun i hi => ?_, ?_⟩
  · have h1 : e (QuotientAddGroup.mk (Finsupp.single i 1)) = c ⟨g i, hi⟩ := by
      apply Subtype.ext
      show f1 (Finsupp.single i 1) = g i
      simp [f1]
    have h2 : e.symm (c ⟨g i, hi⟩) = QuotientAddGroup.mk (Finsupp.single i 1) := by
      rw [← h1, AddEquiv.symm_apply_apply]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, h2]
    simp [q, f2]
  · have hq : Function.Injective q := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using QuotientAddGroup.induction_on with
      | H m =>
        have : f2 m = 0 := hx
        exact (QuotientAddGroup.eq_zero_iff m).2 (hb m this)
    exact hq.comp (e.symm.injective.comp c.injective)
end DiscClassHomomorphism
theorem discDivisorClassComparison_isAwayFromConstantTerms : DiscClassesSpan → PrincipalDivisorClassZero → ClassZeroPrincipal → DiscDivisorClassComparison := by
  intro hS hF hB l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k1, h1⟩ := hS l Ω κ F b M k τ hA hG
  obtain ⟨k2, h2⟩ := hF l Ω κ F b M k τ hA hG
  obtain ⟨k3, h3⟩ := hB l Ω κ F b M k τ hA hG
  refine ⟨DiscClassHomomorphism.sup (DiscClassHomomorphism.sup k1 k2) k3, fun k' hk r X Q hQ D fn hD K _ C hC ex hex => ?_⟩
  have e1 : k1.1 ≤ k'.1 := le_trans (le_trans le_sup_left le_sup_left) hk
  have e2 : k2.1 ≤ k'.1 := le_trans (le_trans le_sup_right le_sup_left) hk
  have e3 : k3.1 ≤ k'.1 := le_trans le_sup_right hk
  have hsp := h1 k' e1 r X Q hQ D fn hD
  have hset : {x : Pic Ω F | ∃ (j : Fin (r + 1)) (z : Ω), ‖b.j z‖ < 1 ∧ x = df (Q j z) (Q j 0)} = Set.range (DiscPointPicClass (b := b) Q) := by
    ext x
    constructor
    · rintro ⟨j, z, hz, rfl⟩
      exact ⟨⟨(j, z), hz⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1.1, p.1.2, p.2, rfl⟩
  obtain ⟨io, hv, hi⟩ := DiscClassHomomorphism.build (DiscPointPicClass (b := b) Q) (DiscLinearFactorClass b C) M.SameDiscClasses (hset ▸ hsp)
    (h2 k' e2 r X Q hQ D fn hD K C hC ex hex) (h3 k' e3 r X Q hQ D fn hD K C hC ex hex)
  exact ⟨io, fun j z hz h => hv ⟨(j, z), hz⟩ h, hi, hsp⟩
end PadicSections.G.LocalCurveModels
