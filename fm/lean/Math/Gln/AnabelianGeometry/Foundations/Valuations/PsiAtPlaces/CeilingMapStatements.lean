import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

def D3 : Prop :=
  ∀ (R : ℕ) (o : ℤ), 2 ≤ R → ¬ ((R : ℤ) - 1 ∣ o) →
    ∃ b₀ : ℤ, (fun be : ℤ => ⌈((be - o : ℤ) : ℚ) / R⌉) b₀ = b₀ ∧
      (∀ b, (fun be : ℤ => ⌈((be - o : ℤ) : ℚ) / R⌉) b = b → b = b₀) ∧
      ∀ be : ℤ, ∃ N : ℕ, (fun be : ℤ => ⌈((be - o : ℤ) : ℚ) / R⌉)^[N] be = b₀

def B5 : Prop :=
  ∀ (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (p : W), Irreducible p →
  ∀ (κ R : ℕ) (C : Type) [CommRing C] [Algebra (TruncatedWittModel.PowerQuotientRing W p κ) C] [Module.Flat (TruncatedWittModel.PowerQuotientRing W p κ) C],
    (Ideal.span {algebraMap (TruncatedWittModel.PowerQuotientRing W p κ) C (Ideal.Quotient.mk _ p)}).IsMaximal →
    (∀ x : C, x ^ R - x ∈ Ideal.span {algebraMap (TruncatedWittModel.PowerQuotientRing W p κ) C (Ideal.Quotient.mk _ p)} →
      ∃ a : W, x - algebraMap (TruncatedWittModel.PowerQuotientRing W p κ) C (Ideal.Quotient.mk _ a) ∈ Ideal.span {algebraMap (TruncatedWittModel.PowerQuotientRing W p κ) C (Ideal.Quotient.mk _ p)}) →
  ∀ (si0 : C →ₐ[TruncatedWittModel.PowerQuotientRing W p κ] C), (∀ x, si0 x - x ^ R ∈ Ideal.span {algebraMap (TruncatedWittModel.PowerQuotientRing W p κ) C (Ideal.Quotient.mk _ p)}) →
  ∀ (n : ℕ) (g : Fin n → Cˣ), (∀ i j, g i = g j ∨ ∀ z : C,
      ((g i : C) * ((g j)⁻¹ : Cˣ) - z ^ (R - 1)) ∉ Ideal.span {algebraMap (TruncatedWittModel.PowerQuotientRing W p κ) C (Ideal.Quotient.mk _ p)}) →
  ∀ Bt : Submodule C (Fin n → C), (∀ x ∈ Bt, (fun i => (g i : C) * si0 (x i)) ∈ Bt) →
    ∃ Vs : Set (Fin n → TruncatedWittModel.PowerQuotientRing W p κ), (∀ v ∈ Vs, ∀ i j, v i ≠ 0 → v j ≠ 0 → g i = g j) ∧
      Bt = Submodule.span C ((fun v i => algebraMap (TruncatedWittModel.PowerQuotientRing W p κ) C (v i)) '' Vs)

end Hzk
end G
end PadicSections
