import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ProductOfFunction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def ProductFromPrincipalDivisor : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ (m : DiscPoint b r →₀ ℤ) (x y : K), x ∈ C.A → y ∈ C.B → U1 x → U1 y →
          m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ n.toNat) = x * y * m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ (-n).toNat) →
          ∃ f : F, IsPrincipalDivisorOf f (DiscPointDivisor Q m)
namespace DiscProductClasses
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {r : ℕ}
theorem mk (Q : Fin (r + 1) → Ω → HPlace Ω F) (m : DiscPoint b r →₀ ℤ) :
    Finsupp.linearCombination ℤ (DiscPointPicClass (b := b) Q) m = QuotientAddGroup.mk (DiscPointDivisor Q m) := by
  rw [Finsupp.linearCombination_apply, DiscPointDivisor, Finsupp.linearCombination_apply]
  rw [← QuotientAddGroup.mk'_apply, map_finsuppSum]
  apply Finsupp.sum_congr
  intro p _
  rw [map_zsmul]
  rfl
theorem lin {k : FinitePadicSubfield l} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K) (m : DiscPoint b r →₀ ℤ) :
    IsUnit (m.prod fun p n => C.pt p.1.1 (b.j p.1.2) ^ n.toNat) ∧ IsUnit (m.prod fun p n => C.pt p.1.1 (b.j p.1.2) ^ (-n).toNat) ∧
    Finsupp.linearCombination ℤ (DiscLinearFactorClass b C) m = C.toCe.cl (m.prod fun p n => C.pt p.1.1 (b.j p.1.2) ^ n.toNat) -
      C.toCe.cl (m.prod fun p n => C.pt p.1.1 (b.j p.1.2) ^ (-n).toNat) := by
  let N := AddSubgroup.closure {u : Additive Kˣ | U1 (u.toMul : K) ∧ ((u.toMul : K) ∈ C.A ∨ (u.toMul : K) ∈ C.B)}
  let φ : Additive Kˣ →+ C.toCe.Q := QuotientAddGroup.mk' N
  have hcl : ∀ w : Kˣ, C.toCe.cl (w : K) = φ (Additive.ofMul w) := by
    intro w
    unfold Ce.cl
    rw [dif_pos w.isUnit]
    congr 2
    exact Units.ext rfl
  let U : DiscPoint b r → Kˣ := fun p => (OneUnitPointFactor.u1unit C.toCe _ (OneUnitPointFactor.isOneUnit_discPoint C p.1.1 (b.j p.1.2) p.2)).unit
  have hU : ∀ p, (U p : K) = C.pt p.1.1 (b.j p.1.2) := fun p => IsUnit.unit_spec _
  have hH : ∀ p, DiscLinearFactorClass b C p = φ (Additive.ofMul (U p)) := by
    intro p
    unfold DiscLinearFactorClass
    rw [← hcl, hU]
  have hc : ∀ g : DiscPoint b r → ℤ → ℕ, ((m.prod fun p n => U p ^ g p n : Kˣ) : K) = m.prod fun p n => C.pt p.1.1 (b.j p.1.2) ^ g p n := by
    intro g
    simp only [Finsupp.prod, Units.coe_prod, Units.val_pow_eq_pow_val, hU]
  have hs : ∀ g : DiscPoint b r → ℤ → ℕ, φ (Additive.ofMul (m.prod fun p n => U p ^ g p n)) = m.sum fun p n => g p n • DiscLinearFactorClass b C p := by
    intro g
    simp only [Finsupp.prod, Finsupp.sum, ofMul_prod, map_sum, ofMul_pow, map_nsmul, hH]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hc (fun _ n => n.toNat)]; exact Units.isUnit _
  · rw [← hc (fun _ n => (-n).toNat)]; exact Units.isUnit _
  rw [← hc (fun _ n => n.toNat), ← hc (fun _ n => (-n).toNat), hcl, hcl, hs, hs, Finsupp.linearCombination_apply, ← Finsupp.sum_sub]
  apply Finsupp.sum_congr
  intro p _
  rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]
end DiscProductClasses
theorem classZeroPrincipal_isAwayFromConstantTerms : N1 → ProductFromPrincipalDivisor → ClassZeroPrincipal := by
  intro hN hA' l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k0, h0⟩ := hA' l Ω κ F b M k τ hA hG
  refine ⟨k0, fun k' hk r X Q hQ D fn hD K _ C hC ex hex m hm => ?_⟩
  obtain ⟨hu, hv, hl⟩ := DiscProductClasses.lin (b := b) C m
  rw [hl, sub_eq_zero] at hm
  obtain ⟨x, hxA, y, hyB, hx1, hy1, he⟩ := ((hN K C.toCe).2.1 _ _ hu hv).2.1 hm
  obtain ⟨f, hf⟩ := h0 k' hk r X Q hQ D fn hD K C hC ex hex m x y hxA hyB hx1 hy1 (by rw [he]; ring)
  rw [DiscProductClasses.mk, QuotientAddGroup.eq_zero_iff]
  exact ⟨f, hf.1, hf.2⟩
end PadicSections.G.LocalCurveModels
