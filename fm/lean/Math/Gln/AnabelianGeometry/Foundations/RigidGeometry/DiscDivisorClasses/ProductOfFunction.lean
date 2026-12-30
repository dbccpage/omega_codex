import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.Defs
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def DiscPointDivisor {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {r : ℕ}
    (Q : Fin (r + 1) → Ω → HPlace Ω F) (m : DiscPoint b r →₀ ℤ) : HDiv Ω F :=
  Finsupp.linearCombination ℤ (fun p : DiscPoint b r => Finsupp.single (Q p.1.1 p.1.2) 1 - Finsupp.single (Q p.1.1 0) 1) m
def DiscFunctionOneUnit : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ (m : DiscPoint b r →₀ ℤ) (f : F), IsPrincipalDivisorOf f (DiscPointDivisor Q m) → ∃ x ∈ C.A, ∃ y ∈ C.B, U1 x ∧ U1 y ∧
          m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ n.toNat) = x * y * m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ (-n).toNat)
namespace OneUnitPointFactor
theorem u1unit {K : Type} [NormedCommRing K] (C : Ce K) (u : K) (h : U1 u) : IsUnit u := by
  have : CompleteSpace K := C.um.2.1
  have h' : ‖1 - u‖ < 1 := by rw [norm_sub_rev]; exact h
  have := (Units.oneSub (1 - u) h').isUnit
  simpa using this
theorem isOneUnit_discPoint {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D S K) (j : Fin (r + 1)) (z : S) (hz : ‖z‖ < 1) : U1 (C.pt j z) := by
  set f : LaurentCoefficientFamily r S := Pi.single j (Pi.single (-1) z) with hf
  have hb : ∀ j' i, ‖f j' i‖ ≤ ‖z‖ := by
    intro j' i
    rw [hf]
    by_cases h1 : j' = j
    · subst h1
      by_cases h2 : i = -1
      · subst h2; simp
      · simp [h2]
    · simp [h1]
  have hex : ∃ x, C.co x = f := by
    refine (C.rg f).2 ⟨⟨‖z‖, hb⟩, fun j' => ?_⟩
    apply tendsto_const_nhds.congr'
    rw [Filter.EventuallyEq, Filter.eventually_atBot]
    refine ⟨-2, fun i hi => ?_⟩
    have : i ≠ -1 := by omega
    rw [hf]
    by_cases h1 : j' = j
    · subst h1; simp [this]
    · simp [h1]
  have hco : C.co (C.of f) = f := by
    unfold Lr.of
    exact Classical.epsilon_spec hex
  have hn : ‖C.of f‖ ≤ ‖z‖ := (C.nr (C.of f) ‖z‖ (norm_nonneg _)).2 fun j' i => by rw [hco]; exact hb j' i
  unfold U1 Lr.pt
  rw [← hf, sub_sub_cancel_left, norm_neg]
  exact lt_of_le_of_lt hn hz
end OneUnitPointFactor
theorem principalDivisorClassZero_isAwayFromConstantTerms : DiscFunctionOneUnit → PrincipalDivisorClassZero := by
  intro hL l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k0, h0⟩ := hL l Ω κ F b M k τ hA hG
  refine ⟨k0, fun k' hk r X Q hQ D fn hD K _ C hC ex hex m hm => ?_⟩
  have hmk : Finsupp.linearCombination ℤ (DiscPointPicClass (b := b) Q) m = QuotientAddGroup.mk (DiscPointDivisor Q m) := by
    rw [Finsupp.linearCombination_apply, DiscPointDivisor, Finsupp.linearCombination_apply]
    rw [← QuotientAddGroup.mk'_apply, map_finsuppSum]
    apply Finsupp.sum_congr
    intro p _
    rw [map_zsmul]
    rfl
  rw [hmk, QuotientAddGroup.eq_zero_iff] at hm
  obtain ⟨f, hf0, hfD⟩ := hm
  obtain ⟨x, hxA, y, hyB, hx1, hy1, heq⟩ := h0 k' hk r X Q hQ D fn hD K C hC ex hex m f ⟨hf0, hfD⟩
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
  let ux := (OneUnitPointFactor.u1unit C.toCe x hx1).unit
  let uy := (OneUnitPointFactor.u1unit C.toCe y hy1).unit
  have hx0 : φ (Additive.ofMul ux) = 0 := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.subset_closure ⟨by simpa [ux] using hx1, Or.inl (by simpa [ux] using hxA)⟩
  have hy0 : φ (Additive.ofMul uy) = 0 := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.subset_closure ⟨by simpa [uy] using hy1, Or.inr (by simpa [uy] using hyB)⟩
  let WL : Kˣ := m.prod fun p n => U p ^ n.toNat
  let WR : Kˣ := m.prod fun p n => U p ^ (-n).toNat
  have hW : WL = ux * uy * WR := by
    apply Units.ext
    simp only [WL, WR, Finsupp.prod, Units.coe_prod, Units.val_pow_eq_pow_val, Units.val_mul, hU]
    rw [IsUnit.unit_spec, IsUnit.unit_spec]
    simpa [Finsupp.prod] using heq
  have hs : ∀ g : DiscPoint b r → ℤ → ℕ, φ (Additive.ofMul (m.prod fun p n => U p ^ g p n)) = m.sum fun p n => g p n • DiscLinearFactorClass b C p := by
    intro g
    simp only [Finsupp.prod, Finsupp.sum, ofMul_prod, map_sum, ofMul_pow, map_nsmul, hH]
  have h2 := congrArg (fun w => φ (Additive.ofMul w)) hW
  simp only [ofMul_mul, map_add, hx0, hy0, zero_add] at h2
  have hL' := hs (fun _ n => n.toNat)
  have hR' := hs (fun _ n => (-n).toNat)
  rw [Finsupp.linearCombination_apply]
  have : (m.sum fun p n => n • DiscLinearFactorClass b C p) = (m.sum fun p n => n.toNat • DiscLinearFactorClass b C p) - m.sum fun p n => (-n).toNat • DiscLinearFactorClass b C p := by
    rw [← Finsupp.sum_sub]
    apply Finsupp.sum_congr
    intro p _
    rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]
  rw [this, ← hL', ← hR']
  exact sub_eq_zero.2 h2
end PadicSections.G.LocalCurveModels
