import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.Statements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.CompositeValuation
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.CompositionDefs

noncomputable section

namespace PadicSections
namespace G

open B

theorem residue_mk_mem_residueValuationSubringOfLe_iff {k₁ : Type} [Field k₁] (O O₁ : ValuationSubring k₁) (h : O ≤ O₁)
    (c : k₁) (hc : c ∈ O₁) :
    IsLocalRing.residue O₁ ⟨c, hc⟩ ∈ ResidueValuationSubringOfLe O O₁ h ↔ c ∈ O := by
  constructor
  · rintro ⟨a, haO, ha⟩
    have hm : (⟨c, hc⟩ - a : O₁) ∈ IsLocalRing.maximalIdeal O₁ :=
      (Ideal.Quotient.eq (I := IsLocalRing.maximalIdeal O₁)).1 ha.symm
    have hv : O₁.valuation ((⟨c, hc⟩ - a : O₁) : k₁) < 1 := (O₁.valuation_lt_one_iff _).1 hm
    have hmO : c - (a : k₁) ∈ O := by
      by_contra hn
      have hi : (c - (a : k₁))⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left hn
      have hne : c - (a : k₁) ≠ 0 := fun h0 => hn (h0 ▸ O.zero_mem)
      have h1 : O₁.valuation (c - (a : k₁)) * O₁.valuation (c - (a : k₁))⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hne, map_one]
      have h2 : O₁.valuation (c - (a : k₁))⁻¹ ≤ 1 := (O₁.valuation_le_one_iff _).2 (h hi)
      have h3 : O₁.valuation (c - (a : k₁)) < 1 := by simpa using hv
      have : O₁.valuation (c - (a : k₁)) * O₁.valuation (c - (a : k₁))⁻¹ < 1 :=
        lt_of_lt_of_le (mul_lt_of_lt_of_le_one h3 h2) le_rfl
      rw [h1] at this; exact lt_irrefl _ this
    have := O.add_mem _ _ hmO haO
    simpa using this
  · intro hcO
    exact ⟨⟨c, hc⟩, hcO, rfl⟩

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k₁ L)}

theorem exists_ringEquiv_induced_preserving_valuationSubring (O : ValuationSubring k₁) (φ : twT k₁ L A l S ≃+* twT k₁ L A l S)
    (h1 : GrdKeeps O φ) (h2 : GrdKeeps O φ.symm) :
    ∃ τ : k₁ ≃+* k₁, (∀ c, φ (algebraMap L _ (algebraMap k₁ L c)) =
      algebraMap L _ (algebraMap k₁ L (τ c))) ∧ ∀ c, c ∈ O ↔ τ c ∈ O := by
  set ι : k₁ →+* twT k₁ L A l S := (algebraMap L (twT k₁ L A l S)).comp (algebraMap k₁ L) with hι
  have hinj : Function.Injective ι := ι.injective
  choose f hf hfO using h1.2
  choose g hg hgO using h2.2
  have hgf : ∀ c, g (f c) = c := fun c => hinj (by
    show ι (g (f c)) = ι c
    have := hg (f c); simp only [hι, RingHom.comp_apply] at this ⊢
    rw [← this, ← hf c, RingEquiv.symm_apply_apply])
  have hfg : ∀ c, f (g c) = c := fun c => hinj (by
    show ι (f (g c)) = ι c
    have := hf (g c); simp only [hι, RingHom.comp_apply] at this ⊢
    rw [← this, ← hg c, RingEquiv.apply_symm_apply])
  have hmul : ∀ a b, f (a * b) = f a * f b := fun a b => hinj (by
    show ι (f (a * b)) = ι (f a * f b)
    simp only [hι, RingHom.comp_apply, map_mul] at *
    rw [← hf, ← hf, ← hf, map_mul, map_mul, map_mul])
  have hadd : ∀ a b, f (a + b) = f a + f b := fun a b => hinj (by
    show ι (f (a + b)) = ι (f a + f b)
    simp only [hι, RingHom.comp_apply, map_add] at *
    rw [← hf, ← hf, ← hf, map_add, map_add, map_add])
  let τ : k₁ ≃+* k₁ :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      map_mul' := hmul
      map_add' := hadd }
  exact ⟨τ, fun c => hf c, fun c => hfO c⟩

variable (O O₁ : ValuationSubring k₁) (h : O ≤ O₁) in
theorem compositeValuationStable_keepsRes
    (H1 : ∀ τ : k₁ ≃+* k₁, (∀ c, c ∈ O ↔ τ c ∈ O) → ∀ c, c ∈ O₁ ↔ τ c ∈ O₁)
    (W₁ : ValuationSubring (twT k₁ L A l S))
    (H2 : ∀ c : k₁, algebraMap L _ (algebraMap k₁ L c) ∈ W₁ ↔ c ∈ O₁)
    {Lb Ab : Type} [Field Lb] [Field Ab] [Algebra (IsLocalRing.ResidueField O₁) Lb] [Algebra Lb Ab]
    {Sb : Set (HPlace (IsLocalRing.ResidueField O₁) Lb)}
    (r₁ : W₁ →+* twT (IsLocalRing.ResidueField O₁) Lb Ab l Sb)
    (hcst : ∀ (c : k₁) (hc : c ∈ O₁) (h : algebraMap L _ (algebraMap k₁ L c) ∈ W₁),
        r₁ ⟨_, h⟩ = algebraMap Lb _ (algebraMap _ Lb (IsLocalRing.residue O₁ ⟨c, hc⟩)))
    (hLin : ∀ (x : L) (h : algebraMap L _ x ∈ W₁), ∃ y : Lb, r₁ ⟨_, h⟩ = algebraMap Lb _ y)
    (hLon : ∀ y : Lb, ∃ (x : L) (h : algebraMap L _ x ∈ W₁), r₁ ⟨_, h⟩ = algebraMap Lb _ y)
    (χ : twT (IsLocalRing.ResidueField O₁) Lb Ab l Sb ≃+* twT (IsLocalRing.ResidueField O₁) Lb Ab l Sb)
    (ρ : twT k₁ L A l S ≃+* twT k₁ L A l S) (hρ : GrdKeeps O ρ) (hρs : GrdKeeps O ρ.symm)
    (hWρ : ∀ x, x ∈ W₁ → ρ x ∈ W₁)
    (hχ : ∀ (x : twT k₁ L A l S) (hx : x ∈ W₁), χ (r₁ ⟨x, hx⟩) = r₁ ⟨ρ x, hWρ x hx⟩) :
    GrdKeeps (ResidueValuationSubringOfLe O O₁ h) χ := by
  obtain ⟨τ, hτ, hτO⟩ := exists_ringEquiv_induced_preserving_valuationSubring O ρ hρ hρs
  refine ⟨fun x => ?_, fun cb => ?_⟩
  · obtain ⟨x0, hx0, hr0⟩ := hLon x
    obtain ⟨y0, hy0⟩ := hρ.1 x0
    have h' : algebraMap L _ y0 ∈ W₁ := hy0 ▸ hWρ _ hx0
    obtain ⟨y, hy⟩ := hLin y0 h'
    refine ⟨y, ?_⟩
    rw [← hr0, hχ _ hx0, ← hy]
    exact congrArg r₁ (Subtype.ext hy0)
  · obtain ⟨⟨c, hc⟩, rfl⟩ := IsLocalRing.residue_surjective cb
    have hc' : τ c ∈ O₁ := (H1 τ hτO c).1 hc
    have hcW : algebraMap L _ (algebraMap k₁ L c) ∈ W₁ := (H2 c).2 hc
    have hcW' : algebraMap L _ (algebraMap k₁ L (τ c)) ∈ W₁ := (H2 (τ c)).2 hc'
    refine ⟨IsLocalRing.residue O₁ ⟨τ c, hc'⟩, ?_, ?_⟩
    · rw [← hcst c hc hcW, hχ _ hcW, ← hcst (τ c) hc' hcW']
      exact congrArg r₁ (Subtype.ext (hτ c))
    · rw [residue_mk_mem_residueValuationSubringOfLe_iff, residue_mk_mem_residueValuationSubringOfLe_iff]
      exact hτO c

theorem compositeValuation_stable_holds : CompositeValuationPreserved := by
  intro l n k₁ L A _ _ _ _ _ S O O₁ h H1 W₁ H2 H3 Lb Ab _ _ _ _ Sb r₁ hr hk hcst hLin hLon W' hW' H4
    φ hφ hφs
  have keep1 : ∀ χ : twT k₁ L A l (Set.range S) ≃+* twT k₁ L A l (Set.range S),
      GrdKeeps O χ → GrdKeeps O χ.symm → GrdKeeps O₁ χ := by
    intro χ h1 h2
    obtain ⟨τ, hτ, hτO⟩ := exists_ringEquiv_induced_preserving_valuationSubring O χ h1 h2
    exact ⟨h1.1, fun c => ⟨τ c, hτ c, H1 τ hτO c⟩⟩
  have hφs' : GrdKeeps O φ.symm.symm := by rw [RingEquiv.symm_symm]; exact hφ
  have hW : ∀ x, φ x ∈ W₁ ↔ x ∈ W₁ := by
    intro x
    have e := H3 φ (keep1 φ hφ hφs) (keep1 φ.symm hφs hφs')
    conv_rhs => rw [← e]
    rfl
  have hWs : ∀ x, φ.symm x ∈ W₁ ↔ x ∈ W₁ := by
    intro x
    rw [← hW (φ.symm x), RingEquiv.apply_symm_apply]
  let φ₁ : W₁ ≃+* W₁ :=
    { toFun := fun a => ⟨φ a, (hW a).2 a.2⟩
      invFun := fun a => ⟨φ.symm a, (hWs a).2 a.2⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hφ₁ : ∀ a : W₁, ((φ₁ a : W₁) : twT k₁ L A l (Set.range S)) = φ a := fun _ => rfl
  have hφ₁s : ∀ a : W₁, ((φ₁.symm a : W₁) : twT k₁ L A l (Set.range S)) = φ.symm a := fun _ => rfl
  have hlt : ∀ a : W₁, W₁.valuation (φ a) < 1 ↔ W₁.valuation (a : twT k₁ L A l (Set.range S)) < 1 := by
    intro a
    rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₉, valuation_lt_one_iff_eq_zero_or_inv_not_mem₉, ← map_inv₀, hW,
      map_eq_zero_iff φ φ.injective]
  have hker : RingHom.ker (r₁.comp φ₁.toRingHom) = RingHom.ker r₁ := by
    ext a
    simp only [RingHom.mem_ker, RingHom.comp_apply]
    rw [hk, hk]
    exact hlt a
  have hrφ : Function.Surjective (r₁.comp φ₁.toRingHom) := hr.comp φ₁.surjective
  let ψ := ((RingHom.quotientKerEquivOfSurjective hr).symm.trans
    (Ideal.quotEquivOfEq hker.symm)).trans (RingHom.quotientKerEquivOfSurjective hrφ)
  have hψ : ∀ a : W₁, ψ (r₁ a) = r₁ (φ₁ a) := by
    intro a
    have e1 : (RingHom.quotientKerEquivOfSurjective hr).symm (r₁ a) = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq]; rfl
    simp only [ψ, RingEquiv.trans_apply, e1, Ideal.quotEquivOfEq_mk]
    rfl
  have hψs : ∀ a : W₁, ψ.symm (r₁ a) = r₁ (φ₁.symm a) := by
    intro a
    rw [RingEquiv.symm_apply_eq, hψ, RingEquiv.apply_symm_apply]
  have k1 := compositeValuationStable_keepsRes O O₁ h H1 W₁ H2 r₁ hcst hLin hLon ψ φ hφ hφs
    (fun x hx => (hW x).2 hx) (fun x hx => hψ ⟨x, hx⟩)
  have k2 := compositeValuationStable_keepsRes O O₁ h H1 W₁ H2 r₁ hcst hLin hLon ψ.symm φ.symm hφs hφs'
    (fun x hx => (hWs x).2 hx) (fun x hx => hψs ⟨x, hx⟩)
  have hW'ψ := H4 ψ k1 k2
  have hmemW' : ∀ y, ψ y ∈ W' ↔ y ∈ W' := by
    intro y
    conv_rhs => rw [← hW'ψ]
    rfl
  ext x
  show φ x ∈ CompositeValuationRing W₁ r₁ hk W' ↔ x ∈ CompositeValuationRing W₁ r₁ hk W'
  constructor
  · rintro ⟨hx1, hx2⟩
    have hx : x ∈ W₁ := (hW x).1 hx1
    refine ⟨hx, ?_⟩
    rw [← hmemW', hψ]
    exact hx2
  · rintro ⟨hx, hx2⟩
    refine ⟨(hW x).2 hx, ?_⟩
    rw [← hmemW', hψ] at hx2
    exact hx2

end G
end PadicSections
