import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.ValuationDivision

noncomputable section

open Classical

namespace PadicSections.G.LiftExistence

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G PadicSections.G.UniformizerExactValuation PadicSections.G.SubfieldTranscendenceDegree PadicSections.G.LiftConstruction PadicSections.G.ValuationDivision

theorem sub0 {F : Type} [Field F] (a b c : F) (h : a - 0 = (b - 0) * c) : a = b * c := by
  simpa using h

theorem finsupp_single_mul_apply_mul {P F : Type} [Field F] (v V : P) (x u d : F) :
    Finsupp.single v (x * u) V * d = Finsupp.single v x V * (u * d) := by
  by_cases h : v = V
  · subst h; simp [mul_assoc]
  · simp [h]

theorem valuationDivisionOneDerivation_of (hDn0 : CurveFormAuxiliaryA) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) (hKa0 : KodairaSpencerStatement) (hRs : ResidueStatement) (hKsE : KsE)
    (hLD : PlaceDivisorFirstStatement) : ValuationDivisionOneDerivation := by
  intro p k Ω _ _ _ hp hUm C hC L F₁ hSL hF D hD Δ hks
  have hΩ : IsAlgClosed Ω := hUm.2.2.1
  have hck : CharP k p := hUm.1
  have hcΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hUmL : IsUniversalDomain p L k Ω := universalDomain_of_purelyInseparable hp hUm (fun c => by
    obtain ⟨e, he⟩ := hSL.2 c
    exact ⟨e, ⟨_, he⟩, rfl⟩)
  have hrange : (algebraMap L k).fieldRange = L := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  have hF' : IsFormOver₂ C (algebraMap L k).fieldRange F₁ := by rw [hrange]; exact hF
  obtain ⟨v, hMd, -⟩ := hDn0 p L k Ω hp hUmL hUm hSL.1 C hC F₁ hF'
  obtain ⟨Δ'⟩ := hDe p L k Ω hp hUmL (Cv.dn L C F₁ v) hMd
  have hbot : ∀ a : Ω, a ∈ (⊥ : IntermediateField L Ω) ↔ a ∈ iO L := by
    intro a
    rw [IntermediateField.mem_bot]
    constructor
    · rintro ⟨c, rfl⟩
      exact Subfield.mem_map.2 ⟨c, c.2, (IsScalarTower.algebraMap_apply L k Ω c).symm⟩
    · intro h
      obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 h
      exact ⟨⟨c, hc⟩, (IsScalarTower.algebraMap_apply L k Ω ⟨c, hc⟩)⟩
  have hD' : DerOn (⊥ : IntermediateField L Ω).toSubfield D := by
    intro a ha b hb
    have ha' := (hbot a).1 ha
    have hb' := (hbot b).1 hb
    obtain ⟨h1, h2, h3⟩ := hD a ha' b hb'
    exact ⟨(hbot _).2 h1, h2, h3⟩
  have himg : ∀ a ∈ (⊥ : IntermediateField L Ω), algebraMap Ω C.F a ∈ F₁ := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 ((hbot a).1 ha)
    rw [← IsScalarTower.algebraMap_apply k Ω C.F c]
    exact hF.1 (Subfield.mem_map.2 ⟨c, hc, rfl⟩)
  have hFL : (Cv.dn L C F₁ v).FunctionSubfieldOver ⊥ = (Cv.dn L C F₁ v).F₀ := by
    apply le_antisymm
    · rw [Cv.FunctionSubfieldOver, Subfield.closure_le]
      refine Set.union_subset (fun f hf => hf) ?_
      rintro _ ⟨a, ha, rfl⟩
      exact himg a ha
    · intro f hf
      exact Subfield.subset_closure (Or.inl hf)
  obtain ⟨⟨δ₀, x, hx, hLf, hKp'⟩, -, -, -, -⟩ :=
    hKa0 p L k Ω hp hUmL (Cv.dn L C F₁ v) hMd Δ' ⊥ D hD'
  have hxF : x ∈ (Cv.dn L C F₁ v).F₀ := by rw [← hFL]; exact hx
  have hδ₀ : DerOn (Cv.dn L C F₁ v).F₀ δ₀ := by rw [← hFL]; exact hLf.1
  have hD0k : DerOn (⊤ : IntermediateField k Ω).toSubfield (fun _ => (0 : Ω)) := by
    intro a _ b _; simp
  obtain ⟨-, -, huC, -, -⟩ := hKa0 p k k Ω hp hUm C hC Δ ⊤ (fun _ => 0) hD0k
  have hCtop : C.FunctionSubfieldOver ⊤ = ⊤ := hC.2.2.2.2.1
  have hLfd : IsDerivationLiftToFunctions C ⊤ (fun _ => 0) (fun f => Δ'.dr f) := by
    refine ⟨by rw [hCtop]; intro a _ b _; exact ⟨trivial, map_add _ _ _, Δ'.dr.leibniz a b⟩,
      fun a _ => by simp only; rw [map_zero]; exact Δ'.dr.map_algebraMap a⟩
  have hLf0 : IsDerivationLiftToFunctions C ⊤ (fun _ => 0) (fun _ => 0) := by
    refine ⟨by intro a _ b _; simp, fun a _ => by simp⟩
  set u : C.F := Δ'.dr Δ.t₀ with hudef
  have hdr' : ∀ f : C.F, Δ'.dr f = u * Δ.dr f := by
    intro f
    exact sub0 (F := C.F) _ _ _ (huC (fun _ => 0) (fun f => Δ'.dr f) hLf0 hLfd f (by rw [hCtop]; trivial))
  set xC : C.F := x with hxC
  set δC : C.F → C.F := δ₀ with hδC
  set drC : C.F → C.F := fun f => Δ'.dr f with hdrC
  have hKpC : ∀ V : C.CurvePlace₂, ∀ f ∈ F₁, f ∈ V.1 → δC f - Finsupp.single v xC V * drC f ∈ V.1 :=
    fun V f hf hfV => hKp' V f (by rw [hFL]; exact hf) hfV
  have hKC : ∀ (V : C.CurvePlace₂) (τ : C.F), IsUnif V τ →
      V.1.valuation (drC τ) = V.1.valuation τ ^ (-(Δ'.K₀ V)) := fun V τ h => Δ'.hK V τ h
  have hdrC' : ∀ f : C.F, drC f = u * Δ.dr f := hdr'
  obtain ⟨hks1, -⟩ := hKsE p k Ω hp hUm C hC Δ L F₁ hSL hF
  obtain ⟨ks, hKs, -, -⟩ := hks1 D hD
  set ξ : C.CurvePlace₂ →₀ C.F := Finsupp.single v (xC * u) with hξ
  have hpr : ∀ q ∈ LSp (2 • Δ.K₀), Δ.pr ξ q = 0 := by
    intro q hq
    rw [hKs δC ξ hδ₀ (fun b hb => hLf.2 b ((hbot b).2 hb)) (fun V f hf hfV => by
      have := hKpC V f hf hfV
      rw [hdrC' f, ← finsupp_single_mul_apply_mul] at this
      exact this) q hq]
    exact hks ks hKs q hq
  obtain ⟨-, -, -, hRsD⟩ := hRs p k k Ω hp hUm C hC Δ
  obtain ⟨φ, hφ⟩ := ((hRsD (-Δ.K₀)).1 ξ).2 (fun h hh => hpr h (by
    simp only [CoordinateDerivation₂.FormsWithBoundedPoles, neg_neg] at hh
    rwa [two_nsmul]))
  set ψC : C.F := φ * u⁻¹ with hψC
  have hTvC : ∀ (V : C.CurvePlace₂) (τ : C.F), IsUnif V τ →
      V.1.valuation (Finsupp.single v xC V - ψC) ≤ V.1.valuation τ ^ (Δ'.K₀ V) := by
    intro V τ hτ
    have hne := unif_ne' V τ hτ
    have huv : V.1.valuation u = V.1.valuation τ ^ (Δ.K₀ V - Δ'.K₀ V) := by
      have h1 := hKC V τ hτ
      rw [hdrC', map_mul, Δ.hK V τ hτ] at h1
      rw [(eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hne)).2 h1, ← zpow_neg, ← zpow_add₀ hne]
      congr 1; ring
    have e : u * Finsupp.single v xC V = ξ V := by
      rw [hξ]
      by_cases h : v = V
      · subst h; simp [mul_comm]
      · simp [h]
    have hab : V.1.valuation (u * Finsupp.single v xC V - φ) ≤ V.1.valuation τ ^ (Δ.K₀ V) := by
      rw [e]
      have := hφ V τ hτ
      rwa [Finsupp.neg_apply, neg_neg] at this
    exact conv V u _ φ τ hτ _ _ huv hab
  obtain ⟨-, -, -, hyp128⟩ := hDe2 p L k Ω hp hUmL (Cv.dn L C F₁ v) hMd Δ'
  have hdrF : ∀ f ∈ (Cv.dn L C F₁ v).F₀, Δ'.dr f ∈ (Cv.dn L C F₁ v).F₀ := by
    intro f hf
    have := (hyp128 ⊥).2 f (by rw [hFL]; exact hf)
    rwa [hFL] at this
  have hD0L : DerOn (⊤ : IntermediateField L Ω).toSubfield (fun _ => (0 : Ω)) := by
    intro a _ b _; simp
  obtain ⟨-, -, -, h4, -⟩ := hKa0 p L k Ω hp hUmL (Cv.dn L C F₁ v) hMd Δ' ⊤ (fun _ => 0) hD0L
  have htop0 : (Cv.dn L C F₁ v).FunctionSubfieldOver ⊤ = ⊤ := hMd.2.2.2.2.1
  have hdb : ∀ (V : (Cv.dn L C F₁ v).CurvePlace₂) (τ : (Cv.dn L C F₁ v).F), IsUnif V τ → ∀ f ∈ V.1,
      V.1.valuation (Δ'.dr f) ≤ V.1.valuation (Δ'.dr τ) := by
    intro V τ hτ f hf
    have hne := unif_ne' V τ hτ
    have hne' : Δ'.dr τ ≠ 0 := by
      intro h0
      have := Δ'.hK V τ hτ
      rw [h0, map_zero] at this
      exact zpow_ne_zero _ hne this.symm
    have hLq : IsDerivationLiftToFunctions (Cv.dn L C F₁ v) ⊤ (fun _ => 0) (fun g => Δ'.dr g / Δ'.dr τ) := by
      refine ⟨?_, fun a _ => by simp⟩
      rw [htop0]
      intro a _ b _
      refine ⟨trivial, ?_, ?_⟩
      · show Δ'.dr (a + b) / Δ'.dr τ = Δ'.dr a / Δ'.dr τ + Δ'.dr b / Δ'.dr τ
        rw [map_add, add_div]
      · show Δ'.dr (a * b) / Δ'.dr τ = a * (Δ'.dr b / Δ'.dr τ) + b * (Δ'.dr a / Δ'.dr τ)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_assoc, mul_div_assoc]
    have hq := h4 (fun g => Δ'.dr g / Δ'.dr τ) τ V 0 hLq (by rw [htop0]; trivial) (by simpa using hτ)
      (show Δ'.dr τ / Δ'.dr τ ∈ V.1 by rw [div_self hne']; exact V.1.one_mem) f
      (by rw [htop0]; trivial) hf
    have hv : V.1.valuation (Δ'.dr f / Δ'.dr τ) ≤ 1 := (V.1.valuation_le_one_iff _).2 hq
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (by rw [Ne, map_eq_zero]; exact hne'))] at hv
  obtain ⟨⟨tv, htvF, htvu⟩, -⟩ := hMd.2.2.2.2.2.2.2.1
  have hbas := hMd.2.2.2.2.2.2.2.2.2.2
  have hDS : ∀ (M n : ℕ) (w r : Fin n → (Cv.dn L C F₁ v).F) (ν₀ : Fin n) (y : (Cv.dn L C F₁ v).F),
      (∀ ν, w ν ∈ (Cv.dn L C F₁ v).F₀) → (∀ ν, r ν ∈ (Cv.dn L C F₁ v).F₀) → r ν₀ ≠ 0 →
      (∀ ν, w ν - y * r ν ∈ LSp ((Cv.dn L C F₁ v).nInf M)) →
      ∃ y' ∈ (Cv.dn L C F₁ v).F₀, ∀ ν, w ν - y' * r ν ∈ LSp ((Cv.dn L C F₁ v).nInf M) := by
    intro M n w r ν₀ y hw hr hr0 hy
    obtain ⟨y', hy'F, hy'⟩ := linearDescentOfScalar_of_linear_descent hLD p L k Ω hp hUmL (Cv.dn L C F₁ v) hMd ⊥
      (LSp ((Cv.dn L C F₁ v).nInf M)) n w r ν₀ y (by show _ = _; rw [hFL]; exact hbas M)
      (fun ν => by rw [hFL]; exact hw ν) (fun ν => by rw [hFL]; exact hr ν) hr0 hy
    exact ⟨y', by rw [← hFL]; exact hy'F, hy'⟩
  obtain ⟨δ, hδ, hlift, hreg⟩ := exists_lifted_derivation (Cv.dn L C F₁ v) hMd.1 hMd.2.1 Δ' p hp hdrF hdb D δ₀ hδ₀
    hLf.2 x (fun V f hf hfV => hKp' V f (by rw [hFL]; exact hf) hfV) ψC hTvC tv
    (by rw [← hFL]; exact htvF) htvu hbas hDS
  exact ⟨δ, hδ, fun b hb => hlift b ((hbot b).2 hb), hreg⟩

end PadicSections.G.LiftExistence
