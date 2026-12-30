import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.CanonicalBound

noncomputable section

open Classical

namespace PadicSections.G.LiftConstruction

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G PadicSections.G.UniformizerExactValuation PadicSections.G.LeibnizPoleValuation PadicSections.G.RiemannRochMonotoneConstantValuation PadicSections.G.DerivativePoleValuation
  PadicSections.G.CanonicalDivisorBound

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem exists_lifted_derivation [IsAlgClosed Ω] (C₀ : Cv K Ω) (hFF : IsFunField Ω C₀.F)
    (hgen : IsGenus Ω C₀.F C₀.g) (Δ : CoordinateDerivation₂ C₀) (p : ℕ) (hp : p.Prime) [CharP Ω p]
    (hdrF : ∀ f ∈ C₀.F₀, Δ.dr f ∈ C₀.F₀)
    (hdb : ∀ (V : C₀.CurvePlace₂) (τ : C₀.F), IsUnif V τ → ∀ f ∈ V.1,
      V.1.valuation (Δ.dr f) ≤ V.1.valuation (Δ.dr τ))
    (D : Ω → Ω) (δ₀ : C₀.F → C₀.F) (hδ₀ : DerOn C₀.F₀ δ₀)
    (hδ₀L : ∀ a ∈ (⊥ : IntermediateField K Ω), δ₀ (algebraMap Ω C₀.F a) = algebraMap Ω C₀.F (D a))
    (x : C₀.F)
    (hKp : ∀ V : C₀.CurvePlace₂, ∀ f ∈ C₀.F₀, f ∈ V.1 → δ₀ f - Finsupp.single C₀.inf x V * Δ.dr f ∈ V.1)
    (ψ₀ : C₀.F) (hTv : ∀ (V : C₀.CurvePlace₂) (τ : C₀.F), IsUnif V τ →
      V.1.valuation (Finsupp.single C₀.inf x V - ψ₀) ≤ V.1.valuation τ ^ (Δ.K₀ V))
    (tv : C₀.F) (htv : tv ∈ C₀.F₀) (htvu : IsUnif C₀.inf tv)
    (hbas : ∀ N : ℕ, LSp (C₀.nInf N) = Submodule.span Ω ((LSp (C₀.nInf N) : Set C₀.F) ∩ C₀.F₀))
    (hDS : ∀ (M n : ℕ) (w r : Fin n → C₀.F) (ν₀ : Fin n) (y : C₀.F), (∀ ν, w ν ∈ C₀.F₀) →
      (∀ ν, r ν ∈ C₀.F₀) → r ν₀ ≠ 0 → (∀ ν, w ν - y * r ν ∈ LSp (C₀.nInf M)) →
      ∃ y' ∈ C₀.F₀, ∀ ν, w ν - y' * r ν ∈ LSp (C₀.nInf M)) :
    ∃ δ : C₀.F → C₀.F, DerOn C₀.F₀ δ ∧
      (∀ a ∈ (⊥ : IntermediateField K Ω), δ (algebraMap Ω C₀.F a) = algebraMap Ω C₀.F (D a)) ∧
      ∀ V : C₀.CurvePlace₂, ∀ f ∈ C₀.F₀, f ∈ V.1 → δ f ∈ V.1 := by
  have hreg1 : ∀ V : C₀.CurvePlace₂, ∀ f ∈ C₀.F₀, f ∈ V.1 → δ₀ f - ψ₀ * Δ.dr f ∈ V.1 := by
    intro V f hf hfV
    have := V.1.add_mem _ _ (hKp V f hf hfV) (cdr C₀ hFF Δ hdb V _ (hTv V) f hfV)
    convert this using 1; ring
  set N' : ℕ := (2 * C₀.g + 2) * p with hN'
  have hNΩ : ((N' + 1 : ℕ) : Ω) ≠ 0 := by
    rw [hN']; push_cast; rw [CharP.cast_eq_zero Ω p, mul_zero, zero_add]; exact one_ne_zero
  have hNg : 2 * (C₀.g : ℤ) + 3 ≤ (N' + 1 : ℕ) := by
    have := hp.two_le; rw [hN']; push_cast; nlinarith
  set S := (LSp (C₀.nInf ((N' + 1 : ℕ) : ℤ)) : Set C₀.F) ∩ C₀.F₀ with hS
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent Ω S
  have hfd : FiniteDimensional Ω (LSp (C₀.nInf ((N' + 1 : ℕ) : ℤ))) := (hgen.1 _).1
  have hli' : LinearIndependent Ω (fun i : b =>
      (⟨(i : C₀.F), (hbS i.2).1⟩ : LSp (C₀.nInf ((N' + 1 : ℕ) : ℤ)))) :=
    LinearIndependent.of_comp (LSp _).subtype hbli
  have hfin : Finite b := hli'.finite
  have := Fintype.ofFinite b
  set e := Fintype.equivFin b
  set n := Fintype.card b
  set s : Fin n → C₀.F := fun ν => ((e.symm ν : b) : C₀.F) with hsdef
  have hsS : ∀ ν, s ν ∈ S := fun ν => hbS (e.symm ν).2
  have hrange : Set.range s = b := by
    ext y
    constructor
    · rintro ⟨ν, rfl⟩; exact (e.symm ν).2
    · intro hy; exact ⟨e ⟨y, hy⟩, by simp [hsdef]⟩
  have hspan : Submodule.span Ω (Set.range s) = LSp (C₀.nInf ((N' + 1 : ℕ) : ℤ)) := by
    rw [hrange, hbspan, hS, ← hbas]
  have hall : ∀ c : C₀.F, (∀ ν, c * Δ.dr (s ν) ∈ LSp (C₀.nInf ((N' + 2 : ℕ) : ℤ))) →
      ∀ f ∈ LSp (C₀.nInf ((N' + 1 : ℕ) : ℤ)), c * Δ.dr f ∈ LSp (C₀.nInf ((N' + 2 : ℕ) : ℤ)) := by
    intro c hc f hf
    rw [← hspan] at hf
    induction hf using Submodule.span_induction with
    | mem y hy => obtain ⟨ν, rfl⟩ := hy; exact hc ν
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, mul_add]; exact add_mem hy hz
    | smul a y _ hy => rw [Derivation.map_smul, mul_smul_comm]; exact Submodule.smul_mem _ a hy
  have hν₀ : ∃ ν₀, Δ.dr (s ν₀) ≠ 0 := by
    by_contra hz
    push Not at hz
    have hne := unif_ne' C₀.inf tv htvu
    have hb0 := hbound C₀ hFF hgen Δ hdb N' hNΩ hNg (tv ^ (Δ.K₀ C₀.inf - 1))
      (hall _ fun ν => by rw [hz ν, mul_zero]; exact zero_mem _) C₀.inf tv htvu
    rw [map_zpow₀] at hb0
    have hlt : C₀.inf.1.valuation tv ^ (Δ.K₀ C₀.inf) < C₀.inf.1.valuation tv ^ (Δ.K₀ C₀.inf - 1) :=
      zpow_lt_zpow_right_of_lt_one₀ (zero_lt_iff.2 hne) htvu.1 (by omega)
    exact absurd hb0 (not_le.2 hlt)
  obtain ⟨ν₀, hν₀⟩ := hν₀
  have hLe : LeibOn C₀.F₀ (fun f => δ₀ f - ψ₀ * Δ.dr f) := by
    intro a ha b hb
    refine ⟨?_, ?_⟩
    · simp only
      rw [(hδ₀ a ha b hb).2.1, map_add]; ring
    · simp only
      rw [(hδ₀ a ha b hb).2.2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have hrow0 : ∀ ν, δ₀ (s ν) - ψ₀ * Δ.dr (s ν) ∈ LSp (C₀.nInf ((N' + 2 : ℕ) : ℤ)) := by
    intro ν
    have hf₀ : s ν ∈ C₀.F₀ := (hsS ν).2
    have hfL := mem_riemannRochSpace_iff_inL₃.1 (hsS ν).1
    rw [mem_riemannRochSpace_iff_inL₃]
    intro W t ht
    by_cases hW : W = C₀.inf
    · subst hW
      have hne := unif_ne' C₀.inf tv htvu
      have htvne : tv ≠ 0 := fun h => hne (by rw [h, map_zero])
      set g := s ν * tv ^ (N' + 1) with hg
      have hgF : g ∈ C₀.F₀ := C₀.F₀.mul_mem hf₀ (C₀.F₀.pow_mem htv _)
      have hsv := hfL C₀.inf tv htvu
      rw [nInf_apply, if_pos rfl] at hsv
      have hgv : C₀.inf.1.valuation g ≤ 1 := by
        rw [hg, map_mul, map_pow]
        calc C₀.inf.1.valuation (s ν) * C₀.inf.1.valuation tv ^ (N' + 1)
            ≤ C₀.inf.1.valuation tv ^ (-(((N' + 1 : ℕ) : ℤ))) * C₀.inf.1.valuation tv ^ (N' + 1) :=
              mul_le_mul_left hsv _
          _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ hne]; simp
      have hsg : s ν = g * (tv⁻¹) ^ (N' + 1) := by
        rw [hg, mul_assoc, ← mul_pow, mul_inv_cancel₀ htvne, one_pow, mul_one]
      have htvV : tv ∈ C₀.inf.1 := (C₀.inf.1.valuation_le_one_iff _).1 htvu.1.le
      have hgV : g ∈ C₀.inf.1 := (C₀.inf.1.valuation_le_one_iff _).1 hgv
      have h1 := (C₀.inf.1.valuation_le_one_iff _).2 (hreg1 C₀.inf tv htv htvV)
      have h2 := (C₀.inf.1.valuation_le_one_iff _).2 (hreg1 C₀.inf g hgF hgV)
      have hp := val_pole C₀.inf.1.valuation hLe htv hgF hne hgv h1 h2 htvu.1 N'
      rw [← hsg] at hp
      rw [unif_val_eq htvu ht, nInf_apply, if_pos rfl]
      exact hp
    · have hfW : s ν ∈ W.1 := by
        have := hfL W t ht
        rw [nInf_apply, if_neg hW, neg_zero, zpow_zero] at this
        exact (W.1.valuation_le_one_iff _).1 this
      rw [nInf_apply, if_neg hW, neg_zero, zpow_zero]
      exact (W.1.valuation_le_one_iff _).2 (hreg1 W _ hf₀ hfW)
  obtain ⟨v', hv'F, hrow⟩ := hDS (N' + 2) n (fun ν => δ₀ (s ν)) (fun ν => Δ.dr (s ν)) ν₀ ψ₀
    (fun ν => (hδ₀ _ (hsS ν).2 _ (hsS ν).2).1) (fun ν => hdrF _ (hsS ν).2) hν₀ hrow0
  have hεrow : ∀ ν, (ψ₀ - v') * Δ.dr (s ν) ∈ LSp (C₀.nInf ((N' + 2 : ℕ) : ℤ)) := by
    intro ν
    have := sub_mem (hrow ν) (hrow0 ν)
    convert this using 1; ring
  have hεb := hbound C₀ hFF hgen Δ hdb N' hNΩ hNg (ψ₀ - v') (hall _ hεrow)
  refine ⟨fun f => δ₀ f - v' * Δ.dr f, ?_, ?_, ?_⟩
  · intro a ha b hb
    refine ⟨C₀.F₀.sub_mem (hδ₀ a ha a ha).1 (C₀.F₀.mul_mem hv'F (hdrF a ha)), ?_, ?_⟩
    · simp only
      rw [(hδ₀ a ha b hb).2.1, map_add]; ring
    · simp only
      rw [(hδ₀ a ha b hb).2.2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  · intro a ha
    simp only
    rw [hδ₀L a ha, Derivation.map_algebraMap, mul_zero, sub_zero]
  · intro V f hf hfV
    have := V.1.add_mem _ _ (hreg1 V f hf hfV) (cdr C₀ hFF Δ hdb V _ (hεb V) f hfV)
    convert this using 1; ring

end PadicSections.G.LiftConstruction
