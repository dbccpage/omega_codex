import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Module (finrank)

namespace AbelTheoremInTorus
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} {c : Curve Λ}

private theorem infinite_points (S : Surf) : Infinite S.C := by
  obtain ⟨P⟩ := (inferInstance : Nonempty S.C)
  have h1 : (chartAt ℂ P).target.Infinite :=
    infinite_of_mem_nhds (chartAt ℂ P P)
      ((chartAt ℂ P).open_target.mem_nhds (mem_chart_target ℂ P))
  have h2 := h1.image (chartAt ℂ P).symm.injOn
  exact Set.infinite_univ_iff.mp (h2.mono (Set.subset_univ _))

private theorem minimalIn_top (hm : c.Minimal) : c.MinimalIn ⊤ := fun v w => by
  simp [hm v w, Submodule.starProjection_top]

variable [DiscreteTopology Λ] [UptoCanon]

private theorem abelJacobi_sub (D E : c.C →₀ ℤ) : c.aj (D - E) = c.aj D - c.aj E := by
  have h := c.curve_abelJacobi_add (D - E) E
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem divisorOfMultiset_nonneg {X : Type} (T : Multiset X) : 0 ≤ divisorOfMultiset T := exists_multisetDivisor.mp ⟨T, rfl⟩

private theorem divisor_eq_zero_of_add_divisorOfMultiset_nonneg [Nontrivial W] (hm : c.Minimal) (hf : c.AllForms ⊤)
    (hr : c.SurfaceRiemannRoch (finrank ℂ W)) (Φ : c.MeromorphicFunctionField₃) {T : Finset c.C} (hT : LinearIndepOn ℂ c.vel T)
    {f : Φ.F} (h0 : f ≠ 0) (h : 0 ≤ Φ.V.dv f + divisorOfMultiset T.val) : Φ.V.dv f = 0 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨K, hK, -⟩ := (minimalIn_top hm).exists_div Submodule.mem_top hw
  have hl := hf.l_sub (minimalIn_top hm) Φ hK hT
  rw [finrank_top] at hl
  have hrr := (hr Φ _ K hK).2 (divisorOfMultiset T.val)
  rw [multisetDivisor_degree, Finset.card_val] at hrr
  have h1 : Φ.V.l (divisorOfMultiset T.val) = 1 := by omega
  have := Φ.V.finite_L (divisorOfMultiset T.val)
  have hL : Φ.V.L 0 = Φ.V.L (divisorOfMultiset T.val) :=
    Submodule.eq_of_le_of_finrank_eq (Φ.V.L_mono (divisorOfMultiset_nonneg _))
      (by change Φ.V.l 0 = Φ.V.l (divisorOfMultiset T.val); rw [Φ.V.l_zero, h1])
  have hmem : f ∈ Φ.V.L (divisorOfMultiset T.val) := (Φ.V.mem_L).mpr (Or.inr h)
  rw [← hL, Φ.V.L_zero] at hmem
  obtain ⟨r, rfl⟩ := hmem
  exact Φ.V.const r

private theorem riemannRoch [Nontrivial W] (ha : c.AbelIf) (hm : c.Minimal) (hf : c.AllForms ⊤)
    (hj : c.Jacobi ⊤) : c.SurfaceRiemannRoch (finrank ℂ W) := by
  intro Φ a K hK
  have := infinite_points c.toSurf
  refine Places.riemannRoch_of_canonical_divisor Φ.V Module.finrank_pos K ?_ (Φ.no_simple_pole hK) ?_
  · intro E hE
    obtain ⟨Q⟩ := (inferInstance : Nonempty c.C)
    obtain ⟨T, hT, hs⟩ := hj (c.aj E - finrank ℂ W • c.x Q) Submodule.mem_top Q
    rw [finrank_top] at hT hs
    have h0 : (divisorOfMultiset T - E).degree = 0 := by
      rw [map_sub, multisetDivisor_degree, hT, hE, sub_self]
    have hΛ : c.aj (divisorOfMultiset T - E) ∈ Λ := by
      rw [abelJacobi_sub, c.curve_abelJacobi_divisorOfMultiset]
      convert hs using 1
      abel
    obtain ⟨b, hb⟩ := ha _ h0 hΛ
    obtain ⟨f, hf0, hfd⟩ := Φ.isDiv_iff.mp ⟨b, hb⟩
    exact (Φ.V.l_pos_iff).mpr ⟨f, hf0, by rw [hfd, sub_add_cancel]; exact divisorOfMultiset_nonneg T⟩
  · have h := hf.l_sub (minimalIn_top hm) Φ hK (T := ∅) (by simp)
    simpa [divisorOfMultiset] using h

private theorem rigid [Nontrivial W] (ha : c.AbelIf) (hm : c.Minimal) (hf : c.AllForms ⊤)
    (hr : c.SurfaceRiemannRoch (finrank ℂ W)) : c.Rigid := by
  intro T T' hT hc hs
  obtain ⟨Φ⟩ := Surf.exists_functionField₂ c.toSurf
  have h0 : (divisorOfMultiset T' - divisorOfMultiset T.val).degree = 0 := by
    rw [map_sub, multisetDivisor_degree, multisetDivisor_degree, hc, Finset.card_val, sub_self]
  obtain ⟨b, hb⟩ := ha _ h0 (by rw [abelJacobi_sub, c.curve_abelJacobi_divisorOfMultiset, c.curve_abelJacobi_divisorOfMultiset]; exact hs)
  obtain ⟨f, hf0, hfd⟩ := Φ.isDiv_iff.mp ⟨b, hb⟩
  have h := divisor_eq_zero_of_add_divisorOfMultiset_nonneg hm hf hr Φ hT hf0 (by rw [hfd, sub_add_cancel]; exact divisorOfMultiset_nonneg T')
  rw [hfd, sub_eq_zero] at h
  exact multisetDivisor_injective h

private theorem abel [Nontrivial W] (ha : c.AbelIf) (hm : c.Minimal) (hf : c.AllForms ⊤)
    (hj : c.Jacobi ⊤) (hr : c.SurfaceRiemannRoch (finrank ℂ W)) : c.Abel := by
  intro D hD
  refine ⟨fun ⟨a, had⟩ => ?_, ha D hD⟩
  obtain ⟨Φ⟩ := Surf.exists_functionField₂ c.toSurf
  have := infinite_points c.toSurf
  obtain ⟨f, hf0, hfd⟩ := Φ.isDiv_iff.mp ⟨a, had⟩
  obtain ⟨T, -, hTc, -, hTi⟩ := (minimalIn_top hm).general Set.univ ∅ (finrank ℂ W)
    Set.infinite_univ (fun T hT _ => by simp [Finset.subset_empty.mp hT])
  rw [finrank_top] at hTi
  have hT : LinearIndepOn ℂ c.vel (T : Set c.C) := hTi T (by simp) hTc.le
  obtain ⟨Q⟩ := (inferInstance : Nonempty c.C)
  obtain ⟨E, hE, hs⟩ := hj (c.sum T.val + c.aj D - finrank ℂ W • c.x Q) Submodule.mem_top Q
  rw [finrank_top] at hE hs
  have hs' : c.sum E - c.sum T.val - c.aj D ∈ Λ := by
    convert hs using 1
    abel
  have h0 : (divisorOfMultiset E - divisorOfMultiset T.val - D).degree = 0 := by
    rw [map_sub, map_sub, multisetDivisor_degree, multisetDivisor_degree, hE, Finset.card_val, hTc, hD, sub_self,
      sub_zero]
  obtain ⟨b, hb⟩ := ha _ h0 (by rw [abelJacobi_sub, abelJacobi_sub, c.curve_abelJacobi_divisorOfMultiset, c.curve_abelJacobi_divisorOfMultiset]; exact hs')
  obtain ⟨h, hh0, hhd⟩ := Φ.isDiv_iff.mp ⟨b, hb⟩
  have hprod : Φ.V.dv (h * f) = divisorOfMultiset E - divisorOfMultiset T.val := by
    rw [Φ.V.mul h f hh0 hf0, hhd, hfd, sub_add_cancel]
  have hz := divisor_eq_zero_of_add_divisorOfMultiset_nonneg hm hf hr Φ hT (mul_ne_zero hh0 hf0)
    (by rw [hprod, sub_add_cancel]; exact divisorOfMultiset_nonneg E)
  rw [hprod, sub_eq_zero] at hz
  rw [multisetDivisor_injective hz, sub_self, zero_sub] at hs'
  exact neg_mem_iff.mp hs'

end AbelTheoremInTorus

theorem abelTheoremLemmas_holds : AbelTheoremLemmasOf := by
  intro _
  exact ⟨fun ha hm hf hj =>
    have hr := AbelTheoremInTorus.riemannRoch ha hm hf hj
    ⟨hr, AbelTheoremInTorus.rigid ha hm hf hr, AbelTheoremInTorus.abel ha hm hf hj hr⟩⟩

end AbcNumberFields.Torelli
