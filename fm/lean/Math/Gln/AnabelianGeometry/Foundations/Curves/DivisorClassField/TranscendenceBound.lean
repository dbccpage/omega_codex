import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G.ThetaVarieties.AdjoinTranscendenceDegreeBound

theorem alg_mono {Ω R S : Type} [Field Ω] [CommRing R] [CommRing S] [Algebra R Ω] [Algebra S Ω]
    (f : R →+* S) (hf : ∀ r, algebraMap S Ω (f r) = algebraMap R Ω r) (hinj : Function.Injective f)
    {a : Ω} (h : IsAlgebraic R a) : IsAlgebraic S a := by
  obtain ⟨q, hq0, hq⟩ := h
  refine ⟨q.map f, (Polynomial.map_ne_zero_iff hinj).2 hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap S Ω).comp f = algebraMap R Ω := RingHom.ext hf
  rw [this, ← Polynomial.aeval_def, hq]

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem trdeg_adjoin_le (S : Set Ω) :
    Algebra.trdeg K (IntermediateField.adjoin K S) ≤ Cardinal.mk S := by
  set F1 := IntermediateField.adjoin K S
  let s1 : Set F1 := {y | (y : Ω) ∈ S}
  have hmap : (Algebra.adjoin K s1).map F1.val = Algebra.adjoin K S := by
    rw [AlgHom.map_adjoin]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, IntermediateField.subset_adjoin K S hx⟩, hx, rfl⟩
  have hlift : ∀ r ∈ Algebra.adjoin K S, ∃ r' ∈ Algebra.adjoin K s1, (r' : Ω) = r := by
    intro r hr
    rw [← hmap] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact ⟨r', hr', rfl⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin K s1) F1 := by
    constructor
    intro y
    obtain ⟨r, hr, s, hs, hy⟩ := IntermediateField.mem_adjoin_iff_div.1 y.2
    obtain ⟨r', hr', hrr⟩ := hlift r hr
    obtain ⟨s', hs', hss⟩ := hlift s hs
    by_cases hs0 : s' = 0
    · have : y = 0 := Subtype.ext (by rw [hy, ← hss, hs0]; simp)
      rw [this]; exact isAlgebraic_zero
    · refine ⟨C ⟨s', hs'⟩ * X - C ⟨r', hr'⟩, ?_, ?_⟩
      · intro h0
        have := congrArg (fun P => P.coeff 1) h0
        simp only [coeff_sub, coeff_C_mul_X, coeff_C, coeff_zero] at this
        simp at this
        exact hs0 (congrArg Subtype.val this)
      · simp only [map_sub, map_mul, aeval_C, aeval_X]
        show s' * y - r' = 0
        have hy' : y = r' / s' := Subtype.ext (by rw [IntermediateField.coe_div, hrr, hss]; exact hy)
        rw [hy', mul_div_cancel₀ _ hs0, sub_self]
  have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk K s1
  exact h.trans (Cardinal.mk_preimage_of_injective (fun y : F1 => (y : Ω)) S
    (fun a b h => Subtype.ext h))

theorem trdeg_le_of_alg (F1 M : IntermediateField K Ω) (hM : ∀ a ∈ M, IsAlgebraic F1 a) :
    Algebra.trdeg K M ≤ Algebra.trdeg K F1 := by
  set L'' := algebraicClosure F1 Ω
  let φ : M →ₐ[K] L'' :=
    { toFun := fun y => ⟨(y : Ω), (mem_algebraicClosure_iff).2 (hM y y.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (by
        simp only [IntermediateField.algebraMap_apply]
        rfl) }
  have hφ : Function.Injective φ := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  have h1 := trdeg_le_of_injective φ hφ
  haveI : FaithfulSMul K F1 := (faithfulSMul_iff_algebraMap_injective K F1).mpr (RingHom.injective _)
  haveI : FaithfulSMul F1 L'' := (faithfulSMul_iff_algebraMap_injective F1 L'').mpr (RingHom.injective _)
  have hadd := trdeg_add_eq K F1 (A := L'')
  have h0 : Algebra.trdeg F1 L'' = 0 := trdeg_eq_zero
  rw [h0, add_zero] at hadd
  rw [hadd]
  exact h1

end PadicSections.G.ThetaVarieties.AdjoinTranscendenceDegreeBound
