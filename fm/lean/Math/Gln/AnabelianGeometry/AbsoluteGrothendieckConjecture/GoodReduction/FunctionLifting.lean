import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.PlaceReductionStatement

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv RankOneReductionValuation J IsDiv IsReductionOfDivisorClasses Rep DegreeZeroDivisors₂ PrincipalDivisors₂)
open AbsoluteGrothendieck.GoodReductionLogForms (Val)
noncomputable section

section Any
variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra (RatFunc K) F]
  [FiniteDimensional (RatFunc K) F] [Algebra K F] [IsScalarTower K (RatFunc K) F]

theorem deg_poleDivisor_inv (f : F) : deg (poleDivisor₇ K f⁻¹) = deg (poleDivisor₇ K f) := by
  have h : poleDivisor₇ K f⁻¹ = poleDivisor₇ K f + dv K f := Finsupp.ext fun V => by
    rw [Finsupp.add_apply, poleDivisor_apply₅, poleDivisor_apply₅, principalDivisor_apply₂, ord_inv]
    omega
  rw [h, deg_add, deg_principal_divisor_eq_zero₃, add_zero]

theorem one_le_deg_poleDivisor_of_transcendental {f : F} (hf : Transcendental K f) : 1 ≤ deg (poleDivisor₇ K f) := by
  obtain ⟨h1, h2⟩ := finrank_eq_deg_poleDivisor₂ hf
  have := Module.finrank_pos (R := IntermediateField.adjoin K {f}) (M := F)
  omega

theorem mem_LL_nsmul_poleDivisor_iff {s : F} (hs : s ≠ 0) (n : ℕ) (o : F) :
    o ∈ LL (n • poleDivisor₇ K s) ↔ Fn K s o ∧ Fn K s⁻¹ (o * s⁻¹ ^ n) := by
  by_cases h0 : o = 0
  · subst h0
    exact ⟨fun _ => ⟨fun Q _ => zero_mem _, fun Q _ => by rw [zero_mul]; exact zero_mem _⟩, fun _ => Or.inl rfl⟩
  have e : ∀ V : Place K F, ord V (o * s⁻¹ ^ n) = ord V o - n * ord V s := fun V => by
    rw [ord_mul V h0 (pow_ne_zero _ (inv_ne_zero hs)), ord_pow, ord_inv]; ring
  have e2 : ∀ V : Place K F, (n • poleDivisor₇ K s) V = n * max 0 (-ord V s) := fun V => by
    rw [Finsupp.smul_apply, poleDivisor_apply₅, nsmul_eq_mul]
  simp only [Fn, mem_iff_ord, e, ord_inv]
  constructor
  · intro h
    have h1 := h.resolve_left h0
    refine ⟨fun V hV => ?_, fun V hV => ?_⟩
    · have := h1 V
      rwa [e2, max_eq_left (by omega), mul_zero, neg_zero] at this
    · have := h1 V
      rw [e2, max_eq_right hV] at this
      linarith
  · rintro ⟨h1, h2⟩
    refine Or.inr fun V => ?_
    rw [e2]
    rcases le_total 0 (ord V s) with h | h
    · rw [max_eq_left (by omega), mul_zero, neg_zero]; exact h1 V h
    · rw [max_eq_right (by omega)]; linarith [h2 V (by omega)]

theorem mem_LL_iff_mem_LS (D : Dv K F) (f : F) : f ∈ LL D ↔ f ∈ RiemannRochSubmodule₅ D := (mem_riemannRochSpace D f).symm
end Any

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)

theorem dm_le_dm_reduction_and_lift_of_ge (hO : ExistsOrthonormalBasis R) (D : Dv k X.F) (E : Dv κ Y.F) (hin : ∀ o : R.O, (o : X.F) ∈ LL D → R.r o ∈ LL E) :
    dm k (LL D) ≤ dm κ (LL E) ∧ (dm κ (LL E) ≤ dm k (LL D) → ∀ y ∈ LL E, ∃ o : R.O, (o : X.F) ∈ LL D ∧ R.r o = y) := by
  have := finiteDimensional_riemannRochSpace₂ E
  obtain ⟨b, hb, e⟩ := hO (RiemannRochSubmodule₅ D) (finiteDimensional_riemannRochSpace₂ D)
  have hbD : ∀ i, (b i : X.F) ∈ RiemannRochSubmodule₅ D := fun i => e ▸ Submodule.subset_span ⟨i, rfl⟩
  have e0 : Submodule.span κ (Set.range fun i => R.r (b i)) ≤ RiemannRochSubmodule₅ E := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact (mem_LL_iff_mem_LS _ _).1 (hin _ ((mem_LL_iff_mem_LS _ _).2 (hbD i))))
  have e3 := finrank_span_eq_card hb
  rw [Fintype.card_fin] at e3
  refine ⟨by rw [riemannRochDim_eq_finrank, riemannRochDim_eq_finrank, ← e3]; exact Submodule.finrank_mono e0, fun h1 y hy => ?_⟩
  have e1 : Submodule.span κ (Set.range fun i => R.r (b i)) = RiemannRochSubmodule₅ E :=
    Submodule.eq_of_le_of_finrank_le e0 (by rw [e3]; exact h1)
  rw [mem_LL_iff_mem_LS, ← e1, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨d, rfl⟩ := hy
  choose c hc hcd using fun i => R.cst' (d i)
  refine ⟨∑ i, ⟨_, hc i⟩ * b i, ?_, ?_⟩
  · have : ((∑ i, ⟨_, hc i⟩ * b i : R.O) : X.F) = ∑ i, algebraMap k X.F (c i) * (b i : X.F) :=
      map_sum R.O.subtype _ _
    rw [mem_LL_iff_mem_LS, this]
    exact Submodule.sum_mem _ fun i _ => by
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (hbD i)
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hcd, Algebra.smul_def]

end
end AbsoluteGrothendieck.ReductionOfPlaces
