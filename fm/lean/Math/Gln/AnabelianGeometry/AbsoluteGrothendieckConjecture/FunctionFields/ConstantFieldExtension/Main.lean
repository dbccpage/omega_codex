import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension.SpanIntersection

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {F' : Type} [Field F']
  [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F']
  [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'}
open Module

theorem ex_sub (hι : IsConstExt k k' ι) (D E : Dv k F) :
    ex_up hι (D - E) = ex_up hι D - ex_up hι E := by
  symm
  refine ex_eq_up hι _ _ (fun V' V hV => ?_) (fun V' hV => ?_)
  · rw [Finsupp.sub_apply, pt_up_eq hι hV, ex_up_apply_up, ex_up_apply_up, Finsupp.sub_apply]
  · rw [Finsupp.sub_apply, ex_up_apply_not hι D hV, ex_up_apply_not hι E hV, sub_zero]

theorem ex_mono (hι : IsConstExt k k' ι) {D E : Dv k F} (h : D ≤ E) : ex_up hι D ≤ ex_up hι E := by
  intro V'
  by_cases hV : ∃ V : Place k F, Over ι V' V
  · obtain ⟨V, hV⟩ := hV
    rw [pt_up_eq hι hV, ex_up_apply_up, ex_up_apply_up]
    exact h V
  · push Not at hV
    rw [ex_up_apply_not hι D hV, ex_up_apply_not hι E hV]

theorem ex_S_le (hι : IsConstExt k k' ι) (D : Dv k F) :
    Submodule.span k' (ι '' LL D) ≤ Submodule.span k' (LL (ex_up hι D)) :=
  Submodule.span_le.mpr fun _ hx => Submodule.subset_span (image_riemannRoch_subset_constExt hι D hx)

theorem ex_s_eq (hι : IsConstExt k k' ι) (D : Dv k F) :
    finrank k' (Submodule.span k' (ι '' LL D)) = finrank k (Submodule.span k (LL D)) := by
  have hE : ((Submodule.span k (LL D) : Submodule k F) : Set F) = LL D := coe_span_riemannRoch D
  have : FiniteDimensional k (Submodule.span k (LL D)) := riemannRochSpace_finiteDimensional D
  have : FiniteDimensional k' (Submodule.span k' (LL (ex_up hι D))) := riemannRochSpace_finiteDimensional _
  have : FiniteDimensional k' (Submodule.span k' (ι '' LL D)) :=
    Submodule.finiteDimensional_of_le (ex_S_le hι D)
  apply le_antisymm
  · have h := ex_dim_le hι (Submodule.span k (LL D))
    rwa [hE] at h
  · exact ex_dim_ge hι _ _ (by rw [hE]; exact Submodule.subset_span)

theorem ex_delta_mono (hι : IsConstExt k k' ι) {D E : Dv k F} (h : D ≤ E) :
    (finrank k' (Submodule.span k' (LL (ex_up hι D))) : ℤ) - finrank k (Submodule.span k (LL D)) ≤
      (finrank k' (Submodule.span k' (LL (ex_up hι E))) : ℤ) - finrank k (Submodule.span k (LL E)) := by
  have : FiniteDimensional k' (Submodule.span k' (LL (ex_up hι E))) := riemannRochSpace_finiteDimensional _
  have : FiniteDimensional k' (Submodule.span k' (LL (ex_up hι D))) := riemannRochSpace_finiteDimensional _
  have : FiniteDimensional k' (Submodule.span k' (ι '' LL E)) :=
    Submodule.finiteDimensional_of_le (ex_S_le hι E)
  have : FiniteDimensional k' (Submodule.span k' (ι '' LL D)) :=
    Submodule.finiteDimensional_of_le (ex_S_le hι D)
  have hinf : Submodule.span k' (ι '' LL E) ⊓ Submodule.span k' (LL (ex_up hι D)) ≤
      Submodule.span k' (ι '' LL D) := by
    intro z hz
    have h2 : z ∈ LL (ex_up hι D) := by
      exact (mem_span_riemannRoch_iff _ z).mp hz.2
    exact ex_inter hι D E hz.1 h2
  have hsup : Submodule.span k' (ι '' LL E) ⊔ Submodule.span k' (LL (ex_up hι D)) ≤
      Submodule.span k' (LL (ex_up hι E)) :=
    sup_le (ex_S_le hι E) (span_riemannRoch_mono (ex_mono hι h))
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span k' (ι '' LL E))
    (Submodule.span k' (LL (ex_up hι D)))
  have h2 := Submodule.finrank_mono hsup
  have h3 := Submodule.finrank_mono hinf
  have e1 := ex_s_eq hι D
  have e2 := ex_s_eq hι E
  omega

theorem coe_span_formsWithDivisorGe (D : Dv k F) : ((Submodule.span k (WW D) : Submodule k F) : Set F) = WW D := by
  rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub]
  exact coe_span_riemannRoch _

theorem ex_gen_le (hι : IsConstExt k k' ι) : gen k F ≤ gen k' F' := by
  unfold gen dm
  have : FiniteDimensional k (Submodule.span k (WW (0 : Dv k F))) := finiteDimensional_WS 0
  have : FiniteDimensional k' (Submodule.span k' (WW (0 : Dv k' F'))) := finiteDimensional_WS 0
  refine ex_dim_ge hι _ _ ?_
  rw [coe_span_formsWithDivisorGe]
  intro x hx
  have h := image_formsWithDivisorGe_subset_constExt hι 0 hx
  rw [show ex_up hι (0 : Dv k F) = 0 from Finsupp.mapDomain_zero] at h
  exact Submodule.subset_span h

theorem ex_big (hι : IsConstExt k k' ι) (D : Dv k F) :
    ∃ E : Dv k F, D ≤ E ∧ 2 * (gen k' F' : ℤ) - 1 ≤ deg E := by
  classical
  obtain ⟨P⟩ := exists_place (k := k) (F := F)
  have ht := Int.self_le_toNat (2 * (gen k' F' : ℤ) - 1 - deg D)
  refine ⟨D + Finsupp.single P ((2 * (gen k' F' : ℤ) - 1 - deg D).toNat : ℤ), ?_, ?_⟩
  · intro V
    rw [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  · rw [deg_add, deg_single]
    omega

theorem ex_delta_zero (hι : IsConstExt k k' ι) (D : Dv k F) :
    (gen k' F' : ℤ) ≤ gen k F ∧
      finrank k' (Submodule.span k' (LL (ex_up hι D))) = finrank k (Submodule.span k (LL D)) := by
  have hg := ex_gen_le hι
  obtain ⟨E, hDE, hE⟩ := ex_big hι D
  have hm := ex_delta_mono hι hDE
  have hF := (riemann_roch_of_large_deg (k := k) (F := F) (D := E) (by omega)).2
  have hF' := (riemann_roch_of_large_deg (k := k') (F := F') (D := ex_up hι E) (by rw [ex_deg]; exact hE)).2
  rw [ex_deg] at hF'
  unfold dm at hF hF'
  have : FiniteDimensional k' (Submodule.span k' (LL (ex_up hι D))) := riemannRochSpace_finiteDimensional _
  have hpos := Submodule.finrank_mono (ex_S_le hι D)
  rw [ex_s_eq hι D] at hpos
  constructor <;> omega

theorem ex_ext : ExtensionStatement k F := by
  unfold ExtensionStatement
  intro k' _ _ _ _ F' _ _ _ _ _ ι hι
  have hz := ex_delta_zero (k := k) (F := F) hι
  refine ⟨?_, fun D D' h1 h2 => ?_⟩
  · have := (hz 0).1
    have := ex_gen_le (k := k) (F := F) hι
    omega
  obtain rfl := ex_eq_up hι D D' h1 h2
  have hL : ∀ D : Dv k F, (Submodule.span k' (ι '' LL D) : Set F') = LL (ex_up hι D) := by
    intro D
    have : FiniteDimensional k' (Submodule.span k' (LL (ex_up hι D))) := riemannRochSpace_finiteDimensional _
    have hSD : Submodule.span k' (ι '' LL D) = Submodule.span k' (LL (ex_up hι D)) :=
      Submodule.eq_of_le_of_finrank_eq (ex_S_le hι D) (by rw [ex_s_eq hι D, (hz D).2])
    rw [hSD]
    exact coe_span_riemannRoch _
  refine ⟨ex_deg hι D, (hz D).2, ?_, hL D, ?_⟩
  · rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub, formsWithDivisorGe_eq_riemannRoch_canonical_sub, ex_K hι, ← ex_sub]
    exact (hz _).2
  · rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub D, formsWithDivisorGe_eq_riemannRoch_canonical_sub (ex_up hι D), ex_K hι, ← ex_sub]
    exact hL _

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
