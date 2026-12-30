import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Transcendence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.DifferentialForm

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem t3g_key {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {d : ℕ} {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [Algebra HH Ω]
    (Q : MvPolynomial (Fin (d + 1)) K) :
    eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
        (fun j => algebraMap HH Ω (extensionVar K d HH j)) Q =
      algebraMap HH Ω (ratFuncToExtension K d HH (algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) Q)) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    simp only [extensionConstHom, gaussCompletionConst, ratFuncToExtension, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d),
      MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    rw [eval₂_add, hp, hq, map_add, map_add, map_add]
  | mul_X p n hp =>
    rw [eval₂_mul, eval₂_X, hp, map_mul, map_mul, map_mul]
    rfl

theorem t3g_coef {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) {d : ℕ} {HH : Type} [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y]
    {u : Y → Fin (d + 1) → HH} {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}
    (h : isHyperplaneMomentData K d HH D' u M x) (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k0 : Type) [Field k0] [Algebra k0 Ω] (a : Fin (d + 1)) (c : K →+* k0)
    (hc : ∀ c0, algebraMap k0 Ω (c c0) = algebraMap HH Ω (extensionConstHom K d HH c0))
    (th : Fin (d + 1) → k0)
    (hth : ∀ l, l ≠ a → algebraMap k0 Ω (th l) = algebraMap HH Ω (extensionVar K d HH l))
    (y : Y) (w : Fin (d + 1) → K) :
    ∃ g : IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))),
      ∀ (y' : Y) (σ : IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))) →ₐ[k0] Ω),
        (∀ j, σ ⟨algebraMap HH Ω (u y j), IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩ =
          algebraMap HH Ω (u y' j)) →
        σ g = algebraMap HH Ω (M y' * (∑ j, extensionConstHom K d HH (w j) * u y' j) * u y' a) := by
  classical
  set E := IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))) with hE
  have hu0 : ∀ y' j, algebraMap HH Ω (u y' j) ≠ 0 := fun y' j =>
    (map_ne_zero _).2 (h.2.2.2.1 y' j)
  have hθrel : ∀ y', algebraMap HH Ω (extensionVar K d HH a) =
      -(∑ l ∈ Finset.univ.erase a, algebraMap HH Ω (extensionVar K d HH l) * algebraMap HH Ω (u y' l)) /
        algebraMap HH Ω (u y' a) := by
    intro y'
    have hs : ∑ j, algebraMap HH Ω (extensionVar K d HH j) * algebraMap HH Ω (u y' j) = 0 := by
      have := congrArg (algebraMap HH Ω) (h.2.2.2.2.2.2.2.2.2.2 y')
      rw [map_sum, map_zero] at this
      simpa only [map_mul] using this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hs
    rw [eq_div_iff (hu0 y' a)]
    linear_combination hs
  have entries_mem_ideal : ∀ j, algebraMap HH Ω (u y j) ∈ E := fun j =>
    IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩
  have memθ : ∀ l, algebraMap HH Ω (extensionVar K d HH l) ∈ E := by
    intro l
    by_cases hl : l = a
    · subst hl
      rw [hθrel y]
      refine E.div_mem (E.neg_mem (E.sum_mem fun l hl' => E.mul_mem ?_ (entries_mem_ideal l))) (entries_mem_ideal _)
      rw [← hth l (Finset.ne_of_mem_erase hl')]
      exact E.algebraMap_mem _
    · rw [← hth l hl]
      exact E.algebraMap_mem _
  let θE : Fin (d + 1) → E := fun l => ⟨_, memθ l⟩
  let uE : Fin (d + 1) → E := fun j => ⟨algebraMap HH Ω (u y j),
    IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩⟩
  let P0 : MvPolynomial (Fin (d + 1)) K →+* E := eval₂Hom ((algebraMap k0 E).comp c) θE
  have hP0 : ∀ p, (P0 p : Ω) = eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
      (fun j => algebraMap HH Ω (extensionVar K d HH j)) p := by
    have e : E.val.toRingHom.comp P0 = eval₂Hom ((algebraMap HH Ω).comp (extensionConstHom K d HH))
        (fun j => algebraMap HH Ω (extensionVar K d HH j)) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C]
        exact hc r
      · rw [RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X']
        rfl
    exact fun p => RingHom.congr_fun e p
  have hinj : Function.Injective P0 := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply t1c_θ_indep (HH := HH) Ω p
    rw [← hP0, hp]
    rfl
  let ρE : MvRationalFunctionField K d →+* E := IsFractionRing.lift (K := MvRationalFunctionField K d) hinj
  let ρ : MvRationalFunctionField K d →+* Ω := (algebraMap HH Ω).comp (ratFuncToExtension K d HH)
  have hρE : ∀ r, (ρE r : Ω) = ρ r := by
    have e : E.val.toRingHom.comp ρE = ρ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin (d + 1)) K))
      refine RingHom.ext fun p => ?_
      show ((ρE (algebraMap _ _ p) : E) : Ω) = algebraMap HH Ω (ratFuncToExtension K d HH (algebraMap _ _ p))
      rw [IsFractionRing.lift_algebraMap, hP0, t3g_key]
    exact fun r => RingHom.congr_fun e r
  obtain ⟨A, B, hAB⟩ := exists_uniform_ratFunc_multiplier hK h
  let g : E := eval₂ ρE uE A / eval₂ ρE uE B *
    (∑ j, algebraMap k0 E (c (w j)) * uE j) * uE a
  refine ⟨g, fun y' σ hσu => ?_⟩
  have hσθ : ∀ l, σ (θE l) = algebraMap HH Ω (extensionVar K d HH l) := by
    intro l
    by_cases hl : l = a
    · subst hl
      have e : θE l = -(∑ l' ∈ Finset.univ.erase l, algebraMap k0 E (th l') * uE l') / uE l := by
        apply Subtype.ext
        show algebraMap HH Ω (extensionVar K d HH l) =
          E.val (-(∑ l' ∈ Finset.univ.erase l, algebraMap k0 E (th l') * uE l') / uE l)
        rw [map_div₀, map_neg, map_sum, hθrel y]
        congr 2
        refine Finset.sum_congr rfl fun l' hl' => ?_
        rw [map_mul, AlgHom.commutes, hth l' (Finset.ne_of_mem_erase hl')]
        rfl
      rw [e, map_div₀, map_neg, map_sum, hσu, hθrel y']
      congr 2
      refine Finset.sum_congr rfl fun l' hl' => ?_
      rw [map_mul, AlgHom.commutes, hσu, hth l' (Finset.ne_of_mem_erase hl')]
    · have e : θE l = algebraMap k0 E (th l) := by
        apply Subtype.ext
        show algebraMap HH Ω (extensionVar K d HH l) = algebraMap k0 Ω (th l)
        rw [hth l hl]
      rw [e, AlgHom.commutes, hth l hl]
  have hσρ : ∀ r, σ (ρE r) = ρ r := by
    have e : (σ : E →+* Ω).comp ρE = ρ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin (d + 1)) K))
      refine RingHom.ext fun p => ?_
      show σ (ρE (algebraMap _ _ p)) = algebraMap HH Ω (ratFuncToExtension K d HH (algebraMap _ _ p))
      rw [IsFractionRing.lift_algebraMap, ← t3g_key]
      have e2 : (σ : E →+* Ω).comp P0 = eval₂Hom ((algebraMap HH Ω).comp (extensionConstHom K d HH))
          (fun j => algebraMap HH Ω (extensionVar K d HH j)) := by
        refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
        · rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C]
          exact (σ.commutes (c r)).trans (hc r)
        · rw [RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X']
          exact hσθ j
      exact RingHom.congr_fun e2 p
    exact fun r => RingHom.congr_fun e r
  have hσev : ∀ P : MvPolynomial (Fin (d + 1)) (MvRationalFunctionField K d),
      σ (eval₂ ρE uE P) = eval₂ ρ (fun j => algebraMap HH Ω (u y' j)) P := by
    have e : (σ : E →+* Ω).comp (eval₂Hom ρE uE) = eval₂Hom ρ (fun j => algebraMap HH Ω (u y' j)) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C]
        exact hσρ r
      · rw [RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X']
        exact hσu j
    exact fun P => RingHom.congr_fun e P
  have hΩev : ∀ P : MvPolynomial (Fin (d + 1)) (MvRationalFunctionField K d),
      algebraMap HH Ω (eval₂ (ratFuncToExtension K d HH) (u y') P) =
        eval₂ ρ (fun j => algebraMap HH Ω (u y' j)) P := fun P =>
    MvPolynomial.eval₂_comp_left (algebraMap HH Ω) (ratFuncToExtension K d HH) (u y') P
  have hσuE : ∀ j, σ (uE j) = algebraMap HH Ω (u y' j) := hσu
  have hσc : ∀ j, σ (algebraMap k0 E (c (w j))) = algebraMap HH Ω (extensionConstHom K d HH (w j)) :=
    fun j => (σ.commutes (c (w j))).trans (hc _)
  have hS : ∑ j, σ (algebraMap k0 E (c (w j))) * σ (uE j) =
      ∑ j, algebraMap HH Ω (extensionConstHom K d HH (w j)) * algebraMap HH Ω (u y' j) :=
    Finset.sum_congr rfl fun j _ => by rw [hσc j, hσuE j]
  simp only [g, map_mul, map_div₀, map_sum, hσev]
  rw [hS, hσuE a, (hAB y').2, map_div₀, hΩev, hΩev]

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
