import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.AxSenTate

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open Polynomial AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem exists_finite_orbit_card_le_index (S : W4Base p Cp G) (H : Subgroup G) (hH : IsOpen (H : Set G))
    (x : Cp) (hx : x ∈ S.fix H) :
    ∃ O : Finset Cp, (∀ σ ∈ S.De, σ • x ∈ O) ∧ (∀ z ∈ O, ∃ σ ∈ S.De, z = σ • x) ∧
      O.card ≤ Nat.card (G ⧸ H) := by
  haveI := S.G_compact
  haveI : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  set Ω : Set Cp := {z | ∃ σ ∈ S.De, z = σ • x} with hΩ
  have hc : ∀ z : Ω, ∃ σ ∈ S.De, (z : Cp) = σ • x := fun z => z.2
  choose f hfD hf using hc
  have hinj : Function.Injective fun z : Ω => (QuotientGroup.mk (f z) : G ⧸ H) := by
    intro z w hzw
    have h1 : (f z)⁻¹ * f w ∈ H := QuotientGroup.eq.mp hzw
    have h2 : (f z)⁻¹ * f w ∈ S.De := S.De.mul_mem (S.De.inv_mem (hfD z)) (hfD w)
    have h3 : ((f z)⁻¹ * f w) • x = x := hx _ (Subgroup.mem_inf.mpr ⟨h1, h2⟩)
    rw [mul_smul, inv_smul_eq_iff] at h3
    apply Subtype.ext
    rw [hf z, hf w, h3]
  haveI : Finite Ω := Finite.of_injective _ hinj
  have hfin : Ω.Finite := Set.toFinite Ω
  refine ⟨hfin.toFinset, fun σ hσ => by simpa [hΩ] using ⟨σ, hσ, rfl⟩, fun z hz => by
    simpa [hΩ] using hz, ?_⟩
  rw [← Set.ncard_eq_toFinset_card Ω hfin, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective _ hinj

theorem isIntegral_and_natDegree_minpoly_le_index (S : W4Base p Cp G) (H : Subgroup G) (hH : IsOpen (H : Set G))
    (x : Cp) (hx : x ∈ S.fix H) :
    IsIntegral S.F' x ∧ (minpoly S.F' x).natDegree ≤ Nat.card (G ⧸ H) := by
  classical
  obtain ⟨O, hO1, hO2, hOc⟩ := exists_finite_orbit_card_le_index S H hH x hx
  set P : Cp[X] := ∏ z ∈ O, (X - C z) with hP
  have hPm : P.Monic := monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  have hPd : P.natDegree = O.card := by
    rw [hP, natDegree_prod_of_monic _ _ fun z _ => monic_X_sub_C z]
    simp
  have hxO : x ∈ O := by simpa using hO1 1 S.De.one_mem
  have hPx : P.eval x = 0 := by
    rw [hP, eval_prod]
    exact Finset.prod_eq_zero hxO (by simp)
  have hfix : ∀ σ ∈ S.De, P.map (MulSemiringAction.toRingHom G Cp σ) = P := by
    intro σ hσ
    have hinj : Set.InjOn (fun z : Cp => σ • z) O := fun a _ b _ h => smul_left_cancel σ h
    have himg : O.image (fun z : Cp => σ • z) = O := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨τ, hτ, rfl⟩ := hO2 z hz
        rw [← mul_smul]
        exact hO1 _ (S.De.mul_mem hσ hτ)
      · rw [Finset.card_image_of_injOn hinj]
    rw [hP, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, MulSemiringAction.toRingHom_apply]
    conv_rhs => rw [← himg]
    rw [Finset.prod_image hinj]
  have hcoeff : ∀ n, P.coeff n ∈ Set.range (algebraMap S.F' Cp) := by
    intro n
    have : P.coeff n ∈ S.F' := by
      apply axSenTateForBase_thm S
      intro σ hσ
      have := congrArg (fun Q => Q.coeff n) (hfix σ hσ)
      simpa [coeff_map] using this
    exact ⟨⟨_, this⟩, rfl⟩
  obtain ⟨Q, hQ, hQd, hQm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts P).mpr hcoeff) hPm
  have hQx : aeval x Q = 0 := by
    rw [aeval_def, ← eval_map, hQ, hPx]
  have hint : IsIntegral S.F' x := ⟨Q, hQm, hQx⟩
  refine ⟨hint, ?_⟩
  calc (minpoly S.F' x).natDegree ≤ Q.natDegree :=
        natDegree_le_of_dvd (minpoly.dvd _ _ hQx) hQm.ne_zero
    _ = O.card := by rw [hQd, hPd]
    _ ≤ _ := hOc

abbrev fixedIntermediateField (S : W4Base p Cp G) (H : Subgroup G) : IntermediateField S.F' Cp :=
  (S.fix H).toIntermediateField fun x => F'_le_fix S H x.2

theorem finiteDimensional_fixedIntermediateField (S : W4Base p Cp G) (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    FiniteDimensional S.F' (fixedIntermediateField S H) := by
  classical
  set K := fixedIntermediateField S H with hK
  set m := Nat.card (G ⧸ H)
  have bd : ∀ E : IntermediateField S.F' Cp, E ≤ K → FiniteDimensional S.F' E →
      Module.finrank S.F' E ≤ m := by
    intro E hE hfd
    obtain ⟨α, hα⟩ := Field.exists_primitive_element S.F' E
    rw [← (Field.primitive_element_iff_minpoly_natDegree_eq S.F' α).mp hα,
      IntermediateField.minpoly_eq]
    exact (isIntegral_and_natDegree_minpoly_le_index S H hH α (hE α.2)).2
  let P : ℕ → Prop := fun n => ∃ E : IntermediateField S.F' Cp, E ≤ K ∧
    FiniteDimensional S.F' E ∧ Module.finrank S.F' E = n
  have hP1 : P 1 := ⟨⊥, bot_le, inferInstance, IntermediateField.finrank_bot⟩
  have h1m : 1 ≤ m := by
    have := bd ⊥ bot_le inferInstance
    rwa [IntermediateField.finrank_bot] at this
  obtain ⟨E0, hE0K, hE0f, hE0r⟩ := Nat.findGreatest_spec h1m hP1
  have hKE : K ≤ E0 := by
    intro x hx
    set E1 := E0 ⊔ IntermediateField.adjoin S.F' {x} with hE1
    have hxi : IsIntegral S.F' x := (isIntegral_and_natDegree_minpoly_le_index S H hH x hx).1
    haveI : FiniteDimensional S.F' (IntermediateField.adjoin S.F' {x}) :=
      IntermediateField.adjoin.finiteDimensional hxi
    haveI : FiniteDimensional S.F' E1 := IntermediateField.finiteDimensional_sup _ _
    have hE1K : E1 ≤ K := sup_le hE0K (IntermediateField.adjoin_simple_le_iff.mpr hx)
    have hle : Module.finrank S.F' E1 ≤ Module.finrank S.F' E0 := by
      rw [hE0r]
      exact Nat.le_findGreatest (bd E1 hE1K inferInstance) ⟨E1, hE1K, inferInstance, rfl⟩
    have heq : E0 = E1 := IntermediateField.eq_of_le_of_finrank_le le_sup_left hle
    rw [heq]
    exact le_sup_right (a := E0) (IntermediateField.mem_adjoin_simple_self S.F' x)
  have : K = E0 := le_antisymm hKE hE0K
  rw [this]
  exact hE0f

theorem fixedFieldClosedFinite_thm (S : W4Base p Cp G) : fixedFieldClosedFinite S := by
  intro H hH
  refine ⟨isClosed_fix S H, F'_le_fix S H,
    fun x hx => (isIntegral_and_natDegree_minpoly_le_index S H hH x hx).1.isAlgebraic, ?_⟩
  classical
  haveI := finiteDimensional_fixedIntermediateField S H hH
  set K := fixedIntermediateField S H
  let b := Module.finBasis S.F' K
  set n := Module.finrank S.F' K
  have hbinj : Function.Injective fun i : Fin n => ((b i : K) : Cp) :=
    Subtype.val_injective.comp b.injective
  refine ⟨Finset.univ.image fun i => ((b i : K) : Cp), fun x hx => ?_⟩
  set x' : K := ⟨x, hx⟩
  let a : Cp → Cp := fun z =>
    if h : ∃ i, ((b i : K) : Cp) = z then ((b.repr x' h.choose : S.F') : Cp) else 0
  have ha : ∀ i, a ((b i : K) : Cp) = ((b.repr x' i : S.F') : Cp) := by
    intro i
    have h : ∃ j, ((b j : K) : Cp) = ((b i : K) : Cp) := ⟨i, rfl⟩
    simp only [a, dif_pos h]
    rw [hbinj h.choose_spec]
  refine ⟨a, fun z => ?_, ?_⟩
  · simp only [a]
    split_ifs
    · exact (b.repr x' _).2
    · exact zero_mem _
  · rw [Finset.sum_image fun i _ j _ h => hbinj h]
    simp only [ha]
    have hx' := b.sum_repr x'
    have := congrArg (fun w : K => (w : Cp)) hx'
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
    have hxx : (x' : Cp) = x := rfl
    rw [← hxx, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    rfl

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
