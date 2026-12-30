import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismConstruction.BasePoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section D

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem mem_of_isAlgClosed_of_isAlgebraic (L : IntermediateField K Ω) (hL : IsAlgClosed L) (a : Ω) (ha : IsAlgebraic L a) :
    a ∈ L := by
  have hi : IsIntegral L a := ha.isIntegral
  have hirr := minpoly.irreducible hi
  have hd := IsAlgClosed.degree_eq_one_of_irreducible L hirr
  have hn : (minpoly L a).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hd
  obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff).1 hn
  rw [← hc]
  exact c.2

theorem mem_galoisPlace_of_rational {C : Cv K Ω} (h0 : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c)
    {V : C.CurvePlace₂} {g : C.F} (hg : g ∈ C.FunctionSubfieldOver (k0 K k Ω)) (hgV : g ∈ V.1) : g ∈ (C.gp σ V).1 := by
  have hfix := lift_fixes_base_functions h0 σ hσ g hg
  show g ∈ (B.HPlace.push (C.lift σ) V).1
  simp only [B.HPlace.push, ValuationSubring.mem_comap]
  have e : (C.lift σ).σ.symm g = g := by rw [RingEquiv.symm_apply_eq, hfix]
  change (C.lift σ).σ.symm g ∈ V.1
  rw [e]; exact hgV

theorem map_pointField_le_pointField_galoisPlace {C : Cv K Ω} (h0 : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c)
    (V : C.CurvePlace₂) : (C.ptF (k0 K k Ω) V).map σ.toAlgHom ≤ C.ptF (k0 K k Ω) (C.gp σ V) := by
  unfold Cv.ptF
  rw [IntermediateField.adjoin_map]
  apply IntermediateField.adjoin_le_iff.2
  rintro _ ⟨a, ha, rfl⟩
  rcases ha with ha | ⟨g, hg, hgV, rfl⟩
  · apply IntermediateField.subset_adjoin
    left
    change σ a ∈ k0 K k Ω
    rw [hσ a ha]; exact ha
  · apply IntermediateField.subset_adjoin
    right
    refine ⟨g, hg, mem_galoisPlace_of_rational h0 σ hσ hg hgV, ?_⟩
    have hv := placeValue_gp_lift C σ (h0.2.2.2.2.2.2.1 σ) V g
    rw [lift_fixes_base_functions h0 σ hσ g hg] at hv
    exact hv.symm

end D

theorem mapWithGenericValue_of_hypotheses (hPs : ThetaFunctionFourthStatement) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (hAc : PlaceDivisorThirdStatement) (hXt : PlaceDivisorEleventhStatement) (hJ8L : J8L) (hJR : CurveWithFormFifthStatement)
    (hS0a : S0a) (hS0b : S0b) (hC0 : C0) : MapWithGenericValue := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C h0 T₀ Φ d η i hJ h T hT P y hP hy
  have hC0' := hC0 p K k Ω hp hU
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hC0'.1
  let m : ℕ := if p = 2 then 3 else 2
  have hm : m ∈ ({2, 3} : Finset ℕ) := by
    simp only [m]; split <;> simp
  have hpm : ¬ p ∣ m := by
    simp only [m]
    split
    · next h2 => subst h2; norm_num
    · next h2 => intro hd; exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd)
  obtain ⟨N, ψ, hψS, hψ0, hinj⟩ := hPs p K k Ω hp hU h T hT m hm hpm
  have hn : 2 ≤ m ^ 2 := by
    have : 2 ≤ m := by simp only [m]; split <;> norm_num
    nlinarith
  have hG := (hGv p K k Ω hp hU C h0 (k0 K k Ω)).2
  have hex : ∀ j j0, ψ j0 y ≠ 0 → ∃ g : C.F, g ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ C.vl P g = ψ j y / ψ j0 y := by
    intro j j0 hj0
    have hRg := (hS0b p K k Ω hp hU h T hT (k0 K k Ω) hL (m ^ 2) 0 (ψ j) hn (fun τ _ => smul_zero τ)
      (hψS j)).2.2.2 (ψ j0) (hψS j0)
    have ha : ψ j y / ψ j0 y ∈ k0 K k Ω ⊔ T.fl y := (hRg.1 y hj0).1
    have hk0 : k0 K k Ω ≤ C.ptF (k0 K k Ω) P := fun a ha => IntermediateField.subset_adjoin K _ (Or.inl ha)
    have ha' : ψ j y / ψ j0 y ∈ C.ptF (k0 K k Ω) P := sup_le hk0 hy ha
    obtain ⟨g, hg, -⟩ := ((hG P).2.1 hP _ ha').1
    exact ⟨g, hg.1, hg.2⟩
  choose! f hf1 hf2 using hex
  have hf : CoordinateFunctionData k C P ψ y f := fun j j0 hj => ⟨hf1 j j0 hj, hf2 j j0 hj⟩
  have hsv : ∀ V : C.CurvePlace₂, ∃ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧ ∃ (u : ValuationSubring C.F) (rd : u →+* C.F)
      (rp : C.CurvePlace₂ → C.CurvePlace₂), C.IsCurveReductionAlong (k0 K k Ω) s u rd rp ∧ rp P = V := by
    intro V
    obtain ⟨s, hs, hrp⟩ := (hXt p K k Ω hp hU C h0 (k0 K k Ω) P le_rfl hP).1 (TrivialSpecialization₂ Ω) V
      (fun c _ => trivialSpecialization_to_self Ω c)
    have hso : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hs c hc c (trivialSpecialization_to_self Ω c)
    obtain ⟨u, rd, rp, hR⟩ := hJR p K k Ω hp hU C h0 s hso
    exact ⟨s, hso, u, rd, rp, hR, hrp u rd rp hR⟩
  choose sv hsvO uv rdv rpv hRv hrpv using hsv
  have hbase := hasPlaceCoordinates_basePoint hGv hS0a hS0b hp hU h0 hP hT hL hn hψS hψ0 hf
  have hCh : ∀ V, HasPlaceCoordinates C ψ y f V (T.red (sv V) y) := by
    intro V
    have := hasPlaceCoordinates_reduction hGv hS0a hS0b hp hU h0 hP hT hL hn hψS hψ0 hf hJ8L hbase (hsvO V) (hRv V)
    rw [hrpv V] at this
    exact this
  let π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T := fun V => ZarhinThetaJacobians.cl T (T.red (sv V) y)
  have hUNI : ∀ V X X', HasPlaceCoordinates C ψ y f V X → HasPlaceCoordinates C ψ y f V X' →
      ZarhinThetaJacobians.cl T X = ZarhinThetaJacobians.cl T X' := by
    intro V X X' hX hX'
    apply QuotientAddGroup.eq.mpr
    have := sub_mem_lattice_of_hasPlaceCoordinates hGv hp hU h0 hP hf hinj hX hX'
    rw [neg_add_eq_sub]; exact this
  have hπ' : ∀ V X, HasPlaceCoordinates C ψ y f V X → π V = ZarhinThetaJacobians.cl T X := fun V X hX => hUNI V _ _ (hCh V) hX
  have hChcl : ∀ V y', π V = ZarhinThetaJacobians.cl T y' → HasPlaceCoordinates C ψ y f V y' := by
    intro V y' hy'
    have hl : -T.red (sv V) y + y' ∈ T.Λ := QuotientAddGroup.eq.mp hy'
    have := hasPlaceCoordinates_add_lattice hGv hS0a hS0b hp hU h0 hP hT hL hn hψS hψ0 hf (hCh V) hl
    rwa [add_neg_cancel_left] at this
  have hsig := fun {V : C.CurvePlace₂} {X : T.M} (hX : HasPlaceCoordinates C ψ y f V X) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c ∈ k0 K k Ω, σ c = c) =>
    hasPlaceCoordinates_galois hGv hS0a hS0b hp hU h0 hP hT hL hn hψS hψ0 hf hX σ hσ
  refine ⟨π, fun V y' hy' => ?_, hπ' P y hbase⟩
  have hc := hChcl V y' hy'
  refine ⟨?_, fun σ hσ => hπ' _ _ (hsig hc σ hσ), fun s u rd rp hs hR =>
    hπ' _ _ (hasPlaceCoordinates_reduction hGv hS0a hS0b hp hU h0 hP hT hL hn hψS hψ0 hf hJ8L hc hs hR)⟩
  by_cases hGV : C.IsGenericPointOver (k0 K k Ω) V
  ·
    have hmap : (k0 K k Ω).map (1 : Ω ≃ₐ[K] Ω).toAlgHom = k0 K k Ω := by
      ext a; simp [IntermediateField.mem_map]
    obtain ⟨σ, hσ1, hσP⟩ := (hXt p K k Ω hp hU C h0 (k0 K k Ω) P le_rfl hP).2 1 V hL.2 (by rw [hmap]; exact hGV)
    have hσ : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => by rw [hσ1 c hc]; rfl
    have hcσ := hsig hbase σ hσ
    rw [hσP] at hcσ
    have hl := sub_mem_lattice_of_hasPlaceCoordinates hGv hp hU h0 hP hf hinj hc hcσ
    have hl' : σ • y - y' ∈ T.Λ := hl
    have e : y' = σ • y - (σ • y - y') := by abel
    intro a ha
    rw [e] at ha
    have ha2 := hT.o5d _ _ ha
    rw [hT.o5c _ hl', sup_bot_eq, (hT.o4 σ).2.1] at ha2
    have ha3 : a ∈ (C.ptF (k0 K k Ω) P).map σ.toAlgHom := IntermediateField.map_mono _ hy ha2
    have := map_pointField_le_pointField_galoisPlace h0 σ hσ P ha3
    rwa [hσP] at this
  ·
    have hVpt : C.IsRationalPointOver (k0 K k Ω) V := by
      apply (hPv p K k Ω hp hU C h0 (k0 K k Ω) V).2
      intro g hg hgV
      have hgFL : g ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl hg)
      exact mem_of_isAlgClosed_of_isAlgebraic _ hL.1 _ ((hG V).2.2.1 hGV _ (placeValue_mem_ptF C (k0 K k Ω) V g hgFL hgV))
    intro a ha
    have hk0 : k0 K k Ω ≤ C.ptF (k0 K k Ω) V := fun b hb => IntermediateField.subset_adjoin K _ (Or.inl hb)
    apply hk0
    apply (hC0'.2.1 (k0 K k Ω) hL).2
    intro σ hσ
    have hgp : C.gp σ V = V := ((hAc p K k Ω hp hU C h0).2.2 σ).2.2 (k0 K k Ω) V hVpt hσ
    have hcσ := hsig hc σ hσ
    rw [hgp] at hcσ
    have hl := sub_mem_lattice_of_hasPlaceCoordinates hGv hp hU h0 hP hf hinj hc hcσ
    exact hT.o5f y' σ hl a ha

end PadicSections.G.Mv
