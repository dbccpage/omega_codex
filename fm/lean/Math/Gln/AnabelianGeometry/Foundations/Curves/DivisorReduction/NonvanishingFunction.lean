import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ReducedQuotient
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.SubspaceReduction

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem deg_residualZeroDivisor (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {f : C.F} (hf : f ≠ 0)
    {D : C.Dv} (hD : B.IsDivOf Ω C.F f D) (x P : C.CurvePlace₂) :
    B.HDiv.deg (C.ResidualZeroDivisor D x P) = -1 - D P := by
  haveI := hΩ
  unfold Cv.ResidualZeroDivisor
  rw [PadicSections.G.RiemannRochInterpolation.deg_sub, PadicSections.G.RiemannRochInterpolation.deg_sub, deg_principal_divisor_eq_zero hF hf hD, divisor_deg_single_of_isFunField hF,
    Finsupp.smul_single, smul_eq_mul, mul_one, divisor_deg_single_of_isFunField hF]
  ring

theorem deg_smul_single_sub (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (M : ℕ) (P : C.CurvePlace₂)
    (Z : C.Dv) :
    B.HDiv.deg ((M : ℤ) • Finsupp.single P 1 - Z) = M - B.HDiv.deg Z := by
  haveI := hΩ
  rw [PadicSections.G.RiemannRochInterpolation.deg_sub, Finsupp.smul_single, smul_eq_mul, mul_one, divisor_deg_single_of_isFunField hF]

theorem reduction_divisor_of_nonvanishing_function (H : IsReductionSetting k p C s u rd rp) {P x : C.CurvePlace₂} (hxP : x ≠ P)
    (hyP : rp x ≠ P) {N0 M : ℕ} (hN0 : 2 * (C.g : ℤ) < N0) (hM : N0 + 2 * C.g + 1 ≤ M)
    {n0 : ℕ} (e0 : Fin n0 → C.F) (he0 : ∀ i, e0 i ∈ C.FunctionSubfieldOver (k0 K k Ω))
    (hsp0 : Submodule.span Ω (Set.range e0) = B.LSp ((N0 : ℤ) • Finsupp.single P 1))
    {nM : ℕ} (eM : Fin nM → C.F) (heM : ∀ i, eM i ∈ C.FunctionSubfieldOver (k0 K k Ω)) (heMi : LinearIndependent Ω eM)
    (hspM : Submodule.span Ω (Set.range eM) = B.LSp ((M : ℤ) • Finsupp.single P 1))
    {nN : ℕ} (eN : Fin nN → C.F) (heN : ∀ i, eN i ∈ C.FunctionSubfieldOver (k0 K k Ω)) (heNi : LinearIndependent Ω eN)
    (hspN : Submodule.span Ω (Set.range eN) = B.LSp (((N0 + M : ℕ) : ℤ) • Finsupp.single P 1))
    (τ : u) (hτ0 : rd τ ≠ 0) (hτL : (τ : C.F) ∈ B.LSp ((N0 : ℤ) • Finsupp.single P 1))
    {Dτ Dτ' : C.Dv} (hD : B.IsDivOf Ω C.F (τ : C.F) Dτ)
    (hD' : B.IsDivOf Ω C.F (rd τ) Dτ') (hA : ∀ V, V ≠ P → 0 ≤ Dτ V) (hx1 : 1 ≤ Dτ x)
    (hA' : ∀ V, V ≠ P → 0 ≤ Dτ' V) (hy1 : Dτ' (rp x) = 1) (hP0 : Dτ P < 0)
    (hPP : Dτ' P = Dτ P) :
    ∃ b : u, (b : C.F) ∈ B.LSp ((M : ℤ) • Finsupp.single P 1 - C.ResidualZeroDivisor Dτ x P) ∧
      rd b ∈ (rp x).1 ∧ C.vl (rp x) (rd b) ≠ 0 := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  haveI := hΩ
  have hg := H.2.2.1.2.1
  have hτF0 : (τ : C.F) ≠ 0 := fun h => hτ0 (by rw [show τ = 0 from Subtype.ext h, map_zero])
  have hrτ0 : rd τ ≠ 0 := hτ0
  have hPN : -(N0 : ℤ) ≤ Dτ P := by
    have := (mem_riemannRochSpace_iff_neg_le_div hF hD _).1 hτL P
    simpa using this
  have hdU : B.HDiv.deg ((M : ℤ) • Finsupp.single P 1 - C.ResidualZeroDivisor Dτ x P) = M + 1 + Dτ P := by
    rw [deg_smul_single_sub hF hΩ, deg_residualZeroDivisor hF hΩ hτF0 hD]; ring
  have hdU' : B.HDiv.deg ((M : ℤ) • Finsupp.single P 1 - C.ResidualZeroDivisor Dτ' (rp x) P) =
      M + 1 + Dτ P := by
    rw [deg_smul_single_sub hF hΩ, deg_residualZeroDivisor hF hΩ hrτ0 hD', hPP]; ring
  set X : C.Dv := (M : ℤ) • Finsupp.single P 1 - C.ResidualZeroDivisor Dτ x P with hXdef
  set X' : C.Dv := (M : ℤ) • Finsupp.single P 1 - C.ResidualZeroDivisor Dτ' (rp x) P with hX'def
  haveI : FiniteDimensional Ω (B.LSp X) := (hg.1 _).1
  haveI : FiniteDimensional Ω (B.LSp X') := (hg.1 _).1
  have hr1 : (Module.finrank Ω (B.LSp X) : ℤ) = M + 1 + Dτ P + 1 - C.g := by
    rw [finrank_riemannRochSpace_of_deg_gt hF hg (D := X) (by rw [hdU]; omega), hdU]
  have hr2 : (Module.finrank Ω (B.LSp X') : ℤ) = M + 1 + Dτ P + 1 - C.g := by
    rw [finrank_riemannRochSpace_of_deg_gt hF hg (D := X') (by rw [hdU']; omega), hdU']
  obtain ⟨n, b', hsp', hli', hlr'⟩ :=
    gaussReductionReducedBases_holds p K k Ω H.1 H.2.1 C H.2.2.1 s H.2.2.2.1 u rd H.2.2.2.2.1 (B.LSp X) inferInstance
  have hbU : ∀ i, ((b' i : u) : C.F) ∈ B.LSp X := fun i => hsp' ▸ Submodule.subset_span ⟨i, rfl⟩
  have hrb0 : ∀ i, rd (b' i) ≠ 0 := fun i => hlr'.ne_zero i
  have hmem : ∀ i, rd (b' i) ∈ B.LSp X' := fun i =>
    gaussRing_red H hxP hyP hN0 e0 he0 hsp0 eM heM heMi hspM eN heN heNi hspN τ hτ0 hD hD'
      hA hx1 hA' hy1 hP0 (b' i) (hbU i) (hrb0 i)
  have hfU : Module.finrank Ω (B.LSp X) = n := by
    rw [← hsp', finrank_span_eq_card hli', Fintype.card_fin]
  have hle : Submodule.span Ω (Set.range fun i => rd (b' i)) ≤ B.LSp X' := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hmem i
  have hfs : Module.finrank Ω (Submodule.span Ω (Set.range fun i => rd (b' i))) = n := by
    rw [finrank_span_eq_card hlr', Fintype.card_fin]
  have heq : Submodule.span Ω (Set.range fun i => rd (b' i)) = B.LSp X' :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hdeg2 : 2 * (C.g : ℤ) - 1 < B.HDiv.deg X' := by
    rw [hdU']; omega
  obtain ⟨f0, hf0, hf0n⟩ := exists_mem_riemannRochSpace_notMem_sub_single hF hg (rp x) hdeg2
  have hex : ∃ i, rd (b' i) ∉ B.LSp (X' - Finsupp.single (rp x) 1) := by
    by_contra hall
    push_neg at hall
    apply hf0n
    rw [← heq] at hf0
    refine Submodule.span_le.2 ?_ hf0
    rintro _ ⟨i, rfl⟩
    exact hall i
  obtain ⟨i, hi⟩ := hex
  have hZy : X' (rp x) = 0 := by
    rw [hX'def, Finsupp.sub_apply, C.residual_zero_divisor_apply Dτ' hyP (rp x)]
    simp [Finsupp.single_apply, Ne.symm hyP, hyP, hy1]
  have hry : rd (b' i) ∈ (rp x).1 := C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ hZy (hmem i)
  refine ⟨b' i, hbU i, hry, fun h0 => hi (C.mem_riemannRochSpace_sub_single_of_value_eq_zero hF hΩ hZy (hmem i) hry h0)⟩

end

end PadicSections.G.ThetaVarieties
