import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.FrobeniusMatching.LevelKernel
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigA
theorem one {G B F : Type} [Group G] [CommRing B] [MulSemiringAction G B] [CommRing F] [IsDomain F] (χ χ' : B →+* F)
    (h : ∀ x, (∀ g : G, g • x = x) → χ x = χ' x) (u : B) (hu : (MulAction.orbit G u).Finite) : ∃ g : G, χ (g • u) = χ' u := by
  set P : B[X] := ∏ o ∈ hu.toFinset, (X - C o) with hP
  have h1 : ∀ g : G, g • P = P := fun g => by
    rw [hP, Finset.smul_prod']
    refine Finset.prod_bijective (g • ·) (MulAction.bijective g) (fun o => ?_) (fun o _ => by simp [smul_sub, smul_C])
    simp only [Set.Finite.mem_toFinset]
    exact ⟨fun h => MulAction.mem_orbit_of_mem_orbit g h, fun h => by simpa using MulAction.mem_orbit_of_mem_orbit g⁻¹ h⟩
  have h2 : P.map χ = P.map χ' := by
    ext n; simp only [coeff_map]; exact h _ fun g => by rw [← coeff_smul, h1]
  have h3 : (P.map χ).eval (χ' u) = 0 := by
    rw [h2, hP, Polynomial.map_prod, eval_prod]
    exact Finset.prod_eq_zero (i := u) (by simp) (by simp)
  rw [hP, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at h3
  obtain ⟨o, ho, e⟩ := h3
  obtain ⟨g, rfl⟩ := hu.mem_toFinset.1 ho
  exact ⟨g, Eq.symm (by simpa [sub_eq_zero] using e)⟩
theorem many {G B F : Type} [Group G] [CommRing B] [MulSemiringAction G B] [CommRing F] [IsDomain F] (χ χ' : B →+* F)
    (h : ∀ x, (∀ g : G, g • x = x) → χ x = χ' x) (hu : ∀ u : B, (MulAction.orbit G u).Finite) (s : Finset B) : ∃ g : G, ∀ x ∈ s, χ (g • x) = χ' x := by
  let x : Fin s.card → B := fun j => s.equivFin.symm j
  let f : (Fin s.card → B) → B[X] := fun y => ∑ j : Fin s.card, monomial j (y j)
  have hf : ∀ y (j : Fin s.card), (f y).coeff j = y j := fun y j => by simp [f, coeff_monomial, Fin.val_inj]
  obtain ⟨g, hg⟩ := one (G := G) (mapRingHom χ) (mapRingHom χ') (fun P hP => by
    ext n; simp only [coe_mapRingHom, coeff_map]; exact h _ fun g => by rw [← coeff_smul, hP]) (f x)
    (((Set.Finite.pi' fun j => hu (x j)).image f).subset (by
      rintro _ ⟨g, rfl⟩
      exact ⟨fun j => g • x j, fun j => ⟨g, rfl⟩, by simp [f, Finset.smul_sum, smul_monomial]⟩))
  refine ⟨g, fun y hy => ?_⟩
  have := congrArg (coeff · (s.equivFin ⟨y, hy⟩)) hg
  simpa [hf, x] using this
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
theorem nrm : Normal K Ω := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
theorem mem_range_algebraMap_of_isSeparable_of_fixed (x : Ω) (hx : IsSeparable K x) (h : ∀ g : Ω ≃ₐ[K] Ω, g x = x) : ∃ k, algebraMap K Ω k = x := by
  by_contra hn
  have := nrm (K := K) (Ω := Ω)
  obtain ⟨y, h1, h2⟩ := (notMem_iff_exists_ne_and_isConjRoot hx (IsAlgClosed.splits _)).1 (fun hb => hn (Algebra.mem_bot.1 hb))
  obtain ⟨σ, rfl⟩ := isConjRoot_iff_exists_algEquiv.1 h2.symm
  exact h1 (h σ).symm
omit [IsAlgClosed Ω] in
theorem exists_isSeparable_pow_char_pow (p : ℕ) [Fact p.Prime] [CharP Ω p] (x : Ω) : ∃ n, IsSeparable K (x ^ p ^ n) := by
  obtain ⟨n, y, h⟩ := IsPurelyInseparable.pow_mem (separableClosure K Ω) p x
  exact ⟨n, h ▸ mem_separableClosure_iff.1 y.2⟩
theorem exists_algEquiv_conj_integralClosure_hom {R F : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K] [Algebra R Ω] [IsScalarTower R K Ω]
    [Field F] (p : ℕ) [Fact p.Prime] [CharP Ω p] [CharP F p] (χ χ' : integralClosure R Ω →+* F) (h : ∀ r, χ (algebraMap R _ r) = χ' (algebraMap R _ r)) :
    ∃ g : Ω ≃ₐ[K] Ω, ∀ x y : integralClosure R Ω, g x = y → χ y = χ' x := by
  have : CompactSpace (Ω ≃ₐ[K] Ω) := FrobeniusMatchingMonomialMatrix.levelQuotientKernelLe_cpt
  have : SMulCommClass (Ω ≃ₐ[K] Ω) R Ω := ⟨fun g r x => map_smul (g.restrictScalars R) r x⟩
  have h1 := many (G := Ω ≃ₐ[K] Ω) χ χ' (fun x hx => by
    obtain ⟨n, hn⟩ := exists_isSeparable_pow_char_pow (K := K) p x.1
    obtain ⟨k, hk⟩ := mem_range_algebraMap_of_isSeparable_of_fixed _ hn fun g => by rw [map_pow]; congr 1; exact congrArg Subtype.val (hx g)
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := R) (x := k)
      ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K Ω).injective).1 (hk ▸ x.2.pow _))
    have : algebraMap R _ r = x ^ p ^ n := Subtype.ext ((IsScalarTower.algebraMap_apply R K Ω r).trans hk)
    apply iterateFrobenius_inj F p n
    simp only [iterateFrobenius_def, ← map_pow, ← this, h]) (fun u => ((rootSet_finite (minpoly K u.1) Ω).preimage Subtype.val_injective.injOn).subset (by
      rintro _ ⟨g, rfl⟩
      exact (isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral _)).1 (isConjRoot_of_algEquiv u.1 g)))
  have hc : ∀ x : integralClosure R Ω, IsClosed {g : Ω ≃ₐ[K] Ω | χ (g • x) = χ' x} := fun x => by
    have : IsLocallyConstant fun g : Ω ≃ₐ[K] Ω => g • x := by
      rw [IsLocallyConstant.iff_exists_open]
      refine fun g => ⟨(g⁻¹ * ·) ⁻¹' MulAction.stabilizer (Ω ≃ₐ[K] Ω) x.1, (stabilizer_isOpen_of_isIntegral x.1).preimage (by fun_prop), by simp, fun y hy => Subtype.ext ?_⟩
      have : (g⁻¹ * y) • x.1 = x.1 := hy
      rw [mul_smul, inv_smul_eq_iff] at this
      exact this
    exact (this.comp χ).isClosed_fiber _
  obtain ⟨g, -, hg⟩ := isCompact_univ.inter_iInter_nonempty _ hc fun s => by
    obtain ⟨g, hg⟩ := h1 s
    exact ⟨g, trivial, by simpa using hg⟩
  exact ⟨g, fun x y e => by rw [← Set.mem_iInter.1 hg x]; congr 1; exact Subtype.ext e.symm⟩
omit [Algebra K Ω] [Algebra.IsAlgebraic K Ω] in
theorem conj {R F : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra R Ω] [FaithfulSMul R Ω] [Algebra.IsAlgebraic R Ω]
    [Field F] (p : ℕ) [Fact p.Prime] [CharP Ω p] [CharP F p] (i : R ≃+* R) (χ χ' : integralClosure R Ω →+* F) (h : ∀ r, χ (algebraMap R _ (i r)) = χ' (algebraMap R _ r)) :
    ∃ g : Ω ≃+* Ω, (∀ r, g (algebraMap R _ r) = algebraMap R _ (i r)) ∧ ∀ x y : integralClosure R Ω, g x = y → χ y = χ' x := by
  have : IsAlgClosure R Ω := ⟨inferInstance, inferInstance⟩
  let g0 := IsAlgClosure.equivOfEquiv Ω Ω i
  have h0 : ∀ r, g0 (algebraMap R _ r) = algebraMap R _ (i r) := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω i
  let t : integralClosure R Ω →+* integralClosure R Ω := (g0.toRingHom.comp (integralClosure R Ω).val.toRingHom).codRestrict _ fun x =>
    IsIntegral.map_of_comp_eq (i : R →+* R) g0.toRingHom (RingHom.ext fun a => (h0 a).symm) x.2
  let := FractionRing.liftAlgebra R Ω
  have := FractionRing.isScalarTower_liftAlgebra R Ω
  have : Algebra.IsAlgebraic (FractionRing R) Ω := .extendScalars (IsFractionRing.injective R _)
  obtain ⟨g, hg⟩ := exists_algEquiv_conj_integralClosure_hom (K := FractionRing R) p (χ.comp t) χ' fun r => by rw [← h]; exact congrArg χ (Subtype.ext (h0 r))
  refine ⟨g.toRingEquiv.trans g0, fun r => ?_, fun x y e => ?_⟩
  · rw [← h0]; exact congrArg g0 ((g.restrictScalars R).commutes r)
  · rw [← hg x ⟨g x, x.2.map (g.restrictScalars R).toAlgHom⟩ rfl]; exact congrArg χ (Subtype.ext e.symm)
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigA
