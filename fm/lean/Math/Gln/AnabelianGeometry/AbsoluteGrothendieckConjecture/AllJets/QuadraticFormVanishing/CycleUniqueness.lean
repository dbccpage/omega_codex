import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.FamilyExistence

namespace AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas cj)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem kl_polar {A : Type} [CommRing A] [Algebra ℂ_[p] A] (E : Submodule ℂ_[p] A) (a : ℕ) :
    ∀ L : A →ₗ[ℂ_[p]] ℂ_[p], (∀ ψ ∈ E, L (ψ ^ a) = 0) → ∀ l : List A, l.length = a → (∀ φ ∈ l, φ ∈ E) → L l.prod = 0 := by
  induction a with
  | zero =>
    intro L h l hl _
    rw [List.length_eq_zero_iff.1 hl]
    simpa using h 0 E.zero_mem
  | succ a ih =>
    intro L h l hl hE
    obtain ⟨φ, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hφ := hE φ (by simp)
    refine ih (L ∘ₗ LinearMap.mulLeft ℂ_[p] φ) (fun ψ hψ => ?_) l (by simpa using hl)
      fun x hx => hE x (List.mem_cons_of_mem _ hx)
    let P : Polynomial ℂ_[p] := ∑ i ∈ Finset.range (a + 2),
      Polynomial.monomial i (L (φ ^ i * ψ ^ (a + 1 - i) * ((a + 1).choose i : A)))
    have hP : P = 0 := Polynomial.funext fun t => by
      have := h (t • φ + ψ) (E.add_mem (E.smul_mem t hφ) hψ)
      rw [add_pow, map_sum] at this
      rw [Polynomial.eval_zero, ← this, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, smul_pow, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
    have h1 := congrArg (Polynomial.coeff · 1) hP
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range,
      Polynomial.coeff_zero, Nat.choose_one_right, pow_one, Nat.add_sub_cancel] at h1
    rw [if_pos (by omega), mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero a))

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V : Subgroup F}
variable {g : ℕ} {α β : Fin g → V}

omit [IsTopologicalGroup F] in
theorem kl_mon {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) {a : ℕ}
    (h : ∀ ψ : F → ℂ_[p], (fun v : V => ψ v) ∈ WeightHomSpan p ρ V 0 → κ (ψ ^ a) = 0) (m : F → ℂ_[p])
    (hm : (fun v : V => m v) ∈ Mon p ρ V (a, 0)) : κ m = 0 := by
  obtain ⟨l0, l1, e0, e1, m0, -, e⟩ := hm
  rw [List.length_eq_zero_iff.1 e1, List.prod_nil, mul_one] at e
  rw [kl_sup hκ (m' := extendByZeroLinear₂ p V l0.prod) fun v hv => by rw [← e]; exact (extendByZeroLinear_apply (fun v : V => m v) ⟨v, hv⟩).symm]
  refine kl_polar (WeightHomSpan p ρ V 0) a (κ ∘ₗ extendByZeroLinear₂ p V) (fun ψ hψ => ?_) l0 e0 fun φ hφ => Submodule.subset_span (m0 φ hφ)
  rw [← h (extendByZeroLinear₂ p V ψ) (by simpa only [extendByZeroLinear_apply] using hψ)]
  exact kl_sup hκ fun v hv => by
    rw [Pi.pow_apply, extendByZeroLinear_apply ψ ⟨v, hv⟩]
    exact extendByZeroLinear_apply (ψ ^ a) ⟨v, hv⟩

theorem exists_family_norm_commutator_eq (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) (hg : 2 ≤ g) {ψ : F → ℂ_[p]}
    (hψ : (fun v : V => ψ v) ∈ WeightHomSpan p ρ V 0) (t : Fin g × Bool) : ∃ Φ : ℕ → F → ℂ_[p], kl_Fam ρ V ψ Φ ∧
      (∃ u ∈ V, ∃ v ∈ V, ∀ n : ℕ, ‖Φ 2 (cm (u ^ n) (v ^ n))‖ = ‖(2 : ℂ_[p])‖ * ‖(n : ℂ_[p])‖ ^ 2 * ‖ψ (gn α β t)‖ ^ 2) ∧
      ((∀ v ∈ V, ‖ψ v‖ ≤ 1) → ∀ n y, ‖Φ n y‖ ≤ 1) := by
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  obtain ⟨i, hi⟩ := exists_ne t.1
  obtain ⟨Φ, h, h1, h2, h3⟩ := kl_ex hV hG hψ (i, false) (t.1, !t.2) hi
  simp only [Bool.not_not, Prod.mk.eta] at h1 h2
  refine ⟨Φ, h, ⟨_, surface_generator_mem (α := α) (β := β) t, _, surface_generator_mem (α := α) (β := β) (i, false), fun n => ?_⟩, h3⟩
  have a1 : Φ 1 (gn α β t ^ n) = n * Φ 1 (gn α β t) := InnerNilpotentPart.TransferCorestriction.map_pow_of_mem_hm (kl_hm1 h) ⟨_, surface_generator_mem t⟩ n
  have a2 : Φ 1 (gn α β (i, false) ^ n) = n * Φ 1 (gn α β (i, false)) := 
    InnerNilpotentPart.TransferCorestriction.map_pow_of_mem_hm (kl_hm1 h) ⟨gn α β (i, false), surface_generator_mem _⟩ n
  have a3 : ψ (gn α β t ^ n) = n * ψ (gn α β t) := InnerNilpotentPart.TransferCorestriction.map_pow_of_mem_hm (mem_hom_of_mem_weightSpace hψ) ⟨_, surface_generator_mem t⟩ n
  rw [kl_cm h (V.pow_mem (surface_generator_mem _) n) (V.pow_mem (surface_generator_mem _) n), a1, a2, a3, h1]
  simp only [mul_zero, sub_zero, norm_mul, h2]
  ring

theorem kl_nz [CompactSpace F] (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) (hg : 2 ≤ g) {ψ : F → ℂ_[p]}
    (hψ : (fun v : V => ψ v) ∈ WeightHomSpan p ρ V 0) (h0 : (fun v : V => ψ v) ≠ 0) : ∃ Φ : ℕ → F → ℂ_[p], kl_Fam ρ V ψ Φ ∧
      ∀ V' : Subgroup F, IsOpenNormalOverN V' → ∃ z ∈ AbelianisationKernel p V', Φ 2 z ≠ 0 := by
  obtain ⟨t, ht⟩ : ∃ t, ψ (gn α β t) ≠ 0 := by
    by_contra hn
    push Not at hn
    refine h0 (funext fun v => norm_le_zero_iff.1 (hG.surface₃.bd _ (mem_hom_of_mem_weightSpace hψ) 0 le_rfl (fun i => ?_) v))
    exact ⟨norm_le_zero_iff.2 (hn (i, false)), norm_le_zero_iff.2 (hn (i, true))⟩
  obtain ⟨Φ, h, ⟨u, -, v, -, e⟩, -⟩ := exists_family_norm_commutator_eq hV hG hg hψ t
  refine ⟨Φ, h, fun V' hV' => ?_⟩
  have := hV'.1
  have : Finite (F ⧸ V') := V'.quotient_finite_of_isOpen hV'.2.1
  refine ⟨_, commutator_mem_abelianisationKernel p (V'.pow_index_mem u) (V'.pow_index_mem v), norm_ne_zero_iff.1 ?_⟩
  have hn : (V'.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 V'.index_ne_zero_of_finite
  rw [e]
  exact mul_ne_zero (mul_ne_zero (by simp) (pow_ne_zero _ (norm_ne_zero_iff.2 hn))) (pow_ne_zero _ (norm_ne_zero_iff.2 ht))

variable (p) in
theorem formUniqueness_of_generatorsExist (hGEN : GenericOrGeneratorStatement p) : AuxiliaryLinearStatement p := by
  intro B c V V' hV hV' hle a κ hκ h
  obtain ⟨⟨g, α, β, hG, hg⟩, -⟩ := hGEN B c V hV.1
  have hg2 : 2 ≤ g := by have := hV.2; omega
  have key : ∀ ψ : c.F → ℂ_[p], (fun v : V => ψ v) ∈ WeightHomSpan p c.ρ V 0 → (fun v : V => ψ v) ≠ 0 → κ (ψ ^ a) = 0 := by
    intro ψ hψ h0
    obtain ⟨Φ, hΦ, hz⟩ := kl_nz hV.1 hG hg2 hψ h0
    obtain ⟨z, hz, hne⟩ := hz V' hV'
    have e := h _ (hΦ.sk (a + 2)) z hz
    rw [contraction_family_eq_choose_mul hΦ hκ (a := a) (fun i hi => by simpa using hi) _ (hle hz.1), Nat.add_sub_cancel_left] at e
    exact (mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hne)).resolve_left
      (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')
  refine kl_mon hκ.1 fun ψ hψ => ?_
  by_cases h0 : (fun v : V => ψ v) = 0
  · rcases a with _ | a
    · have hr := (hG.surface₃.iso 0 (Or.inl rfl)).2
      obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := WeightHomSpan p c.ρ V 0) fun hb => by
        rw [hb, finrank_bot] at hr
        omega
      exact key (extendByZeroLinear₂ p V x) (by simpa only [extendByZeroLinear_apply] using hx) (by simpa only [extendByZeroLinear_apply] using hne)
    · exact hκ.1 _ fun v hv => by simp [show ψ v = 0 from congrFun h0 ⟨v, hv⟩]
  · exact key ψ hψ h0
end
end AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
