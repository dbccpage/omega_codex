import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MinimalVectorMajorants
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.EqualRankIntegrands
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.MeasurableEntireFamilies
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
section
open MeasureTheory Filter Topology Pointwise Set
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open SymplecticTransfer EisensteinContinuation.N WhittakerL2Bounds
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ σ' : Submodule ℂ (H → ℂ)}
theorem inner_rightTranslate_rightTranslate (hD : IsFundamentalDomain Γ D μ) (h : ClosedInv Γ 𝒩 μ D σ) (h' : ClosedInv Γ 𝒩 μ D σ') (g : H)
    (φ : σ) (ψ : σ') : ⟪closedInvariantToLp h' (rtL h' g ψ), closedInvariantToLp h (rtL h g φ)⟫_ℂ = ⟪closedInvariantToLp h' ψ, closedInvariantToLp h φ⟫_ℂ := by
  have key : ∀ (c : ℂ), ‖closedInvariantToLp h' (rtL h' g ψ) + c • closedInvariantToLp h (rtL h g φ)‖ = ‖closedInvariantToLp h' ψ + c • closedInvariantToLp h φ‖ := fun c => by
    have m1 := (h'.1 ψ.2).2.2.1
    have m2 := (h.1 φ.2).2.2.1
    have m3 := (h'.1 (rtL h' g ψ).2).2.2.1
    have m4 := (h.1 (rtL h g φ).2).2.2.1
    have e1 : closedInvariantToLp h' ψ + c • closedInvariantToLp h φ = (m1.add (m2.const_smul c)).toLp _ := by
      rw [MemLp.toLp_add m1 (m2.const_smul c), MemLp.toLp_const_smul c m2]; rfl
    have e2 : closedInvariantToLp h' (rtL h' g ψ) + c • closedInvariantToLp h (rtL h g φ) = (m3.add (m4.const_smul c)).toLp _ := by
      rw [MemLp.toLp_add m3 (m4.const_smul c), MemLp.toLp_const_smul c m4]; rfl
    rw [e1, e2, Lp.norm_toLp, Lp.norm_toLp]
    refine congrArg _ (eLpNorm_mul_right_restrict hD (f := ψ.1 + c • φ.1) (fun γ hγ x => ?_) g)
    simp [(h'.1 ψ.2).2.1 γ hγ x, (h.1 φ.2).2.1 γ hγ x]
  have k1 := key 1
  have k2 := key (-1)
  have k3 := key (-Complex.I)
  have k4 := key Complex.I
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at k1 k2 k3 k4
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp only [RCLike.I_to_complex, k1, k2, k3, k4]
theorem pair_iso (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
    (h : CuspRep Γ 𝒩 μ D σ) (h' : CuspRep Γ 𝒩 μ D σ') {φ ψ} (a : φ ∈ σ) (b : ψ ∈ σ')
    (hne : ∫ y in D, φ y * conj (ψ y) ∂μ ≠ 0) :
    ∃ I : HS h.1 →L[ℂ] HS h'.1, (∀ g x, I (π0 h.1 g x) = π0 h'.1 g (I x)) ∧ Function.Injective I := by
  let A := (LinearMap.range (closedInvariantToLp h.1)).topologicalClosure
  let B := (LinearMap.range (closedInvariantToLp h'.1)).topologicalClosure
  have : CompleteSpace B := inferInstanceAs (CompleteSpace (HS h'.1))
  let I : HS h.1 →L[ℂ] HS h'.1 := (B.orthogonalProjectionOnto).comp A.subtypeL
  have cross : ∀ g (x : HS h.1) (y : HS h'.1), ⟪(π0 h'.1 g y).1, (π0 h.1 g x).1⟫_ℂ = ⟪y.1, x.1⟫_ℂ := fun g x y => by
    refine (denseRange_jH h.1).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun p => ?_
    refine (denseRange_jH h'.1).induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun q => ?_
    rw [π0_j h.1 hD, π0_j h'.1 hD]
    exact inner_rightTranslate_rightTranslate hD h.1 h'.1 g p q
  have iB : ∀ (y : HS h'.1) (x : HS h.1), ⟪y, I x⟫_ℂ = ⟪y.1, x.1⟫_ℂ := fun y x =>
    B.inner_orthogonalProjectionOnto_eq_of_mem_left y x.1
  have self : ∀ g (y y' : HS h'.1), ⟪π0 h'.1 g y, π0 h'.1 g y'⟫_ℂ = ⟪y, y'⟫_ℂ := fun g y y' =>
    (⟨(π0 h'.1 g).toLinearMap, π0_norm h'.1 hD g⟩ : HS h'.1 →ₗᵢ[ℂ] HS h'.1).inner_map_map y y'
  have eqv : ∀ g x, I (π0 h.1 g x) = π0 h'.1 g (I x) := fun g x => by
    refine ext_inner_left ℂ fun y => ?_
    have e : y = π0 h'.1 g (π0 h'.1 g⁻¹ y) := by
      rw [← π0_mul h'.1 hD, mul_inv_cancel, π0_one h'.1 hD]
    rw [e, self, iB, iB, cross]
  have v : ⟪closedInvariantToLp h'.1 ⟨ψ, b⟩, closedInvariantToLp h.1 ⟨φ, a⟩⟫_ℂ = ∫ y in D, φ y * conj (ψ y) ∂μ := by
    refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
    filter_upwards [MemLp.coeFn_toLp (h.1.1 a).2.2.1, MemLp.coeFn_toLp (h'.1.1 b).2.2.1] with y h1 h2
    have e1 : ((closedInvariantToLp h.1 ⟨φ, a⟩ : Lp ℂ 2 (μ.restrict D)) : H → ℂ) y = φ y := h1
    have e2 : ((closedInvariantToLp h'.1 ⟨ψ, b⟩ : Lp ℂ 2 (μ.restrict D)) : H → ℂ) y = ψ y := h2
    rw [e1, e2]; simp
  refine ⟨I, eqv, ?_⟩
  have hz : LinearMap.ker I.toLinearMap = ⊥ := by
    refine (irr h.1 hD hΓ h.2.2 (LinearMap.ker I.toLinearMap) I.isClosed_ker fun g x hx => ?_).resolve_right fun e => hne ?_
    · rw [LinearMap.mem_ker] at hx ⊢
      exact (eqv g x).trans (by simp [show I x = 0 from hx])
    · have : I (jH h.1 ⟨φ, a⟩) = 0 := by
        have : jH h.1 ⟨φ, a⟩ ∈ LinearMap.ker I.toLinearMap := e ▸ Submodule.mem_top
        exact this
      have k := iB (jH h'.1 ⟨ψ, b⟩) (jH h.1 ⟨φ, a⟩)
      rw [this, inner_zero_right] at k
      exact v.symm.trans k.symm
  exact LinearMap.ker_eq_bot.1 hz
end abs
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory
namespace EqualRankIntegral
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem ad_cpow [NeZero n] (g : G K n) (w : ℂ) : ((ad g : ℝ) : ℂ) ^ w = Complex.exp (nd K (Fin n) * tG g * w) := by
  have p := archimedeanDimension_pos (K := K) (ι := Fin n)
  have e : Real.log (ad g) = nd K (Fin n) * tG g := by
    rw [tG, nd, ad, mul_div_cancel₀ _ (by simpa [nd] using p.ne')]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (ad_pos g).ne'), ← Complex.ofReal_log (ad_pos g).le, e]
  push_cast; rfl
theorem duB (hn : 0 < n) {π π' : Cusp K (Fin n)} (u : π.Unitary) (u' : π'.Unitary) {μ₁ : Measure (G1 K (Fin n))} [μ₁.IsHaarMeasure]
    {D₁} (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁) {φ φ'} (a : φ ∈ π.1) (b : φ' ∈ π'.1)
    (hne : ∫ g in D₁, φ g.1 * φ' g.1 ∂μ₁ ≠ 0) : ∃ t : ℝ, IsTwistedConjugate π π' t := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s, s0, hs⟩ := u
  obtain ⟨s', s0', hs'⟩ := u'
  have := WhittakerFunctionals.right_of_lattice μ₁ hD (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D₁ inferInstance hD).1
  obtain ⟨-, μ, D, hμ, hD0, h⟩ := π.2
  obtain ⟨-, μ', D', hμ', hD', h'⟩ := isCusp_bar π'.2
  replace h := LocalHarmonicAnalysis.StrongMultiplicityOne₂.cuspRep_change_fundamentalDomain hD hD0 h
  replace h' := LocalHarmonicAnalysis.StrongMultiplicityOne₂.cuspRep_change_fundamentalDomain hD hD' h'
  obtain ⟨I, i1, i2⟩ := pair_iso hD LocalHarmonicAnalysis.NumberFieldFlath.Γ1_fin h h' (φ := res1 φ) (ψ := res1 (star φ')) ⟨_, a, rfl⟩
    ⟨_, mem_conjSubmodule.2 (by simpa using b), rfl⟩ (by simpa [res1] using hne)
  have e : π.1.map res1 = (T.conjFunctionSubmodule π'.1).map res1 := LocalHarmonicAnalysis.StrongMultiplicityOne₂.meet (LocalHarmonicAnalysis.StrongMultiplicityOne₂.du LocalHarmonicAnalysis.StrongMultiplicityOne₂.uq _ _ n) hD h h' I i1 i2
  have p := archimedeanDimension_pos (K := K) (ι := Fin n)
  set t : ℝ := -(s + s').im / nd K (Fin n) with ht
  have k : ∀ g : G K n, ((ad g : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) = Complex.exp (-(s + s') * tG g) := fun g => by
    rw [ad_cpow]; congr 1
    have : (nd K (Fin n) : ℂ) * ((t : ℂ) * Complex.I) = -(s + s') := by
      have e1 : (nd K (Fin n) : ℂ) * (t : ℂ) = -((s + s').im : ℝ) := by
        rw [ht]; push_cast; field_simp
      rw [← mul_assoc, e1]
      apply Complex.ext <;> simp [s0, s0']
    linear_combination (tG g : ℂ) * this
  have cj : ∀ (x : ℂ), x.re = 0 → ∀ T : ℝ, conj (Complex.exp (x * T)) = Complex.exp (-x * T) := fun x hx T => by
    rw [← Complex.exp_conj]; congr 1
    apply Complex.ext <;> simp [hx]
  have sm : ∀ (T : ℝ), Complex.exp (s' * T) * Complex.exp (-(s + s') * T) = Complex.exp (-s * T) := fun T => by
    rw [← Complex.exp_add]; congr 1; ring
  refine ⟨t, fun f => ⟨fun hf => ?_, fun hF => ?_⟩⟩
  · have m : res1 (star f) ∈ π.1.map res1 := e ▸ ⟨_, mem_conjSubmodule.2 (by simpa using hf), rfl⟩
    obtain ⟨f₁, m₁, e₁⟩ := m
    have E : (fun g => conj (f g * ((ad g : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I))) = f₁ := by
      funext g
      have r : f₁ (pj g).1 = conj (f (pj g).1) := congrFun e₁ _
      rw [hs.eq m₁ g, r, k, hs'.eq hf g, mul_right_comm, sm, map_mul, cj _ (by simpa using s0), neg_neg]
    exact E ▸ m₁
  · have m : res1 (fun g => conj (f g * ((ad g : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I))) ∈ (T.conjFunctionSubmodule π'.1).map res1 := e ▸ ⟨_, hF, rfl⟩
    obtain ⟨f₂, m₂, e₂⟩ := m
    have m₃ : star f₂ ∈ π'.1 := mem_conjSubmodule.1 m₂
    have E : f = star f₂ := by
      funext g
      let F : G K n → ℂ := fun g => conj (f g * ((ad g : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I))
      have r : (star f₂) (pj g).1 = conj (F (pj g).1) := congrArg star (congrFun e₂ _)
      have c1 : F g = Complex.exp (s * tG g) * F (pj g).1 := hs.eq hF g
      have e3 : F (pj g).1 = Complex.exp (-s * tG g) * F g := by
        rw [c1, ← mul_assoc, ← Complex.exp_add]; simp
      have cg : conj (F g) = f g * Complex.exp (-(s + s') * tG g) := by simp only [F, Complex.conj_conj, k]
      have c3 : conj (Complex.exp (-s * tG g)) = Complex.exp (s * tG g) := by
        have := cj (-s) (by simpa using s0) (tG g); simpa using this
      rw [hs'.eq m₃ g, r, e3, map_mul, c3, cg]
      have : Complex.exp (s' * tG g) * Complex.exp (s * tG g) * Complex.exp (-(s + s') * tG g) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
      linear_combination (-f g) * this
    exact E ▸ m₃
end EqualRankIntegral
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem exists_tenB_of_finiteSchwartzBruhat {b : (Fin n → FiniteAdeles₄ K) → ℂ} (h : D.FiniteSchwartzBruhat b) : ∃ (L : ℕ) (M : ℝ), 0 < L ∧ IsBoundedLatticeSupported b L M := by
  obtain ⟨N, β, hN, -, hb⟩ := h.lev
  exact ⟨N, β, hN, ⟨h.1.continuous, fun y => (hb y).1, fun y e => (hb y).2 e⟩⟩
theorem exists_seminorm_polynomial_bound {a : ArchimedeanRowVector K (Fin n) → SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ}
    (h : ∀ k l, ∃ (C : ℝ) (N : ℕ), ∀ y, SchwartzMap.seminorm ℝ k l (a y) ≤ C * (1 + ‖y‖) ^ N) (m : ℕ) :
    ∃ (C : ℝ) (N : ℕ), ∀ y, D.SchwartzSeminormsBounded m (C * (1 + ‖y‖) ^ N) (a y) := by
  choose Cf Nf hf using h
  refine ⟨∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), |Cf i j|,
    ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), Nf i j, fun y i hi j hj => ?_⟩
  have hi' : i ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
  have hj' : j ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
  have p : (1 : ℝ) ≤ 1 + ‖y‖ := by simp
  have e1 : Nf i j ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), Nf i j :=
    (Finset.single_le_sum (f := fun j => Nf i j) (fun _ _ => Nat.zero_le _) hj').trans
      (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (m + 1), Nf i j) (fun _ _ => Nat.zero_le _) hi')
  have e2 : |Cf i j| ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), |Cf i j| :=
    (Finset.single_le_sum (f := fun j => |Cf i j|) (fun _ _ => abs_nonneg _) hj').trans
      (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (m + 1), |Cf i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hi')
  calc _ ≤ Cf i j * (1 + ‖y‖) ^ Nf i j := hf i j y
    _ ≤ |Cf i j| * (1 + ‖y‖) ^ Nf i j := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ _ := mul_le_mul e2 (pow_le_pow_right₀ p e1) (by positivity) ((abs_nonneg _).trans e2)
theorem ab_of {a : ArchimedeanRowVector K (Fin n) → SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ}
    (h : ∀ k l, ∃ (C : ℝ) (N : ℕ), ∀ y, SchwartzMap.seminorm ℝ k l (a y) ≤ C * (1 + ‖y‖) ^ N) (k : ℕ) :
    ∃ (α : ℝ) (N : ℕ), ∀ y x, ‖a y x‖ * (1 + ‖x‖) ^ (k : ℝ) ≤ α * (1 + ‖y‖) ^ (N : ℝ) := by
  obtain ⟨C, N, hC⟩ := exists_seminorm_polynomial_bound h k
  refine ⟨2 ^ k * C, N, fun y x => ?_⟩
  have q := (hC y).le x
  have p : 0 < (1 + ‖x‖) ^ (k : ℝ) := Real.rpow_pos_of_pos (rp x) _
  rw [show (1 + ‖y‖) ^ (N : ℝ) = (1 + ‖y‖) ^ N from Real.rpow_natCast _ _]
  calc _ ≤ 2 ^ k * (C * (1 + ‖y‖) ^ N) * (1 + ‖x‖) ^ (-(k : ℝ)) * (1 + ‖x‖) ^ (k : ℝ) := mul_le_mul_of_nonneg_right q p.le
    _ = _ := by rw [mul_assoc _ ((1 + ‖x‖) ^ (-(k : ℝ))), ← Real.rpow_add (rp x), neg_add_cancel, Real.rpow_zero, mul_one, mul_assoc]
theorem exp_inj {a b : ℂ} (h : ∀ τ : ℝ, Complex.exp (a * τ) = Complex.exp (b * τ)) : a = b := by
  have da : HasDerivAt (fun τ : ℝ => Complex.exp (a * τ)) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul a).cexp
  have db : HasDerivAt (fun τ : ℝ => Complex.exp (b * τ)) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul b).cexp
  rw [funext h] at da
  exact da.unique db
theorem central_exponent_add_of_isTwistedConjugate (hn : 0 < n) {π π' : Cusp K (Fin n)} {t : ℝ} (h : IsTwistedConjugate π π' t) {s s' : ℂ} (hs : Cen π.1 s) (hs' : Cen π'.1 s')
    (s0' : s'.re = 0) : s + s' = -(t * Complex.I * nd K (Fin n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨-, μ, D, -, -, hc⟩ := π'.2
  obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 hc.2.1
  obtain ⟨φ, hφ, rfl⟩ := hf
  obtain ⟨g₁, hg⟩ := Function.ne_iff.1 f0
  have hg' : φ g₁.1 ≠ 0 := hg
  have hψ := (h φ).1 hφ
  have tg : ∀ τ : ℝ, tG (scA (aI τ) * g₁.1 : G K n) = τ := fun τ => by rw [logNormDet_mul, tG_scA_aI, tG_eq_zero_of_mem_G1, add_zero]
  have key : ∀ τ : ℝ, Complex.exp (s * τ) = Complex.exp ((-s' - t * Complex.I * nd K (Fin n)) * τ) := fun τ => by
    have e := hs _ hψ τ g₁.1
    simp only [ad_cpow, hs' φ hφ τ g₁.1, tg, tG_eq_zero_of_mem_G1, map_mul] at e
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, map_one, mul_one] at e
    have c1 : conj (Complex.exp (s' * τ)) = Complex.exp (-s' * τ) := by
      rw [← Complex.exp_conj]; congr 1; apply Complex.ext <;> simp [s0']
    have c2 : conj (Complex.exp (nd K (Fin n) * τ * (t * Complex.I))) = Complex.exp (-(t * Complex.I * nd K (Fin n)) * τ) := by
      rw [← Complex.exp_conj]; congr 1; apply Complex.ext <;> simp <;> ring
    rw [c1, c2] at e
    have z : conj (φ g₁.1) ≠ 0 := by simpa using hg'
    have e' : Complex.exp (s * τ) * conj (φ g₁.1) = Complex.exp ((-s' - t * Complex.I * nd K (Fin n)) * τ) * conj (φ g₁.1) := by
      rw [show (-s' - t * Complex.I * nd K (Fin n)) * τ = -s' * τ + (-(t * Complex.I * nd K (Fin n))) * τ by ring, Complex.exp_add]
      linear_combination -e
    exact mul_right_cancel₀ z e'
  linear_combination exp_inj key
theorem ker_of {T : ℝ → ArchimedeanRowVector K (Fin n) → Op K n} {a : ArchimedeanRowVector K (Fin n) → SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ}
    (Tg : ∀ t y, GoodOp (T t y)) (Tc : ∀ t φ, IsSmoothBoundedCuspidal φ → Continuous fun p : ArchimedeanRowVector K (Fin n) × G K n => lift (T t p.1) φ p.2)
    (Tb : ∀ k M : ℕ, ∃ (k' N : ℕ) (C : ℝ), ∀ t y φ B, IsSmoothBoundedCuspidal φ → RightDerivativesBounded₂ k' B φ →
      RightDerivativesBounded₂ k (C * (1 + |t|) ^ N * (1 + ‖y‖) ^ (-(M : ℝ)) * B) (lift (T t y) φ))
    (ac : Continuous fun p : ArchimedeanRowVector K (Fin n) × ArchimedeanRowVector K (Fin n) => a p.1 p.2)
    (as : ∀ k l, ∃ (C : ℝ) (N : ℕ), ∀ y, SchwartzMap.seminorm ℝ k l (a y) ≤ C * (1 + ‖y‖) ^ N)
    {π : Cusp K (Fin n)} (u : π.Unitary) {φ : G K n → ℂ} (hφ : IsSmoothBoundedCuspidal φ) (m : φ ∈ π.1) {U : Subgroup (GF K n)} (hU : Fix U φ)
    {z : ℂ} (hz : Cen π.1 z) (z0 : z.re = 0) (t : ℝ) : Ker U (fun y => lift (T t y) φ) (fun y x => a y x) z where
  joint := Tc t φ hφ
  sc y := (Tg t y).sc φ hφ
  fix y := LocalIntegrandEulerProduct.fix_lift hU
  sem k M := by
    obtain ⟨k', N, C, h⟩ := Tb k M
    obtain ⟨B, hB⟩ := hφ.bd k'
    refine ⟨C * (1 + |t|) ^ N * B, fun y => ?_⟩
    have := h t y φ B hφ hB
    rwa [show C * (1 + |t|) ^ N * (1 + ‖y‖) ^ (-(M : ℝ)) * B = C * (1 + |t|) ^ N * B * (1 + ‖y‖) ^ (-(M : ℝ)) by ring] at this
  z0 := z0
  cen y τ g := hz _ ((Tg t y).mem π u φ m hφ) τ g
  ja := ac
  ab := ab_of as
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem le_adm (hn : 0 < n) {π π' : Cusp K (Fin n)} {W W' : ∀ v : Pl K, GLv (Fin n) v → ℂ} {Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ}
    (hl : ∀ v, (π.loc v).Good ∧ SymplecticTransfer.Admis (π.loc v).π ∧ Generic (π.loc v) (ψb true v))
    (hl' : ∀ v, (π'.loc v).Good ∧ SymplecticTransfer.Admis (π'.loc v).π ∧ Generic (π'.loc v) (ψb false v))
    (hW : Adm true π W) (hW' : Adm false π' W') (hΦ : AdmΦ Φ) : EulerProductLocalData psi W W' Φ := by
  have h1 : ∀ v, W v ∈ Wh (π.loc v) (psi v) := fun v => by simpa [ψb] using hW.1 v
  have h2 : ∀ v, W' v ∈ Wh (π'.loc v) (psi v)⁻¹ := fun v => by simpa [ψb] using hW'.1 v
  exact ⟨hn, fun v => (LocalIntegrandEulerProduct.GW_psi_of_generic_true (hl v).1 (hl v).2.2).cont (h1 v), fun v => (LocalIntegrandEulerProduct.GW_psi_inv_of_generic_false (hl' v).1 (hl' v).2.2).cont (h2 v),
    fun v => (hΦ.1 v).1.continuous, fun v u hu g => whittaker_unipotent_mul₅ (h1 v) hu g, fun v u hu g => whittaker_unipotent_mul₅ (h2 v) hu g, hW.2, hW'.2, hΦ.2⟩
theorem measurable_parametric_setIntegral {μ : Measure (G K n)} [SFinite μ] {DP : Set (G K n)} {F : ArchimedeanRowVector K (Fin n) → G K n → ℂ}
    (hc : Continuous fun p : ArchimedeanRowVector K (Fin n) × G K n => F p.1 p.2) : Measurable fun y => ∫ g in DP, F y g ∂μ :=
  (hc.stronglyMeasurable.integral_prod_right (ν := μ.restrict DP)).measurable
theorem fix_mono {U U' : Subgroup (GF K n)} {φ : G K n → ℂ} (h : Fix U' φ) (e : U ≤ U') : Fix U φ := fun u hu => h u (e hu)
theorem bd_lev {N k C} {Φ : AdelicRowVector K (Fin n) → ℂ} (h : Bd N k C Φ) (M : ℕ) : Bd (N * M) k C Φ := h.mono le_rfl le_rfl M
theorem tenB_mul_left {b : (Fin n → FiniteAdeles₄ K) → ℂ} {L M} (h : IsBoundedLatticeSupported b L M) (N : ℕ) : IsBoundedLatticeSupported b (N * L) M :=
  ⟨h.cont, h.bd, fun x e i => by rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (h.lev x e i)⟩
theorem Ker.continuous_parametric_rankinSelberg_integrand {U : Subgroup (GF K n)} {φy : ArchimedeanRowVector K (Fin n) → G K n → ℂ} {a : ArchimedeanRowVector K (Fin n) → ArchimedeanRowVector K (Fin n) → ℂ} {z : ℂ}
    (k : Ker U φy a z) {b : (Fin n → FiniteAdeles₄ K) → ℂ} {L : ℕ} {M : ℝ} (hb : IsBoundedLatticeSupported b L M) {φ₂ : G K n → ℂ} (s2 : Continuous φ₂) (s : ℂ) :
    Continuous fun p : ArchimedeanRowVector K (Fin n) × G K n => φy p.1 p.2 * φ₂ p.2 * (pureTensor₃ (a p.1) b (lr p.2) * ((ad p.2 : ℝ) : ℂ) ^ s) :=
  (k.joint.mul (s2.comp continuous_snd)).mul
    (((k.ja.comp (continuous_fst.prodMk ((inf_cont.comp C2.lr_cont).comp continuous_snd))).mul
      ((hb.cont.comp (fin_cont.comp C2.lr_cont)).comp continuous_snd)).mul ((ad_cpow_cont s).comp continuous_snd))
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (archimedeanAbsDet_one continuous_archimedeanAbsDet₂ norm_archimedeanCharacter archimedeanCharacter_true_mul_false)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem killDir (hn : 0 < n) {π π' : Cusp K (Fin n)} {Q : ℂ → ℂ} (hQ : IsPoleCancellingFactor π π' Q) {z₁ z₂ : ℂ} (hz₁ : Cen π.1 z₁) (hz₂ : Cen π'.1 z₂)
    (z1 : z₁.re = 0) (z2 : z₂.re = 0) (hu : π.Unitary) (hu' : π'.Unitary) {μ₁ : Measure (G1 K (Fin n))} [μ₁.IsHaarMeasure] {D₁}
    (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁) (x y : ℝ) :
    ∃ A₁ A₀ : ℂ → ℂ, Differentiable ℂ Q ∧ Differentiable ℂ A₁ ∧ Differentiable ℂ A₀ ∧
      (∃ P₀ : ℝ, ∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖ ≤ P₀ * (1 + |s.im|)) ∧
      ∀ φ₁ ∈ π.1, ∀ φ₂ ∈ π'.1, ∀ Φ : AdelicRowVector K (Fin n) → ℂ, Φ 0 = 0 → Kill D₁ μ₁ φ₁ φ₂ Φ (z₁ + z₂) Q A₁ A₀ := by
  have : NeZero n := ⟨hn.ne'⟩
  have p := archimedeanDimension_pos (K := K) (ι := Fin n)
  rcases hQ with ⟨nd0, rfl⟩ | ⟨t₀, hd, rfl⟩
  · refine ⟨0, 0, differentiable_const _, differentiable_const _, differentiable_const _, ⟨1, fun s _ _ => ?_⟩,
      fun φ₁ h₁ φ₂ h₂ Φ h0 s hs => ?_⟩
    · simp
    · by_cases e : ∫ g in D₁, φ₁ g.1 * φ₂ g.1 ∂μ₁ = 0
      · simp [e]
      · exact absurd (duB hn hu hu' hD h₁ h₂ e) fun ⟨t, ht⟩ => nd0 t ht
  · have ez := central_exponent_add_of_isTwistedConjugate hn hd hz₁ hz₂ z2
    refine ⟨fun _ => (1 / nd K (Fin n) : ℂ), 0, by fun_prop, differentiable_const _, differentiable_const _,
      ⟨|x| + |y| + 1 + |t₀| + |1 / nd K (Fin n)|, fun s a b => ?_⟩, fun φ₁ h₁ φ₂ h₂ Φ h0 s hs => ?_⟩
    · simp only [Pi.zero_apply, norm_zero, add_zero, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs]
      have q : ‖s - 1 - t₀ * Complex.I‖ ≤ |s.re - 1| + |s.im - t₀| := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_); simp
      have r1 : |s.re - 1| ≤ |x| + |y| + 1 := by
        rw [abs_le]; constructor <;> cases abs_le.1 (le_refl |x|) <;> cases abs_le.1 (le_refl |y|) <;>
          nlinarith [abs_nonneg x, abs_nonneg y, le_abs_self x, neg_abs_le x, le_abs_self y, neg_abs_le y]
      have r2 : |s.im - t₀| ≤ |s.im| + |t₀| := abs_sub _ _
      have h1 : 0 ≤ |s.im| := abs_nonneg _
      have h2 := abs_nonneg t₀
      have h3 := abs_nonneg (1 / nd K (Fin n))
      have h4 : 1 / |nd K (Fin n)| = |1 / nd K (Fin n)| := by rw [abs_div, abs_one]
      rw [h4]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ |x| + |y| + |t₀| + |1 / nd K (Fin n)|) h1]
    · simp only [PolarPart₂, h0, zero_div, sub_zero, mul_zero]
      have e1 : (nd K (Fin n) : ℂ) * (s - 1) + (z₁ + z₂) = nd K (Fin n) * (s - 1 - t₀ * Complex.I) := by rw [ez]; ring
      have e2 : s - 1 - t₀ * Complex.I ≠ 0 := fun c => by
        have := congrArg Complex.re c
        simp at this
        rcases hs with hs | hs <;> linarith
      have e3 : (nd K (Fin n) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
      rw [e1]; field_simp; simp
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (archimedeanAbsDet_one continuous_archimedeanAbsDet₂ norm_archimedeanCharacter archimedeanCharacter_true_mul_false cpow_cont archimedeanAbsDet_unipotent_mul)
theorem dirEq (hKE : KirillovKernelEqualRank) (hF : FacEx) (hD : Decay) (hC : Chain) (hE : Euler) : DirEq := by
  have hJE := D.je hD
  have hJL := D.jl hD
  intro K _ _ n π π' x y Q hn hu hu' hQ
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨hl, hs, w, wc, w1, wN, wF⟩ := hF K n π true hn hu
  obtain ⟨hl', hs', w', wc', w1', wN', wF'⟩ := hF K n π' false hn hu'
  let μ : Measure (G K n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  have : SigmaFinite μ := @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ gSig
  obtain ⟨DP, hDP⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 (n - 1)
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨ν, hν⟩ := (L1.sec K n).1
  obtain ⟨c, c0, hEc⟩ := LocalIntegrandEulerProduct.euler_ex hE hμ hDN hν
  obtain ⟨-, μ₁, D₁, hμ₁, hD₁, -⟩ := π.2
  obtain ⟨z₁, z1, hz₁⟩ := id hu
  obtain ⟨z₂, z2, hz₂⟩ := id hu'
  obtain ⟨A₁, A₀, hQd, hA1, hA0, ⟨P₀, hP₀⟩, hK⟩ := killDir hn hQ hz₁ hz₂ z1 z2 hu hu' hD₁ x y
  have Uo : IsOpen {h : ArchimedeanGL₃ K n | 1 / 2 < (w' h).re ∧ 1 / 2 < adI h ∧ adI h < 2} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp wc')).inter
      ((isOpen_lt continuous_const continuous_archimedeanAbsDet₂).inter (isOpen_lt continuous_archimedeanAbsDet₂ continuous_const))
  obtain ⟨Ω, hΩ, h1, hΩU⟩ := exists_compact_subset Uo (x := 1) ⟨by simp [w1']; norm_num, by simp [archimedeanAbsDet_one]; norm_num, by simp [archimedeanAbsDet_one]⟩
  obtain ⟨f, T, a, fc, f1, fN, fs, Tg, a0, ac, as, Tw, Tb⟩ := hKE K n true hn Ω (mem_interior_iff_mem_nhds.1 h1)
  have fN' : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖f (u * x)‖ = ‖f x‖ := fun u hu x => by rw [fN u hu, norm_mul, norm_archimedeanCharacter, one_mul]
  have wN'' : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖w' (u * x)‖ = ‖w' x‖ := fun u hu x => by rw [wN' u hu, norm_mul, norm_archimedeanCharacter, one_mul]
  have fw : ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) * w' (u * x) = f x * w' x := fun u hu x => by
    rw [fN u hu, wN' u hu]; linear_combination (f x * w' x) * archimedeanCharacter_true_mul_false u
  obtain ⟨δ, hδ⟩ := LocalIntegrandEulerProduct.dirLow L1.sec hν hΩ (fun h hh => ⟨(hΩU hh).2.1.le, (hΩU hh).2.2.le⟩) fc wc' f1 fN' wN'' fw fs
    (fun h hh => (hΩU hh).1.le) c0 x y 0 (by simp)
  refine ⟨δ, _, hδ, fun W W' Φ hW hW' hΦ => ?_⟩
  obtain ⟨φ, φm, hφ, eφ⟩ := wF π hu hs W hW
  obtain ⟨φ', φm', hφ', eφ'⟩ := wF' π' hu' hs' W' hW'
  have Dl := le_adm hn hl hl' hW hW' hΦ
  have finiteSchwartzBruhat_prod₂ : D.FiniteSchwartzBruhat (PhF Φ) := (D.isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  obtain ⟨Lb, Mb, Lb0, hb⟩ := exists_tenB_of_finiteSchwartzBruhat finiteSchwartzBruhat_prod₂
  obtain ⟨Lt, Lt0, hten⟩ := D.pureTensor_bound_of_seminorms finiteSchwartzBruhat_prod₂
  have hL : 0 < Lt * Lb := Nat.mul_pos Lt0 Lb0
  have hbL : IsBoundedLatticeSupported (PhF Φ) (Lt * Lb) Mb := tenB_mul_left hb Lt
  obtain ⟨U₁, Uo₁, Uf₁⟩ := hφ.lev
  obtain ⟨U₂, Uo₂, Uf₂⟩ := hφ'.lev
  have hU : IsOpen ((U₁ ⊓ U₂ : Subgroup (GF K n)) : Set (GF K n)) := by rw [Subgroup.coe_inf]; exact Uo₁.inter Uo₂
  have f1U : Fix (U₁ ⊓ U₂) φ := fix_mono Uf₁ inf_le_left
  have f2U : Fix (U₁ ⊓ U₂) φ' := fix_mono Uf₂ inf_le_right
  have kt : ∀ t, Ker (U₁ ⊓ U₂) (fun y => lift (T t y) φ) (fun y x => a y x) z₁ := fun t =>
    ker_of Tg (fun t φ h => (Tw t φ h).1) Tb ac as hu hφ φm f1U hz₁ z1 t
  have cen2 : ∀ (τ : ℝ) g, φ' (scA (aI τ) * g) = Complex.exp (z₂ * τ) * φ' g := hz₂ φ' φm'
  have bdt : ∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (a' : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) B, D.SchwartzSeminormsBounded m B a' →
      Bd (Lt * Lb) k (C * B) (pureTensor₃ a' (PhF Φ)) ∧ Bd (Lt * Lb) k (C * B) (FT (pureTensor₃ a' (PhF Φ))) := fun k => by
    obtain ⟨m, C, C0, h⟩ := hten k
    exact ⟨m, C, C0, fun a' B hB => ⟨bd_lev (h a' B hB).1 Lb, bd_lev (h a' B hB).2 Lb⟩⟩
  have dat : ∀ t y, Dat (U₁ ⊓ U₂) (Lt * Lb) (lift (T t y) φ) φ' (pureTensor₃ (a y) (PhF Φ)) (z₁ + z₂) := fun t y =>
    ⟨(kt t).sc y, (kt t).fix y, hφ', D.sb_of_schwartzBruhat_tensor (a y) finiteSchwartzBruhat_prod₂, fun k => by
      obtain ⟨m, C, C0, h⟩ := bdt k
      obtain ⟨B, hB⟩ := D.exists_schwartzSeminormsBounded m (a y)
      exact ⟨C * B, h _ _ hB⟩, by simp [z1, z2], fun τ g => by rw [(kt t).cen, cen2, add_mul, Complex.exp_add]; ring⟩
  have hc : ∀ x y, ∃ c k C, JEc μ DP μ₁ D₁ (U₁ ⊓ U₂) (Lt * Lb) x y c k C := fun x y =>
    exists_entireFamily_constants hJE μ DP μ₁ D₁ _ _ x y hn hμ hDP hμ₁ hD₁ hU hL
  have Hex := fun t y => H_ex hQd hA1 hA0 hc (dat t y) (hK _ ((Tg t y).mem π hu φ φm hφ) φ' φm' _ (by have e : inf (0 : AdelicRowVector K (Fin n)) = 0 := rfl; simp [pureTensor₃, e, a0]))
  choose H Hd H1 H2 Hb using Hex
  set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1 with hr
  have yi : Integrable (fun y : ArchimedeanRowVector K (Fin n) => (1 + ‖y‖) ^ (-(r : ℝ))) (μI K (Fin n)) := y_int r (by omega)
  have Pc : Continuous fun s => ‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖ :=
    (hQd.continuous.norm.add hA1.continuous.norm).add hA0.continuous.norm
  have Hbd : ∀ a b : ℝ, ∃ (K₀ : ℝ) (N : ℕ), 0 ≤ K₀ ∧ ∀ t y (s : ℂ), a ≤ s.re → s.re ≤ b →
      ‖H t y s‖ ≤ K₀ * (1 + |t|) ^ N * ((1 + ‖y‖) ^ (-(r : ℝ)) * (‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖)) := fun a b => by
    obtain ⟨c', k, C, hJ⟩ := hc a b
    obtain ⟨m, C₂, C₂0, h2⟩ := bdt k
    obtain ⟨C₃, N₃, h3⟩ := exists_seminorm_polynomial_bound as m
    obtain ⟨k', N, C₁, h1⟩ := Tb k (N₃ + r)
    obtain ⟨B₀, hB₀⟩ := hφ.bd k'
    obtain ⟨B', hB'⟩ := hφ'.bd 0
    refine ⟨|C * C₁ * B₀ * B' * (C₂ * C₃)|, N, abs_nonneg _, fun t y s ha hb => ?_⟩
    refine (Hb t y a b c' k C hJ _ B' _ (h1 t y φ B₀ hφ hB₀) hB' (h2 _ _ (h3 y)).1 (h2 _ _ (h3 y)).2 s ha hb).trans ?_
    have ey : (1 + ‖y‖) ^ (-((N₃ + r : ℕ) : ℝ)) * (1 + ‖y‖) ^ N₃ = (1 + ‖y‖) ^ (-(r : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (rp y)]; congr 1; push_cast; ring
    have P0 : 0 ≤ ‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖ := by positivity
    have e : C * (C₁ * (1 + |t|) ^ N * (1 + ‖y‖) ^ (-((N₃ + r : ℕ) : ℝ)) * B₀) * B' * (C₂ * (C₃ * (1 + ‖y‖) ^ N₃)) *
        (‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖) = (C * C₁ * B₀ * B' * (C₂ * C₃)) * (1 + |t|) ^ N * ((1 + ‖y‖) ^ (-(r : ℝ)) *
          (‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖)) := by rw [← ey]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      (mul_nonneg (Real.rpow_pos_of_pos (rp y) _).le P0)
  obtain ⟨K₀, Nb, K0, hKb⟩ := Hbd x y
  have I0 : 0 ≤ ∫ y, (1 + ‖y‖) ^ (-(r : ℝ)) ∂μI K (Fin n) := integral_nonneg fun y => (Real.rpow_pos_of_pos (rp y) _).le
  refine ⟨fun t s => ∫ y, H t y s ∂μI K (Fin n), 1, K₀ * (∫ y, (1 + ‖y‖) ^ (-(r : ℝ)) ∂μI K (Fin n)) * |P₀|, Nb + 1,
    fun t => ?_, fun s ha hb => ?_, fun s hs1 => ?_⟩
  · refine int_ent (Hd t) (fun s hs1 => ?_) fun a b => ?_
    · have e : (fun y => H t y s) = fun y => Q s * EqualRankIntegral₂ μ DP (lift (T t y) φ) φ' (pureTensor₃ (a y) (PhF Φ)) s := funext fun y => H1 t y s hs1
      rw [e]
      exact (measurable_parametric_setIntegral ((kt t).continuous_parametric_rankinSelberg_integrand hbL hφ'.cont s)).const_mul _
    · obtain ⟨K₁, N₁, K1, h⟩ := Hbd a b
      exact ⟨fun y => K₁ * (1 + |t|) ^ N₁ * (1 + ‖y‖) ^ (-(r : ℝ)), fun s => ‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖,
        yi.const_mul _, fun y => by positivity, Pc, fun y s a b => (h t y s a b).trans (le_of_eq (by ring))⟩
  · have int : Integrable (fun y => K₀ * (1 + |s.im|) ^ Nb * ((1 + ‖y‖) ^ (-(r : ℝ)) * (‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖)))
        (μI K (Fin n)) := (yi.mul_const _).const_mul _
    refine (norm_integral_le_of_norm_le int (.of_forall fun y => hKb s.im y s ha hb)).trans ?_
    rw [integral_const_mul, integral_mul_const]
    have q := hP₀ s ha hb
    have q' : ‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖ ≤ |P₀| * (1 + |s.im|) := q.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    calc K₀ * (1 + |s.im|) ^ Nb * ((∫ y, (1 + ‖y‖) ^ (-(r : ℝ)) ∂μI K (Fin n)) * (‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖)) ≤
          K₀ * (1 + |s.im|) ^ Nb * ((∫ y, (1 + ‖y‖) ^ (-(r : ℝ)) ∂μI K (Fin n)) * (|P₀| * (1 + |s.im|))) := by gcongr
      _ = _ := by ring
  · obtain ⟨k₀, C₀, hJLc⟩ := auxiliary_statement_holds₂ hJL (μ := μ) (DP := DP) (U := U₁ ⊓ U₂) (L := Lt * Lb) hn hμ hDP hU hL hs1
    have Uf := fun t => (kt t).kernel_unfolding_whittaker_integral hC hn hDP hDN hbL hJLc hφ' f2U z2 cen2 true s rfl
    have hI : ∀ t, ∫ y, H t y s ∂μI K (Fin n) = Q s * ∫ g in DN, PartialWhittakerCoefficient (χb K true) 1 (AK' (fun y => lift (T t y) φ) fun y x => a y x) g *
        PartialWhittakerCoefficient (χb K !true) 1 φ' g * ρE (PhF Φ) s g ∂μ := fun t => by
      rw [integral_congr_ae (.of_forall fun y => H1 t y s hs1), integral_const_mul, (Uf t).2.2]
    let F : ℝ → ArchimedeanGL₃ K n → ℂ := fun t x => f x * ((adI x : ℝ) : ℂ) ^ (-(t * Complex.I)) * w' x * 1 * ((adI x : ℝ) : ℂ) ^ s
    have key : ∀ t g, PartialWhittakerCoefficient (χb K true) 1 (AK' (fun y => lift (T t y) φ) fun y x => a y x) g * PartialWhittakerCoefficient (χb K !true) 1 φ' g *
        ρE (PhF Φ) s g = pW (F t) (LocalRankinSelbergIntegrand W W' Φ s) g := fun t g => by
      rw [← Dl.global_integrand_eq_pureTensor_equalRank (fun x => f x * ((adI x : ℝ) : ℂ) ^ (-(t * Complex.I))) w' (fun _ => 1) s g]
      have e1 : PartialWhittakerCoefficient (χb K true) 1 (AK' (fun y => lift (T t y) φ) fun y x => a y x) g =
          f g.1 * ((adI g.1 : ℝ) : ℂ) ^ (-(t * Complex.I)) * PartialWhittakerCoefficient (χb K true) 1 φ (1, g.2) := (Tw t φ hφ).2 g.1 g.2
      rw [e1, eφ, Bool.not_true, eφ']
      simp only [ρE, pW, w1, one_mul]
    have ee := fun t : ℝ => Dl.euler hEc s (f := F t)
      (fun _ => ⟨(((fc.mul (cpow_cont _)).mul wc').mul continuous_const).mul (cpow_cont _), fun u hu x => by
        simp only [F, archimedeanAbsDet_unipotent_mul hu]; linear_combination (((adI x : ℝ) : ℂ) ^ (-(t * Complex.I)) * ((adI x : ℝ) : ℂ) ^ s) * fw u hu x⟩)
      (by simpa only [← funext (key t)] using (Uf t).2.1) (fun z => by
        have := congrFun z 1
        simp [F, f1, w1', archimedeanAbsDet_one] at this)
    obtain ⟨a₀, ha₀, -⟩ := ee 0
    refine ⟨a₀, ha₀, fun t => ?_⟩
    obtain ⟨a', ha', e2⟩ := ee t
    obtain rfl := ha'.unique ha₀
    show ∫ y, H t y s ∂μI K (Fin n) = _
    rw [hI t, setIntegral_congr_fun₀ hDN.nullMeasurableSet fun g _ => key t g, e2]
    simp only [F, mul_one, sub_zero]
    ring
end RankinSelbergTheory.EqualRankIntegral
end
end
