import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.AbelianWeights
open Module Matrix Filter Topology ProPGrothendieck
open ProPGrothendieck.SurfaceGroupOuterActions (mu)

section linear
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem exists_eq_trace_mul (φ : End k V →ₗ[k] k) : ∃ B : End k V, ∀ A, φ A = (B * A).trace k V := by
  let b := finBasis k V
  refine ⟨toLin b b (of fun i j => φ (toLin b b (single j i 1))),
    (toLin b b).surjective.forall.2 fun M => ?_⟩
  rw [End.mul_eq_comp, ← toLin_mul, trace_toLin_eq]
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add M N hM hN => simp only [map_add, mul_add, trace_add, hM, hN]
  | h_std_basis i j c =>
    rw [trace_mul_single, of_apply, op_smul_eq_smul, ← map_smul, ← map_smul, smul_single,
      smul_eq_mul, mul_one]

theorem exists_coefficient_of_similitude {ω : V →ₗ[k] V →ₗ[k] k} (hω : Function.Injective ω)
    (B : End k V) : ∃ B' : End k V, ∀ (u : k) (A A' : End k V), (∀ l, A (A' l) = l) →
      (∀ l m, u * ω (A l) (A m) = ω l m) → u * (B * A).trace k V = (B' * A').trace k V := by
  let e := ω.linearEquivOfInjective hω Subspace.dual_finrank_eq.symm
  obtain ⟨B', hB'⟩ := exists_eq_trace_mul
    (LinearMap.trace k V ∘ₗ LinearMap.mulLeft k B ∘ₗ e.symm.conj.toLinearMap ∘ₗ Dual.transpose)
  refine ⟨B', fun u A A' inverse h => ?_⟩
  have adjoint : u • A = e.symm.conj (Dual.transpose A') := LinearMap.ext fun l =>
    e.eq_symm_apply.2 <| LinearMap.ext fun m => by
      change ω (u • A l) m = ω l (A' m)
      rw [← h l, inverse, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← hB', ← smul_eq_mul u, ← map_smul, ← mul_smul_comm, adjoint]
  rfl

end linear

variable {p : ℕ} [Fact p.Prime]

theorem exists_symplectic_sum {V I : Type} [AddCommGroup V] [Module ℂ_[p] V] [Fintype I]
    {g : I → ℕ} (ev : V ≃ₗ[ℂ_[p]] ∀ i, Fin (g i) ⊕ Fin (g i) → ℂ_[p]) :
    ∃ ω : V →ₗ[ℂ_[p]] V →ₗ[ℂ_[p]] ℂ_[p], Function.Injective ω ∧
      ∀ (A : End ℂ_[p] V) (J : ∀ i, Matrix _ _ ℤ_[p]) (u : ℤ_[p]),
        (∀ i a b, mu (J i a) (J i b) = u * mu (Pi.single a 1) (Pi.single b 1)) →
        (∀ l i, ev l i = ev (A l) i ᵥ* (J i).map (zC p)) →
        ∀ l m, zC p u * ω (A l) (A m) = ω l m := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ∀ g, LinearMap.BilinForm ℂ_[p] (Fin g ⊕ Fin g → ℂ_[p]),
      ∀ g y z, B g y z = mu y z :=
    ⟨fun g => ∑ i, ((LinearMap.mul _ _).compl₁₂ (.proj (.inl i)) (.proj (.inr i)) -
      (LinearMap.mul _ _).compl₁₂ (.proj (.inr i)) (.proj (.inl i))), fun g y z => by simp [mu]⟩
  obtain ⟨ω, hω⟩ : ∃ ω : V →ₗ[ℂ_[p]] V →ₗ[ℂ_[p]] ℂ_[p], ∀ l m, ω l m = ∑ i, B _ (ev l i) (ev m i) :=
    ⟨∑ i, (B (g i)).compl₁₂ (.proj i ∘ₗ ev.toLinearMap) (.proj i ∘ₗ ev.toLinearMap),
      fun l m => by simp⟩
  refine ⟨ω, (injective_iff_map_eq_zero _).2 fun l hl => ?_, fun A J u hJ hA l m => ?_⟩
  · refine ev.map_eq_zero_iff.1 (funext₂ fun i a => ?_)
    have h := LinearMap.congr_fun hl (ev.symm (Pi.single i (Pi.single a.swap 1)))
    rw [hω, ev.apply_symm_apply,
      Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, map_zero],
      Pi.single_eq_same, hB] at h
    cases a <;> simpa [mu, Pi.single_apply] using h
  · rw [hω, hω, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA l, hA m]
    have : zC p u • B _ =
        (B _).compl₁₂ ((J i).map (zC p)).vecMulLinear ((J i).map (zC p)).vecMulLinear :=
      LinearMap.ext_basis (Pi.basisFun _ _) (Pi.basisFun _ _) fun a b => by
        simpa [hB, mu, Pi.single_apply, apply_ite (zC p)] using congrArg (zC p) (hJ i a b).symm
    exact LinearMap.congr_fun₂ this _ _

theorem exists_dual_coefficient {K k F Γ : Type} [Field K] [NumberField K] [Field k] [Algebra K k]
    [IsAlgClosure K k] [Field F] [Algebra k F] [IsAlgClosed F] [Group Γ] [TopologicalSpace Γ]
    {π : Γ →* k ≃ₐ[K] k} {r : ℕ} {C : Fin r → IntermediateField k F}
    {ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)} (hρ : MonodromyTensorLemmas.IsSmoothCurveAction C (π ·) ρ) (B : End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)) :
    ∃ B' : End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C), ∀ᶠ γ in 𝓝 1,
      zC p (MeasureValuedCocycles.cy p K k (π γ) : ℤ_[p]ˣ) * (B * ρ γ).trace _ _ = (B' * ρ γ⁻¹).trace _ _ := by
  obtain ⟨σ, a, h, act⟩ := hρ
  have := IsAlgClosure.isAlgClosed K (K := k)
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have := Algebra.IsAlgebraic.trans ℚ K k
  have := MonodromyTensorLemmas.E.finite_curve_classes (p := p) fun i => (h i).1
  choose Z g ev hZ cup using fun i => MonodromyTensorLemmas.E.wp_1 (p := p) (MotivicMarkedExtensions.isAlgebraic_int_of_algebraic_closure K) (h i).1
  obtain ⟨ω, hω, similitude⟩ := exists_symplectic_sum (V := AbsoluteGenusZero.CurveHomProduct p C) (.piCongrRight ev)
  obtain ⟨B', hB'⟩ := exists_coefficient_of_similitude hω B
  obtain ⟨one, mul⟩ := MonodromyTensorLemmas.E.curve_class_action_one_mul (fun i z hz => ((h i).2 z hz).2) act
  have fix (i z) (hz : z ∈ C i) : ∀ᶠ γ in 𝓝 1, σ γ i = i ∧ a γ i z = z :=
    ((h i).2 z hz).1.mem_nhds ⟨by simp, by simpa [eq_comm] using ((h i).2 z hz).2 1 1⟩
  refine ⟨B', ?_⟩
  filter_upwards [eventually_all.2 fun i => fix i 0 (zero_mem _),
    eventually_all.2 fun i => (Z i).eventually_all.2 fun z hz => fix i z (hZ i z hz)] with γ hσ ha
  choose J hJ move using fun i => cup i (a γ i) fun z hz => (ha i z hz).2
  have hγ := act γ
  rw [show σ γ = 1 from Equiv.ext fun i => (hσ i).1] at hγ
  exact hB' _ _ _ (fun l => by rw [← mul, mul_inv_cancel, one]) <| similitude (ρ γ) J _
    (fun i => MotivicMarkedExtensions.cyclotomicCharacter_eq_cy_of_restrict (p := p) _ _ (hγ i).1 ▸ hJ i) fun l i => move i _ _ ((hγ i).2.2 l)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.AbelianWeights
