import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InfinitePlaces
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.StandardModuleCoefficients
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.CoefficientsDeterminedByJets₂
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F
section riesz
variable {K V : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
theorem fd_riesz (N : Submodule ℂ V) [FiniteDimensional ℂ N] (l : V →ₗ[ℂ] ℂ) : ∃ h ∈ N, ∀ x ∈ N, l x = ⟪h, x⟫_ℂ := by
  have := FiniteDimensional.complete ℂ N
  let h := (InnerProductSpace.toDual ℂ N).symm (LinearMap.toContinuousLinearMap (l ∘ₗ N.subtype))
  exact ⟨h.1, h.2, fun x hx => (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := (⟨x, hx⟩ : N))
    (y := LinearMap.toContinuousLinearMap (l ∘ₗ N.subtype))).symm⟩
theorem riesz2 (ρ : K →* Module.End ℂ V) (ρu : ∀ k a b, ⟪ρ k a, b⟫_ℂ = ⟪a, ρ k⁻¹ b⟫_ℂ)
    (fin : ∀ v, FiniteDimensional ℂ (Submodule.span ℂ (range fun k => ρ k v))) (ev : V →ₗ[ℂ] ℂ)
    (hev : ∀ v, (∀ k, ev (ρ k v) = 0) → v = 0) (P : Submodule ℂ V) (hP : ∀ k, ∀ x ∈ P, ρ k x ∈ P) (l : V →ₗ[ℂ] ℂ)
    {ι : Type} [Fintype ι] (a : K → ι → ℂ) (b : ι → ∀ f ∈ P, ℂ) (hl : ∀ k f (hf : f ∈ P), l (ρ k f) = ∑ i, a k i * b i f hf) :
    ∃ f₀ ∈ P, ∀ f ∈ P, l f = ⟪f₀, f⟫_ℂ := by
  let W : Submodule ℂ (K → ℂ) := Submodule.span ℂ (range fun i k => conj (a k⁻¹ i))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (finite_range _)
  let r : V →ₗ[ℂ] (K → ℂ) := LinearMap.pi fun k => ev ∘ₗ ρ k
  have ri : Injective r := (injective_iff_map_eq_zero _).2 fun v h => hev v (congrFun h)
  let Z := W.comap r
  have : FiniteDimensional ℂ Z := Module.Finite.of_injective (r.restrict (p := Z) (q := W) fun x h => h) fun a b e =>
    Subtype.ext (ri (congrArg Subtype.val e))
  have key : ∀ N : Submodule ℂ V, FiniteDimensional ℂ N → (∀ k, ∀ x ∈ N, ρ k x ∈ N) →
      ∃ h ∈ Z ⊓ P, ∀ x ∈ N ⊓ P, l x = ⟪h, x⟫_ℂ := fun N _ hN => by
    have : FiniteDimensional ℂ (N ⊓ P : Submodule ℂ V) := Submodule.finiteDimensional_of_le inf_le_left
    obtain ⟨h, h1, h2⟩ := fd_riesz (N ⊓ P) l
    obtain ⟨e, e1, e2⟩ := fd_riesz (N ⊓ P) ev
    refine ⟨h, ⟨?_, h1.2⟩, h2⟩
    have : r h = ∑ i, conj (b i e e1.2) • fun k => conj (a k⁻¹ i) := funext fun k => by
      show ev (ρ k h) = _
      rw [e2 _ ⟨hN k _ h1.1, hP k _ h1.2⟩, ← inner_conj_symm, ρu, ← h2 _ ⟨hN _ _ e1.1, hP _ _ e1.2⟩, hl _ _ e1.2]
      simp [mul_comm]
    show r h ∈ W
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨N, n1, n2, n3⟩ := st_hull ρ fin Z
  obtain ⟨h, h1, h2⟩ := key N n1 n3
  refine ⟨h, h1.2, fun f hf => ?_⟩
  obtain ⟨N', m1, m2, m3⟩ := st_hull ρ fin (N ⊔ Submodule.span ℂ {f})
  obtain ⟨h', h1', h2'⟩ := key N' m1 m3
  have m := n2 (sub_mem h1.1 h1'.1)
  have m' := sub_mem h1.2 h1'.2
  have : h - h' = 0 := inner_self_eq_zero (𝕜 := ℂ).1 (by
    rw [inner_sub_left, ← h2 _ ⟨m, m'⟩, ← h2' _ ⟨m2 (Submodule.mem_sup_left m), m'⟩, sub_self])
  rw [sub_eq_zero.1 this]
  exact h2' _ ⟨m2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)), hf⟩
theorem fd_sum {M : Type} [AddCommGroup M] [Module ℂ M] {S : Set M} (h : FiniteDimensional ℂ (Submodule.span ℂ S)) :
    ∃ (m : ℕ) (b : Fin m → M), ∀ c ∈ S, ∃ a : Fin m → ℂ, c = ∑ i, a i • b i := by
  let b := Module.finBasis ℂ (Submodule.span ℂ S)
  exact ⟨_, fun i => (b i).1, fun c hc => ⟨b.repr ⟨c, Submodule.subset_span hc⟩,
    (congrArg Subtype.val (b.sum_repr ⟨c, Submodule.subset_span hc⟩)).symm.trans
      (by simp only [Submodule.coe_sum, Submodule.coe_smul])⟩⟩
theorem inner_sum' (ρ : K →* Module.End ℂ V) (ρu : ∀ k a b, ⟪ρ k a, b⟫_ℂ = ⟪a, ρ k⁻¹ b⟫_ℂ) (u : V)
    (fin : FiniteDimensional ℂ (Submodule.span ℂ (range fun k => ρ k u))) :
    ∃ (m : ℕ) (a : K → Fin m → ℂ) (b : Fin m → V), ∀ k f, ⟪u, ρ k f⟫_ℂ = ∑ i, a k i * ⟪b i, f⟫_ℂ := by
  obtain ⟨m, b, hb⟩ := fd_sum fin
  choose a ha using fun k => hb _ ⟨k, rfl⟩
  refine ⟨m, fun k i => conj (a k⁻¹ i), b, fun k f => ?_⟩
  have := ρu k⁻¹ u f
  rw [inv_inv] at this
  rw [← this, show ρ k⁻¹ u = _ from ha k⁻¹, sum_inner]
  simp only [inner_smul_left]
end riesz
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem gdP (χ : Fin n → 𝕜 → ℂ) : Gd χ (PrincipalSeriesSubmodule₂ χ) := ⟨le_rfl, span_principalSeriesKFinite χ ▸ isGK_span_prin⟩
theorem rzP (χ : Fin n → 𝕜 → ℂ) (P : Submodule ℂ (G 𝕜 n → ℂ)) (hP : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ f ∈ P, rt k f ∈ P)
    (l : PrincipalSubmoduleCarrier (gdP χ) →ₗ[ℂ] ℂ) {ι : Type} [Fintype ι] (a : MaximalCompactGL 𝕜 n → ι → ℂ) (b : ι → ∀ f ∈ P.comap (vl (gdP χ)), ℂ)
    (hl : ∀ k f hf, l (rK _ k f) = ∑ i, a k i * b i f hf) :
    ∃ f₀ ∈ P.comap (vl (gdP χ)), ∀ f ∈ P.comap (vl (gdP χ)), l f = ⟪f₀, f⟫_ℂ :=
  riesz2 (rK _) (rK_u _) (rK_fin _) (LinearMap.proj 1 ∘ₗ vl _)
    (fun f e => zero_K _ f fun k hk => by simpa using (show vl _ f (1 * k) = 0 from e ⟨k, hk⟩)) _
    (fun k x hx => hP k k.2 _ hx) l a b hl
end InducedModule.CoefficientsDeterminedByJets₂
namespace InducedModule
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F InducedModule.CoefficientsDeterminedByJets₂
theorem sepa_holds : InducedModule.CompactSubmoduleSeparation := fun 𝕜 _ n χ P le hP => by
  refine ⟨fun N hN sN f₁ h₁ h₂ => ?_, fun l hl => ?_⟩
  · let u : PrincipalSubmoduleCarrier (gdP χ) := ⟨f₁, le h₁⟩
    obtain ⟨m, a, b, e⟩ := inner_sum' (rK _) (rK_u _) u (rK_fin _ u)
    obtain ⟨h, k1, k2⟩ := rzP χ N sN (innerₛₗ ℂ u) a (fun i f _ => ⟪b i, f⟫_ℂ) fun k f _ => e k f
    have o : ∀ f ∈ N.comap (vl (gdP χ)), ⟪u - h, f⟫_ℂ = 0 := fun f hf => by
      rw [inner_sub_left, ← k2 f hf]; exact sub_self _
    refine ⟨vl _ (u - h), sub_mem h₁ (hN k1), fun f hf => (inner_eq_pr_vl _ _ ⟨f, le (hN hf)⟩).symm.trans (o _ hf), fun z => h₂ ?_⟩
    have z' : ⟪u - h, u⟫_ℂ = 0 := (inner_eq_pr_vl _ _ u).trans z
    have : u - h = 0 := inner_self_eq_zero (𝕜 := ℂ).1 (by rw [inner_sub_right, z', o h k1, sub_self])
    have : u ∈ N.comap (vl (gdP χ)) := sub_eq_zero.1 this ▸ k1
    exact this
  · obtain ⟨m, b, hb⟩ := fd_sum hl
    choose a ha using fun k : MaximalCompactGL 𝕜 n => hb _ ⟨k.1, k.2, rfl⟩
    obtain ⟨h, k1, k2⟩ := rzP χ P hP (l ∘ₗ vl _) a (fun i f hf => b i ⟨vl _ f, hf⟩) fun k f hf =>
      (congrFun (ha k) ⟨vl _ f, hf⟩).trans (by simp)
    exact ⟨vl _ h, k1, fun f hf => (k2 ⟨f, le hf⟩ hf).trans (inner_eq_pr_vl _ _ _)⟩
end InducedModule
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.CoefficientsDeterminedByJets₂
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F
end InducedModule.CoefficientsDeterminedByJets₂
namespace InducedModule
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F InducedModule.CoefficientsDeterminedByJets₂
theorem coefficientsDeterminedByJets : InducedModule.CoefficientsDeterminedByJets₂ := fun 𝕜 _ n χ χ' Γ q hΓ f₀ h₀ f₀' h₀' h1 => by
  have h := gdP χ
  have h' := gdP χ'
  let Q : G 𝕜 n → Prop := fun g => ∀ p ∈ Γ, pr f₀ p.1 g = pr f₀' p.2 g
  have key : ∀ x g, Q g → Q (g * x) := gl_gen (P := fun x => ∀ g, Q g → Q (g * x)) (fun k hk g H p hp => by
      have := H _ ((hΓ p hp).2.2.1 k hk)
      simpa only [LocalHarmonicAnalysis.Lr.pr, rt, mul_assoc] using this) (fun X g H p hp => ?_)
    fun a b p r g H => by rw [← mul_assoc]; exact r _ (p _ H)
  · exact fun p hp => funext fun g => by simpa only [one_mul] using key g 1 h1 p hp
  let f : PrincipalSubmoduleCarrier h := ⟨p.1, (hΓ p hp).1⟩
  let f' : PrincipalSubmoduleCarrier h' := ⟨p.2, (hΓ p hp).2.1⟩
  let u : PrincipalSubmoduleCarrier h := ⟨f₀, h₀⟩
  let u' : PrincipalSubmoduleCarrier h' := ⟨f₀', h₀'⟩
  obtain ⟨R, R0, hR⟩ := growth_P h X f
  obtain ⟨R', R0', hR'⟩ := growth_P h' X f'
  obtain ⟨C, C0, hC⟩ := exists_norm_pairing_le₂ h LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv (fun i => (q i).1) u (γ := fun t => g * matrixExpGL X t)
    (continuous_const.mul (continuous_expG X))
  obtain ⟨C', C0', hC'⟩ := exists_norm_pairing_le₂ h' LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv (fun i => (q i).2) u' (γ := fun t => g * matrixExpGL X t)
    (continuous_const.mul (continuous_expG X))
  have tm : ∀ m, (vl h ((LieAlgebraActionOnModule h X ^ m) f), vl h' ((LieAlgebraActionOnModule h' X ^ m) f')) ∈ Γ := fun m => by
    induction m with
    | zero => exact hp
    | succ m ih => rw [pow_succ', pow_succ']; exact (hΓ _ ih).2.2.2 X
  refine sub_eq_zero.1 (eq_zero_of_deriv_factorial_bound (f := fun m t => pr (vl h u) (vl h ((LieAlgebraActionOnModule h X ^ m) f)) (g * matrixExpGL X t) -
    pr (vl h' u') (vl h' ((LieAlgebraActionOnModule h' X ^ m) f')) (g * matrixExpGL X t)) (C := C * ‖f‖ + C' * ‖f'‖) (R := R + R')
    (fun m t => HasDerivAt.sub ?_ ?_) (by positivity) (fun m t ht => (norm_sub_le _ _).trans ?_) fun m => ?_)
  · rw [pow_succ']; exact hasDerivAt_pr_mul_expG (continuous_of_smooth_on_generalLinear (sm u)) (sm _) X g t
  · rw [pow_succ']; exact hasDerivAt_pr_mul_expG (continuous_of_smooth_on_generalLinear (sm u')) (sm _) X g t
  · refine (add_le_add (hC t ht _) (hC' t ht _)).trans ?_
    calc _ ≤ C * (‖f‖ * (R + R') ^ m * m !) + C' * (‖f'‖ * (R + R') ^ m * m !) := by
          gcongr
          · exact (hR m).trans (by gcongr; linarith)
          · exact (hR' m).trans (by gcongr; linarith)
      _ = _ := by ring
  · simp only [expG_zero, mul_one]; exact sub_eq_zero.2 (H _ (tm m))
end InducedModule
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.CoefficientsDeterminedByJets₂
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem lie_sub {f g : G 𝕜 n → ℂ} (a : SmoothG f) (b : SmoothG g) (X) :
    lieDerivativeAlong (.id _) X (f - g) = lieDerivativeAlong (.id _) X f - lieDerivativeAlong (.id _) X g :=
  funext fun x => lD_eq_of_hasDerivAt ((hasDerivAt_lD_of_smoothG a X x).sub (hasDerivAt_lD_of_smoothG b X x))
end InducedModule.CoefficientsDeterminedByJets₂
namespace InducedModule
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F InducedModule.CoefficientsDeterminedByJets₂
theorem asLnk : InducedModule.LinkageOfAnalyticity := fun hA hS 𝕜 _ n χ χ' q P le P' le' gk gk' N lt gN ⟨T, ⟨f₁, h₁, h₂⟩, hT⟩ => by
  have h := gdP χ
  obtain ⟨f₀, m₀, o₀, n₀⟩ := (hS 𝕜 n χ P le fun k hk f hf => (gk f hf).2.2.1 k hk).1 N lt.le
    (fun k hk f hf => (gN f hf).2.2.1 k hk) _ (hT _ h₁).1 h₂
  let u : PrincipalSubmoduleCarrier h := ⟨f₀, le m₀⟩
  let T₀ : P' →ₗ[ℂ] PrincipalSubmoduleCarrier h := LinearMap.codRestrict (PrincipalSeriesSubmodule₂ χ) (T ∘ₗ P'.subtype) fun f => le (hT _ f.2).1
  obtain ⟨l, hl⟩ := (innerₛₗ ℂ u ∘ₗ T₀).exists_extend
  have l1 : ∀ f : P', l f = ⟪u, T₀ f⟫_ℂ := fun f => DFunLike.congr_fun hl f
  have oN : ∀ a b : PrincipalSubmoduleCarrier h, vl h a - vl h b ∈ N → ⟪u, a⟫_ℂ = ⟪u, b⟫_ℂ := fun a b e =>
    sub_eq_zero.1 ((inner_sub_right _ _ _).symm.trans ((inner_eq_pr_vl h u (a - b)).trans (o₀ _ e)))
  obtain ⟨m, a, b, e⟩ := inner_sum' (rK h) (rK_u h) u (rK_fin h u)
  have : FiniteDimensional ℂ (Submodule.span ℂ (range fun i (f : P') => ⟪b i, T₀ f⟫_ℂ)) :=
    FiniteDimensional.span_of_finite ℂ (finite_range _)
  obtain ⟨f₀', m₀', l2⟩ := (hS 𝕜 n χ' P' le' fun k hk f hf => (gk' f hf).2.2.1 k hk).2 l
    (Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (range fun i (f : P') => ⟪b i, T₀ f⟫_ℂ))
      (Submodule.span_le.2 (by
        rintro _ ⟨k, hk, rfl⟩
        have : (fun f : P' => l (rt k f.1)) = ∑ i, a ⟨k, hk⟩ i • fun f : P' => ⟪b i, T₀ f⟫_ℂ := funext fun f => by
          refine (l1 ⟨_, (gk' _ f.2).2.2.1 k hk⟩).trans ((oN _ (rK h ⟨k, hk⟩ (T₀ f)) ((hT _ f.2).2.1 k hk)).trans ?_)
          rw [e]; simp
        rw [this]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))))
  let Γ : Submodule ℂ (GLFunction n 𝕜 × GLFunction n 𝕜) :=
    P.prod P' ⊓ N.comap (T ∘ₗ LinearMap.snd ℂ _ _ - LinearMap.fst ℂ _ _)
  have mΓ : ∀ p, p ∈ Γ ↔ (p.1 ∈ P ∧ p.2 ∈ P') ∧ T p.2 - p.1 ∈ N := fun p => Iff.rfl
  have := hA 𝕜 n χ χ' Γ q (fun p hp => ?_) f₀ (le m₀) f₀' (le' m₀') fun p hp => ?_
  · refine ⟨f₀, m₀, f₀', m₀', fun z => n₀ ?_, fun f' hf => ⟨T f', (hT _ hf).1, ?_⟩⟩
    · refine (inner_eq_pr_vl h u (T₀ ⟨f₁, h₁⟩)).symm.trans ((l1 _).symm.trans ((l2 _ h₁).trans ?_))
      simp [z, LocalHarmonicAnalysis.Lr.pr]
    · exact (this (T f', f') ((mΓ _).2 ⟨⟨(hT _ hf).1, hf⟩, by simp⟩)).symm
  · obtain ⟨⟨p1, p2⟩, p3⟩ := (mΓ _).1 hp
    refine ⟨le p1, le' p2, fun k hk => (mΓ _).2 ⟨⟨(gk _ p1).2.2.1 k hk, (gk' _ p2).2.2.1 k hk⟩, ?_⟩,
      fun X => (mΓ _).2 ⟨⟨(gk _ p1).2.2.2 X, (gk' _ p2).2.2.2 X⟩, ?_⟩⟩
    · have := add_mem ((hT _ p2).2.1 k hk) ((gN _ p3).2.2.1 k hk)
      rwa [show rt k (T p.2 - p.1) = rt (MonoidHom.id _ k) (T p.2) - rt k p.1 from rfl, sub_add_sub_cancel] at this
    · have := add_mem ((hT _ p2).2.2 X) ((gN _ p3).2.2.2 X)
      rwa [lie_sub (gk _ (hT _ p2).1).1 (gk _ p1).1, sub_add_sub_cancel] at this
  · obtain ⟨⟨p1, p2⟩, p3⟩ := (mΓ _).1 hp
    exact (inner_eq_pr_vl h u ⟨p.1, le p1⟩).symm.trans ((oN (T₀ ⟨p.2, p2⟩) _ p3).symm.trans ((l1 _).symm.trans (l2 _ p2)))
theorem matrixCoefficientLinkage_holds : InducedModule.MatrixCoefficientLinkage := asLnk coefficientsDeterminedByJets sepa_holds
end InducedModule
end
end
