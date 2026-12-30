import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.LaurentCoefficients

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
namespace NewformZetaDegree
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}
open NewformFunctionalEquation
variable [AdeleTopologyProperties k] {F : CuspEigenformOfRank k m} (L : Loc F v)

theorem rightTranslate_mem_space₂ (B : L.Base) {φ} (hφ : F.V φ) (x) : F.V (R v x φ) := by
  obtain ⟨U, hU, h⟩ := B.sub
  exact (h _).1 ((hU φ ((h φ).2 hφ)).2 x)

theorem dual (B : L.Base) (O : L.Ops) (fe : L.LocalFunctionalEquation₃) (l : ℕ) (E) (hE : F.Simple v E) : ∃ ν : (Fin (m + 1) → kv v) →₀ ℂ, (∀ r ∈ ν.support, ‖r‖ ≤ 1) ∧
    ∀ φ ∈ E, ∀ φ' ∈ E, Fix v l φ → Fix v l φ' → ∀ X ≠ (0 : ℂ),
    X ^ (l - L.a) * TranslatedInnerProduct φ (L.NormalizedLevelZetaSeries l (refl (q v) X) φ') 1 = ν.sum fun r b => b * TranslatedInnerProduct (L.Y (Psi v (L.ϖ.val ^ l) r) X (R v (L.g₀ l) φ)) φ' 1 := by
  obtain ⟨hI, hP, ⟨s, s0, hs⟩, w, w0, hw⟩ := O.ft l
  obtain ⟨r, r0, h⟩ := fe E l hE _ hP
  obtain ⟨T, c, hT, hc⟩ := exists_PL_eq_sum_Psi L B l
  obtain ⟨b, hb⟩ := B.inner
  have hΨ := Psi_mem_testFunctions (m := m) (pow_ne_zero l L.ϖ.ne_zero)
  obtain ⟨t1, t2⟩ := Y_lin L O T c _ hΨ
  have hV := fun φ hφ => ((B.simple E hE).2.1 φ hφ).1
  have yV := fun Ψ hΨ X φ hφ => mem_space_of_mem_span L B hφ (O.linY Ψ hΨ Ψ hΨ φ φ X 0 hφ hφ).1
  generalize hu : ((√(q v) : ℂ) ^ m) ^ (-((m + 1 : ℤ) * L.d) - l) = u
  refine ⟨Finsupp.onFinset T (fun x => if x ∈ T then (u * r * L.C * s * w)⁻¹ * c x else 0) fun x hx => by_contra fun h => hx (ite_eq_right h),
    fun x hx => hT x (Finsupp.support_onFinset_subset hx), fun φ hφ φ' hφ' hf hf' X hX => ?_⟩
  have h1 := h φ hφ φ' hφ' hf hf' X hX
  have a := hV φ hφ
  have a' := hV φ' hφ'
  have aR := rightTranslate_mem_space₂ L B a (L.g₀ l)
  have e : L.Y (ConjTransposeFourierTransform v L.μ (TruncatedCornerCharacter v (L.ϖ.val ^ l) ‖L.δ.val‖)) (refl (q v) X) φ' = (s : ℂ) • L.Y (L.LevelIndicator₂ l) (refl (q v) X) φ' := by
    simpa [hs] using (Y_lin L O {()} (fun _ => s) _ fun _ => hI).2 _ _ a'
  obtain ⟨U, -, hU⟩ := B.sub
  have sV := fun (z : ℂ) φ hφ => (hU _).1 (U.smul_mem z ((hU φ).2 hφ))
  rw [e, ← hb _ _ (yV _ hP X φ a) a', ← hb _ _ a (sV _ _ (yV _ hI _ _ a')), hc, (O.moveY _ t1 φ a X hX _).2.2, t2 _ _ aR, order_det_baseElement L B, div_zpow, hu] at h1
  rw [Loc.NormalizedLevelZetaSeries, ← hb _ _ a (sV _ _ (yV _ hI _ _ a')), Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp),
    Finset.sum_congr rfl fun x hx => by rw [Finsupp.onFinset_apply, ite_eq_left hx, ← hb _ _ (yV _ (hΨ x) X _ aR) a', mul_assoc _ (c x)], ← Finset.mul_sum, hw]
  simp only [map_smul, map_sum, LinearMap.map_smulₛₗ, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, map_inv₀, conj_ofReal] at h1 ⊢
  have u0 : u ≠ 0 := hu ▸ zpow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (one_pos.trans B.q1)).ne'))
  have := L.ne
  have : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have : (s : ℂ) ≠ 0 := by exact_mod_cast s0.ne'
  have : (w : ℂ) ≠ 0 := by exact_mod_cast w0.ne'
  rw [show -L.a - (m + 1) * L.d = (-((m + 1 : ℤ) * L.d) - l) + (l - L.a) by ring, zpow_add₀ hX] at h1
  have := zpow_ne_zero (-((m + 1 : ℤ) * L.d) - l) hX
  generalize X ^ (-((m + 1 : ℤ) * L.d) - l) = z at *
  field_simp at h1 ⊢
  linear_combination -h1

theorem top (B : L.Base) (O : L.Ops) (fe : L.LocalFunctionalEquation₃) (l : ℕ) (E) (hE : F.Simple v E) (ψ) (hψ : ψ ∈ E) (hf : Fix v l ψ) (i : ℤ) (hi : l - L.a < i) :
    TA v L.μ L.β (L.LevelIndicator₂ l) i ψ = 0 := by
  obtain ⟨ν, -, h⟩ := dual L B O fe l E hE
  obtain ⟨hI, -, -, w, w0, hw⟩ := O.ft l
  have hS := (B.simple E hE).2.1
  have a := (hS ψ hψ).1
  obtain ⟨m1, f1⟩ := (O.poly l ψ a).1 i
  by_contra h0
  obtain ⟨S, hs⟩ := exS L O hI a
  have a' := mem_space_of_mem_span L B a m1
  obtain ⟨ρ, ρ0, hρ⟩ := B.pos _ a' h0
  have hi' : i ∈ S := by_contra fun h => h0 ((hs i).1 h)
  replace h := h _ (B.spanLeOfStable E hS ψ hψ m1) ψ hψ f1 hf
  generalize hφ : TA v L.μ L.β (L.LevelIndicator₂ l) i ψ = φ at h a'
  choose p hp using fun r => Y_poly L B O (Psi_mem_testFunctions (pow_ne_zero l L.ϖ.ne_zero) r) (fun x hx => by_contra fun h => hx (ite_eq_right fun h' => h h'.1)) (rightTranslate_mem_space₂ L B a' (L.g₀ l)) a
  obtain ⟨b, hb⟩ := B.inner
  obtain ⟨U, -, hU⟩ := B.sub
  have q0 := one_pos.trans B.q1
  have := coef (S := S) (a := fun e => (w : ℂ)⁻¹ * ((√(q v) : ℂ) ^ (m + 2) / q v) ^ e * conj (TranslatedInnerProduct (TA v L.μ L.β (L.LevelIndicator₂ l) e ψ) φ 1)) (j := l - L.a)
    (p := ∑ r ∈ ν.support, Polynomial.C (ν r) * p r) (fun X hX => by
      have yV := mem_space_of_mem_span L B a (O.linY _ hI _ hI ψ ψ (refl (q v) X) 0 a a).1
      have h := h X hX
      rw [Loc.NormalizedLevelZetaSeries, ← hb _ _ a' ((hU _).1 (U.smul_mem _ ((hU _).2 yV))), LinearMap.map_smulₛₗ, hb _ _ a' yV, ← (B.herm _ _ yV a').1,
        Y_pi L B O hI a a' S fun e => (hs e).1, hw] at h
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, ← hp]
      refine .trans ?_ h
      simp only [map_sum, smul_eq_mul, Finset.mul_sum, map_mul, map_zpow₀, map_pow, map_inv₀, conj_ofReal, refl, conj_conj]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [zpow_sub₀ hX, mul_one_div, ← div_div, div_zpow _ X]; ring) hi' hi
  simp [← hφ, hρ, w0.ne', ρ0.ne', zpow_ne_zero, q0.ne', (Real.sqrt_pos.2 q0).ne'] at this

end NewformZetaDegree
open NewformFunctionalEquation NewformZetaDegree in
theorem s_deg (hb : St_base) (ho : St_ops) (hs : St_simple) (hf : NewformFunctionalEquationForAll₂) : St_deg := by
  intro k _ _ _ m F v L l
  have B := hb k m F v L
  have O := ho k m F v L
  refine ⟨fun φ hφ h r hr => ?_, dual L B O (hf k m F v L) l⟩
  obtain ⟨U, hU, hV⟩ := B.sub
  have hI := (O.ft l).1
  have lin : ∀ (b : ℂ) φ φ', φ ∈ U → φ' ∈ U → TA v L.μ L.β (L.LevelIndicator₂ l) r (b • φ + φ') = b • TA v L.μ L.β (L.LevelIndicator₂ l) r φ + TA v L.μ L.β (L.LevelIndicator₂ l) r φ' := fun b φ φ' a a' => by
    simp only [TA, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (congrArg _ (O.lin _ hI _ hI φ φ' _ b ((hV _).1 a) ((hV _).1 a')).2.2).trans (by rw [smul_add, smul_comm]; rfl)
  have z : TA v L.μ L.β (L.LevelIndicator₂ l) r 0 = 0 := by simpa using lin 1 0 0 U.zero_mem U.zero_mem
  refine (Submodule.span_induction (p := fun ψ _ => ψ ∈ U ∧ TA v L.μ L.β (L.LevelIndicator₂ l) r ψ = 0) ?_ ⟨U.zero_mem, z⟩ (fun x y _ _ a a' => ⟨U.add_mem a.1 a'.1, ?_⟩)
    (fun b x _ a => ⟨U.smul_mem b a.1, ?_⟩) ((hs k m F v L).2 U hU l φ ((hV φ).2 hφ) h)).2
  · rintro ψ ⟨f, E, hE, s, hψ⟩
    exact ⟨hE hψ, top L B O (hf k m F v L) l E s ψ hψ f r hr⟩
  · simpa [a.2, a'.2] using lin 1 x y a.1 a'.1
  · simpa [a.2, z] using lin b x 0 a.1 U.zero_mem

end GeneralLinearForms.Newforms
