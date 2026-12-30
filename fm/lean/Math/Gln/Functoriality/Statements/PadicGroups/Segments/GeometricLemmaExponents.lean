import Gln.Functoriality.Statements.PadicGroups.Segments.JointExponents
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.JointExponentGeometricLemma
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset LocalHarmonicAnalysis.Jac Module LocalHarmonicAnalysis.SquareIntegrableExponents
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {μ ν lam κ x : Fin n → ℤ} {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ M W} {z : ℂ}
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem geometric_lemma_joint_exponents (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) (hx : ∀ a b, ν a = ν b → κ a = κ b → x a = x b)
    {I : Type} (u : I → G) (cu : I → Fin n → Fv F v) (du : ∀ k, IsDiagonalElement₆ D (u k) (cu k)) (uK : ∀ k, u k ∈ D.K)
    (hu : ∀ k a b, ν a = ν b → κ a = κ b → cu k a = cu k b)
    (H : IsJointExponent (leviInducedRepresentation j (D.U μ) σ) (D.U κ) fun g c => (g = D.t x ∧ c = z) ∨ ((∃ k, g = u k) ∧ c = 1)) :
    ∃ s : Equiv.Perm (Fin n), (∀ a, ν (s a) = ν a) ∧ (∃ z',
      Ex σ (DM.U (κ ∘ s.symm)) (DM.t (x ∘ s.symm)) z' ∧
      ‖z‖ = qv v ^ (-(SS' ν κ 0 x - SS' ν κ (μ ∘ s) x : ℝ)) * ‖z'‖) ∧
      ∀ k m, IsDiagonalElement₆ DM m (cu k ∘ s.symm) → Ex σ (DM.U (κ ∘ s.symm)) m 1 := by
  by_contra no
  obtain ⟨N, s, h1, c⟩ := L.gt.cells μ κ
  set E : Representation ℂ (D.P μ) W := σ.comp L.pm
  set X := leviInducedRepresentation j (D.U μ) σ
  let O := WhittakerFunctionals.OO (D.P μ) (D.P κ) fun j => D.w (s j)
  let A : ℕ → Submodule ℂ (leviInductionSpace j (D.U μ) σ) := fun i => (compactInductionSubmodule E (O i)).comap (Submodule.subtype _)
  have hE := L.E_smooth hs
  have up : ∀ {O'} {f}, f ∈ compactInductionSubmodule E O' → f ∈ leviInductionSpace j (D.U μ) σ := fun h => L.mem_induced_iff_mem_compactInduction.2 (WhittakerFunctionals.mem_compactInduction_univ h)
  have u0 : D.U κ ⊓ D.P 0 = D.U κ := inf_eq_left.2 fun x _ a b e => by simp at e
  have cell : ∀ (i : Fin N) (t : G) (t' : M) (ct : Fin n → Fv F v), IsDiagonalElement₆ D t ct → IsDiagonalElement₆ DM t' (ct ∘ (s i).symm) →
      (∀ a b, ν a = ν b → κ a = κ b → ct a = ct b) → ∀ (a b : ℝ≥0) (d : ℂ), d = ((a : ℝ) : ℂ) / ((b : ℝ) : ℂ) → d ≠ 0 →
      (hm (D.U κ ⊓ D.P 0)).map (fun x => t⁻¹ * x * t) = a • hm (D.U κ ⊓ D.P 0) →
      (hm (D.U κ ⊓ D.P (μ ∘ s i))).map (fun x => t⁻¹ * x * t) = b • hm (D.U κ ⊓ D.P (μ ∘ s i)) →
      ∀ p : ℂ[X], (∀ y, aeval (σ t') p y ∈ cv σ (DM.U (κ ∘ (s i).symm))) →
      ∀ y ∈ A (i + 1) ⊔ cv X (D.U κ), aeval (X t) (p.comp (C d⁻¹ * Polynomial.X)) y ∈ A i ⊔ cv X (D.U κ) := by
    intro i t t' ct dt dt' hct a b d hd d0 a2 b2 p hp
    have ge := L.gt.geo h1 c i
    have pw := L.gt.Pw (μ := μ) (h1 i)
    rw [u0] at a2
    have tL := dt.lev
    have tc : ∀ y ∈ cv X (D.U κ), X t y ∈ cv X (D.U κ) := fun y => action_mem_coinvariantsKer_of_conj (D.conj_mem_unipotentRadical₂ κ _ (D.L_le κ (tL κ)))
    have tP := pw.ge (D.L_le _ (tL _))
    have et : rho E (D.w (s i)) t = σ t' := by
      have : D.w (s i) * t * (D.w (s i))⁻¹ = j t' := D.emb.injective (Units.ext (Matrix.ext fun a b => by
        obtain ⟨a, rfl⟩ := (s i).surjective a; obtain ⟨b, rfl⟩ := (s i).surjective b
        rw [L.gt.w_conj' (h1 i), L.φ, dt, dt']; simp [diagonal_apply]))
      rw [rho_eq tP]; simp only [this, E, MonoidHom.comp_apply, L.pm_apply_j]
    refine sup_le (c := (A i ⊔ cv X (D.U κ)).comap (aeval (X t) _)) (fun f hf => ?_)
      fun y hy => Submodule.mem_sup_right (G2.aeval_mem tc _ y hy)
    have hf' : f.1 ∈ compactInductionSubmodule E (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P κ : Set G)) := by rw [← WhittakerFunctionals.OO_succ_eq_union_doubleCoset i]; exact hf
    have := low ge (B := cv σ (DM.U (κ ∘ (s i).symm))) (fun r hr y => by
      rw [rho_eq hr.2]
      refine action_sub_mem_coinvariantsKer (π := σ) (mem_unipotentRadicalGL.2 fun a b e => ?_) y
      have := (L.gt.weyl_conj_mem_unipotent_iff (μ := κ ∘ (s i).symm) (h1 i)).2 (show r ∈ _ by simpa [Function.comp_def] using hr.1)
      rw [L.leviComponent_val, ← leviPartMatrix_one (μ := μ)]; simp only [leviPartMatrix, of_apply]; split_ifs
      exacts [mem_unipotentRadicalGL.1 this a b e, rfl]) hE (fun ℓ hℓ => coinvariantsKer_le₂ fun m hm y => by
      have hp := D.L_le μ (L.mem m)
      have e : D.w (s i) * ((D.w (s i))⁻¹ * j m * D.w (s i)) * (D.w (s i))⁻¹ = j m := by group
      have h2 : (D.w (s i))⁻¹ * j m * D.w (s i) ∈ Pw (D.P μ) (D.w (s i)) := mem_conjSubgroup_iff_mul_mul_inv.2 (e.symm ▸ hp)
      have := hℓ _ ⟨by simpa [Function.comp_def] using (L.gt.weyl_conj_mem_unipotent_iff (μ := κ ∘ (s i).symm) (h1 i)).1 (e.symm ▸ L.U.2 hm), h2⟩ y
      rw [rho_eq h2] at this
      simp only [e, E, MonoidHom.comp_apply, L.pm_apply_j] at this
      simpa [sub_eq_zero] using this) (D.L_le _ (tL κ)) tP (fun q hq => by
      obtain ⟨u, hu, l, hl, rfl, -⟩ := D.dec (L.gt.all κ) hq
      have cm := dt.comm L.gt hct hl
      convert mul_mem (D.conj_mem_unipotentRadical₂ κ _ (inv_mem (D.L_le _ (tL κ))) u hu) (inv_mem hu) using 1
      rw [mul_assoc _ (u * l), mul_assoc u, ← cm]; group)
      (fun y hy => et ▸ action_mem_coinvariantsKer_of_conj (DM.conj_mem_unipotentRadical₂ _ _ (DM.L_le _ (dt'.lev _))) hy) a2 b2
      (p.comp (C d⁻¹ * Polynomial.X)) (fun y => by
        rw [comp_eq_aeval, ← aeval_algHom_apply, et, ← hd]
        show aeval (aeval (d • σ t') (C d⁻¹ * Polynomial.X)) p y ∈ _
        simpa [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ d0, mul_inv_cancel₀ d0] using hp y) hf'
    rw [← show ∀ p, (aeval (X t) p f).1 = aeval (rtL t) p f.1 from fun p => aeval_int (T := Submodule.subtype _)
      (C := ⊤) (by simp) (fun _ _ => rfl) p f trivial] at this
    rw [Submodule.mem_comap]
    generalize aeval (X t) (p.comp (C d⁻¹ * Polynomial.X)) f = g at this
    have : g.1 ∈ (A i ⊔ cv X (D.U κ)).map (Submodule.subtype _) := by
      revert this; generalize g.1 = z; revert z
      refine sup_le (a := compactInductionSubmodule E (O i)) (c := (A i ⊔ cv X (D.U κ)).map (Submodule.subtype _))
        (fun x hx => ⟨⟨x, up hx⟩, Submodule.mem_sup_left hx, rfl⟩) (Submodule.span_le.2 ?_)
      rintro _ ⟨y, hy, h, hh, rfl⟩
      exact ⟨_, Submodule.mem_sup_right (action_sub_mem_coinvariantsKer hy ⟨h, up hh⟩), rfl⟩
    obtain ⟨x, a, b⟩ := this; exact Subtype.ext b ▸ a
  obtain ⟨p, p0, hp⟩ := lowerL (π := X) (ev := fun g c => (g = D.t x ∧ c = z) ∨ ((∃ k, g = u k) ∧ c = 1))
    (fun i => A i ⊔ cv X (D.U κ)) N (fun i hi => by
    let i : Fin N := ⟨i, hi⟩
    by_cases hU : ∀ k m, IsDiagonalElement₆ DM m (cu k ∘ (s i).symm) → Ex σ (DM.U (κ ∘ (s i).symm)) m 1
    · obtain ⟨a, a1, a2⟩ := L.gt.mod_t κ 0 x
      obtain ⟨b, b1, b2⟩ := L.gt.mod_t κ (μ ∘ s i) x
      set d : ℂ := ((a : ℝ) : ℂ) / ((b : ℝ) : ℂ) with hd
      have dn : d = ((qv v ^ (-(SS' ν κ 0 x - SS' ν κ (μ ∘ s i) x : ℝ)) : ℝ) : ℂ) := by
        rw [neg_sub', Real.rpow_sub (residueCard_pos₃ v), ← a1, ← b1, Complex.ofReal_div]
      have dp := Real.rpow_pos_of_pos (residueCard_pos₃ v) (-(SS' ν κ 0 x - SS' ν κ (μ ∘ s i) x : ℝ))
      have d0 : d ≠ 0 := dn ▸ Complex.ofReal_ne_zero.2 dp.ne'
      obtain ⟨p, hp⟩ := not_forall.1 fun e : Ex σ (DM.U (κ ∘ (s i).symm)) (DM.t (x ∘ (s i).symm)) (d⁻¹ * z) =>
        no ⟨s i, h1 i, ⟨_, e, by rw [norm_mul, norm_inv, dn, Complex.norm_of_nonneg dp.le, mul_inv_cancel_left₀ dp.ne']⟩, hU⟩
      rw [Classical.not_imp] at hp
      exact ⟨(D.t x, p.comp (C d⁻¹ * Polynomial.X)), ⟨z, .inl ⟨rfl, rfl⟩, by simpa using hp.2⟩,
        cell i _ _ _ (diagonal_torus_uniformizer_pow L.gt x) (diagonal_torus_uniformizer_pow L.gm _) (fun a b e e' => by rw [hx a b e e']) a b d hd d0 a2 b2 p hp.1⟩
    · simp only [Ex, not_forall] at hU
      obtain ⟨k, m, dm, p, p1, p2⟩ := hU
      exact ⟨(u k, p.comp (C (1 : ℂ)⁻¹ * Polynomial.X)), ⟨1, .inr ⟨⟨k, rfl⟩, rfl⟩, by simpa using p2⟩,
        cell i _ _ _ (du k) dm (hu k) 1 1 1 (by simp) one_ne_zero (mod_K L.gt (du k) (uK k) _ _)
          (mod_K L.gt (du k) (uK k) _ _) p p1⟩)
  refine H p p0 fun y => ?_
  have a0 : A 0 = ⊥ := eq_bot_iff.2 fun f hf => Subtype.ext (funext fun g => by_contra fun e => by
    simpa [O, WhittakerFunctionals.OO] using hf.2.2.2 g e)
  simpa [a0] using hp y (Submodule.mem_sup_left (by simpa [A, O, c.top] using L.mem_induced_iff_mem_compactInduction.1 y.2))
end AdmissibleField.JointExponentGeometricLemma
