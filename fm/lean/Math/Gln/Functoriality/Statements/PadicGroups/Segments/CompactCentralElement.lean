import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.JacquetModuleCentralElement
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents Module
theorem lowPow {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (B : ℕ → Submodule ℂ V) (N : ℕ)
    (h : ∀ i < N, ∀ y ∈ B (i + 1), T y ∈ B i) : ∀ y ∈ B N, (T ^ N) y ∈ B 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    intro y hy
    rw [pow_succ, Module.End.mul_apply]
    exact ih (fun i hi => h i (by omega)) _ (h N (by omega) y hy)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {μ ν lam κ : Fin n → ℤ} {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ M W} {z : ℂ}
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem geoNil (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) {g : G} (gL : ∀ l, g ∈ D.L l) (gK : g ∈ D.K)
    (gc : ∀ l ∈ D.L κ, g * l = l * g)
    (H : ∀ (s : Equiv.Perm (Fin n)) m, (∀ a, ν (s a) = ν a) → j m = D.w s * g * (D.w s)⁻¹ → ∀ y, σ m y = z • y) :
    ∃ N : ℕ, ∀ f, ((leviInducedRepresentation j (D.U μ) σ g - z • 1) ^ N) f ∈ cv (leviInducedRepresentation j (D.U μ) σ) (D.U κ) := by
  obtain ⟨N, s, h1, c⟩ := L.gt.cells μ κ
  set E : Representation ℂ (D.P μ) W := σ.comp L.pm
  set X := leviInducedRepresentation j (D.U μ) σ
  let O := WhittakerFunctionals.OO (D.P μ) (D.P κ) fun j => D.w (s j)
  let A : ℕ → Submodule ℂ (leviInductionSpace j (D.U μ) σ) := fun i => (compactInductionSubmodule E (O i)).comap (Submodule.subtype _)
  have hE := L.E_smooth hs
  have up : ∀ {O'} {f}, f ∈ compactInductionSubmodule E O' → f ∈ leviInductionSpace j (D.U μ) σ := fun h => L.mem_induced_iff_mem_compactInduction.2 (WhittakerFunctionals.mem_compactInduction_univ h)
  have tc : ∀ y ∈ cv X (D.U κ), X g y ∈ cv X (D.U κ) := fun y => action_mem_coinvariantsKer_of_conj (D.conj_mem_unipotentRadical₂ κ _ (D.L_le _ (gL κ)))
  have md : ∀ l, (hm (D.U κ ⊓ D.P l)).map (fun x => g⁻¹ * x * g) = (1 : ℝ≥0) • hm (D.U κ ⊓ D.P l) := fun l => by
    have cW := (D.U_closed κ).inter (D.P_closed l)
    have hB := (L.gt.big κ).sub cW inf_le_left
    have hl := D.L_le _ (gL l)
    exact mod_one (haarMeasure_subgroup_spec cW hB) cW (fun x => and_congr (norm_iff (D.conj_mem_unipotentRadical₂ κ) (D.L_le κ (gL κ)) x)
      (((D.P l).mul_mem_cancel_right hl).trans ((D.P l).mul_mem_cancel_left (inv_mem hl))).symm) D.K_open D.K_cpt gK
  have ae : ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] (T : Module.End ℂ Y) (y : Y),
      aeval T (Polynomial.X - C z) y = (T - z • 1) y := fun T y => by
    simp [Algebra.algebraMap_eq_smul_one]
  have hp := lowPow (X g - z • 1) (fun i => A i ⊔ cv X (D.U κ)) N (fun i hi => by
    let i : Fin N := ⟨i, hi⟩
    have ge := L.gt.geo h1 c i
    have pw := L.gt.Pw (μ := μ) (h1 i)
    have a2 := md 0
    have b2 := md (μ ∘ s i)
    rw [show D.U κ ⊓ D.P 0 = D.U κ from inf_eq_left.2 fun x _ a b e => by simp at e] at a2
    have tP := pw.ge (D.L_le _ (gL _))
    have et : ∀ y, rho E (D.w (s i)) g y = z • y := fun y => by
      obtain ⟨m, hm⟩ := L.sur (g := D.w (s i) * g * (D.w (s i))⁻¹) (mem_weightLeviGL.2 fun a b e => by
        obtain ⟨a, rfl⟩ := (s i).surjective a; obtain ⟨b, rfl⟩ := (s i).surjective b
        rw [L.gt.w_conj' (h1 i)]; exact mem_weightLeviGL.1 (gL (μ ∘ s i)) a b e)
      rw [rho_eq tP]; simp only [← hm, E, MonoidHom.comp_apply, L.pm_apply_j]
      exact H _ m (h1 i) hm y
    refine sup_le (c := (A i ⊔ cv X (D.U κ)).comap (X g - z • 1)) (fun f hf => ?_)
      fun y hy => Submodule.mem_sup_right (sub_mem (tc y hy) (Submodule.smul_mem _ _ hy))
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
      simpa [sub_eq_zero] using this) (D.L_le _ (gL κ)) tP (fun q hq => by
      obtain ⟨u, hu, l, hl, rfl, -⟩ := D.dec (L.gt.all κ) hq
      have cm := gc l hl
      convert mul_mem (D.conj_mem_unipotentRadical₂ κ _ (inv_mem (D.L_le _ (gL κ))) u hu) (inv_mem hu) using 1
      rw [mul_assoc _ (u * l), mul_assoc u, ← cm]; group) (fun y hy => (et y).symm ▸ Submodule.smul_mem _ _ hy) a2 b2
      (Polynomial.X - C z) (fun y => by
        have := et y
        simp only [E] at this
        rw [ae]; simp [this]) hf'
    rw [← show ∀ p, (aeval (X g) p f).1 = aeval (rtL g) p f.1 from fun p => aeval_int (T := Submodule.subtype _)
      (C := ⊤) (by simp) (fun _ _ => rfl) p f trivial, ae] at this
    rw [Submodule.mem_comap]
    generalize (X g - z • 1) f = g at this
    have : g.1 ∈ (A i ⊔ cv X (D.U κ)).map (Submodule.subtype _) := by
      revert this; generalize g.1 = z; revert z
      refine sup_le (a := compactInductionSubmodule E (O i)) (c := (A i ⊔ cv X (D.U κ)).map (Submodule.subtype _))
        (fun x hx => ⟨⟨x, up hx⟩, Submodule.mem_sup_left hx, rfl⟩) (Submodule.span_le.2 ?_)
      rintro _ ⟨y, hy, h, hh, rfl⟩
      exact ⟨_, Submodule.mem_sup_right (action_sub_mem_coinvariantsKer hy ⟨h, up hh⟩), rfl⟩
    obtain ⟨x, a, b⟩ := this; exact Subtype.ext b ▸ a)
  refine ⟨N, fun y => ?_⟩
  have a0 : A 0 = ⊥ := eq_bot_iff.2 fun f hf => Subtype.ext (funext fun g => by_contra fun e => by
    simpa [O, WhittakerFunctionals.OO] using hf.2.2.2 g e)
  simpa [a0] using hp y (Submodule.mem_sup_left (by simpa [A, O, c.top] using L.mem_induced_iff_mem_compactInduction.1 y.2))
end AdmissibleField.JacquetModuleCentralElement
