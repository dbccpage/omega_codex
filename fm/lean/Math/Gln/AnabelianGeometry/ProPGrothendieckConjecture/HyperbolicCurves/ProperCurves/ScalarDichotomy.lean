import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.CocycleFamily

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem actionFixing_or_matricesSpanTop_offThinTorsion {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] (A : Cu X Q) {O : Subgroup Q} {h r : ℕ} {x : Ix h → Q} {i₀ : Ix h} {e₀ : Fin r → Ix h}
    (H : analyticCocycleFamilyData p O x i₀) (en : EnumeratesComplementOfPair₂ i₀ e₀) {F : Type} [Field F] [Algebra (AnalyticFunctionAlgebra₂ p O) F] [IsFractionRing (AnalyticFunctionAlgebra₂ p O) F] (σ : A.E → F ≃+* F) (m : A.E → GL (Fin r) F)
    (km : ∀ e, (∀ φ : AnalyticFunctionAlgebra₂ p O, ∃ φ' : AnalyticFunctionAlgebra₂ p O, σ e (algebraMap _ _ φ) = algebraMap _ _ φ' ∧ ∀ ψ ψ' : CharacterSpace₂ p O, (∀ u, ψ'.1 (e.1.2 u) = X.res e.1.1 • ψ.1 u) → φ'.1 ψ' = X.res e.1.1 • φ.1 ψ) ∧
      ∃ a : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O), (m e).1 = a.map (algebraMap _ _) ∧ ∀ ψ i j, (a i j).1 ψ = my O x i₀ e₀ e.1.2 ψ.1 i j)
    (D : ∀ S : Submodule F (Matrix (Fin r) (Fin r) F), 1 ∈ S → (∀ b c, b ∈ S → c ∈ S → b * c ∈ S) →
      (∀ᶠ e : A.E in ⨅ S : Finset X.Ω, 𝓟 {e | e.1.1 ∈ X.PointwiseFixingSubgroup S}, ∀ b ∈ S, (m e).1 * b.map (σ e) * (m e)⁻¹.1 ∈ S) → (∀ b ∈ S, ∃ f, ∀ i j, b i j = if i = j then f else 0) ∨ ∀ b, b ∈ S)
    (N : Subgroup (MulAut Q)) (tv : ∀ n ∈ N, IsTrivialOnHoms p O n) (nm : A.AutomorphismSubgroupCondition₂ O N) : (∀ n ∈ N, ActsByScalars p O n) ∨ HoldsOffThinTorsionSet (MatricesSpanTop (p := p) O x i₀ e₀ N) := by
  have ch := H.ch
  have := H.dm
  choose a ha using fun n : N => exists_analytic_matrix_eq_actionMatrix (e := e₀) H (tv n n.2)
  rcases Nat.eq_zero_or_pos r with rfl | r1
  · exact .inr (matricesSpanTop_offThinTorsion_of_generic_span H (N := N) (F := F) a ha fun b => Subsingleton.elim 0 b ▸ zero_mem _)
  have ex : ∀ a : Ix h, ∃ k, k ≠ a ∧ k ≠ a.swap := fun a => by
    by_contra! n
    have k := (en.2 _).1 ⟨⟨0, r1⟩, rfl⟩
    by_cases c : i₀ = a
    · exact k.2 (c ▸ n _ (c ▸ k.1))
    · have := n _ c
      subst this
      exact k.1 (n _ (by simpa using k.2))
  let w : Q → AnalyticFunctionAlgebra₂ p O := fun u => ⟨_, H.W u⟩
  have inj := IsFractionRing.injective (AnalyticFunctionAlgebra₂ p O) F
  have d0 : algebraMap _ F ((w (x i₀) - 1) ^ 2) ≠ 0 := by
    obtain ⟨ξ, k⟩ := H.d
    exact (map_ne_zero_iff _ inj).2 (pow_ne_zero _ fun e => k (sub_eq_zero.1 (congrFun (congrArg Subtype.val e) ξ)))
  have ms : ∀ (f : AnalyticFunctionAlgebra₂ p O) (b : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)), (f • b).map (algebraMap _ F) = algebraMap _ F f • b.map (algebraMap _ F) := fun f b => by ext; simp
  have tx : ∀ n ∈ N, ∀ (ψ : CharacterSpace₂ p O) u, ψ.1 (n u) = ψ.1 u := fun n k ψ => congrFun (character_comp_eq_of_tv H (tv n k) ψ)
  let S := Submodule.span F (Set.range fun n => (a n).map (algebraMap _ F))
  have s1 : 1 ∈ S := by
    have : a 1 = ((w (x i₀) - 1) ^ 2) • (1 : Matrix _ _ _) := matrix_ext_of_map_apply fun ψ => by
      rw [ha, matrix_map_eval_smul, Matrix.map_one _ rfl rfl]; exact actionMatrix_one_eq_smul_one H.U en ψ.2.1
    refine (S.smul_mem_iff d0).1 (Submodule.subset_span ⟨1, ?_⟩)
    simp only [this, ms, Matrix.map_one _ (map_zero _) (map_one _)]
  have sm : ∀ b c, b ∈ S → c ∈ S → b * c ∈ S := fun b c k l => by
    refine (?_ : S * S ≤ S) (Submodule.mul_mem_mul k l)
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨n, rfl⟩, _, ⟨n', rfl⟩, rfl⟩
    have : a n * a n' = ((w (x i₀) - 1) ^ 2) • a (n * n') := matrix_ext_of_map_apply fun ψ => by
      have := actionMatrix_mul_eq_smul_actionMatrix H.U en ch (tv n n.2).1 (tv n' n'.2).1 (dp_sym (tv n' n'.2).1) ψ.2.1
      rw [character_comp_eq_of_tv H (tv n n.2), tx n n.2] at this
      rw [matrix_map_eval_mul, matrix_map_eval_smul, ha, ha, ha]; exact this
    simp only [← Matrix.map_mul, this, ms]
    exact S.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  suffices sa : ∀ᶠ e : A.E in ⨅ S : Finset X.Ω, 𝓟 {e | e.1.1 ∈ X.PointwiseFixingSubgroup S}, ∀ b ∈ S, (m e).1 * b.map (σ e) * (m e)⁻¹.1 ∈ S by
    refine (D S s1 sm sa).imp (fun e n k => isContinuousActionFixing_of_scalar_off_wall H ex (tv n k) fun ψ o => ?_) fun e => matricesSpanTop_offThinTorsion_of_generic_span H (N := N) a ha e
    obtain ⟨f, e⟩ := e _ (show (a ⟨n, k⟩⁻¹).map (algebraMap _ F) ∈ S from Submodule.subset_span ⟨_, rfl⟩)
    have : a ⟨n, k⟩⁻¹ = a ⟨n, k⟩⁻¹ ⟨0, r1⟩ ⟨0, r1⟩ • (1 : Matrix _ _ _) := by
      have g : ∀ i j, algebraMap _ F (a ⟨n, k⟩⁻¹ i j) = if i = j then f else 0 := e
      ext1 i j
      apply inj
      rw [g, Matrix.smul_apply, smul_eq_mul, map_mul, g, if_pos rfl, Matrix.one_apply]
      split_ifs <;> simp
    have t := tv _ (inv_mem k)
    refine ⟨_, fun c z => coboundary_sub_smul_of_actionMatrix_scalar H.U en ch t.1 (dp_sym t.1) (character_comp_eq_of_tv H t ψ) o (a := (a ⟨n, k⟩⁻¹ ⟨0, r1⟩ ⟨0, r1⟩).1 ψ) ?_ z⟩
    refine (ha ⟨n, k⟩⁻¹ ψ).symm.trans ?_
    conv_lhs => rw [this, matrix_map_eval_smul, Matrix.map_one _ rfl rfl]
  clear D
  obtain ⟨T, fT, hT⟩ := nm
  refine mem_iInf_of_mem fT.toFinset (mem_principal.2 fun (e : A.E) he (b : Matrix _ _ F) hb => ?_)
  change (m e).1 * b.map (σ e) * (m e)⁻¹.1 ∈ S
  change b ∈ S at hb
  induction hb using Submodule.span_induction with
  | zero => simp
  | add b c _ _ k l => rw [Matrix.map_add _ (map_add _), mul_add, add_mul]; exact add_mem k l
  | smul f b _ k =>
    rw [show (f • b).map (σ e) = σ e f • b.map (σ e) by ext; simp, mul_smul_comm, smul_mul_assoc]
    exact S.smul_mem _ k
  | mem b k =>
    obtain ⟨n, rfl⟩ := k
    obtain ⟨⟨s, κ⟩, ga⟩ := e
    obtain ⟨q, qO, nq⟩ := hT s (by simpa using he) κ ga n n.2
    obtain ⟨k1, M, eM, hM⟩ := km ⟨⟨s, κ⟩, ga⟩
    choose τ t1 t2 using k1
    have kc : Continuous κ := ga.1
    have tn := tv n n.2
    have tq : IsTrivialOnHoms p O (MulAut.conj q) := ⟨by simp only [funext (MulAut.conj_apply q)]; fun_prop, fun l z u k => by
      rw [MulAut.conj_apply, (z.2.2.2 _ (mul_mem qO k) _ (inv_mem qO)).2, (z.2.2.2 _ qO _ k).2, (dp_inv z qO).2]; simp⟩
    have K : (((w (x i₀) - 1) ^ 2) * w q⁻¹) • (M * (a n).map τ) = ((w (κ (x i₀)) - 1) ^ 2) • (a ⟨_, nq⟩ * M) := matrix_ext_of_map_apply fun ψ => by
      let ξ : CharacterSpace₂ p O := ⟨fun u => galoisExtendCompletion (X.res s)⁻¹ (ψ.1 (κ u)), dp_z0 (dp_gal (galoisExtendCompletion_continuous _) (dp_comp ch kc ψ.2.1)), fun u k => (congrArg _ (ψ.2.2 _ (mt (ch κ kc u).1 k))).trans (map_zero _)⟩
      have e1 : (fun u => galoisExtendCompletion (X.res s) (ξ.1 u)) = ψ.1 ∘ κ := funext fun u => smul_inv_smul (X.res s) (ψ.1 (κ u))
      have e2 : ((a n).map τ).map (·.1 ψ) = my O x i₀ e₀ n (ψ.1 ∘ κ) := by
        ext i j
        rw [← e1, actionMatrix_ringHom_comp_character H.U ch tn.1 ξ.2.1 (galoisExtendCompletion_continuous _), ← ha]
        exact t2 _ ξ ψ fun u => (congrFun e1 u).symm
      have e3 : M.map (·.1 ψ) = my O x i₀ e₀ κ ψ.1 := by ext i j; exact hM ψ i j
      have e4 := actionMatrix_mul_eq_smul_actionMatrix H.U en ch (tv _ nq).1 kc (dp_sym kc) ψ.2.1
      have kn : Continuous (κ * n.1 : MulAut Q) := kc.comp tn.1
      rw [character_comp_eq_of_tv H (tv _ nq), tx _ nq, mul_assoc _ _ κ, inv_mul_cancel_right, my_conj_mul H.U ch kn (dp_sym kn) ψ.2.1 qO (character_comp_eq_of_tv H tq ψ)] at e4
      rw [matrix_map_eval_smul, matrix_map_eval_smul, matrix_map_eval_mul, matrix_map_eval_mul, e2, e3, ha, e4, actionMatrix_mul_eq_smul_actionMatrix H.U en ch kc tn.1 (dp_sym tn.1) ψ.2.1, smul_smul, smul_smul, smul_smul]
      congr 1
      simp [w]; ring
    have q0 : algebraMap _ F (((w (x i₀) - 1) ^ 2) * w q⁻¹) ≠ 0 := by
      obtain ⟨ξ, -⟩ := H.d
      rw [map_mul]
      exact mul_ne_zero d0 ((map_ne_zero_iff _ inj).2 fun e => left_ne_zero_of_mul_eq_one (dp_inv ξ.2.1 qO).1 (congrFun (congrArg Subtype.val e) ξ))
    have K' := congrArg (·.map (algebraMap _ F)) K
    simp only [ms, Matrix.map_mul] at K'
    have e5 : ((a n).map (algebraMap _ F)).map (σ ⟨⟨s, κ⟩, ga⟩) = ((a n).map τ).map (algebraMap _ F) := by ext i j; exact t1 _
    rw [← S.smul_mem_iff q0, e5, ← smul_mul_assoc]
    rw [← eM] at K'
    rw [K', smul_mul_assoc, Units.mul_inv_cancel_right]
    exact S.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
theorem properPointwiseDichotomy_of_stableSubalgebraDichotomy (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (rj : ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows) (q1 : ProPGrothendieck.HyperbolicCurves.Q1) (q3 : ProPGrothendieck.HyperbolicCurves.Q3) (di : ProPGrothendieck.HyperbolicCurves.StableSubalgebraDichotomy) : ProPGrothendieck.HyperbolicCurves.ProperPointwiseDichotomy := by
  obtain ⟨qe, qw, qv, qc, -⟩ := hB
  intro p _ Y S O h x hs ch X A tg cs ky r i e N en tv nm
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S qe qw qv qc hs ch (fun i j => (rj p Y S O h x hs ch X A i j).1) i
  have := H.dm
  obtain ⟨σ, m, km⟩ := q1 p Y S O h x hs ch X A r i e en
  exact actionFixing_or_matricesSpanTop_offThinTorsion A H en σ m km (scalar_or_full_matrix_dichotomy di _ (q3 p Y S O h x hs ch X A tg cs r i e σ m en km ky)) N tv nm
end ProPGrothendieck.HyperbolicCurves
