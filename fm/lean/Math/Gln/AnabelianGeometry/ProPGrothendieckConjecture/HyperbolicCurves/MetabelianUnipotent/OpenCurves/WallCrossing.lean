import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.ScalarDichotomy

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q} {n : MulAut Q}
  {R : CharacterSpace₂ p O → Prop} {F : Type} [Field F] {π : AnalyticFunctionAlgebra₂ p O →+* F} (H : dp_H p O x) (hπ : ∀ φ, π φ = 0 ↔ ∀ ψ, R ψ → φ.1 ψ = 0) (d0 : ∃ ψ, R ψ ∧ ψ.1 (x 0) ≠ 1)
include H hπ d0
theorem map_generator_value_sub_one_ne_zero : π (⟨_, H.W (x 0)⟩ - 1) ≠ 0 := fun o => d0.elim fun ξ k => k.2 (sub_eq_zero.1 ((hπ _).1 o ξ k.1))
theorem analytic_eq_zero_of_eq_zero_off_wall₂ {φ : CharacterSpace₂ p O → ℂ_[p]} (m : φ ∈ AnalyticFunctionAlgebra₂ p O) (z : ∀ ψ : CharacterSpace₂ p O, R ψ → ψ.1 (x 0) ≠ 1 → φ ψ = 0) : ∀ ψ, R ψ → φ ψ = 0 := by
  refine (hπ ⟨φ, m⟩).1 ((mul_eq_zero.1 ((map_mul π _ _).symm.trans ((hπ _).2 fun ψ d => ?_))).resolve_left (map_generator_value_sub_one_ne_zero H hπ d0))
  by_cases e : ψ.1 (x 0) = 1
  · simp [e]
  · simp [z ψ d e]
theorem scalar_on_cohomology_across_wall₂ (r1 : 1 ≤ r) (t : IsTrivialOnHoms p O n) (h : ∀ ψ : CharacterSpace₂ p O, R ψ → ψ.1 (x 0) ≠ 1 → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (c ∘ n - a • c)) :
    ∀ ψ : CharacterSpace₂ p O, R ψ → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (c ∘ n - a • c) := by
  intro ψ hψ
  have nx := fun i => (H.ch n t.1 _).2 (H.U.1 i)
  by_cases e : ∀ i, ψ.1 (x i) = 1
  · have o : ∀ u ∈ O, ψ.1 u = 1 := fun u m => sub_eq_zero.1 (dp_ext H.U (dp_bd ψ.2.1) ψ.2.1 (fun i => by simp [e]) m)
    refine ⟨1, fun c z => ⟨0, fun u m => ?_⟩⟩
    simpa [sub_eq_zero] using t.2 c ⟨continuousOn_const, z.2.1, rfl, fun a k b l => ⟨by simp, by simpa [o a k] using (z.2.2.2 a k b l).2⟩⟩ u m
  obtain ⟨i, e⟩ := not_forall.1 e
  have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨k, ki⟩ := exists_ne i
  let D : Fin (r + 1) → CharacterSpace₂ p O → ℂ_[p] := fun j => (fun ψ => ψ.1 (x j)) - 1
  let E : (Fin (r + 1) → ℂ_[p]) → Fin (r + 1) → CharacterSpace₂ p O → ℂ_[p] := fun w j ψ => ec O x ψ.1 w (n (x j))
  let ν := D i * E (Pi.single k 1) k - D k * E (Pi.single k 1) i
  have dm : ∀ j, D j ∈ AnalyticFunctionAlgebra₂ p O := fun j => sub_mem (H.W _) (one_mem _)
  have em : ∀ w j, E w j ∈ AnalyticFunctionAlgebra₂ p O := fun w j => cocycle_value_mem_analyticFunctionAlgebra H w (nx j)
  have nm : ν ∈ AnalyticFunctionAlgebra₂ p O := sub_mem (mul_mem (dm _) (em _ _)) (mul_mem (dm _) (em _ _))
  have K : ∀ w j ξ, R ξ → (D i * (D i * E w j - w j • ν) - D j * (D i * E w i - w i • ν)) ξ = 0 := fun w j => by
    refine analytic_eq_zero_of_eq_zero_off_wall₂ H hπ d0 (sub_mem (mul_mem (dm _) (sub_mem (mul_mem (dm _) (em _ _)) ((AnalyticFunctionAlgebra₂ p O).smul_mem nm _))) (mul_mem (dm _) (sub_mem (mul_mem (dm _) (em _ _)) ((AnalyticFunctionAlgebra₂ p O).smul_mem nm _)))) fun ξ d o => ?_
    obtain ⟨a, f⟩ := h ξ d o
    have g : ∀ w, ∃ b, ∀ j, E w j ξ = a * w j + b * D j ξ := fun w => (f _ (H.U.2 _ w ξ.2.1).1).imp fun b l j => by
      have := l _ (H.U.1 j)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dp_val H.U ξ.2.1] at this
      exact eq_add_of_sub_eq' this
    obtain ⟨b, g1⟩ := g w
    obtain ⟨b', g2⟩ := g (Pi.single k 1)
    simp only [ν, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, g1, g2, Pi.single_eq_same, Pi.single_eq_of_ne ki.symm]
    ring
  have n' : D i ψ ≠ 0 := sub_ne_zero.2 e
  refine ⟨ν ψ / D i ψ, fun c z => coboundary_of_proportional_on_basis H.U (by convert dp_lin 1 (ν ψ / D i ψ) (character_comp_of_isTrivialOnHoms H t ψ ▸ dp_comp H.ch t.1 z) z using 1; ext; simp) i e fun j => ?_⟩
  have l : ∀ j, c (n (x j)) = E (c ∘ x) j ψ := fun j => (H.U.2 _ _ ψ.2.1).2.2 c z rfl (nx j)
  have := K (c ∘ x) j ψ hψ
  change D i ψ * _ = D j ψ * _
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, l] at this ⊢
  field_simp
  linear_combination this
theorem exists_analytic_nonvanishing_of_span_top (fr : ∀ f, ∃ a b, π b ≠ 0 ∧ π a = π b * f) {N : Set (MulAut Q)} (a : N → Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)) (ha : ∀ n ψ, (a n).map (·.1 ψ) = mx O x n ψ.1)
    (hh : ∀ b, b ∈ Submodule.span F (Set.range fun n => (a n).map π)) : ∃ δ ∈ AnalyticFunctionAlgebra₂ p O, (∃ ψ, R ψ ∧ δ ψ ≠ 0) ∧ ∀ ψ, R ψ → δ ψ ≠ 0 → AutomorphismSetConditionAt O x N ψ := by
  have k : ∀ b ∈ Submodule.span F (Set.range fun n => (a n).map π), ∃ t, π t ≠ 0 ∧ ∃ c : Matrix _ _ (AnalyticFunctionAlgebra₂ p O), (∀ j k, π (c j k) = π t * b j k) ∧
      ∀ ζ : CharacterSpace₂ p O, c.map (·.1 ζ) ∈ Submodule.span ℂ_[p] ((mx O x · ζ.1) '' N) := fun b m => by
    induction m using Submodule.span_induction with
    | mem b m => obtain ⟨n, rfl⟩ := m; exact ⟨1, by simp, a n, by simp, fun ζ => Submodule.subset_span ⟨n, n.2, (ha n ζ).symm⟩⟩
    | zero => exact ⟨1, by simp, 0, by simp, fun ζ => zero_mem _⟩
    | add b c _ _ k l =>
      obtain ⟨t, t0, b, u, k⟩ := k
      obtain ⟨t', t1, c, v, l⟩ := l
      exact ⟨t * t', by simp [t0, t1], t' • b + t • c, fun j k => by simp [u, v]; ring, fun ζ => add_mem (Submodule.smul_mem _ (t'.1 ζ) (k ζ)) (Submodule.smul_mem _ (t.1 ζ) (l ζ))⟩
    | smul f b _ k =>
      obtain ⟨t, t0, b, u, k⟩ := k
      obtain ⟨g, t', t1, v⟩ := fr f
      exact ⟨t * t', by simp [t0, t1], g • b, fun j k => by simp [u, v]; ring, fun ζ => Submodule.smul_mem _ (g.1 ζ) (k ζ)⟩
  choose t t0 c f g using fun i : Fin r × Fin r => k _ (hh (Matrix.single i.1 i.2 1))
  let δ : AnalyticFunctionAlgebra₂ p O := (⟨_, H.W (x 0)⟩ - 1) * ∏ i, t i
  have ev : ∀ ζ, δ.1 ζ = (ζ.1 (x 0) - 1) * ∏ i, (t i).1 ζ := fun ζ => by simp [δ]
  refine ⟨δ, δ.2, ?_, fun ζ d e => ?_⟩
  · by_contra! o
    have := (hπ δ).2 o
    rw [map_mul, map_prod] at this
    exact mul_ne_zero (map_generator_value_sub_one_ne_zero H hπ d0) (Finset.prod_ne_zero_iff.2 fun i _ => t0 i) this
  rw [ev, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at e
  refine ⟨sub_ne_zero.1 e.1, eq_top_iff.2 fun b _ => ?_⟩
  rw [Matrix.matrix_eq_sum_single b]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  convert Submodule.smul_mem _ (b i j / (t (i, j)).1 ζ) (g (i, j) ζ) using 1
  ext i' j'
  have n := e.2 (i, j) (Finset.mem_univ _)
  have u := f (i, j) i' j'
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply] at u ⊢
  split_ifs at u ⊢
  · rw [show (c (i, j) i' j').1 ζ = (t (i, j)).1 ζ from sub_eq_zero.1 ((hπ (_ - _)).1 (by rw [map_sub, u, mul_one, sub_self]) ζ d)]; simp [n]
  · rw [(hπ _).1 (u.trans (mul_zero _)) ζ d, smul_zero]
end
theorem scalar_on_cohomology_or_exists_analytic {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] (A : Cu X Q) {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q}
    (H : dp_H p O x) (r1 : 1 ≤ r) {F : Type} [Field F] {R : CharacterSpace₂ p O → Prop} {π : AnalyticFunctionAlgebra₂ p O →+* F} (hπ : ∀ φ, π φ = 0 ↔ ∀ ψ, R ψ → φ.1 ψ = 0) (d1 : ∃ ψ, R ψ ∧ ψ.1 (x 0) ≠ 1)
    (fr : ∀ f, ∃ a b, π b ≠ 0 ∧ π a = π b * f) (σ : A.E → F ≃+* F) (m : A.E → GL (Fin r) F)
    (km : ∀ e, (∀ φ : AnalyticFunctionAlgebra₂ p O, ∃ φ' : AnalyticFunctionAlgebra₂ p O, σ e (π φ) = π φ' ∧ ∀ ψ ψ' : CharacterSpace₂ p O, (∀ u, ψ'.1 (e.1.2 u) = X.res e.1.1 • ψ.1 u) → φ'.1 ψ' = X.res e.1.1 • φ.1 ψ) ∧
      ∃ a : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O), (m e).1 = a.map π ∧ ∀ ψ i j, (a i j).1 ψ = mx O x e.1.2 ψ.1 i j)
    (D : ∀ S : Submodule F (Matrix (Fin r) (Fin r) F), 1 ∈ S → (∀ b c, b ∈ S → c ∈ S → b * c ∈ S) →
      (∀ᶠ e : A.E in ⨅ S : Finset X.Ω, 𝓟 {e | e.1.1 ∈ X.PointwiseFixingSubgroup S}, ∀ b ∈ S, (m e).1 * b.map (σ e) * (m e)⁻¹.1 ∈ S) → (∀ b ∈ S, ∃ f, ∀ i j, b i j = if i = j then f else 0) ∨ ∀ b, b ∈ S)
    (N : Subgroup (MulAut Q)) (tv : ∀ n ∈ N, IsTrivialOnHoms p O n) (nm : A.AutomorphismSubgroupCondition₂ O N) : (∀ n ∈ N, ∀ ψ : CharacterSpace₂ p O, R ψ → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (c ∘ n - a • c)) ∨
      ∃ δ ∈ AnalyticFunctionAlgebra₂ p O, (∃ ψ, R ψ ∧ δ ψ ≠ 0) ∧ ∀ ψ, R ψ → δ ψ ≠ 0 → AutomorphismSetConditionAt O x N ψ := by
  have ch := H.ch
  choose a ha using fun n : N => dp_mat H (tv n n.2)
  let w : Q → AnalyticFunctionAlgebra₂ p O := fun u => ⟨_, H.W u⟩
  have d0 : π (w (x 0) - 1) ≠ 0 := map_generator_value_sub_one_ne_zero H hπ d1
  have ms : ∀ (f : AnalyticFunctionAlgebra₂ p O) (b : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)), (f • b).map π = π f • b.map π := fun f b => by ext; simp
  have tx : ∀ n ∈ N, ∀ (ψ : CharacterSpace₂ p O) u, ψ.1 (n u) = ψ.1 u := fun n k ψ => congrFun (character_comp_of_isTrivialOnHoms H (tv n k) ψ)
  let S := Submodule.span F (Set.range fun n => (a n).map π)
  have s1 : 1 ∈ S := by
    have : a 1 = (w (x 0) - 1) • (1 : Matrix _ _ _) := matrix_ext_of_map_apply fun ψ => by
      rw [ha, matrix_map_eval_smul, Matrix.map_one _ rfl rfl]; exact dp_id H.U ψ.2.1
    refine (S.smul_mem_iff d0).1 (Submodule.subset_span ⟨1, ?_⟩)
    simp only [this, ms, Matrix.map_one _ (map_zero _) (map_one _)]
  have sm : ∀ b c, b ∈ S → c ∈ S → b * c ∈ S := fun b c k l => by
    refine (?_ : S * S ≤ S) (Submodule.mul_mem_mul k l)
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨n, rfl⟩, _, ⟨n', rfl⟩, rfl⟩
    have : a n * a n' = (w (x 0) - 1) • a (n * n') := matrix_ext_of_map_apply fun ψ => by
      have := dp_mul H.U ch (tv n n.2).1 (tv n' n'.2).1 (dp_sym (tv n' n'.2).1) ψ.2.1
      rw [character_comp_of_isTrivialOnHoms H (tv n n.2), tx n n.2] at this
      rw [matrix_map_eval_mul, matrix_map_eval_smul, ha, ha, ha]; exact this
    simp only [← Matrix.map_mul, this, ms]
    exact S.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  suffices sa : ∀ᶠ e : A.E in ⨅ S : Finset X.Ω, 𝓟 {e | e.1.1 ∈ X.PointwiseFixingSubgroup S}, ∀ b ∈ S, (m e).1 * b.map (σ e) * (m e)⁻¹.1 ∈ S by
    refine (D S s1 sm sa).imp (fun e n k => scalar_on_cohomology_across_wall₂ H hπ d1 r1 (tv n k) fun ψ d o => ?_) fun e => exists_analytic_nonvanishing_of_span_top H hπ d1 fr (N := N) a ha e
    obtain ⟨f, e⟩ := e _ (show (a ⟨n, k⟩⁻¹).map π ∈ S from Submodule.subset_span ⟨_, rfl⟩)
    have g : ∀ i j, π (a ⟨n, k⟩⁻¹ i j) = if i = j then f else 0 := e
    have t := tv _ (inv_mem k)
    refine ⟨_, fun c z => dp_sc H.U ch t.1 (dp_sym t.1) (character_comp_of_isTrivialOnHoms H t ψ) o (a := (a ⟨n, k⟩⁻¹ ⟨0, r1⟩ ⟨0, r1⟩).1 ψ) ?_ z⟩
    refine (ha ⟨n, k⟩⁻¹ ψ).symm.trans ?_
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs with c
    · exact (sub_eq_zero.1 ((hπ (_ - _)).1 (by rw [map_sub, g, g, if_pos c, if_pos rfl, sub_self]) ψ d)).trans (mul_one _).symm
    · exact ((hπ _).1 ((g i j).trans (if_neg c)) ψ d).trans (smul_zero _).symm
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
    have K : ((w (x 0) - 1) * w q⁻¹) • (M * (a n).map τ) = (w (κ (x 0)) - 1) • (a ⟨_, nq⟩ * M) := matrix_ext_of_map_apply fun ψ => by
      let ξ : CharacterSpace₂ p O := ⟨fun u => galoisExtendCompletion (X.res s)⁻¹ (ψ.1 (κ u)), dp_z0 (dp_gal (galoisExtendCompletion_continuous _) (dp_comp ch kc ψ.2.1)), fun u k => (congrArg _ (ψ.2.2 _ (mt (ch κ kc u).1 k))).trans (map_zero _)⟩
      have e1 : (fun u => galoisExtendCompletion (X.res s) (ξ.1 u)) = ψ.1 ∘ κ := funext fun u => smul_inv_smul (X.res s) (ψ.1 (κ u))
      have e2 : ((a n).map τ).map (·.1 ψ) = mx O x n (ψ.1 ∘ κ) := by
        ext i j
        rw [← e1, actionMatrix_ringHom_comp H.U ch tn.1 ξ.2.1 (galoisExtendCompletion_continuous _), ← ha]
        exact t2 _ ξ ψ fun u => (congrFun e1 u).symm
      have e3 : M.map (·.1 ψ) = mx O x κ ψ.1 := by ext i j; exact hM ψ i j
      have e4 := dp_mul H.U ch (tv _ nq).1 kc (dp_sym kc) ψ.2.1
      have kn : Continuous (κ * n.1 : MulAut Q) := kc.comp tn.1
      rw [character_comp_of_isTrivialOnHoms H (tv _ nq), tx _ nq, mul_assoc _ _ κ, inv_mul_cancel_right, actionMatrix_conj_mul H.U ch kn (dp_sym kn) ψ.2.1 qO (character_comp_of_isTrivialOnHoms H tq ψ)] at e4
      rw [matrix_map_eval_smul, matrix_map_eval_smul, matrix_map_eval_mul, matrix_map_eval_mul, e2, e3, ha, e4, dp_mul H.U ch kc tn.1 (dp_sym tn.1) ψ.2.1, smul_smul, smul_smul, smul_smul]
      congr 1
      simp [w]; ring
    have q0 : π ((w (x 0) - 1) * w q⁻¹) ≠ 0 := by
      obtain ⟨ξ, d, -⟩ := d1
      rw [map_mul]
      exact mul_ne_zero d0 fun e => left_ne_zero_of_mul_eq_one (dp_inv ξ.2.1 qO).1 ((hπ _).1 e ξ d)
    have K' := congrArg (·.map π) K
    simp only [ms, Matrix.map_mul] at K'
    have e5 : ((a n).map π).map (σ ⟨⟨s, κ⟩, ga⟩) = ((a n).map τ).map π := by ext i j; exact t1 _
    rw [← S.smul_mem_iff q0, e5, ← smul_mul_assoc]
    rw [← eM] at K'
    rw [K', smul_mul_assoc, Units.mul_inv_cancel_right]
    exact S.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
end ProPGrothendieck.HyperbolicCurves
