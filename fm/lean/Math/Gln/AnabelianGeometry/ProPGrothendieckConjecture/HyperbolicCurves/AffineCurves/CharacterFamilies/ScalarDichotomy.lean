import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.MatrixFamily

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q}
theorem matrix_ext_of_map_apply {a b : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)} (h : ∀ ψ, a.map (·.1 ψ) = b.map (·.1 ψ)) : a = b := by
  ext i j ψ; exact congrFun (congrFun (h ψ) i) j
theorem matrix_map_eval_mul (a b : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)) (ψ) : (a * b).map (·.1 ψ) = a.map (·.1 ψ) * b.map (·.1 ψ) :=
  Matrix.map_mul (f := (Pi.evalAlgHom ℂ_[p] (fun _ => ℂ_[p]) ψ).comp (AnalyticFunctionAlgebra₂ p O).val)
theorem matrix_map_eval_smul (f : AnalyticFunctionAlgebra₂ p O) (a : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)) (ψ) : (f • a).map (·.1 ψ) = f.1 ψ • a.map (·.1 ψ) := rfl
theorem dp_top (H : dp_H p O x) {N : Set (MulAut Q)} (a : N → Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)) (ha : ∀ n ψ, (a n).map (·.1 ψ) = mx O x n ψ.1) {F : Type} [Field F] [Algebra (AnalyticFunctionAlgebra₂ p O) F] [IsFractionRing (AnalyticFunctionAlgebra₂ p O) F]
    (h : ∀ b, b ∈ Submodule.span F (Set.range fun n => (a n).map (algebraMap _ F))) : HoldsOffThinTorsionSet (AutomorphismSetConditionAt (p := p) O x N) := by
  have := H.dm
  have k : ∀ b ∈ Submodule.span (AnalyticFunctionAlgebra₂ p O) (Set.range fun n => (a n).map (algebraMap _ F)), ∃ c : Matrix _ _ (AnalyticFunctionAlgebra₂ p O), c.map (algebraMap _ F) = b ∧
      ∀ ζ : CharacterSpace₂ p O, c.map (·.1 ζ) ∈ Submodule.span ℂ_[p] ((mx O x · ζ.1) '' N) := fun b m => by
    induction m using Submodule.span_induction with
    | mem b m => obtain ⟨n, rfl⟩ := m; exact ⟨a n, rfl, fun ζ => Submodule.subset_span ⟨n, n.2, (ha n ζ).symm⟩⟩
    | zero => exact ⟨0, by simp, fun ζ => zero_mem _⟩
    | add b c _ _ k l =>
      obtain ⟨b, rfl, k⟩ := k
      obtain ⟨c, rfl, l⟩ := l
      exact ⟨b + c, by ext; simp, fun ζ => add_mem (k ζ) (l ζ)⟩
    | smul f b _ k =>
      obtain ⟨b, rfl, k⟩ := k
      exact ⟨f • b, by ext; rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def, Matrix.map_apply], fun ζ => Submodule.smul_mem _ (f.1 ζ) (k ζ)⟩
  choose t ht using fun i : Fin r × Fin r => multiple_mem_span_of_mem_localization_span (nonZeroDivisors (AnalyticFunctionAlgebra₂ p O)) F _ _ (h (Matrix.single i.1 i.2 1))
  let δ : AnalyticFunctionAlgebra₂ p O := ⟨_, sub_mem (H.W (x 0)) (one_mem _)⟩ * ∏ i, (t i).1
  have ev : ∀ ζ, δ.1 ζ = (ζ.1 (x 0) - 1) * ∏ i, (t i).1.1 ζ := fun ζ => by simp [δ]
  refine ⟨δ, δ.2, fun e => ?_, fun ζ _ e => ?_⟩
  · obtain ⟨ξ, k⟩ := H.d
    exact mul_ne_zero (fun e => k (sub_eq_zero.1 (congrFun (congrArg Subtype.val e) ξ))) (Finset.prod_ne_zero_iff.2 fun i _ => nonZeroDivisors.coe_ne_zero (t i)) (Subtype.ext e : δ = 0)
  rw [ev, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at e
  refine ⟨sub_ne_zero.1 e.1, eq_top_iff.2 fun b _ => ?_⟩
  rw [Matrix.matrix_eq_sum_single b]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  obtain ⟨c, f, g⟩ := k _ (ht (i, j))
  obtain rfl : c = Matrix.single i j (t (i, j)).1 := by
    ext1 i' j'
    apply IsFractionRing.injective (AnalyticFunctionAlgebra₂ p O) F
    have := congrFun (congrFun f i') j'
    simp only [Matrix.map_apply, Submonoid.smul_def, Matrix.smul_apply, Matrix.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp [Algebra.smul_def]
  convert Submodule.smul_mem _ (b i j / (t (i, j)).1.1 ζ) (g ζ) using 1
  ext i' j'
  have := e.2 (i, j) (Finset.mem_univ _)
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
  split_ifs <;> simp [this]
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
omit [IsTopologicalGroup Q] in
theorem dp_sym {κ : MulAut Q} (k : Continuous κ) : Continuous κ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) k
theorem dp_h [TotallyDisconnectedSpace Q] (ec' : CharactersCocyclesFromValues) (wa : RingLawsAndGerms) (cn : FreeLineConnected) (hp : p ≠ 2) (ch : SubgroupLayerCondition O) (r1 : 1 ≤ r) (fr : Fr p O x)
    (R : ∀ j u, u ∈ O → (fun ψ : CharacterSpace₂ p O => ec O x ψ.1 (Pi.single j 1) u) ∈ AnalyticFunctionAlgebra₂ p O) : dp_H p O x := by
  classical
  obtain ⟨e1, -, ⟨l, hb, fe⟩, e4, -⟩ := ec' p Q O r x hp r1 fr
  have W := (wa p Q O r x hp r1 fr).1
  obtain ⟨c1, -, c3⟩ := cn p Q O r x hp r1 fr
  refine ⟨⟨fun i => by obtain ⟨z, e, -⟩ := fr.2.2; exact e i ▸ (z i).2, fun ψ w z => ⟨(e4 ψ w z).1, (e4 ψ w z).2.1, fun c a b => ((e4 ψ w z).2.2.2 ψ c a rfl b).2⟩⟩, ch, W, R, fun u m k ψ => ?_, ?_, c1⟩
  · let ζ : CharacterSpace₂ p O := ⟨fun u => if u ∈ O then 1 else 0, ⟨continuousOn_const.congr fun u (m : u ∈ O) => if_pos m, continuousOn_const, if_pos O.one_mem, fun a m b n => by simp [m, n, mul_mem]⟩, fun u m => if_neg m⟩
    have := c3 l hb fe _ (sub_mem (W u) (one_mem _)) ζ ⟨0, fun u m => by simp [ζ, m]⟩ ⟨⟨0, fun k => by simp⟩, fun z ξ _ e => by simp [sv, e u m, ζ, m, k l hb.1]⟩
    exact sub_eq_zero.1 (congrFun this ψ)
  · obtain ⟨z, z0, z1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
    obtain ⟨ψ, e⟩ := (e1 fun _ => 1 + z).1 fun _ => by simpa using z1
    exact ⟨ψ, by simpa [show ψ.1 (x 0) = 1 + z from congrFun e 0] using z0⟩
end
theorem scalar_or_full_matrix_dichotomy (di : StableSubalgebraDichotomy) {C : Type} [Field C] [CharZero C] {r : ℕ} (K : DichotomyData C r) (h : K.Ok) (S : Submodule K.F (Matrix (Fin r) (Fin r) K.F)) (s1 : 1 ∈ S) (sm : ∀ b c, b ∈ S → c ∈ S → b * c ∈ S) (sa : K.IsEventuallyStableMatrixSpace S) :
    (∀ b ∈ S, ∃ f, ∀ i j, b i j = if i = j then f else 0) ∨ ∀ b, b ∈ S :=
  (di C r K h (S.toSubalgebra s1 sm) sa).imp (fun e b m => by
    obtain ⟨f, rfl⟩ := Algebra.mem_bot.1 (e.le (show b ∈ S.toSubalgebra s1 sm from m))
    exact ⟨f, fun i j => rfl⟩) fun e b => (e.ge trivial : b ∈ S.toSubalgebra s1 sm)
theorem dp_main {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] (A : Cu X Q) {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q}
    (H : dp_H p O x) (r1 : 1 ≤ r) {F : Type} [Field F] [Algebra (AnalyticFunctionAlgebra₂ p O) F] [IsFractionRing (AnalyticFunctionAlgebra₂ p O) F] (σ : A.E → F ≃+* F) (m : A.E → GL (Fin r) F)
    (km : ∀ e, (∀ φ : AnalyticFunctionAlgebra₂ p O, ∃ φ' : AnalyticFunctionAlgebra₂ p O, σ e (algebraMap _ _ φ) = algebraMap _ _ φ' ∧ ∀ ψ ψ' : CharacterSpace₂ p O, (∀ u, ψ'.1 (e.1.2 u) = X.res e.1.1 • ψ.1 u) → φ'.1 ψ' = X.res e.1.1 • φ.1 ψ) ∧
      ∃ a : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O), (m e).1 = a.map (algebraMap _ _) ∧ ∀ ψ i j, (a i j).1 ψ = mx O x e.1.2 ψ.1 i j)
    (D : ∀ S : Submodule F (Matrix (Fin r) (Fin r) F), 1 ∈ S → (∀ b c, b ∈ S → c ∈ S → b * c ∈ S) →
      (∀ᶠ e : A.E in ⨅ S : Finset X.Ω, 𝓟 {e | e.1.1 ∈ X.PointwiseFixingSubgroup S}, ∀ b ∈ S, (m e).1 * b.map (σ e) * (m e)⁻¹.1 ∈ S) → (∀ b ∈ S, ∃ f, ∀ i j, b i j = if i = j then f else 0) ∨ ∀ b, b ∈ S)
    (N : Subgroup (MulAut Q)) (tv : ∀ n ∈ N, IsTrivialOnHoms p O n) (nm : A.AutomorphismSubgroupCondition₂ O N) : (∀ n ∈ N, ActsByScalars p O n) ∨ HoldsOffThinTorsionSet (AutomorphismSetConditionAt (p := p) O x N) := by
  have ch := H.ch
  have := H.dm
  choose a ha using fun n : N => dp_mat H (tv n n.2)
  let w : Q → AnalyticFunctionAlgebra₂ p O := fun u => ⟨_, H.W u⟩
  have inj := IsFractionRing.injective (AnalyticFunctionAlgebra₂ p O) F
  have d0 : algebraMap _ F (w (x 0) - 1) ≠ 0 := by
    obtain ⟨ξ, k⟩ := H.d
    exact (map_ne_zero_iff _ inj).2 fun e => k (sub_eq_zero.1 (congrFun (congrArg Subtype.val e) ξ))
  have ms : ∀ (f : AnalyticFunctionAlgebra₂ p O) (b : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)), (f • b).map (algebraMap _ F) = algebraMap _ F f • b.map (algebraMap _ F) := fun f b => by ext; simp
  have tx : ∀ n ∈ N, ∀ (ψ : CharacterSpace₂ p O) u, ψ.1 (n u) = ψ.1 u := fun n k ψ => congrFun (character_comp_of_isTrivialOnHoms H (tv n k) ψ)
  let S := Submodule.span F (Set.range fun n => (a n).map (algebraMap _ F))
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
    refine (D S s1 sm sa).imp (fun e n k => dp_wall H r1 (tv n k) fun ψ o => ?_) fun e => dp_top H (N := N) a ha e
    obtain ⟨f, e⟩ := e _ (show (a ⟨n, k⟩⁻¹).map (algebraMap _ F) ∈ S from Submodule.subset_span ⟨_, rfl⟩)
    have : a ⟨n, k⟩⁻¹ = a ⟨n, k⟩⁻¹ ⟨0, r1⟩ ⟨0, r1⟩ • (1 : Matrix _ _ _) := by
      have g : ∀ i j, algebraMap _ F (a ⟨n, k⟩⁻¹ i j) = if i = j then f else 0 := e
      ext1 i j
      apply inj
      rw [g, Matrix.smul_apply, smul_eq_mul, map_mul, g, if_pos rfl, Matrix.one_apply]
      split_ifs <;> simp
    have t := tv _ (inv_mem k)
    refine ⟨_, fun c z => dp_sc H.U ch t.1 (dp_sym t.1) (character_comp_of_isTrivialOnHoms H t ψ) o (a := (a ⟨n, k⟩⁻¹ ⟨0, r1⟩ ⟨0, r1⟩).1 ψ) ?_ z⟩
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
    have q0 : algebraMap _ F ((w (x 0) - 1) * w q⁻¹) ≠ 0 := by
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
theorem dp_of (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (ri : RowsStatement) (k1 : K1) (k3 : K3) (di : StableSubalgebraDichotomy) : PointwiseDichotomy := by
  obtain ⟨ec', wa, -, -, cn, -⟩ := hP
  intro p _ X hp Q _ _ _ _ _ _ A tg na cs
  obtain ⟨N₀, h3⟩ := k3 p X hp Q A tg na cs
  refine ⟨N₀, fun O le r x ch r1 fr ky N tv nm => ?_⟩
  have H := dp_h ec' wa cn hp ch r1 fr (ri p X hp Q A O r x r1 fr).1
  have := H.dm
  obtain ⟨σ, m, km⟩ := k1 p X hp Q A O r x r1 fr ch
  exact dp_main A H r1 σ m km (scalar_or_full_matrix_dichotomy di _ (h3 O le r x ch r1 fr σ m km ky)) N tv nm
end ProPGrothendieck.HyperbolicCurves
