import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.CoboundaryCriterion

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h r : ℕ} {x : Ix h → Q} {i : Ix h} {e : Fin r → Ix h} {n : MulAut Q}
variable (p O x i) in
structure analyticCocycleFamilyData : Prop where
  U : cocyclesDeterminedByValues₂ p O x
  ch : SubgroupLayerCondition O
  W : ∀ u, (fun ψ : CharacterSpace₂ p O => ψ.1 u) ∈ AnalyticFunctionAlgebra₂ p O
  R : ∀ i j u, u ∈ O → (fun ψ : CharacterSpace₂ p O => kc O x i ψ.1 j u) ∈ AnalyticFunctionAlgebra₂ p O
  T : ∀ u ∈ O, (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l → l u = 0) → ∀ ψ : CharacterSpace₂ p O, ψ.1 u = 1
  d : ∃ ψ : CharacterSpace₂ p O, ψ.1 (x i) ≠ 1
  dm : IsDomain (AnalyticFunctionAlgebra₂ p O)
variable (H : analyticCocycleFamilyData p O x i)
include H
theorem character_comp_eq_of_tv (t : IsTrivialOnHoms p O n) (ψ : CharacterSpace₂ p O) : ψ.1 ∘ n = ψ.1 := by
  ext u
  by_cases m : u ∈ O
  · have k := (H.ch n t.1 u).2 m
    have := H.T _ (mul_mem (inv_mem m) k) (fun l z => by rw [(z.2.2.2 _ (inv_mem m) _ k).2, (dp_inv z m).2, t.2 l z u m]; simp) ψ
    rw [(ψ.2.1.2.2.2 _ (inv_mem m) _ k).1] at this
    have e := (dp_inv ψ.2.1 m).1
    change ψ.1 (n u) = _
    linear_combination ψ.1 u * this - ψ.1 (n u) * e
  · exact (ψ.2.2 _ (mt (H.ch n t.1 u).1 m)).trans (ψ.2.2 _ m).symm
theorem analytic_eq_zero_of_vanish_off_character_eq_one {φ : CharacterSpace₂ p O → ℂ_[p]} (m : φ ∈ AnalyticFunctionAlgebra₂ p O) (z : ∀ ψ : CharacterSpace₂ p O, ψ.1 (x i) ≠ 1 → φ ψ = 0) : φ = 0 := by
  have := H.dm
  obtain ⟨ξ, k⟩ := H.d
  have : (⟨_, sub_mem (H.W (x i)) (one_mem _)⟩ : AnalyticFunctionAlgebra₂ p O) * ⟨φ, m⟩ = 0 := Subtype.ext (funext fun ψ => by
    by_cases e : ψ.1 (x i) = 1
    · simp [e]
    · simp [z ψ e])
  exact congrArg Subtype.val ((mul_eq_zero.1 this).resolve_left fun e => k (sub_eq_zero.1 (congrFun (congrArg Subtype.val e) ξ)))
theorem isContinuousActionFixing_of_scalar_off_wall (ex : ∀ a : Ix h, ∃ k, k ≠ a ∧ k ≠ a.swap) (t : IsTrivialOnHoms p O n) (hh : ∀ ψ : CharacterSpace₂ p O, ψ.1 (x i) ≠ 1 → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (c ∘ n - a • c)) : ActsByScalars p O n := by
  intro ψ
  have nx := fun i => (H.ch n t.1 _).2 (H.U.m i)
  by_cases e : ∀ i, ψ.1 (x i) = 1
  · have o : ∀ u ∈ O, ψ.1 u = 1 := fun u m => sub_eq_zero.1 (H.U.ex (dp_bd ψ.2.1) ψ.2.1 (fun i => by simp [e]) m)
    refine ⟨1, fun c z => ⟨0, fun u m => ?_⟩⟩
    simpa [sub_eq_zero] using t.2 c ⟨continuousOn_const, z.2.1, rfl, fun a k b l => ⟨by simp, by simpa [o a k] using (z.2.2.2 a k b l).2⟩⟩ u m
  obtain ⟨a, e⟩ := not_forall.1 e
  obtain ⟨k, k1, k2⟩ := ex a
  let D : Ix h → CharacterSpace₂ p O → ℂ_[p] := fun j => (fun ψ => ψ.1 (x j)) - 1
  let E : Ix h → Ix h → CharacterSpace₂ p O → ℂ_[p] := fun m j ψ => kc O x a ψ.1 m (n (x j))
  let G : Ix h → Ix h → CharacterSpace₂ p O → ℂ_[p] := fun m j ψ => kc O x a ψ.1 m (x j)
  let ν := D a * E k k.swap - D k.swap * E k a
  let μ := D a * G k k.swap - D k.swap * G k a
  have dm : ∀ j, D j ∈ AnalyticFunctionAlgebra₂ p O := fun j => sub_mem (H.W _) (one_mem _)
  have em : ∀ w j, E w j ∈ AnalyticFunctionAlgebra₂ p O := fun w j => H.R a w _ (nx j)
  have gm : ∀ w j, G w j ∈ AnalyticFunctionAlgebra₂ p O := fun w j => H.R a w _ (H.U.m j)
  have nm : ν ∈ AnalyticFunctionAlgebra₂ p O := sub_mem (mul_mem (dm _) (em _ _)) (mul_mem (dm _) (em _ _))
  have mm : μ ∈ AnalyticFunctionAlgebra₂ p O := sub_mem (mul_mem (dm _) (gm _ _)) (mul_mem (dm _) (gm _ _))
  have K : ∀ w j, D a * (μ * E w j - ν * G w j) - D j * (μ * E w a - ν * G w a) = 0 := fun w j => by
    refine analytic_eq_zero_of_vanish_off_character_eq_one H (sub_mem (mul_mem (dm _) (sub_mem (mul_mem mm (em _ _)) (mul_mem nm (gm _ _)))) (mul_mem (dm _) (sub_mem (mul_mem mm (em _ _)) (mul_mem nm (gm _ _))))) fun ξ o => ?_
    obtain ⟨s, f⟩ := hh ξ o
    have g : ∀ w, ∃ b, ∀ j, E w j ξ = s * G w j ξ + b * D j ξ := fun w => (f _ (H.U.k ξ.2.1 a w)).imp fun b l j => eq_add_of_sub_eq' (l _ (H.U.m j))
    obtain ⟨b, g1⟩ := g w
    obtain ⟨b', g2⟩ := g k
    simp only [ν, μ, Pi.sub_apply, Pi.mul_apply, g1, g2]
    ring
  have n' : D a ψ ≠ 0 := sub_ne_zero.2 e
  have m0 : μ ψ ≠ 0 := by
    have : μ ψ = D a ψ * (D a ψ * symplecticIndexSign k) := by
      simp only [μ, G, Pi.sub_apply, Pi.mul_apply, H.U.v ψ.2.1, kv_swap_eq_ite_sub_ite, koszulVector_apply_self_eq_zero k2, if_neg k1, if_true, mul_zero, sub_zero]; rfl
    rw [this]
    exact mul_ne_zero n' (mul_ne_zero n' (left_ne_zero_of_mul_eq_one (symplecticSign_mul_self k)))
  have B : ∀ w, CharacterCochainCondition O ψ.1 (kc O x a ψ.1 w ∘ n - (ν ψ / μ ψ) • kc O x a ψ.1 w) := fun w => by
    have z := H.U.k ψ.2.1 a w
    have y := dp_comp H.ch t.1 z
    rw [character_comp_eq_of_tv H t ψ] at y
    refine bo_of_mul_apply_eq H.U (by convert dp_lin 1 (ν ψ / μ ψ) y z using 1; ext; simp) a e fun j => ?_
    have := congrFun (K w j) ψ
    change D a ψ * (E w j ψ - _ * G w j ψ) = D j ψ * (E w a ψ - _ * G w a ψ)
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at this
    field_simp
    linear_combination this
  choose b B using B
  refine ⟨ν ψ / μ ψ, fun c z => ⟨(∑ w, symplecticIndexSign w * c (x w.swap) * b w) / D a ψ, fun u m => mul_left_cancel₀ n' ?_⟩⟩
  change (ψ.1 (x a) - 1) * (c (n u) - _ * c u) = _
  rw [← mul_assoc, mul_div_cancel₀ _ n', mul_sub, mul_left_comm, cocycle_eq_sum_sign_mul_koszulCocycle H.U a z m, cocycle_eq_sum_sign_mul_koszulCocycle H.U a z ((H.ch n t.1 u).2 m), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have := B w u m
  simp only [Pi.sub_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at this
  linear_combination (symplecticIndexSign w * c (x w.swap)) * this
theorem exists_analytic_matrix_eq_actionMatrix (t : IsTrivialOnHoms p O n) : ∃ a : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O), ∀ ψ, a.map (·.1 ψ) = my O x i e n ψ.1 := by
  have m : ∀ i, n.symm (x i) ∈ O := fun i => (H.ch n t.1 _).1 (by simpa using H.U.m i)
  refine ⟨.of fun j k => ⟨_, (AnalyticFunctionAlgebra₂ p O).smul_mem (sub_mem (mul_mem (sub_mem (H.W (x i)) (one_mem _)) (H.R i (e k) _ (m (e j).swap))) (mul_mem (H.R i (e k) _ (m i)) (sub_mem (H.W (x (e j).swap)) (one_mem _)))) (symplecticIndexSign (e j))⟩, fun ψ => ?_⟩
  ext j k
  rw [my_apply, character_comp_eq_of_tv H t]
  rfl
omit H
theorem matricesSpanTop_offThinTorsion_of_generic_span (H : analyticCocycleFamilyData p O x i) {N : Set (MulAut Q)} (a : N → Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)) (ha : ∀ n ψ, (a n).map (·.1 ψ) = my O x i e n ψ.1) {F : Type} [Field F] [Algebra (AnalyticFunctionAlgebra₂ p O) F] [IsFractionRing (AnalyticFunctionAlgebra₂ p O) F]
    (hh : ∀ b, b ∈ Submodule.span F (Set.range fun n => (a n).map (algebraMap _ F))) : HoldsOffThinTorsionSet (MatricesSpanTop (p := p) O x i e N) := by
  have := H.dm
  have k : ∀ b ∈ Submodule.span (AnalyticFunctionAlgebra₂ p O) (Set.range fun n => (a n).map (algebraMap _ F)), ∃ c : Matrix _ _ (AnalyticFunctionAlgebra₂ p O), c.map (algebraMap _ F) = b ∧
      ∀ ζ : CharacterSpace₂ p O, c.map (·.1 ζ) ∈ Submodule.span ℂ_[p] ((my O x i e · ζ.1) '' N) := fun b m => by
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
  choose t ht using fun i : Fin r × Fin r => multiple_mem_span_of_mem_localization_span (nonZeroDivisors (AnalyticFunctionAlgebra₂ p O)) F _ _ (hh (Matrix.single i.1 i.2 1))
  let δ : AnalyticFunctionAlgebra₂ p O := ⟨_, sub_mem (H.W (x i)) (one_mem _)⟩ * ∏ i, (t i).1
  have ev : ∀ ζ, δ.1 ζ = (ζ.1 (x i) - 1) * ∏ i, (t i).1.1 ζ := fun ζ => by simp [δ]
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
end
theorem analyticCocycleFamilyData_of_analytic_koszulCocycle {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (qe : CharacterDiscOfFreeGroup) (qw : ProperRingLawsAndGerms) (qv : ProperSmallGrowthVanishing) (qc : AnalyticAlgebraDomainProperties) (hs : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O)
    (R : ∀ i j u, u ∈ O → (fun ψ : CharacterSpace₂ p O => kc O x i ψ.1 j u) ∈ AnalyticFunctionAlgebra₂ p O) (i) : analyticCocycleFamilyData p O x i := by
  obtain ⟨e1, e2, e3⟩ := qe p Y S O h x hs ch
  obtain ⟨W, w2⟩ := qw p Y S O h x hs ch
  have xO : ∀ i, x i ∈ O := fun i => by obtain ⟨-, w, e, -⟩ := hs; rw [e]; exact (w i).2
  have K : ∀ {ψ c : Y.Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ∀ i j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (kc O x i ψ j) ∧ kc O x i ψ j ∘ x = kv i j (ψ ∘ x - 1) := fun z i j =>
    Classical.epsilon_spec (((e3 _ _ (dp_z0 z)).2 (by rw [symplecticForm_koszulVector, mul_comm, sub_self])).imp fun c a => And.intro a.1 a.2.1)
  refine ⟨⟨xO, fun a b f => (((systemsCocyclesSecondHomology_holds p Y O).2 h x hs).2.2.1 _ _ _ _ a b rfl).2 (funext f), fun {ψ c} H => ?_, fun z i j => (K z i j).1, fun z i j => congrFun (K z i j).2⟩, ch, W, R,
    fun u m k ψ => ?_, ?_, (qc p Y S O h x hs ch).1⟩
  · obtain ⟨-, z, hx, hz⟩ := hs
    obtain ⟨F, hF⟩ := exists_affineHom_of_zc H
    refine (rel_c_eq_sy (F ∘ z) _ _ (fun i => by simp [hF, hx]) (fun i => by simp [hF, hx])).symm.trans ?_
    have := map_surface_relator₃ F (z ∘ .inl) (z ∘ .inr)
    rw [hz.2.1, map_one] at this
    exact congrArg kzG.c this.symm
  · obtain ⟨l, n, z, hb, ow⟩ := e2 ψ
    refine sub_eq_zero.1 (qv p Y S O h x hs ch l 0 _ hb one_pos ((w2 l hb).1 _ (sub_mem (W u) (one_mem _))) (fun ζ ⟨a, t⟩ => sub_eq_zero.2 ?_) n z ψ ow)
    exact ((character_eq_prod_pow_appr hs ζ.2.1 fun i => t _ (xO i)).2 u m 0 fun l b => by simp [k l b]).trans (Finset.prod_eq_one fun i _ => by rw [pow_appr_eq_of_toZModPow_eq (a := 0) (t _ (xO i)) (by simp), pow_zero])
  · obtain ⟨z, z0, z1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
    obtain ⟨ψ, e⟩ := (e1 fun _ => 1 + z).1 fun _ => by simpa using z1
    exact ⟨ψ, by simpa [show ψ.1 (x i) = 1 + z from congrFun e i] using z0⟩
end ProPGrothendieck.HyperbolicCurves
