import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.CornerCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.OrderZeroLeadingTerm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.WordRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.IntegralGerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (cf s3_X)
open scoped Classical
attribute [-simp] Function.comp_apply
variable {p : ℕ} [Fact p.Prime] {Y : Fr p} {M : OnePunctureMarking Y} (o : Fin M.C.g)
theorem index_eq_inl_or_inr (i : M.C.I) : i = .inl o ∨ i = .inr o := by
  rcases i with i | i <;> simp [Subsingleton.elim (α := Fin 1) i o]
theorem two_sided_cocycle_eq_zero_of_generators {R : Type} [Ring R] {f χ η : Y.Q → R} (c : IsClosed {x | f x = 0}) (h : ∀ x y, f (x * y) = f x * η y + χ x * f y) (h1 : f 1 = 0) (a : f (M.z (.inl o)) = 0) (b : f (M.z (.inr o)) = 0) : f = 0 :=
  funext (mem_closed_submonoid_of_generators₂ Y.pro Y.fr ⟨⟨{x | f x = 0}, fun {x y} a b => show f _ = 0 by rw [h, a, b]; simp⟩, h1⟩ c (M.e.surjective.forall.2 fun i => by
    rcases index_eq_inl_or_inr o i with rfl | rfl; exacts [a, b]))
variable {o} (L : LineCharacters M o) (ζ : rootsOfUnity p ℂ_[p]) (w : WordCombination Y)
abbrev LineCharacters.b : Y.Q → PS p Unit := L.c ζ ⟨.inr o, Sum.inr_ne_inl⟩
def LineCharacters.l (y : Y.Q) : ℂ_[p] := coeff 1 (L.ch 1 y)
def rootTwistSubOne : PS p Unit := C (ζ.1 : ℂ_[p]) * (1 + X) - 1
theorem lineCharacter_cocycle_generator_values : L.ch ζ (M.z (.inl o)) = C (ζ.1 : ℂ_[p]) * (1 + X) ∧ L.ch ζ (M.z (.inr o)) = 1 ∧ L.b ζ (M.z (.inl o)) = 0 ∧ L.b ζ (M.z (.inr o)) = 1 :=
  ⟨by rw [(L.val ζ _).1, if_pos rfl, smul_eq_C_mul]; rfl, (L.val ζ _).1.trans (by simp), ((L.val ζ _).2 _).trans (by simp), ((L.val ζ _).2 _).trans (by simp)⟩
theorem rootTwistSubOne_ne_zero : rootTwistSubOne ζ ≠ 0 := fun e => by simpa [rootTwistSubOne, coeff_one] using congrArg (coeff 1) e
theorem constantCoeff_ch_pow_eq_one (k : ℕ) (e : (ζ.1 : ℂ_[p]) ^ k = 1) (y) : constantCoeff (L.ch ζ y) ^ k = 1 := sub_eq_zero.1 (congrFun (two_sided_cocycle_eq_zero_of_generators o (f := fun y => constantCoeff (L.ch ζ y) ^ k - 1) (η := 1)
  (χ := fun y => constantCoeff (L.ch ζ y) ^ k) (isClosed_eq (((L.con ζ 0).1.pow k).sub continuous_const) continuous_const) (fun x y => by simp; ring) (by simp) (by simp [lineCharacter_cocycle_generator_values L, e]) (by simp [lineCharacter_cocycle_generator_values L])) y)
theorem constantCoeff_lineCharacter_one (y) : constantCoeff (L.ch 1 y) = 1 := by simpa using constantCoeff_ch_pow_eq_one L 1 1 (by simp) y
theorem isLocallyConstant_constantCoeff_character : IsLocallyConstant fun y => constantCoeff (L.ch ζ y) := fun s => by
  have f : {x : ℂ_[p] | x ^ p = 1}.Finite := (Polynomial.nthRoots p (1 : ℂ_[p])).toFinset.finite_toSet.subset fun x m => by
    simpa [Polynomial.mem_nthRoots (Fact.out : p.Prime).pos] using m
  convert ((f.subset (Set.sdiff_subset (t := s))).isClosed.preimage (show Continuous fun y => constantCoeff (L.ch ζ y) from (L.con ζ 0).1)).isOpen_compl using 1
  ext y
  simp [constantCoeff_ch_pow_eq_one L ζ p ((mem_rootsOfUnity' _ _).1 ζ.2) y]
theorem lineCharacter_cocycle_mem : ⇑(L.ch ζ) ∈ univariateSeriesFunctionSpace Y ∧ L.b ζ ∈ univariateSeriesFunctionSpace Y := ⟨character_mem_powerSeriesFunctionSubmodule unipotent_an_holds (isLocallyConstant_constantCoeff_character L ζ) fun I => (L.con ζ I).1, cocycle_mem_powerSeriesFunctionSubmodule unipotent_an_holds (isLocallyConstant_constantCoeff_character L ζ) ⟨fun I => (L.con ζ I).2 _, L.cocycleMul ζ _⟩⟩
theorem lineAdditive_spec : L.l ∈ evS Y ∧ (∀ x y, L.l (x * y) = L.l x + L.l y) ∧ L.l (M.z (.inl o)) = 1 ∧ L.l (M.z (.inr o)) = 0 :=
  ⟨(lineCharacter_cocycle_mem L 1).1 _, fun x y => by simp [LineCharacters.l, coeff_one_mul, constantCoeff_lineCharacter_one], by simp [LineCharacters.l, lineCharacter_cocycle_generator_values L, coeff_one], by simp [LineCharacters.l, lineCharacter_cocycle_generator_values L, coeff_one]⟩
theorem one_add_X_smul_derivative_eq : (1 + X : PS p Unit) • (fun y => PowerSeries.derivative (R := ℂ_[p]) (L.ch ζ y)) = (fun y => C (L.l y)) * L.ch ζ := by
  obtain ⟨l1, l2, l3, l4⟩ := lineAdditive_spec L
  have m := (lineCharacter_cocycle_mem L ζ).1
  exact sub_eq_zero.1 (two_sided_cocycle_eq_zero_of_generators o (η := L.ch ζ) (χ := L.ch ζ) (isClosed_zero_set_univariateSeriesFunction (sub_mem (Submodule.smul_mem _ _ (derivative_mem_univariateSeriesFunctions m)) (mul_mem_univariateSeriesFunctionSpace (C_comp_mem_univariateSeriesFunctionSpace l1) m))) (fun x y => by simp [l2]; ring)
    (by simp [show L.l 1 = 0 by simpa using l2 1 1]) (by simp [l3, lineCharacter_cocycle_generator_values L, mul_comm]) (by simp [l4, lineCharacter_cocycle_generator_values L]))
theorem lineSeries_log : (1 + X) * PowerSeries.derivative (R := ℂ_[p]) (log ℂ_[p]) = 1 := by
  ext (_ | n) <;> simp [deriv_log, add_mul, coeff_succ_X_mul, coeff_one, pow_succ]
theorem tsT_ch_eq_log_mul_ch (y) : tsT unipotent_an_holds w (L.ch ζ) y = log ℂ_[p] * C (ev w L.l y) * L.ch ζ y := by
  obtain ⟨l1, l2, -⟩ := lineAdditive_spec L
  have m := (lineCharacter_cocycle_mem L ζ).1
  have a := congrArg (tsT unipotent_an_holds w · y) (one_add_X_smul_derivative_eq L ζ)
  have b := congrFun (one_add_X_smul_derivative_eq L ζ) y⁻¹
  have d : L.ch ζ y * L.ch ζ y⁻¹ = 1 := by simp [← map_mul]
  have e : L.l y⁻¹ = -L.l y := by have := l2 y⁻¹ y; have := l2 1 1; rw [inv_mul_cancel, mul_one] at *; grind
  simp only [map_smul, Pi.smul_apply, tsT_derivative, wordOperator_mul_apply _ w (C_comp_mem_univariateSeriesFunctionSpace l1) m, tsT_C_eq_C_ev _ w l1, smul_eq_mul, Pi.mul_apply, e, map_neg] at a b
  have z : constantCoeff (tsT unipotent_an_holds w (L.ch ζ) y) = 0 := by
    rw [wordOperator_eq_coeffwise_eval _ w m]
    exact congrFun ((((unipotent_k0_holds p Y).2.2.1 w).2.2.1 _ (m 0)).2.2.1 (isLocallyConstant_constantCoeff_character L ζ)) y
  have : tsT unipotent_an_holds w (L.ch ζ) y * L.ch ζ y⁻¹ = log ℂ_[p] * C (ev w L.l y) := A.eq_of_one_add_X_mul_derivative (by
    simp only [Derivation.leibniz, smul_eq_mul, derivative_C]
    linear_combination tsT unipotent_an_holds w (L.ch ζ) y * b + L.ch ζ y⁻¹ * a + C (ev w L.l y) * (d - lineSeries_log (p := p))) (by simp [z])
  rw [← this, mul_assoc, mul_comm (L.ch ζ y⁻¹), d, mul_one]
theorem rootTwistSubOne_smul_cocycle_eq {f} (a : f ∈ univariateSeriesFunctionSpace Y) (h : ∀ x y, f (x * y) = f x + L.ch ζ x * f y) : rootTwistSubOne ζ • f = f M.x • L.b ζ + f (M.z (.inl o)) • (L.ch ζ - 1) := by
  have r := cocycle_relator_eq_sum (Y.z ∘ M.e ∘ .inl) (Y.z ∘ M.e ∘ .inr) (L.ch ζ) h fun i => (L.val ζ (.inr i)).1.trans (by simp)
  rw [← M.lop.1, Fintype.sum_subsingleton _ o] at r
  change f M.x = (L.ch ζ (M.z (.inl o)) - 1) * f (M.z (.inr o)) at r
  have m := lineCharacter_cocycle_mem L ζ
  exact sub_eq_zero.1 (two_sided_cocycle_eq_zero_of_generators o (η := 1) (χ := L.ch ζ) (isClosed_zero_set_univariateSeriesFunction (sub_mem (Submodule.smul_mem _ _ a) (add_mem (Submodule.smul_mem _ _ m.2) (Submodule.smul_mem _ _ (sub_mem m.1 one_mem_univariateSeriesFunctionSpace)))))
    (fun x y => by simp [h, L.cocycleMul]; ring) (by simp [show f 1 = 0 by simpa using h 1 1, show L.b ζ 1 = 0 by simpa using L.cocycleMul ζ _ 1 1]) (by simp [lineCharacter_cocycle_generator_values L, rootTwistSubOne, mul_comm]) (by simp [r, lineCharacter_cocycle_generator_values L, rootTwistSubOne]))
theorem bracket_acts_as_euler_operator (sk : ∀ (w : WordCombination Y) f, HasGeometricDecay f → ev w f M.x = 0) {w h v : WordCombination Y} (a : ev w L.l = 0) (b : ev h L.l = L.l) (e : ∀ f, HasGeometricDecay f → ev v f = ev w (ev h f) - ev h (ev w f)) :
    rootTwistSubOne ζ * L.α ζ v = log ℂ_[p] * (1 + X) * (rootTwistSubOne ζ * PowerSeries.derivative (R := ℂ_[p]) (L.α ζ w) - 2 * L.α ζ w * C (ζ.1 : ℂ_[p])) := by
  obtain ⟨m, n⟩ := lineCharacter_cocycle_mem L ζ
  obtain ⟨v1, v2, v3, v4⟩ := lineCharacter_cocycle_generator_values L ζ
  have co := fun u => wordOperator_corner_cocycle unipotent_an_holds u n m (zero_mem _) (zero_mem _) (by simpa using L.cocycleMul ζ _)
  have x0 (u) : tsT unipotent_an_holds u (L.b ζ) M.x = 0 := wordOperator_eq_coeffwise_eval unipotent_an_holds u n ▸ funext fun I => sk _ _ (n I)
  have al (u) : L.α ζ u = tsT unipotent_an_holds u (L.b ζ) (M.z (.inl o)) := by rw [wordOperator_eq_coeffwise_eval _ u n]; rfl
  have cx : rootTwistSubOne ζ = L.b ζ M.x := by simpa [v2, v4] using congrFun (rootTwistSubOne_smul_cocycle_eq L ζ n (L.cocycleMul ζ _)) (M.z (.inr o))
  have k1 := congrArg (tsT unipotent_an_holds h · (M.z (.inl o))) (rootTwistSubOne_smul_cocycle_eq L ζ (wordOperator_mem_univariateSeriesFunctionSpace unipotent_an_holds w n) fun x y => by simp [co, tsT_ch_eq_log_mul_ch, a])
  have k2 := congrArg (tsT unipotent_an_holds w · (M.z (.inl o))) (rootTwistSubOne_smul_cocycle_eq L ζ (sub_mem (wordOperator_mem_univariateSeriesFunctionSpace unipotent_an_holds h n) (Submodule.smul_mem _ (log ℂ_[p] * (1 + X)) (derivative_mem_univariateSeriesFunctions n))) fun x y => by
    have := congrFun (one_add_X_smul_derivative_eq L ζ) x
    simp [co, tsT_ch_eq_log_mul_ch, b, L.cocycleMul] at this ⊢
    linear_combination -log ℂ_[p] * L.b ζ y * this)
  have k3 : L.α ζ v = tsT unipotent_an_holds w (tsT unipotent_an_holds h (L.b ζ)) (M.z (.inl o)) - tsT unipotent_an_holds h (tsT unipotent_an_holds w (L.b ζ)) (M.z (.inl o)) := by
    rw [wordOperator_eq_coeffwise_eval _ w (wordOperator_mem_univariateSeriesFunctionSpace unipotent_an_holds h n), wordOperator_eq_coeffwise_eval _ h (wordOperator_mem_univariateSeriesFunctionSpace unipotent_an_holds w n), wordOperator_eq_coeffwise_eval _ w n, wordOperator_eq_coeffwise_eval _ h n]
    exact funext fun I => congrFun (e _ (n I)) _
  simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, x0, tsT_derivative, wordOperator_one, tsT_ch_eq_log_mul_ch, a, b, ← al, ← cx, (lineAdditive_spec L).2.2.1, v1, Pi.zero_apply, map_zero, map_one,
    show PowerSeries.derivative (R := ℂ_[p]) (rootTwistSubOne ζ) = C (ζ.1 : ℂ_[p]) by simp [rootTwistSubOne]] at k1 k2
  rw [k3]
  linear_combination k2 - k1
theorem commutator_mem_and_ev_eq_zero {w h v : WordCombination Y} (m : w ∈ L.W) (e : ∀ f, HasGeometricDecay f → ev v f = ev w (ev h f) - ev h (ev w f)) : v ∈ L.W ∧ ev w L.l = 0 := ⟨fun ε f h1 h2 => by
  obtain ⟨-, a, b⟩ := twisted_cocycle_decay_and_operator unipotent_an_holds (isLocallyConstant_constantCoeff_character L ε) h1 h2
  have g := (unipotent_k0_holds p Y).2.2.1 h
  rw [e f a, m ε f h1 h2, m ε _ (b _ g).1 (b _ g).2]
  simpa using (g.2.2.1 f a).1 0, m 1 _ (continuous_of_Ac (lineAdditive_spec L).1) fun x y => by rw [(lineAdditive_spec L).2.1, show L.ch 1 x 0 = 1 from constantCoeff_lineCharacter_one L x, one_mul]⟩
theorem exists_nontrivial_combination_mem (w : ℕ → WordCombination Y) : ∃ (s : Finset ℕ) (g : ℕ → ℚ_[p]), (∃ i ∈ s, g i ≠ 0) ∧ ∑ i ∈ s, g i • w i ∈ L.W ∧ ∀ ζ, L.α ζ (∑ i ∈ s, g i • w i) = ∑ i ∈ s, C (algebraMap _ _ (g i)) * L.α ζ (w i) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨s, g, n, f⟩ := exists_nontrivial_word_relation unipotent_an_holds unipotent_k0_holds (O := ⨅ ζ, ((constantCoeff (R := ℂ_[p])).toMonoidHom.comp (L.ch ζ)).ker) (by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun ζ => (isLocallyConstant_constantCoeff_character L ζ).isOpen_fiber 1) 2 w
  exact ⟨s, g, n, fun η h a b => f h (degreeBelow_two_of_cocycle b (fun x u => Subgroup.mem_iInf.1 u η) a), fun ζ => ext fun k => by simp [LineCharacters.α, coeff_cf_apply, word_eval_sum_smul, Algebra.smul_def]⟩
theorem gw_alpha : B.ConvergesOnOpenPolydisc₄ (L.α ζ w) := by
  have z : tlN (Y := Y) fun _ _ => 0 := by simpa using tlN.C (Y := Y) (a := 0) (by simp)
  have u : tlN (Y := Y) fun _ _ => 1 := by simpa using tlN.C (Y := Y) (a := 1) (by simp)
  have v : ∀ ζ i, L.ch ζ (Y.z (M.e i)) = _ := fun ζ i => (L.val ζ i).1
  have v' : ∀ ζ k i, L.c ζ k (Y.z (M.e i)) = _ := fun ζ k i => (L.val ζ i).2 k
  have nb : tlN fun ζ => L.ch ζ := ⟨fun ζ I => (L.con ζ I).1, M.e.surjective.forall.2 fun i => by
    simp only [v]
    split_ifs
    exacts [⟨fun ζ => smul_mem_integral_series (by simpa using (IsUltrametricDist.norm_add_le_max (ζ.1 - 1 : ℂ_[p]) 1).trans (max_le (norm_rootOfUnity_sub_one_lt_one ζ).le norm_one.le)) (add_mem (one_mem _) (s3_X _)), isRootOfUnityGermFamily_smul_one_add_X⟩, u.2 (M.e i)]⟩
  have b0 : ∀ ζ i, ‖MvPowerSeries.constantCoeff (L.ch ζ (Y.z i)) - 1‖ < 1 := fun ζ => M.e.surjective.forall.2 fun i => by
    rw [v]; split_ifs <;> simp [norm_rootOfUnity_sub_one_lt_one]
  exact (isRootOfUnityGermFamily_triangular_entries unipotent_rp_holds (ev_ev unipotent_an_holds w) nb nb z (c := L.b) ⟨fun ζ I => (L.con ζ I).2 _, M.e.surjective.forall.2 fun i => by
    simp only [v']
    split_ifs
    exacts [u.2 (M.e i), z.2 (M.e i)]⟩ z b0 b0 (by simp) (L.cocycleMul · _) (by simp) _).2.1.1 ζ
theorem leading_coeff_eq_freeAlgebra_lift {w n δ} (s : HasOrderWithLeadingTerm w n δ) (d : IsHomogeneousLeadingTerm₂ n δ) (j) (u : j < n + 1) : coeff j (L.α 1 w) =
    coeff j (X ^ n * C (FreeAlgebra.lift ℚ_[p] (fun i => !![if i = M.e (.inl o) then 1 else 0, if i = M.e (.inl o) then 0 else (1 : ℂ_[p]); 0, 0]) (δ (M.e (.inl o))) 0 1)) :=
  ev_coeff_generator_eq_triangular_lift (L.cocycleMul 1 _) (constantCoeff_lineCharacter_one L) (fun _ => (L.con 1 _).2 _) (M.e.surjective.forall.2 fun i => by
    rcases index_eq_inl_or_inr o i with rfl | rfl; exacts [(lineCharacter_cocycle_generator_values L 1).1.trans (by simp), (lineCharacter_cocycle_generator_values L 1).2.1.trans (by simp)]) (M.e.surjective.forall.2 fun i => by
    rcases index_eq_inl_or_inr o i with rfl | rfl; exacts [(lineCharacter_cocycle_generator_values L 1).2.2.1.trans (by simp), (lineCharacter_cocycle_generator_values L 1).2.2.2.trans (by simp)]) s d _ j u
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
