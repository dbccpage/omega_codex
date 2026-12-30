import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.UOperator.Invariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.FiniteIndexMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedEverywhere_t1u
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.WhittakerUnipotentConjugation GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.LocalZetaIntegral
open GeneralLinearForms.Proofs₂.IwahoriHeckeLinearity (Uo_map_add Uo_map_smul translateSpan_le_of_mem₃)

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem vec [AdeleTopologyProperties k] (B : AdeleComponentProperties k) (hc : St_cmp) (hpsi : St_psi) (hmat : ReductionTheory.St_mat) (co1 : St_co1) (co2 : St_co2) (f1 : ConverseTheoremPreliminaries.St_f1) (hr : St_res) (hlevj : LevelIffLocalLevel) (hclsp : ClassClosedUnderSpan) (hvPt : St_vPt)
    {f : Form k} {α : ℂ} (h : Ray v f α) : ∃ ψ, InCuspidalClass f ψ ∧ (∀ t : (v.adicCompletion k)ˣ, Valued.v t.val = 1 → ∀ y, ψ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = ψ y) ∧ IsUOperatorEigenfunction v 1 ψ (√(q v) ^ (f.n - 1) * α) := by
  obtain ⟨-, φ, hφ, hR, y, hy, hw⟩ := h
  have C := hc k f.n
  have A := co1 k f.n 1
  have hR := hR y hy
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨n1, n0⟩ := GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance.norm_unif B hϖ
  obtain ⟨-, -, M, hM, hL⟩ := id hφ
  have M0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  let t : (v.adicCompletion k)ˣ := Units.mk0 _ M0 * ϖ
  have t1 : ‖t.val‖ ≤ ‖ϖ.val‖ := mle (hM.2.1 v) le_rfl
  have t2 : ‖t.val‖ ≤ ‖pv v M.val‖ := by rw [Units.val_mul, mul_comm]; exact mle n1.le le_rfl
  have hK : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v f.n t.val, ∀ g, φ (g * finitePlaceEmbedding v κ) = φ g := fun κ hκ =>
    (hlevj k v f.n M φ).1 (fun y g hy => hL y g ⟨hy.1, fun w hw => absurd trivial hw, hy.2.2⟩) κ ⟨hκ.1, fun a b => (hκ.2 a b).trans t2⟩
  clear_value t
  have hfd := hvPt k v f φ t hφ
  have := (hr k v).1
  let _ := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  set V : Submodule ℂ (G k f.n → ℂ) :=
    { carrier := {ψ | ψ ∈ spn {v} φ ∧ ∀ x ∈ RowCongruenceSubgroup₂ B C v t.val, ∀ g, ψ (g * finitePlaceEmbedding v x) = ψ g}
      add_mem' := by
        rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨add_mem h1 h3, fun x hx g => by simp only [Pi.add_apply, h2 x hx, h4 x hx]⟩
      zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
      smul_mem' := by
        rintro r a ⟨h1, h2⟩
        exact ⟨Submodule.smul_mem _ r h1, fun x hx g => by simp only [Pi.smul_apply, h2 x hx]⟩ } with hV
  have kl : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v f.n t.val, κ ∈ RowCongruenceSubgroup₂ B C v t.val := fun κ hκ => ⟨hκ.1, fun a _ c => hκ.2 a c⟩
  have hle : V ≤ Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) t.val ψ} := fun ψ h => Submodule.subset_span ⟨h.1, fun κ hκ => h.2 κ (kl κ hκ)⟩
  have : FiniteDimensional ℂ V := @Submodule.finiteDimensional_of_le ℂ _ _ _ _ _ _ hfd hle
  let T : Module.End ℂ V :=
    { toFun := fun ψ => ⟨IwahoriHeckeOperator₆ v ϖ 1 ψ.1, translateSpan_le_of_mem₃ {v} φ ψ.1 ψ.2.1 (by rw [uOperator_one_eq_sum_translates]; exact sum_translate_mem_span C _ _ _ _), uOperator_one_invariant_of_invariant B C hr hϖ t1 ψ.2.2⟩
      map_add' := fun x y => Subtype.ext (Uo_map_add v ϖ _ _ _)
      map_smul' := fun r x => Subtype.ext (Uo_map_smul v ϖ _ r _) }
  have bc : ∀ ψ : V, ∃ b : AdelicBoundedContinuous k f.n, ⇑b = ψ.1 ∧ IsInvariantRationalUnipotentFromRow f.n b := fun ψ => by
    by_cases h0 : ψ.1 = 0
    · exact ⟨0, h0.symm, fun _ _ _ => rfl⟩
    · have := hclsp k f φ ψ.1 {v} hφ ψ.2.1 h0
      obtain ⟨b, hb⟩ := exists_boundedContinuous_of_class this
      exact ⟨b, hb, hb ▸ cl_inv this⟩
  choose ι hι hι' using bc
  obtain ⟨L₀, -, hL₀⟩ := A.clm 0
  let L : V →ₗ[ℂ] ℂ :=
    { toFun := fun ψ => co 1 0 ψ.1 y
      map_add' := fun a b => by
        have : ι (a + b) = ι a + ι b := DFunLike.coe_injective (by simp [hι])
        rw [← hι, ← hι, ← hι, ← hL₀, ← hL₀, ← hL₀, this, map_add]; rfl
      map_smul' := fun r a => by
        have : ι (r • a) = r • ι a := DFunLike.coe_injective (by simp [hι]; rfl)
        rw [← hι, ← hι, ← hL₀, ← hL₀, this, map_smul]; rfl }
  have rj : ∀ j : ℕ, ‖(ϖ ^ j).val‖ ≤ 1 := fun j => by rw [Units.val_pow_eq_pow_val, norm_pow]; exact pow_le_one₀ n0.le n1.le
  have step : ∀ (ψ : V) (j : ℕ), co 1 0 (T ψ).1 (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ j))) = (q v : ℂ) ^ (f.n - 1) * co 1 0 ψ.1 (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ (j + 1)))) := fun ψ j => by
    show co 1 0 (IwahoriHeckeOperator₆ v ϖ 1 ψ.1) _ = _
    rw [uOperator_one_eq_sum_translates, ← hι, co_sum A, Finset.sum_congr rfl (g := fun _ => co 1 0 (ι ψ) (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ j) * blockScalarDiagonal 1 ϖ))) fun b _ => by rw [wu B C hpsi hmat co2 _ (hι' ψ) hy (rj j) (b := IwahoriForms.lf v b) (fun p => (hr k v).2.1 _), one_mul], Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey.card_b (i := 1) f.pos, one_mul, pow_succ ϖ, blockScalar_mul]
  have iter : ∀ (i : ℕ) (ψ : V) (j : ℕ), co 1 0 ((T ^ i) ψ).1 (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ j))) = ((q v : ℂ) ^ (f.n - 1)) ^ i * co 1 0 ψ.1 (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ (j + i)))) := fun i => by
    induction i with
    | zero => intro ψ j; simp
    | succ i ih => intro ψ j; rw [pow_succ, Module.End.mul_apply, ih, step, pow_succ _ i, mul_assoc, add_assoc]
  obtain ⟨ε, e1, e2, e3⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_avg.exists_mean_of_relIndex_ne_zero (RowCongruenceSubgroup₂ B C v t.val) (KlS B C v t.val) fun h =>
    congruenceSubgroup_relIndex_ne_zero B C v t.ne_zero (f1 k v f.n).2.1 (Subgroup.relIndex_eq_zero_of_le_right (show RowCongruenceSubgroup₂ B C v t.val ≤ KO v f.n from fun x hx => And.left hx) h)
  have s1 : ∑ κ ∈ ε.support, ε κ = 1 := by simpa [act, Finsupp.sum] using e2 (fun _ => 1) 1 fun _ _ => rfl
  let x : V := ⟨fun g => ∑ κ ∈ ε.support, ε κ * φ (g * finitePlaceEmbedding v κ), sum_translate_mem_span C _ _ _ _, fun z hz g => by
    have := e3 (fun w => φ (g * finitePlaceEmbedding v w)) (fun w hw _ u => by rw [map_mul, ← mul_assoc, hK w hw]) z hz 1
    simpa [act, Finsupp.sum, mul_assoc] using this⟩
  obtain ⟨φb, rfl⟩ := exists_boundedContinuous_of_class hφ
  have q0 : 0 < q v := one_pos.trans (q_gt v)
  have hs : ((√(q v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 q0).ne'
  have vp : ∀ j : ℕ, Valued.v (ϖ ^ j).val = WithZero.exp (-(j : ℤ)) := fun j => by
    rw [Units.val_pow_eq_pow_val, map_pow, hϖ, ← WithZero.exp_nsmul]; simp
  have hx : ∀ j : ℕ, co 1 0 x.1 (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ j))) * √(q v) ^ (j * (f.n - 1)) = α ^ j * co 1 0 φb y := fun j => by
    show co 1 0 (fun g => ∑ κ ∈ ε.support, ε κ * φb (g * finitePlaceEmbedding v κ)) _ * _ = _
    rw [co_sum A, Finset.sum_mul, Finset.sum_congr rfl (g := fun κ => ε κ * (α ^ j * co 1 0 φb y)) fun κ hκ => ?_, ← Finset.sum_mul, s1, one_mul]
    obtain ⟨b, u, κ', h1, h2, h3, rfl⟩ := dec B C f.pos (t1.trans_lt n1) (e1 κ hκ)
    rw [wu B C hpsi hmat co2 _ (cl_inv hφ) hy (rj j) h2, mul_assoc, ← hR (ϖ ^ j * u) j (by rw [Units.val_mul, map_mul, h3, mul_one, vp]), ← mul_assoc (blockScalarDiagonal 1 _), ← blockScalar_mul, map_mul (finitePlaceEmbedding v), ← mul_assoc y, ← A.rt]
    congr 3
    funext z
    exact hK _ h1 z
  have d1 : (blockScalarDiagonal 1 (ϖ ^ 0) : GL (Fin f.n) (v.adicCompletion k)) = 1 := by
    have := blockScalar_mul (n := f.n) (1 : (v.adicCompletion k)ˣ) 1
    rw [mul_one] at this
    rw [pow_zero]; exact left_eq_mul.1 this
  obtain ⟨ψ, h0, hψ⟩ := u_operator_eigen_lemma T L x (√(q v) ^ (f.n - 1) * α) _ hw fun j => by
    have h1 := iter j x 0
    rw [d1, map_one, mul_one, zero_add] at h1
    refine h1.trans (mul_right_cancel₀ (pow_ne_zero (j * (f.n - 1)) hs) ?_)
    have e : (q v : ℂ) = √(q v) * √(q v) := by exact_mod_cast (Real.mul_self_sqrt q0.le).symm
    rw [mul_assoc, hx, e, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm j]; ring
  refine ⟨ψ.1, hclsp k f φb ψ.1 {v} hφ ψ.2.1 fun h => h0 (Subtype.ext h), fun u hu => ψ.2.2 _ (diagonal_mem_congruenceSubgroup B C hu),
    stab_open _ _ _ (isOpen_congruenceSubgroup₄ B C v t.ne_zero) fun κ hκ => ψ.2.2 κ (kl κ hκ), fun b => ψ.2.2 _ (uni_mem B C fun p => (B.nrm v _).1.2 (b p).2), ϖ, hϖ, fun g => congrFun (congrArg Subtype.val hψ) g⟩

end GeneralLinearForms.Proofs₂.TemperedEverywhere_t1u
