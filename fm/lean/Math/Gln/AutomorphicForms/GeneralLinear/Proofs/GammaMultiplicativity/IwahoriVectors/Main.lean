import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.IwahoriVectors.FiniteDimensionality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaIwahoriVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.EigenfunctionalExtension GeneralLinearForms.Proofs₂.TorusLaurentExpansion

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem sup_top {R : Type} [CommRing R] (y : GL (Fin n) R) : sup n y = 0 :=
  Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg fun h => absurd a.2 (by omega)

theorem unramifiedCharacter_ne_zero {α : List ℂ} (hα : (0 : ℂ) ∉ α) (j : ℕ) (t : (v.adicCompletion k)ˣ) : chU v α j t ≠ 0 := by
  have : α.getD j 1 ≠ 0 := by
    by_cases h : j < α.length
    · rw [List.getD_eq_getElem _ _ h]; exact fun e => hα (e ▸ List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (by omega)]; exact one_ne_zero
  rw [chU]
  exact fun e => this ((Complex.cpow_eq_zero_iff _ _).1 e).1

theorem unramifiedCharacter_eq_one_of_norm_one (α : List ℂ) (j : ℕ) {t : (v.adicCompletion k)ˣ} (ht : ‖t.val‖ = 1) : chU v α j t = 1 := by
  simp [chU, ht]

theorem integral_unipotent_mem_iwahori (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {i : ℕ} (x : Blk n i → v.adicCompletionIntegers k) : (uni fun p => (x p).val) ∈ IwahoriSet₃ v n := by
  have hx : ∀ p, ‖(x p).val‖ ≤ 1 := fun p => ((Bs.nrm v _).1).2 (x p).2
  refine ⟨(C.ko v _).2 fun a b => ⟨?_, ?_⟩, fun a b hab => ?_⟩
  · show ‖(1 + blk fun p => (x p).val) a b‖ ≤ 1
    rw [Matrix.add_apply, blk, Matrix.of_apply]
    split_ifs with h
    · rw [Matrix.one_apply_ne (fun e => by subst e; omega), zero_add]; exact hx _
    · rw [add_zero, Matrix.one_apply]; split_ifs <;> simp
  · show ‖(1 - blk fun p => (x p).val) a b‖ ≤ 1
    rw [Matrix.sub_apply, blk, Matrix.of_apply]
    split_ifs with h
    · rw [Matrix.one_apply_ne (fun e => by subst e; omega), zero_sub, norm_neg]; exact hx _
    · rw [sub_zero, Matrix.one_apply]; split_ifs <;> simp
  · show Valued.v ((1 + blk fun p => (x p).val) a b) < 1
    rw [Matrix.add_apply, blk, Matrix.of_apply, dif_neg (fun h => by have : b.val < a.val := hab; omega), Matrix.one_apply_ne hab.ne']
    simp

theorem opn (hf1 : ConverseTheoremPreliminaries.St_f1) (Bs : AdeleComponentProperties k) {ψ : G k n → ℂ} (hψ : IsIwahoriFixed v ψ) : IsOpen {x | ∀ g, ψ (g * finitePlaceEmbedding v x) = ψ g} := by
  obtain ⟨J, J1, J2, J3, -⟩ := (hf1 k v n).2.2 (1 / 2) (by norm_num) (by norm_num)
  let S : Subgroup (GL (Fin n) (v.adicCompletion k)) :=
    { carrier := {x | ∀ g, ψ (g * finitePlaceEmbedding v x) = ψ g}
      mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
      one_mem' := fun g => by rw [map_one, mul_one]
      inv_mem' := fun {a} ha g => by rw [← ha (g * finitePlaceEmbedding v a⁻¹), mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] }
  refine Subgroup.isOpen_mono (H₁ := J) (H₂ := S) (fun x hx g => hψ x (J3 hx) (fun a b hab => (lt_one_iff Bs _).1 ?_) g) J2
  have := (J1 x).1 hx a b
  rw [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero] at this
  linarith

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → TwistsAndConjugates.UniformiserAndDetCompatibility → ConverseTheoremPreliminaries.St_f1 → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → WhittakerRays.LevelVectorsFiniteDimensional → LocalZetaFunction.LevelIffLocalLevel → IwahoriForms.St_g1 → IwahoriForms.IwahoriOperatorPreservesFixed → IwahoriForms.IwahoriOperatorsCommute₂ → EigenvectorFromZeros.CongruenceCosetRepresentativeSet → EigenvectorOfJointEigenfunctional → IwahoriSumOnBorelEquivariant → St_p5 := by
  intro hb hcm hm hpl hf1 hX hA hadm hlevj hg1 hu1 hu2 hT hrz huo k _ _ _ _ v μ _ f φ c₀ h α F c hφ P
  have Bs := hb k
  have C := hcm k f.n
  obtain ⟨ϖ, hϖ⟩ := (hpl k f.n v).1
  have hϖ1 : ‖ϖ.val‖ < 1 := (lt_one_iff Bs _).2 (by
    rw [show Valued.v ϖ.val = WithZero.exp (-1 : ℤ) from hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  obtain ⟨g₀, hg₀⟩ := P.ne
  have ps : psi (ev v (0 : v.adicCompletion k)) = 1 := by
    have := P.ty 1 g₀ ((hm _ f.n).zs 0).1.1
    rw [one_mul, sup_top] at this
    exact (mul_right_cancel₀ hg₀ (this.symm.trans (one_mul _).symm))
  have hU : ∀ y g, Uni y → F (y * g) = F g := fun y g hy => by rw [P.ty y g hy, sup_top, ps, one_mul]
  have tor := fun t g => P.tor t g (fun j hj => absurd j.2 (by omega))
  have hd : ∀ (d : Fin f.n → (v.adicCompletion k)ˣ) g, (∀ i, ‖(d i : v.adicCompletion k)‖ = 1) → F (dg d * g) = F g := fun d g hd => by
    rw [tor, Finset.prod_eq_one fun j _ => by rw [unramifiedCharacter_eq_one_of_norm_one α j (hd j), hd j]; simp, one_mul]
  have hne : ∀ s : Fin f.n → (v.adicCompletion k)ˣ, F (dg s * g₀) ≠ 0 := fun s => by
    rw [tor]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (unramifiedCharacter_ne_zero P.nz _ _) ?_) hg₀
    exact_mod_cast (Real.rpow_pos_of_pos (norm_pos_iff.2 (s j).ne_zero) _).ne'
  obtain ⟨ell, hell⟩ := fac (Finsupp.linearCombination ℂ fun x => LocalRightTranslation₃ v x φ) (Finsupp.linearCombination ℂ F) fun m hm0 => by
    have := P.rel m (fun g => by
      have := congrFun hm0 g
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at this
      exact this) 1
    simp only [one_mul] at this
    exact this
  have hl : ∀ x, ell (LocalRightTranslation₃ v x φ) = F x := fun x => by simpa using hell (Finsupp.single x 1)
  obtain ⟨ψ, ψ1, ψ2, ψ3⟩ := vec hT hg1 hX Bs hcm hm hφ hϖ1 ell hl hU hd g₀ hne
  have := E_fin hadm hlevj Bs hcm hφ hϖ1
  have stab : ∀ i : Fin (f.n + 1), ∀ x ∈ LocalTranslateSpan₃ v φ ⊓ IwahoriFixedSubmodule v f.n, UoL v f.n ϖ i x ∈ LocalTranslateSpan₃ v φ ⊓ IwahoriFixedSubmodule v f.n := fun i x hx =>
    ⟨uOperator_mem_localTranslateSpan ϖ i φ hx.1, by rw [uOperatorLinear_apply]; exact (hu1 k v f.n ϖ i x hϖ (Nat.lt_succ_iff.1 i.2) hx.2).1⟩
  obtain ⟨x, x0, hx⟩ := hrz (LocalTranslateSpan₃ v φ ⊓ IwahoriFixedSubmodule v f.n : Submodule ℂ (G k f.n → ℂ)) (Fin (f.n + 1)) (fun i => (UoL v f.n ϖ i).restrict (stab i))
    (fun i => ((√(q v) ^ (i.val * (f.n - i.val)) : ℝ) : ℂ) * (α.take i).prod) (ell ∘ₗ (LocalTranslateSpan₃ v φ ⊓ IwahoriFixedSubmodule v f.n).subtype)
    (fun i j => LinearMap.ext fun x => Subtype.ext (by
      show UoL v f.n ϖ i (UoL v f.n ϖ j x.1) = UoL v f.n ϖ j (UoL v f.n ϖ i x.1)
      simp only [uOperatorLinear_apply]
      exact hu2 k v f.n ϖ i j x.1 hϖ (Nat.lt_succ_iff.1 i.2) (Nat.lt_succ_iff.1 j.2) x.2.2))
    (fun e => ψ3 (DFunLike.congr_fun e (⟨ψ, ψ1, ψ2⟩ : (LocalTranslateSpan₃ v φ ⊓ IwahoriFixedSubmodule v f.n : Submodule ℂ (G k f.n → ℂ)))))
    (fun i y => ell_uOperator_eq_mul ϖ i φ ell hl _ (huo k v f.n ϖ i α F hϖ (Nat.lt_succ_iff.1 i.2) P.len hU tor) y.2.1)
  obtain ⟨μ', μ1, μ2⟩ := exists_eq_act_of_mem_VV C φ x.2.1
  have x0' : x.1 ≠ 0 := fun e => x0 (Subtype.ext e)
  obtain ⟨cu, same, -⟩ := μ2 ▸ hA k f φ {v} μ' hφ μ1 (μ2 ▸ x0')
  refine ⟨P.len, P.nz, ⟨f.n, f.pos, x.1, cu⟩, same, x.2.2, fun i i0 il => ⟨opn hf1 Bs x.2.2, fun y g => x.2.2 _ (integral_unipotent_mem_iwahori Bs C y).1 (integral_unipotent_mem_iwahori Bs C y).2 g, ϖ, hϖ, fun g => ?_⟩⟩
  have := congrFun (congrArg Subtype.val (hx ⟨i, Nat.lt_succ_iff.2 il⟩)) g
  rw [show (((UoL v f.n ϖ i).restrict (stab ⟨i, Nat.lt_succ_iff.2 il⟩) x : _) : G k f.n → ℂ) = IwahoriHeckeOperator₆ v ϖ i x.1 from uOperatorLinear_apply ϖ i x.1] at this
  exact this

end GeneralLinearForms.Proofs₂.GammaIwahoriVectors
