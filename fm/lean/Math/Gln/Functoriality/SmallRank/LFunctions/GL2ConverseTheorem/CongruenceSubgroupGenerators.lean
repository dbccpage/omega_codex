import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
section
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem matId {F : Type*} [Field F] (a b c D : F) (ha : a ≠ 0) (hD : D ≠ 0) :
    !![(1 : F), 0; c / a, 1] * !![D, 0; 0, 1] *
      !![1, 0; -(a / D - 1) / (a / D), 1] * !![1, 1; 0, 1] *
      !![1, 0; a / D - 1, 1] * !![1, -1 / (a / D); 0, 1] * !![1, b / a; 0, 1] =
      !![a, b; c, (D + b * c) / a] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
variable {k : Fld} [NumberField k]
theorem vle_iff {u : AutomorphicTensorProduct.Pl k} (x : AdelicSymplecticBasics.Fv k u) (r : ℕ) :
    Valued.v x ≤ WithZero.exp (-(r : ℤ)) ↔ ‖x‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) := by
  by_cases hx : x = 0
  · subst hx; simp [zpow_nonneg (SymplecticTransfer.residueCard_pos₃ u).le, pow_nonneg (SymplecticTransfer.residueCard_pos₃ u).le]
  · obtain ⟨j, hj⟩ : ∃ j, Valued.v x = WithZero.exp j :=
      ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩
    rw [hj, SymplecticTransfer.norm_of_val u hj, WithZero.exp_le_exp, zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ u)]
theorem tv {M : Matrix (Fin 2) (Fin 2) k} (h : M.det ≠ 0) : (toGL M).val = M :=
  Classical.epsilon_spec (p := fun g : GL (Fin 2) k => g.val = M)
    ⟨((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h)).unit, rfl⟩
theorem upperUnipotent_val₅ (b : k) : (nU b).val = !![1, b; 0, 1] := tv (by simp [Matrix.det_fin_two_of])
theorem lowerUnipotent_val₄ (c : k) : (lowerUnipotentGL2₂ c).val = !![1, 0; c, 1] := tv (by simp [Matrix.det_fin_two_of])
theorem diagOne_val {a : k} (h : a ≠ 0) : (dk1 a).val = !![a, 0; 0, 1] := tv (by simp [Matrix.det_fin_two_of, h])
theorem det_ne (γ : GL (Fin 2) k) : γ.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit).ne_zero
theorem dec (γ : GL (Fin 2) k) (ha : γ.val 0 0 ≠ 0) :
    γ = lowerUnipotentGL2₂ (γ.val 1 0 / γ.val 0 0) * dk1 γ.val.det * lowerUnipotentGL2₂ (-(γ.val 0 0 / γ.val.det - 1) / (γ.val 0 0 / γ.val.det)) *
      nU 1 * lowerUnipotentGL2₂ (γ.val 0 0 / γ.val.det - 1) * nU (-1 / (γ.val 0 0 / γ.val.det)) * nU (γ.val 0 1 / γ.val 0 0) := by
  apply Units.ext
  simp only [Units.val_mul, upperUnipotent_val₅, lowerUnipotent_val₄, diagOne_val (det_ne γ)]
  rw [matId _ _ _ _ ha (det_ne γ)]
  have he : (γ.val.det + γ.val 0 1 * γ.val 1 0) / γ.val 0 0 = γ.val 1 1 := by
    rw [Matrix.det_fin_two]; field_simp; ring
  rw [he]; exact Matrix.eta_fin_two _
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem tvF {F : Type} [Field F] {M : Matrix (Fin 2) (Fin 2) F} (h : M.det ≠ 0) : (toGL M).val = M :=
  Classical.epsilon_spec (p := fun g : GL (Fin 2) F => g.val = M)
    ⟨((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h)).unit, rfl⟩
theorem isUnitriangular_upper {F : Type} [Field F] (a : F) : SymplecticTransfer.UniT (toGL !![(1 : F), a; 0, 1]) := by
  intro i j hij
  rw [tvF (by simp [Matrix.det_fin_two_of])]
  fin_cases i <;> fin_cases j <;> simp_all
theorem superdiagSum_upperUnipotent {F : Type} [Field F] (a : F) : SymplecticTransfer.supA (toGL !![(1 : F), a; 0, 1]).val = a := by
  rw [tvF (by simp [Matrix.det_fin_two_of])]
  simp [SymplecticTransfer.supA, Fin.sum_univ_two]
variable {k : Fld} [NumberField k]
theorem map_upperUnipotent {F : Type} [Field F] (f : k →+* F) (q : k) :
    Matrix.GeneralLinearGroup.map f (nU q) = toGL !![(1 : F), f q; 0, 1] := by
  apply Units.ext
  rw [tvF (by simp [Matrix.det_fin_two_of])]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map, upperUnipotent_val₅]
theorem whittakerSpan_unipotent_mul {v : AutomorphicTensorProduct.Pl k} (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)) (ψ : AddChar (AdelicSymplecticBasics.Fv k v) Circle)
    {W} (hW : W ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ ψ)) (u : GL (Fin 2) (AdelicSymplecticBasics.Fv k v)) (hu : SymplecticTransfer.UniT u) (h) :
    W (u * h) = (ψ (SymplecticTransfer.supA u.val) : ℂ) * W h := by
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Λ, hΛ, y, rfl⟩ := hx
    simp only [map_mul, Module.End.mul_apply]
    exact hΛ u hu _
  | zero => simp
  | add x y _ _ a b => simp only [Pi.add_apply, a, b, mul_add]
  | smul c x _ a => simp only [Pi.smul_apply, a, smul_eq_mul]; ring
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem localComponent_rationalPoint (v : AutomorphicTensorProduct.Pl k) (γ : GL (Fin 2) k) :
    AutomorphicRepresentationsGL.Loc.cp v (rationalToAdelicGL₄ k (Fin 2) γ).2 = Matrix.GeneralLinearGroup.map (AdelicSymplecticBasics.toV v) γ := by
  apply Units.ext; rfl
theorem localAddChar_apply (v : AutomorphicTensorProduct.Pl k) (x : AdelicSymplecticBasics.Fv k v) : ψv v x = standardLocalAddChar v x := DFunLike.congr_fun (localAddChar_eq_standard v) x
theorem psi_fin {S : Finset (AutomorphicTensorProduct.Pl k)} (q : k) :
    (Function.mulSupport fun v : SymplecticTransfer.Pf k S => ((ψv v.1 (AdelicSymplecticBasics.toV v.1 q) : Circle) : ℂ)).Finite := by
  refine ((LocalHarmonicAnalysis.WeilRepresentationPresentation.poles q).preimage Subtype.val_injective.injOn).subset fun v hv => ?_
  by_contra h
  apply hv
  simp only [Set.mem_preimage, Set.mem_setOf_eq, not_not] at h
  show ((ψv v.1 (AdelicSymplecticBasics.toV v.1 q) : Circle) : ℂ) = 1
  rw [localAddChar_apply, standardLocalAddChar_eq_one_of_integral _ _ h]; rfl
theorem whittaker_apply_ratG_unipotent_mul_eq_finprod_character_mul {S : Finset (AutomorphicTensorProduct.Pl k)} (φ : CD S 2) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan φ)) (q : k) (a : UnitaryConverseTheorem.GLFiniteAdeles k 2) :
    ξ ((rationalToAdelicGL₄ k (Fin 2) (nU q)).2 * a) = (∏ᶠ v : SymplecticTransfer.Pf k S, ((ψv v.1 (AdelicSymplecticBasics.toV v.1 q) : Circle) : ℂ)) * ξ a := by
  refine UnitaryConverseTheorem.Pif_ind (p := fun ξ => ξ ((rationalToAdelicGL₄ k (Fin 2) (nU q)).2 * a) =
    (∏ᶠ v : SymplecticTransfer.Pf k S, ((ψv v.1 (AdelicSymplecticBasics.toV v.1 q) : Circle) : ℂ)) * ξ a) (fun W hW => ?_) (by simp)
    (fun x _ y _ hx hy => by simp only [Pi.add_apply, hx, hy, mul_add])
    (fun c x _ hx => by simp only [Pi.smul_apply, hx, smul_eq_mul]; ring) hξ
  rw [UnitaryConverseTheorem.productOutside_def, UnitaryConverseTheorem.productOutside_def, ← finprod_mul_distrib (psi_fin q) (UnitaryConverseTheorem.finite_mulSupport_local_factors hW.2 a)]
  refine finprod_congr fun v => ?_
  rw [map_mul, localComponent_rationalPoint, map_upperUnipotent]
  have := whittakerSpan_unipotent_mul (rho φ v.1) (ψv v.1) (hW.1 v) _ (isUnitriangular_upper (AdelicSymplecticBasics.toV v.1 q)) (AutomorphicRepresentationsGL.Loc.cp v.1 a)
  rw [superdiagSum_upperUnipotent] at this
  exact this
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
def psiInf (q : k) : ℂ := (∏ w : RP k, cexp (2 * Real.pi * I * (dk ℝ * RCLike.re (reE w q) : ℝ))) *
  ∏ w : CP k, cexp (2 * Real.pi * I * (dk ℂ * RCLike.re (coE w q) : ℝ))
theorem psiInf_eq (q : k) : psiInf q = cexp (2 * Real.pi * I * ((Algebra.trace ℚ k q : ℚ) : ℝ)) := by
  rw [psiInf, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, trace_places]
  congr 1
  simp only [dk, Module.finrank_self, Complex.finrank_real_complex, RCLike.re_to_real, RCLike.re_to_complex]
  push_cast
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => by ring
theorem psi_glob {S : Finset (AutomorphicTensorProduct.Pl k)} (q : k) (hq : ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u q‖ ≤ 1) :
    psiInf q * ∏ᶠ v : SymplecticTransfer.Pf k S, ((ψv v.1 (AdelicSymplecticBasics.toV v.1 q) : Circle) : ℂ) = 1 := by
  set T := (LocalHarmonicAnalysis.WeilRepresentationPresentation.poles q).toFinset
  have hT : ∀ v ∈ T, v ∉ S := fun v hv hs => by
    rw [Set.Finite.mem_toFinset] at hv; exact hv (hq v hs)
  have e : (fun v : SymplecticTransfer.Pf k S => ((ψv v.1 (AdelicSymplecticBasics.toV v.1 q) : Circle) : ℂ)) =
      fun v => ((standardLocalAddChar v.1 (AdelicSymplecticBasics.toV v.1 q) : Circle) : ℂ) := funext fun v => by rw [localAddChar_apply]
  have h1 : ∏ᶠ v : SymplecticTransfer.Pf k S, ((standardLocalAddChar v.1 (AdelicSymplecticBasics.toV v.1 q) : Circle) : ℂ) =
      ∏ v ∈ T, ((standardLocalAddChar v (AdelicSymplecticBasics.toV v q) : Circle) : ℂ) := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := T.subtype fun v => v ∉ S) _ fun v hv => by
      rw [Finset.mem_coe, Finset.mem_subtype, Set.Finite.mem_toFinset]
      intro h
      apply hv
      try simp only [Set.mem_setOf_eq, not_not] at h
      show ((standardLocalAddChar v.1 (AdelicSymplecticBasics.toV v.1 q) : Circle) : ℂ) = 1
      rw [standardLocalAddChar_eq_one_of_integral _ _ h]; rfl]
    rw [Finset.prod_subtype_eq_prod_filter (f := fun v => ((standardLocalAddChar v (AdelicSymplecticBasics.toV v q) : Circle) : ℂ)),
      Finset.filter_true_of_mem hT]
  have h2 := prod_standardLocalAddChar T q fun v hv => by
    by_contra h; exact hv ((Set.Finite.mem_toFinset _).2 h)
  rw [e, h1, ← LocalHarmonicAnalysis.WeilRepresentationPresentation.coe_prod, h2, psiInf_eq]
  change _ * ((Circle.exp _ : Circle) : ℂ) = 1
  rw [Circle.coe_exp, ← Complex.exp_add, map_neg]
  push_cast
  ring_nf
  exact Complex.exp_zero
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem n1 {u : AutomorphicTensorProduct.Pl k} {x y : AdelicSymplecticBasics.Fv k u} (hx : ‖x‖ = 1) (hy : ‖y‖ < 1) : ‖x + y‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hx]; exact hy.ne'), hx, max_eq_left hy.le]
theorem qr_lt (u : AutomorphicTensorProduct.Pl k) {r : ℕ} (hr : 1 ≤ r) : SymplecticTransfer.qv u ^ (-(r : ℤ)) < 1 :=
  zpow_lt_one_of_neg₀ (SymplecticTransfer.one_lt_residueCard₇ u) (by omega)
theorem qr_le (u : AutomorphicTensorProduct.Pl k) (r : ℕ) : SymplecticTransfer.qv u ^ (-(r : ℤ)) ≤ 1 :=
  zpow_le_one_of_nonpos₀ (SymplecticTransfer.one_lt_residueCard₇ u).le (by omega)
def HasCongruenceEntries (S : Finset (AutomorphicTensorProduct.Pl k)) (r : ℕ) (γ : GL (Fin 2) k) : Prop := ∀ u ∈ S,
  ‖AdelicSymplecticBasics.toV u (γ.val 0 0)‖ = 1 ∧ ‖AdelicSymplecticBasics.toV u (γ.val 0 1)‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) ∧
    ‖AdelicSymplecticBasics.toV u (γ.val 1 0)‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) ∧ ‖AdelicSymplecticBasics.toV u (γ.val 1 1 - 1)‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ))
theorem mem_primePow_of_norm_le {S : Finset (AutomorphicTensorProduct.Pl k)} {r : ℕ} {c : k} (h : ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u c‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ))) :
    InP S r c := fun u hu => (vle_iff _ r).2 (h u hu)
theorem inv_gen {S : Finset (AutomorphicTensorProduct.Pl k)} {r : ℕ} (hr : 1 ≤ r) (hS : S.Nonempty) (f : G2 k → ℂ)
    (hU : ∀ b : k, (∀ u ∈ S, ‖AdelicSymplecticBasics.toV u b‖ ≤ 1) → ∀ g, f (rationalToAdelicGL₄ k (Fin 2) (nU b) * g) = f g)
    (hL : ∀ c : k, InP S r c → ∀ g, f (rationalToAdelicGL₄ k (Fin 2) (lowerUnipotentGL2₂ c) * g) = f g)
    (hD : ∀ a : k, a ≠ 0 → (∀ u ∈ S, ‖AdelicSymplecticBasics.toV u a‖ = 1) → ∀ g, f (rationalToAdelicGL₄ k (Fin 2) (dk1 a) * g) = f g)
    (γ : GL (Fin 2) k) (hγ : HasCongruenceEntries S r γ) (g : G2 k) : f (rationalToAdelicGL₄ k (Fin 2) γ * g) = f g := by
  obtain ⟨u0, hu0⟩ := hS
  have ha : γ.val 0 0 ≠ 0 := fun h => by
    have := (hγ u0 hu0).1; rw [h, map_zero, norm_zero] at this; exact zero_ne_one this
  have hD0 : γ.val.det ≠ 0 := det_ne γ
  have hDe : γ.val.det = γ.val 0 0 * γ.val 1 1 - γ.val 0 1 * γ.val 1 0 := Matrix.det_fin_two _
  have he : ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u (γ.val 1 1)‖ = 1 := fun u hu => by
    have := n1 (x := (1 : AdelicSymplecticBasics.Fv k u)) (y := AdelicSymplecticBasics.toV u (γ.val 1 1 - 1)) norm_one
      (((hγ u hu).2.2.2).trans_lt (qr_lt u hr))
    rwa [map_sub, map_one, add_sub_cancel] at this
  have hbc : ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u (γ.val 0 1 * γ.val 1 0)‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) := fun u hu => by
    rw [map_mul, norm_mul]
    exact (mul_le_mul ((hγ u hu).2.1) (((hγ u hu).2.2.1).trans (qr_le u r)) (norm_nonneg _)
      (zpow_pos (SymplecticTransfer.residueCard_pos₃ u) _).le).trans_eq (mul_one _)
  have hDn : ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u γ.val.det‖ = 1 := fun u hu => by
    rw [hDe, sub_eq_add_neg, map_add, map_neg]
    refine n1 ?_ (by rw [norm_neg]; exact (hbc u hu).trans_lt (qr_lt u hr))
    rw [map_mul, norm_mul, (hγ u hu).1, he u hu, one_mul]
  have hz : ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u (γ.val 0 0 / γ.val.det - 1)‖ ≤ SymplecticTransfer.qv u ^ (-(r : ℤ)) := fun u hu => by
    have : γ.val 0 0 / γ.val.det - 1 = (-(γ.val 0 0 * (γ.val 1 1 - 1)) + γ.val 0 1 * γ.val 1 0) / γ.val.det := by
      field_simp; rw [hDe]; ring
    rw [this, map_div₀, norm_div, hDn u hu, div_one, map_add, map_neg]
    refine SymplecticTransfer.norm_add_le_of_le_local (by rw [norm_neg, map_mul, norm_mul, (hγ u hu).1, one_mul]; exact (hγ u hu).2.2.2) (hbc u hu)
  have ht : ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u (γ.val 0 0 / γ.val.det)‖ = 1 := fun u hu => by
    rw [map_div₀, norm_div, hDn u hu, (hγ u hu).1, div_one]
  rw [dec γ ha]
  simp only [map_mul, mul_assoc]
  rw [hL _ (mem_primePow_of_norm_le fun u hu => by rw [map_div₀, norm_div, (hγ u hu).1, div_one]; exact (hγ u hu).2.2.1),
    hD _ hD0 hDn,
    hL _ (mem_primePow_of_norm_le fun u hu => by rw [map_div₀, norm_div, ht u hu, div_one, map_neg, norm_neg]; exact hz u hu),
    hU 1 (fun u _ => by rw [map_one, norm_one]),
    hL _ (mem_primePow_of_norm_le hz),
    hU _ (fun u hu => by rw [map_div₀, norm_div, ht u hu, div_one, map_neg, map_one, norm_neg, norm_one]),
    hU _ (fun u hu => by rw [map_div₀, norm_div, (hγ u hu).1, div_one]; exact ((hγ u hu).2.1).trans (qr_le u r))]
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem diagOne_mul_upperUnipotent {a : k} (ha : a ≠ 0) (b : k) : dk1 a * nU b = nU (a * b) * dk1 a := by
  apply Units.ext
  simp only [Units.val_mul, diagOne_val ha, upperUnipotent_val₅]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem diagOne_mul {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) : dk1 a * dk1 b = dk1 (a * b) := by
  apply Units.ext
  simp only [Units.val_mul, diagOne_val ha, diagOne_val hb, diagOne_val (mul_ne_zero ha hb)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem globalWhittakerFunction_upperUnipotent (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) (q : k) (hq : ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u q‖ ≤ 1)
    (h : G2 k) : GlobalWhittakerFunction D ξ (rationalToAdelicGL₄ k (Fin 2) (nU q) * h) = GlobalWhittakerFunction D ξ h := by
  have hR : ∀ w, D.WR w ((rationalToAdelicGL₄ k (Fin 2) (nU q) * h).1.1 w) =
      cexp (2 * Real.pi * I * (dk ℝ * RCLike.re (reE w q) : ℝ)) * D.WR w (h.1.1 w) := fun w => by
    show D.WR w (Matrix.GeneralLinearGroup.map (reE w) (nU q) * h.1.1 w) = _
    rw [map_upperUnipotent]; exact ((D.re w).1.wh _ (D.hWR w).1 _ _)
  have hC : ∀ w, D.WC w ((rationalToAdelicGL₄ k (Fin 2) (nU q) * h).1.2 w) =
      cexp (2 * Real.pi * I * (dk ℂ * RCLike.re (coE w q) : ℝ)) * D.WC w (h.1.2 w) := fun w => by
    show D.WC w (Matrix.GeneralLinearGroup.map (coE w) (nU q) * h.1.2 w) = _
    rw [map_upperUnipotent]; exact ((D.co w).1.wh _ (D.hWC w).1 _ _)
  have hf : ξ (rationalToAdelicGL₄ k (Fin 2) (nU q) * h).2 = _ := whittaker_apply_ratG_unipotent_mul_eq_finprod_character_mul D.φ hξ q h.2
  rw [GlobalWhittakerFunction, GlobalWhittakerFunction, Finset.prod_congr rfl fun w _ => hR w, Finset.prod_congr rfl fun w _ => hC w, hf,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have g := psi_glob (S := D.S) q hq
  rw [psiInf] at g
  calc _ = ((∏ w : RP k, cexp (2 * Real.pi * I * (dk ℝ * RCLike.re (reE w q) : ℝ))) *
        (∏ w : CP k, cexp (2 * Real.pi * I * (dk ℂ * RCLike.re (coE w q) : ℝ))) *
        ∏ᶠ v : SymplecticTransfer.Pf k D.S, ((ψv v.1 (AdelicSymplecticBasics.toV v.1 q) : Circle) : ℂ)) *
        (((∏ w, D.WR w (h.1.1 w)) * ∏ w, D.WC w (h.1.2 w)) * ξ h.2) := by ring
    _ = _ := by rw [g, one_mul]
end BaseChangeAndInduction.Cp
end
end
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem whittakerSeries_upperUnipotent (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) (b : k) (hb : ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u b‖ ≤ 1) (g : G2 k) :
    U D ξ (rationalToAdelicGL₄ k (Fin 2) (nU b) * g) = U D ξ g := by
  unfold U
  refine tsum_congr fun a => ?_
  have ha : ((a : kˣ) : k) ≠ 0 := (a : kˣ).ne_zero
  rw [← mul_assoc, ← map_mul, diagOne_mul_upperUnipotent ha, map_mul, mul_assoc, globalWhittakerFunction_upperUnipotent D hξ _ (fun u hu => by
    rw [map_mul, norm_mul, a.2 u hu, one_mul]; exact hb u hu)]
def mulSUnitEquiv (S : Finset (AutomorphicTensorProduct.Pl k)) (a0 : kˣ) (h : ∀ u ∈ S, ‖AdelicSymplecticBasics.toV u (a0 : k)‖ = 1) : SU S ≃ SU S where
  toFun x := ⟨x.1 * a0, fun u hu => by rw [Units.val_mul, map_mul, norm_mul, x.2 u hu, h u hu, one_mul]⟩
  invFun x := ⟨x.1 * a0⁻¹, fun u hu => by
    rw [Units.val_mul, map_mul, norm_mul, x.2 u hu, one_mul, Units.val_inv_eq_inv_val, map_inv₀, norm_inv, h u hu,
      inv_one]⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
theorem whittakerSeries_diagOne (D : Dat k) (ξ) (a : k) (ha : a ≠ 0) (hu : ∀ u ∈ D.S, ‖AdelicSymplecticBasics.toV u a‖ = 1) (g : G2 k) :
    U D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 a) * g) = U D ξ g := by
  unfold U
  refine (tsum_congr fun x => ?_).trans ((mulSUnitEquiv D.S (Units.mk0 a ha) hu).tsum_eq
    (fun x : SU D.S => GlobalWhittakerFunction D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 ((x : kˣ) : k)) * g)))
  rw [← mul_assoc, ← map_mul, diagOne_mul (x : kˣ).ne_zero ha]; rfl
end BaseChangeAndInduction.Cp
end
end
