import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.DegreeAndFrobenius

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open Automorphic (IsChar)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.BoundedParameterInverseRoots
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Cuspidal
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)
open SteinbergRankThree.Full.Input (Mean mean_mul exists_rep)
open scoped ComplexOrder

theorem interp {ι : Type} (s : Finset ι) (a z : ι → ℂ) (m : ℂ) (h : ∀ k : ℕ, ∑ i ∈ s, a i * z i ^ k = m) (f : ℂ → ℂ) : ∑ i ∈ s, a i * f (z i) = m * f 1 := by
  have P (P : Polynomial ℂ) : ∑ i ∈ s, a i * P.eval (z i) = m * P.eval 1 := by
    induction P using Polynomial.induction_on' with
    | add p q a b => simp [mul_add, Finset.sum_add_distrib, a, b]
    | monomial n c => simp [mul_comm c, ← mul_assoc, ← Finset.sum_mul, h]
  have e x (hx : x ∈ insert 1 (s.image z)) : (Lagrange.interpolate (insert 1 (s.image z)) id f).eval x = f x := Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  rw [← e 1 (Finset.mem_insert_self ..), ← P]
  exact Finset.sum_congr rfl fun i hi => by rw [e _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem z hi))]

section
variable {G ι : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem exists_mean_matrix {R : G → Matrix ι ι ℂ} (c : Continuous R) : ∃ P : Matrix ι ι ℂ, ∀ A : Matrix ι ι ℂ, ∫ g, (A * R g).trace ∂ν = (A * P).trace := by
  refine ⟨of fun i k => ∫ g, R g i k ∂ν, fun A => ?_⟩
  have int i k : Integrable (fun g => A i k * R g k i) ν := (continuous_const.mul (c.matrix_elem k i)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [trace, diag, mul_apply, of_apply, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => int i k, integral_finsetSum _ fun k _ => int _ k,
    integral_const_mul]

theorem fix_of_mean [Group G] [IsTopologicalGroup G] [ν.IsMulLeftInvariant] (R : G →* Matrix ι ι ℂ) (c : Continuous R) (u : ∀ g, R g⁻¹ = (R g)ᴴ) {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1)
    (h : ∫ g, (U * R g).trace ∂ν = ∫ g, (R g).trace ∂ν) {x : ι → ℂ} (hx : ∀ g, R g *ᵥ x = x) : U *ᵥ x = x := by
  obtain ⟨P, e⟩ := exists_mean_matrix ν c
  have a g : R g * P = P := ext_iff_trace_mul_left.2 fun A => by
    rw [← mul_assoc, ← e, ← e, ← integral_mul_left_eq_self (fun k => (A * R k).trace) g]
    simp only [map_mul, mul_assoc]
  have b : Pᴴ * P = Pᴴ := ext_iff_trace_mul_left.2 fun A => by
    have (g : G) : Pᴴ * R g = Pᴴ := by simpa [u] using congrArg conjTranspose (a g⁻¹)
    rw [← mul_assoc, ← e]
    simp [mul_assoc, this]
  have s : Pᴴ = P := b.symm.trans (by simpa using congrArg conjTranspose b)
  rw [s] at b
  have k : (U * P).trace = P.trace := by simpa [e] using h.trans (by simpa using e 1)
  have k' : (Uᴴ * P).trace = P.trace := by rw [trace_mul_comm, ← s, ← conjTranspose_mul, trace_conjTranspose, k, trace_conjTranspose]
  have z : U * P - P = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 <| by
    rw [conjTranspose_sub, conjTranspose_mul, s, sub_mul, mul_sub, mul_sub, mul_assoc, ← mul_assoc Uᴴ, hU, one_mul, b, trace_sub, trace_sub, trace_sub,
      mul_assoc, trace_mul_comm P, trace_mul_comm P, mul_assoc, mul_assoc, b, k, k']
    simp
  let X : Matrix ι ι ℂ := of fun i _ => x i
  have f : P * X = X := ext_iff_trace_mul_left.2 fun A => by
    have (g : G) : R g * X = X := Matrix.ext fun i _ => congrFun (hx g) i
    rw [← mul_assoc, trace_mul_cycle, ← e]
    simp [trace_mul_comm X, mul_assoc, this]
  have : U * X = X := by rw [← f, ← mul_assoc, sub_eq_zero.1 z]
  exact funext fun i => congrFun₂ this i i
end

theorem clifford_group {Γ : Type} [Group Γ] [TopologicalSpace Γ] (N : Subgroup Γ) [hN : N.Normal] (F : Γ) (gen : ∀ g, ∃ k : ℤ, ∃ n ∈ N, g = n * F ^ k) {φ δ : Γ → ℂ}
    (hφ : Eff φ) (hδ : Irred δ) (h : ip (φ ∘ N.subtype) (δ ∘ N.subtype) ≠ 0) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ χ, IsChar 1 χ → (∀ n ∈ N, χ n = 1) → χ F = u → Eff (χ * φ - δ) := by
  obtain ⟨ρ, a, e⟩ := exists_rep hφ.choose_spec
  obtain ⟨σ, b, f⟩ := exists_rep hδ.1.choose_spec
  obtain ⟨V, mem, m⟩ := mean_mul (ρ := ρ.comp N.subtype) (σ := σ.comp N.subtype) (fun g => a g) fun g => b g
  simp only [MonoidHom.comp_apply, e, f] at m
  rw [UnitaryCharacterTheory.innerProduct_eq_of_mean (φ := φ ∘ N.subtype) (ψ := δ ∘ N.subtype) m] at h
  have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h)
  let T := (mulRightLinearMap _ ℂ (σ F⁻¹)).comp (mulLeftLinearMap _ ℂ (ρ F))
  have st : ∀ M ∈ V, T M ∈ V := fun M hM => (mem _).2 fun n => by
    have := (mem M).1 hM ⟨_, hN.conj_mem' n.1 n.2 F⟩
    change ρ n * (ρ F * M * σ F⁻¹) * σ (n : Γ)⁻¹ = ρ F * M * σ F⁻¹
    conv_rhs => rw [← this]
    simp only [← Matrix.mul_assoc, ← map_mul, MonoidHom.comp_apply]
    simp only [Matrix.mul_assoc, ← map_mul]
    congr 2 <;> simp [mul_assoc]
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict st)
  obtain ⟨M, hM⟩ := hc.exists_hasEigenvector
  have M0 : M.1 ≠ 0 := fun z => hM.2 (Subtype.ext z)
  have ev : ρ F * M.1 * σ F⁻¹ = c • M.1 := congrArg Subtype.val hM.apply_eq_smul
  have c1 : ‖c‖ = 1 := by
    have : ((c • M.1)ᴴ * (c • M.1)).trace = (M.1ᴴ * M.1).trace := by
      rw [← ev, conjTranspose_mul, conjTranspose_mul, ← a, ← b, Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc, ← map_mul]
      rw [← Matrix.mul_assoc (ρ _), ← map_mul]
      simp
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, mul_eq_right₀ (mt trace_conjTranspose_mul_self_eq_zero_iff.1 M0),
      star_def, conj_mul'] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 (by exact_mod_cast this)
  refine ⟨c⁻¹, by simp [c1], fun χ hχ one hF => ?_⟩
  let r : Γ →* Matrix _ _ ℂ := ⟨⟨fun g => χ g • ρ g, by simp [one 1 N.one_mem]⟩, fun g k => by simp [hχ.map_mul, smul_smul, mul_comm]⟩
  obtain ⟨W, mem', m'⟩ := mean_mul (ρ := r) (σ := σ) (fun g => by simp [r, a, hχ.map_inv]) b
  let S : Subgroup Γ :=
    { carrier := {g | r g * M.1 * σ g⁻¹ = M.1}
      one_mem' := by simp
      mul_mem' := fun {g k} x y => by
        rw [Set.mem_ofPred_eq, map_mul, _root_.mul_inv_rev, map_mul, Matrix.mul_assoc (r g), ← Matrix.mul_assoc, Matrix.mul_assoc (r g), y, x]
      inv_mem' := fun {g} x => by
        rw [Set.mem_ofPred_eq]
        conv_lhs => rw [← x, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, ← map_mul]
        simp }
  have MW : M.1 ∈ W := (mem' _).2 fun g => by
    obtain ⟨k, n, hn, rfl⟩ := gen g
    refine S.mul_mem (show χ n • ρ n * M.1 * σ n⁻¹ = M.1 from ?_) (S.zpow_mem (show χ F • ρ F * M.1 * σ F⁻¹ = M.1 from ?_) k)
    · rw [one n hn, one_smul]; exact (mem _).1 M.2 ⟨n, hn⟩
    · rw [Matrix.smul_mul, Matrix.smul_mul, ev, smul_smul, hF, inv_mul_cancel₀ (norm_ne_zero_iff.1 (c1 ▸ one_ne_zero)), one_smul]
  have E : Eff (χ * φ) := Eff.mul ⟨1, hχ⟩ hφ
  rw [← one_nsmul δ, ← UnitaryCharacterTheory.le_innerProduct_iff_effective_sub hδ E, UnitaryCharacterTheory.innerProduct_comm₃ hδ.1 E, UnitaryCharacterTheory.innerProduct_eq_of_mean (m := Module.finrank ℂ W) (by convert m' using 2; simp [r, e, f])]
  exact Nat.pos_of_ne_zero fun z => M0 ((Submodule.eq_bot_iff W).1 (Submodule.finrank_eq_zero.1 z) _ MW)

variable {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {φ δ : CompletionLanglandsSubgroup t → ℂ}

omit [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] in
theorem eff_res (h : Eff φ) : Eff (φ ∘ (Zero t).subtype) := h.imp fun _ a => a.comp _ continuous_subtype_val

theorem clifford_of_inner_restriction_ne_zero (hp : PlaceOf t v) (hφ : Eff φ) (hδ : Irred δ) (h : ip (φ ∘ (Zero t).subtype) (δ ∘ (Zero t).subtype) ≠ 0) : ∃ y : ℝ, Eff (nu (y * I) * φ - δ) := by
  obtain ⟨F, -, d, gen⟩ := exists_frobenius hp
  obtain ⟨u, hu, k⟩ := clifford_group (Zero t) F gen hφ hδ h
  obtain ⟨y, e⟩ := exists_nu_eq (g := F) (by rw [d]; exact_mod_cast (primeDegreeK_pos v).ne') hu
  exact ⟨y, k _ (isChar_nu y) (fun n => nu_of_deg _) e⟩

theorem clifford (hp : PlaceOf t v) (μ : Measure (CompletionLanglandsSubgroup t)) [μ.IsHaarMeasure] (hφ : Eff φ) (hδ : Irred δ) (h : ∫ g in degreeZero t, φ g * conj (δ g) ∂μ ≠ 0) :
    ∃ y : ℝ, Eff (nu (y * I) * φ - δ) := by
  refine clifford_of_inner_restriction_ne_zero hp hφ hδ fun z => h ?_
  obtain ⟨ι, s, c, g, a, b⟩ := UnitaryCharacterTheory.mean_mul_star_ip (eff_res hφ) (eff_res hδ.1)
  obtain ⟨_, E⟩ := (eff_res hφ).mul (eff_res hδ.1).star
  have := compactSpace_Zero (t := t)
  have := Measure.IsHaarMeasure.comap (mH := inferInstance) μ (f := (Zero t).subtype) isOpen_degreeZero.isOpenEmbedding_subtypeVal
  rw [← integral_subtype_comap isOpen_degreeZero.measurableSet]
  change ∫ n : Zero t, (φ ∘ (Zero t).subtype * star (δ ∘ (Zero t).subtype)) n ∂μ.comap (Zero t).subtype = 0
  generalize φ ∘ (Zero t).subtype * star (δ ∘ (Zero t).subtype) = f at *
  have k : ∫ n, ∑ i ∈ s, c i * f (1 * g i * n) ∂μ.comap (Zero t).subtype = 0 := by simp only [b, z, Nat.cast_zero, integral_zero]
  have := E.continuous
  rw [integral_finsetSum _ fun i _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)] at k
  simpa only [integral_const_mul, integral_mul_left_eq_self, ← Finset.sum_mul, a, one_mul] using k

theorem exists_twists (hp : PlaceOf t v) {ι : Type} (s : Finset ι) (δ : ι → CompletionLanglandsSubgroup t → ℂ) (hδ : ∀ j ∈ s, Irred (δ j)) (hφ : Eff φ) (h : (degreeZero t).EqOn φ (∑ j ∈ s, δ j)) :
    ∃ y : ι → ℝ, φ = ∑ j ∈ s, nu (y j * I) * δ j := by
  have zero {φ : CompletionLanglandsSubgroup t → ℂ} (hφ : Eff φ) (h : φ 1 = 0) : φ = 0 := by
    obtain ⟨d, e⟩ := hφ
    obtain rfl : d = 0 := Nat.cast_eq_zero.1 (e.map_one.symm.trans h)
    exact eq_zero_of_isChar e
  induction s using Finset.induction_on generalizing φ with
  | empty => exact ⟨0, zero hφ (h deg_one)⟩
  | insert j s hj ih =>
    rw [Finset.forall_mem_insert] at hδ
    rw [Finset.sum_insert hj] at h
    have E : Eff (∑ j ∈ s, δ j) := Finset.sum_induction _ _ (fun _ _ => Eff.add) eff_zero fun i hi => (hδ.2 i hi).1
    obtain ⟨y, e⟩ := clifford_of_inner_restriction_ne_zero hp hφ hδ.1 fun z => by
      rw [show φ ∘ (Zero t).subtype = δ j ∘ (Zero t).subtype + (∑ j ∈ s, δ j) ∘ (Zero t).subtype from funext fun n => h n.2,
        UnitaryCharacterTheory.innerProduct_add_left₂ (eff_res hδ.1.1) (eff_res E) (eff_res hδ.1.1)] at z
      exact UnitaryCharacterTheory.ne_zero hδ.1 (zero hδ.1.1 (congrFun (UnitaryCharacterTheory.eq_zero_of_innerProduct_self (eff_res hδ.1.1) (by omega)) 1))
    obtain ⟨x, k⟩ := ih hδ.2 (eff_twist (-y) e) fun n hn => by simp [nu_of_deg _ hn, h hn]
    refine ⟨Function.update x j (-y), ?_⟩
    rw [Finset.sum_insert hj, Function.update_self, Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)], ← k]
    simp [mul_sub, nu_neg_mul]

end GeneralLinearForms.LocalBijection.BoundedParameterInverseRoots
