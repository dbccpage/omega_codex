import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
open NumberField IsDedekindDomain Polynomial
open scoped Pointwise Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinSatoTate
namespace Ok

lemma nss {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {a : A} (h : ∀ k : ℕ, ‖a ^ k - 1‖ ≤ 1 / 2) : a = 1 := by
  have key : ∀ m k : ℕ, ‖a ^ k - 1‖ ≤ (2 / 3) ^ m := fun m => by
    induction m with
    | zero => exact fun k => (h k).trans (by norm_num)
    | succ m ih =>
      intro k
      have e : (2 : ℂ) • (a ^ k - 1) = (a ^ (k + k) - 1) - (a ^ k - 1) * (a ^ k - 1) := by
        rw [pow_add, two_smul]; noncomm_ring
      have h1 := norm_sub_le (a ^ (k + k) - 1) ((a ^ k - 1) * (a ^ k - 1))
      rw [← e, norm_smul] at h1
      have h2 := (norm_mul_le (a ^ k - 1) (a ^ k - 1)).trans (mul_le_mul_of_nonneg_right (h k) (norm_nonneg _))
      have := ih (k + k)
      simp only [Complex.norm_ofNat] at h1
      rw [pow_succ]; linarith
  have := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num))
    fun m => key m 1
  rwa [pow_one, norm_le_zero_iff, sub_eq_zero] at this

variable {F L : Type} [Field F] [Field L] [Algebra F L] {N : ℕ}

open scoped Matrix.Norms.Operator in
lemma finLev_of_cont [NumberField F] (ρ : Gal(L/F) →* GL (Fin N) ℂ) (h : Continuous ρ) : FinLev ρ := by
  have c : Continuous fun g => ((ρ g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := Units.continuous_val.comp h
  have m : (fun g => ((ρ g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) ⁻¹' Metric.closedBall 1 (1 / 2) ∈
      𝓝 (1 : Gal(L/F)) := by
    apply c.continuousAt.preimage_mem_nhds
    rw [map_one, Units.val_one]
    exact Metric.closedBall_mem_nhds (1 : Matrix (Fin N) (Fin N) ℂ) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨E, fd, hE⟩ := (krullTopology_mem_nhds_one_iff F L _).1 m
  refine ⟨E, fd, fun σ hσ => Units.ext (nss fun k => ?_)⟩
  have := hE (pow_mem hσ k)
  rw [Set.mem_preimage, mem_closedBall_iff_norm, map_pow, Units.val_pow_eq_pow_val] at this
  exact this

lemma cont_of_finLev [NumberField F] (ρ : Gal(L/F) →* GL (Fin N) ℂ) (h : FinLev ρ) : Continuous ρ := by
  obtain ⟨M, fd, hM⟩ := h
  refine continuous_of_continuousAt_one ρ ?_
  have m : (M.fixingSubgroup : Set Gal(L/F)) ∈ 𝓝 (1 : Gal(L/F)) :=
    (IntermediateField.fixingSubgroup_isOpen M).mem_nhds (one_mem _)
  refine (tendsto_const_nhds (x := (1 : GL (Fin N) ℂ))).congr' ?_ |>.mono_right ?_
  · exact Filter.mem_of_superset m fun σ hσ => (hM σ hσ).symm
  · simp

lemma finite_range [NumberField F] [IsGalois F L] (ρ : Gal(L/F) →* GL (Fin N) ℂ) (h : FinLev ρ) :
    Finite ρ.range := by
  obtain ⟨M, fd, hM⟩ := h
  have : Finite (Gal(L/F) ⧸ M.fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen M)
  have : M.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : ρ.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := M.fixingSubgroup) fun σ hσ => hM σ hσ
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv

lemma reverse_prod (s : Multiset ℂ) :
    ((s.map fun a => (X - C a : ℂ[X])).prod).reverse = (s.map fun a => (1 - C a * X : ℂ[X])).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using reverse_C (1 : ℂ)
  | cons a s ih =>
    have : (X - C a : ℂ[X]).reverse = 1 - C a * X := by
      ext n
      rw [coeff_reverse, natDegree_X_sub_C]
      rcases n with _ | _ | n
      · simp [revAt_le, coeff_X, coeff_one]
      · simp [revAt_le, coeff_X, coeff_one]
      · rw [revAt_eq_self_of_lt (by omega : 1 < n + 1 + 1)]
        simp [coeff_X, coeff_one]
    simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih, this]

lemma det_prod {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (T : Module.End ℂ W) (x : ℂ) :
    LinearMap.det (1 - x • T) = (T.charpoly.roots.map fun a => 1 - a * x).prod := by
  let b := Module.finBasis ℂ W
  let M := LinearMap.toMatrix b b T
  have e1 : LinearMap.det (1 - x • T) = (1 - x • M).det := by
    rw [← LinearMap.det_toMatrix b]; simp [M, map_sub, LinearMap.toMatrix_one]
  have e2 : (1 - x • M).det = eval x M.charpolyRev := by
    rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h] <;> ring
  have e3 : M.charpoly = T.charpoly := LinearMap.charpoly_toMatrix T b
  have e4 : T.charpoly = (T.charpoly.roots.map fun a => (X - C a : ℂ[X])).prod :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic T)
  rw [e1, e2, ← Matrix.reverse_charpoly, e3, e4, reverse_prod, ← e4, eval_multiset_prod, Multiset.map_map]
  simp

lemma rep_eq_one (ρ : Gal(L/F) →* GL (Fin N) ℂ) {g : Gal(L/F)} (h : ρ g = 1) : rep ρ g = 1 := by
  simp [rep, h]

end Ok

theorem openKer : OpenKer := fun F L _ _ _ _ _ N ρ =>
  ⟨⟨Ok.finLev_of_cont ρ, Ok.cont_of_finLev ρ⟩, Ok.finite_range ρ⟩

theorem roots : Roots := by
  intro F L _ _ _ _ N ρ hf v Φ
  let T := Representation.toInvariants ((rep ρ).comp (MulAction.stabilizer Gal(L/F) Φ.P).subtype)
    (Φ.P.inertia (MulAction.stabilizer Gal(L/F) Φ.P)) Φ.σ
  refine ⟨T.charpoly.roots, ?_, ?_, fun x => Ok.det_prod T x⟩
  · refine (card_roots' _).trans ?_
    rw [LinearMap.charpoly_natDegree]
    exact (Submodule.finrank_le _).trans_eq (by simp)
  · intro a ha
    obtain ⟨m, m0, hm⟩ : ∃ m : ℕ, 0 < m ∧ ρ ((Φ.σ : Gal(L/F)) ^ m) = 1 := by
      obtain ⟨m, m0, h⟩ := isOfFinOrder_iff_pow_eq_one.1
        (isOfFinOrder_of_finite (⟨ρ Φ.σ, ⟨_, rfl⟩⟩ : ρ.range))
      refine ⟨m, m0, ?_⟩
      rw [map_pow]
      exact congrArg Subtype.val h
    have hT : T ^ m = 1 := by
      have e : T ^ m = Representation.toInvariants ((rep ρ).comp (MulAction.stabilizer Gal(L/F) Φ.P).subtype)
          (Φ.P.inertia (MulAction.stabilizer Gal(L/F) Φ.P)) (Φ.σ ^ m) := (map_pow _ _ _).symm
      rw [e]
      refine LinearMap.ext fun w => Subtype.ext ?_
      have e2 : ρ ((Φ.σ ^ m : MulAction.stabilizer Gal(L/F) Φ.P) : Gal(L/F)) = 1 := hm
      change rep ρ ((Φ.σ ^ m : MulAction.stabilizer Gal(L/F) Φ.P) : Gal(L/F)) w.1 = w.1
      rw [Ok.rep_eq_one ρ e2]
      rfl
    have r : (T.charpoly).IsRoot a := (isRoot_of_mem_roots ha)
    obtain ⟨w, hw⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly T a).2 r).exists_hasEigenvector
    have p := hw.pow_apply m
    rw [hT] at p
    have : a ^ m = 1 := smul_left_injective ℂ hw.2 (by
      change a ^ m • w = (1 : ℂ) • w
      rw [one_smul]
      exact p.symm)
    exact Complex.norm_eq_one_of_pow_eq_one this m0.ne'
end ArtinSatoTate
