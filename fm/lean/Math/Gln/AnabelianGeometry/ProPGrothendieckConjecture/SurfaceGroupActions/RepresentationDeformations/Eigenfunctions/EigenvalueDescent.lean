import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.JordanDecomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix Polynomial
section
variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
theorem trace_eq_natCast_of_idempotent {A : Matrix n n K} (h : A * A = A) : ∃ m : ℕ, A.trace = m ∧ (m = 0 → A = 0) := by
  have e : IsIdempotentElem (toLin' A) := by
    change toLin' A ∘ₗ toLin' A = _
    rw [← toLin'_mul, h]
  refine ⟨_, (trace_toLin'_eq A).symm.trans (LinearMap.IsIdempotentElem.isProj_range _ e).trace, fun z => toLin'.injective ?_⟩
  rw [map_zero, ← LinearMap.range_eq_bot]
  exact Submodule.finrank_eq_zero.1 z
theorem eq_smul_one_of_rational_vectors_eigen {F : Type} [Field F] [Algebra F K] {P : Matrix n n K} (o : n) (h : ∀ v : n → F, ∃ c : K, P *ᵥ (algebraMap F K ∘ v) = c • (algebraMap F K ∘ v)) : P = P o o • 1 := by
  have s : ∀ k : n, algebraMap F K ∘ Pi.single k 1 = Pi.single k 1 := fun k => funext fun i => by by_cases e : i = k <;> simp [e]
  have a : ∀ i k, i ≠ k → P i k = 0 := fun i k u => by
    obtain ⟨c, e⟩ := h (Pi.single k 1)
    simpa [s, u] using congrFun e i
  ext i k
  by_cases u : i = k
  · subst u
    by_cases w : i = o
    · simp [w]
    obtain ⟨c, e⟩ := h (Pi.single i 1 + Pi.single o 1)
    rw [show algebraMap F K ∘ (Pi.single i 1 + Pi.single o 1 : n → F) = Pi.single i 1 + Pi.single o 1 by rw [← s, ← s]; ext; simp, mulVec_add] at e
    have x := congrFun e i
    have y := congrFun e o
    simp [w, Ne.symm w, a i o w, a o i (Ne.symm w)] at x y
    simp [x, y]
  · simp [a i k u, u]
theorem one_add_smul_tv_mem_symplecticGroup {g : ℕ} (v : Fin g ⊕ Fin g → K) (c : K) : 1 + c • A.tv v ∈ symplecticGroup (Fin g) K := by
  have j : ∀ w : Fin g ⊕ Fin g → K, w ᵥ* J (Fin g) K = -(J (Fin g) K *ᵥ w) := fun w => by rw [← mulVec_transpose, J_transpose, neg_mulVec]
  have jj : J (Fin g) K *ᵥ (J (Fin g) K *ᵥ v) = -v := by rw [mulVec_mulVec, J_squared, neg_mulVec, one_mulVec]
  have z : v ⬝ᵥ (J (Fin g) K *ᵥ v) = 0 := by
    simp [J, dotProduct, mulVec, Fintype.sum_sum_type, one_apply, mul_comm]
  rw [SymplecticGroup.mem_iff, A.tv, transpose_add, transpose_smul, transpose_vecMulVec, transpose_one, add_mul, one_mul, smul_mul_assoc, vecMulVec_mul, j, jj, neg_neg,
    mul_add, mul_one, mul_smul_comm, add_mul, mul_vecMulVec, jj, smul_mul_assoc, vecMulVec_mul_vecMulVec, z]
  simp
end
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem exists_eq_smul_one_of_commute_geometric (os : A.ActionBySymplecticSimilitudes) (ha : LayerCohomology) {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ} (t : TransformsBy ρ φ) (m : IsHomBasisExtendedByZero ⊤ φ) {P : Matrix ι ι ℂ_[p]} (h : ∀ e ∈ X.G, Commute (bc (ρ e)) P) :
    ∃ s : ℂ_[p], P = s • 1 := by
  obtain ⟨-, -, -, cd, -, inj, ho, -⟩ := ha.2 p X ι ρ φ ⊤ t m
  let B : Matrix X.I ι ℂ_[p] := bc (of fun i k => φ k (X.z i))
  have b : ∀ c i, (B *ᵥ c) i = cb φ c (X.z i) := fun c i => by simp [B, cb, mulVec, dotProduct, Algebra.smul_def]
  have o : ∀ c, Continuous (cb φ c) ∧ cb φ c 1 = 0 ∧ ∀ x y, cb φ c (x * y) = cb φ c x + cb φ c y := fun c => by
    have := (ho _).1 ⟨c, rfl⟩
    exact ⟨this.1, by simpa using this.2.2 1 trivial 1 trivial, fun x y => this.2.2 x trivial y trivial⟩
  obtain ⟨L, hL⟩ := (toLin' B).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun c e => inj (funext fun q => by
    rw [show cb φ 0 q = 0 by simp [cb]]
    exact mem_of_isClosed_of_generators_mem₄ ⟨⟨⟨{v | cb φ c v = 0}, fun {x y} u v => ((o c).2.2 x y).trans (by rw [u, v]; simp)⟩, (o c).2.1⟩, fun {x} u => by
      have := (o c).2.2 x⁻¹ x
      rwa [inv_mul_cancel, (o c).2.1, show cb φ c x = 0 from u, add_zero, eq_comm] at this⟩ (isClosed_eq (o c).1 continuous_const)
      (fun i => (b c i).symm.trans (congrFun e i)) q))
  obtain ⟨B', rfl⟩ := toLin'.surjective L
  have l : B' * B = 1 := toLin'.injective (by rw [toLin'_mul, hL, toLin'_one])
  have r : B * B' = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp at cd ⊢; omega))).1 l
  obtain ⟨η, η0, w⟩ := (os p X).2
  have := eq_smul_one_of_rational_vectors_eigen (F := ℚ_[p]) (P := B * P * B') (.inl ⟨0, by have := X.sf.1; omega⟩) fun v => ?_
  · generalize (B * P * B') _ _ = s at this
    refine ⟨s, ?_⟩
    rw [show P = B' * (B * P * B') * B by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.mul_assoc, l]; simp, this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, l]
  obtain rfl | v0 := eq_or_ne v 0
  · exact ⟨0, by ext; simp [mulVec, dotProduct]⟩
  have ev : ∀ᶠ c : ℚ_[p] in nhds 0, ∀ i k, ‖c * A.tv v i k‖ ≤ η := eventually_all.2 fun i => eventually_all.2 fun k =>
    (show Continuous fun c : ℚ_[p] => ‖c * A.tv v i k‖ by fun_prop).continuousAt.eventually_le_const (by simpa using η0)
  obtain ⟨c, c1, c0⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  obtain ⟨e, eG, ak⟩ := w _ (one_add_smul_tv_mem_symplecticGroup v c) (by simpa using c1)
  have k : B * bc (ρ e⁻¹) = bc (1 + c • A.tv v) * B := by
    ext i k
    have s : ∀ q, cb φ (Pi.single k 1) q = algebraMap _ _ (φ k q) := fun q => by simp [cb, Pi.single_apply, Algebra.smul_def]
    have := ak (cb φ (Pi.single k 1)) ⟨(o _).1, fun l u _ => by
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 u
      ext z
      simp [IteratedDifference₂, (o _).2.2]⟩ (o _).2.1 i
    have u := (t.2 k).2 e⁻¹ (X.z i)
    rw [inv_inv] at u
    generalize 1 + c • A.tv v = S at this
    simp only [s, u, map_sum, map_mul, Algebra.smul_def] at this
    simp only [mul_apply, B, map_apply, of_apply, ← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have k' : bc (ρ e⁻¹) * B' = B' * bc (1 + c • A.tv v) := by
    rw [← Matrix.one_mul (_ * B'), ← l, Matrix.mul_assoc, ← Matrix.mul_assoc B, k, Matrix.mul_assoc, r, Matrix.mul_one]
  have cm : B * P * B' * bc (1 + c • A.tv v) = bc (1 + c • A.tv v) * (B * P * B') := by
    rw [Matrix.mul_assoc, ← k', ← Matrix.mul_assoc, Matrix.mul_assoc B, ← (h _ (X.G.inv_mem eG)).eq, ← Matrix.mul_assoc, k]
    simp only [Matrix.mul_assoc]
  generalize B * P * B' = R at cm
  rw [show bc (1 + c • A.tv v) = 1 + algebraMap ℚ_[p] ℂ_[p] c • vecMulVec (algebraMap ℚ_[p] ℂ_[p] ∘ v) (algebraMap ℚ_[p] ℂ_[p] ∘ (J _ _ *ᵥ v)) by
    ext i k; by_cases u : i = k <;> simp [A.tv, vecMulVec_apply, u, -algebraMap_smul], mul_add, add_mul, mul_one, one_mul, add_right_inj, mul_smul_comm, smul_mul_assoc,
    smul_right_inj (by simpa using c0), mul_vecMulVec, vecMulVec_mul] at cm
  obtain ⟨j, hj⟩ : ∃ j, (J (Fin X.g) ℚ_[p] *ᵥ v) j ≠ 0 := Function.ne_iff.1 fun (e : _ = 0) => v0 (by
    have := congrArg (J (Fin X.g) ℚ_[p] *ᵥ ·) e
    simpa [J_squared, neg_mulVec] using this)
  refine ⟨((algebraMap ℚ_[p] ℂ_[p] ∘ (J (Fin X.g) ℚ_[p] *ᵥ v)) ᵥ* R) j / algebraMap ℚ_[p] ℂ_[p] ((J (Fin X.g) ℚ_[p] *ᵥ v) j), funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (by simpa using hj), mul_comm _ (Function.comp _ _ i)]
  exact congrFun (congrFun cm i) j
theorem generalized_eigenvalue_descent_key (ha : LayerCohomology) (av : AV) {Θ : Fam p X.E} (nt : IsNaturalTensorDerivation X.χ 1 Θ) (uu : PowerTraceConditionOutside Θ) {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ O} (t : TransformsBy ρ φ) (m : IsHomBasisExtendedByZero O φ)
    {ρ' : X.E →* Matrix κ κ ℚ_[p]} {φ'} (t' : TransformsBy ρ' φ') (m' : IsHomBasisExtendedByZero ⊤ φ') (z : ℂ_[p]) (h : ∀ v, IsGeneralizedEigenvector (Θ κ ρ') z v → v = 0) :
    (∀ v, IsGeneralizedEigenvector (Θ ι ρ) z v → v = 0) ∧ (O ≠ ⊤ → z ≠ 0) := by
  classical
  obtain ⟨-, -, on, -, t2, -⟩ := ha.2 p X ι ρ φ O t m
  have : Finite (X.Q ⧸ O) := O.quotient_finite_of_isOpen m.1
  have : O.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite ((⊤ : Subgroup X.Q) ⧸ O.subgroupOf ⊤)
  have a : ∀ f : ℂ_[p][X], (O.relIndex ⊤ : ℂ_[p]) * (aeval (Θ κ ρ') f).trace =
      ∑ x : (⊤ : Subgroup X.Q) ⧸ O.subgroupOf ⊤, if x.out.1 ∈ O then (aeval (Θ ι ρ) f).trace else f.eval 0 + f.eval (-1) := fun f => by
    induction f using Polynomial.induction_on' with
    | add f g x y =>
      rw [map_add, trace_add, mul_add, x, y, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp; ring
    | monomial j c =>
      have := av p X ι ρ φ O t m κ ρ' φ' ⊤ 1 Θ t' m' le_top nt 1 j
      rw [finsum_eq_sum_of_fintype, map_one, map_one, bc, Matrix.map_one _ (map_zero _) (map_one _), one_mul] at this
      rw [aeval_monomial, ← Algebra.smul_def, trace_smul, smul_eq_mul, mul_left_comm, this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [one_mul]
      split_ifs with u
      · rw [on _ u, bc, Matrix.map_one _ (map_zero _) (map_one _), one_mul, aeval_monomial, ← Algebra.smul_def, trace_smul, smul_eq_mul]
      · rw [eval_monomial, eval_monomial, ← mul_add]
        congr 1
        rcases j with _ | j
        · rw [pow_zero, mul_one, bc, ← AddMonoidHom.map_trace, t2 _ u, map_ofNat]; norm_num
        · rw [uu ι ρ φ O t m _ u _ (by omega)]; simp
  obtain ⟨f, r, w⟩ := exists_polynomial_isFunctionalCalculus (fun y => if y = z then (1 : ℂ_[p]) else 0) (q := (Θ ι ρ).charpoly * (Θ κ ρ').charpoly * (Polynomial.X * (Polynomial.X - C (-1))))
    (mul_ne_zero (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero) (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)))
  have w1 := w _ (Θ ι ρ) (by simp only [map_mul, aeval_self_charpoly, zero_mul])
  have w2 := w _ (Θ κ ρ') (by simp only [map_mul, aeval_self_charpoly, zero_mul, mul_zero])
  have e2 : aeval (Θ κ ρ') f = 0 := matrix_ext_of_generalizedEigenvectors _ fun y v g => by
    rw [w2 y v g, zero_mulVec]
    beta_reduce
    split_ifs with u
    · rw [h v (u ▸ g), smul_zero]
    · exact zero_smul _ _
  obtain ⟨k, k1, k2⟩ := trace_eq_natCast_of_idempotent (A := aeval (Θ ι ρ) f) (matrix_ext_of_generalizedEigenvectors _ fun y v g => by
    rw [← mulVec_mulVec, w1 y v g, mulVec_smul, w1 y v g]; beta_reduce; split_ifs <;> simp)
  have s := a f
  rw [e2, trace_zero, mul_zero, k1, r 0 (by simp), r (-1) (by simp)] at s
  have s' : ∑ x : (⊤ : Subgroup X.Q) ⧸ O.subgroupOf ⊤, (if x.out.1 ∈ O then k else (if 0 = z then 1 else 0) + if -1 = z then 1 else 0) = 0 := by exact_mod_cast s.symm
  have s2 := fun y : X.Q => Finset.sum_eq_zero_iff.1 s' (QuotientGroup.mk ⟨y, trivial⟩) (Finset.mem_univ _)
  have o : ∀ y : X.Q, (QuotientGroup.mk ⟨y, trivial⟩ : (⊤ : Subgroup X.Q) ⧸ O.subgroupOf ⊤).out.1 ∈ O ↔ y ∈ O := fun y => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (O.subgroupOf ⊤) ⟨y, trivial⟩
    rw [e]
    exact O.mul_mem_cancel_right u.2
  simp only [o] at s2
  refine ⟨fun v g => ?_, fun u e => u ((Subgroup.eq_top_iff' _).2 fun y => by_contra fun n => by simpa [n, e] using s2 y)⟩
  simpa [k2 (by simpa using s2 1)] using (w1 z v g).symm
theorem integralEigenvaluesOfRigid_of_layerCohomology : A.ActionBySymplecticSimilitudes → LayerCohomology → AV → IntegralEigenvaluesOfRigid := fun os ha av p _ X Θ nt rg uu ι _ _ ρ φ O t m z hz => by
  classical
  obtain ⟨-, d, ρ', φ', t', m'⟩ := (ha.1 p X ⊤).2 ⟨isOpen_univ, fun _ _ _ => trivial⟩
  obtain ⟨N, -, n1, n2⟩ := (ha.1 p X ⊤).1 isOpen_univ
  obtain ⟨-, d1, ρ1, φ1, t1, m1⟩ := (ha.1 p X N).2 n1
  obtain ⟨f, -, w⟩ := exists_polynomial_isFunctionalCalculus (fun y : ℂ_[p] => if ∃ k : ℤ, y = k then (1 : ℂ_[p]) else 0) (Θ _ ρ').charpoly_monic.ne_zero
  obtain ⟨s, e⟩ := exists_eq_smul_one_of_commute_geometric os ha t' m' fun e => commute_rep_aeval_of_rigid rg (ha.2 p X _ ρ' φ' ⊤ t' m').2.1 f fun T θ c s => matrix_ext_of_generalizedEigenvectors T fun y v g => by
    have u := w _ T (c ▸ aeval_self_charpoly T)
    have : (∃ k : ℤ, y + 1 = k) ↔ ∃ k : ℤ, y = k := ⟨fun ⟨k, e⟩ => ⟨k - 1, by push_cast; rw [← e]; ring⟩, fun ⟨k, e⟩ => ⟨k + 1, by push_cast; rw [e]⟩⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, u _ _ (g.shift s), u _ _ g, mulVec_smul]
    simp only [this]
  have u := w _ _ (aeval_self_charpoly (Θ _ ρ'))
  rw [e] at u
  have s0 : s ≠ 0 := fun s0 => (generalized_eigenvalue_descent_key ha av nt uu t1 m1 t' m' 0 fun v g => by
    have := u 0 v g
    beta_reduce at this
    rw [if_pos ⟨0, by simp⟩] at this
    simpa [s0] using this.symm).2 n2 rfl
  by_contra n
  obtain ⟨v, g⟩ := Module.End.HasEigenvalue.exists_hasEigenvector (f := toLin' (Θ ι ρ)) (μ := z)
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by rwa [charpoly_toLin']))
  refine g.2 ((generalized_eigenvalue_descent_key ha av nt uu t m t' m' z fun v g => ?_).1 v (generalizedEigenvector_iff_mem_maxGenEigenspace.2 (Module.End.eigenspace_le_maxGenEigenspace g.1)))
  simpa [n, s0, smul_mulVec] using u z v g
end ProPGrothendieck.SurfaceGroupOuterActions.C
