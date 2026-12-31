import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.OrderFiltration
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Mathlib
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
section
open scoped Topology ENNReal ComplexConjugate Classical
open NumberField MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.SimpleSupercuspidalPlace
open SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.SimpleSupercuspidal
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem setup (hn : 0 < n) : ∃ (r : ℝ) (V : Val (Fv F v) n r), r ^ n = qv v := by
  obtain ⟨r, hr, hq⟩ : ∃ r : ℝ, 1 < r ∧ r ^ n = qv v :=
    ⟨qv v ^ (n⁻¹ : ℝ), Real.one_lt_rpow (one_lt_residueCard₇ v) (by positivity), Real.rpow_inv_natCast_pow (residueCard_pos₃ v).le hn.ne'⟩
  exact ⟨r, ⟨hr, hn, fun x hx => by
    obtain ⟨e, he⟩ := exists_norm_zpow hx
    exact ⟨e, by rw [he, ← hq, _root_.zpow_mul, zpow_natCast]⟩⟩, hq⟩
theorem unif_r {r : ℝ} (V : Val (Fv F v) n r) (hq : r ^ n = qv v) : ‖(unif v).val‖ = r ^ (-(n : ℤ)) := by
  rw [norm_unif, ← hq, _root_.zpow_neg, zpow_natCast]
theorem ex_t (hn : 0 < n) {r : ℝ} [V : Val (Fv F v) n r] (hq : r ^ n = qv v) (D : Dat (Fv F v) n r) :
    ∃ t : SimpleSupercuspidalType v n, t.J = J (Fv F v) n r ∧ t.χ = D.χ := by
  have hϖ := unif_r V hq
  obtain ⟨-, -, i1, i2⟩ := iwahoriBruhat F v n (unif v) (norm_unif v)
  have iw : ∀ a ∈ AutomorphicRepresentationsGL.Iw v n, B r 0 a.val := fun a ha => B.mem_iwahoriOrder_of_norm (mem_integralGLSubgroup.1 ((i1 a).1 ha).1).1 ((i1 a).1 ha).2
  have iw' : ∀ a ∈ AutomorphicRepresentationsGL.Iw v n, a ∈ I (Fv F v) n r := fun a ha => ⟨iw a ha, iw _ (inv_mem ha)⟩
  have c2 : ∀ {a : M (Fv F v) n}, Cong v 2 a → B r 2 (a - 1) := fun h i j => (h i j).trans (by
    rw [← hq, ← inv_pow, ← pow_mul, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, rle (V := V)]; push_cast; omega)
  have c0 : ∀ {a : M (Fv F v) n}, Cong v 2 a → B r 0 a := fun h => by
    simpa using ((c2 h).mono (m' := 0) (by omega)).add B.one
  have op : IsOpen (J (Fv F v) n r : Set (GLv (Fin n) v)) :=
    Subgroup.isOpen_mono (H₁ := PrincipalCongruenceSubgroupGL v (Fin n) 2) (fun a ha => ⟨⟨c0 ha.1, c0 ha.2⟩, 1, by simp, by simpa using (c2 ha.1).mono (by omega)⟩)
      (principalCongruenceSubgroupGL_open (v := v) (ι := Fin n) 2)
  have le : J (Fv F v) n r ≤ IntegralGLSubgroup v (Fin n) := fun a ha => mem_integralGLSubgroup.2 ⟨ha.1.1.int, ha.1.2.int⟩
  obtain ⟨z, z1, z2⟩ := D.pow
  refine ⟨⟨J _ n r, D.χ, D.g, op, integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ op) le, D.chi_mul, ?_, le,
    fun u hu => ⟨⟨B.diag fun _ => by simp [hu], B.diag fun _ => by simp [hu]⟩, u, hu, ?_⟩, D.nrm, ?_, ⟨z, z2⟩, fun c hc x => ?_,
    D.irreducible_charpoly_zpow_mul_of_isCoprime, fun x hx => ?_⟩, rfl, rfl⟩
  · filter_upwards [(principalCongruenceSubgroupGL_open (v := v) (ι := Fin n) 2).mem_nhds (one_mem _)] with a ha
    rw [D.chi_one ((c2 ha.1).mono (by omega)), D.L_two (c2 ha.1)]
  · simpa [smul_one_eq_diagonal] using B.zero
  · have := congrArg (fun x : GLv (Fin n) v => ‖x.val.det‖) z2
    simp only [Units.val_pow_eq_pow_val, det_pow, norm_pow, GeneralLinearGroup.coe_scalar, scalar_apply, det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne').1 this, z1, ← hϖ, norm_unif]
  · obtain ⟨u, μ, κ, hκ, hu, e⟩ := iwasawa_GL x⁻¹
    have hp : Up (u * tμ n v μ).val := fun s t h => by
      rw [Units.val_mul, show (tμ n v μ).val = diagonal _ from rfl, mul_diagonal, hu s t h.le, one_apply_ne h.ne', zero_mul]
    have hp' : Up ((u * tμ n v μ)⁻¹).val := by
      have := (u * tμ n v μ).invertible
      rw [coe_units_inv]
      exact fun s t h => blockTriangular_inv_of_blockTriangular (b := id) (fun s t h => hp s t h) h
    have e' : x * (u * tμ n v μ) = κ⁻¹ := by rw [← inv_inv x, e]; group
    obtain ⟨a, ha, b, hb, w, m, hm⟩ := i2 (x * (u * tμ n v μ))
    have hK : a * (x * (u * tμ n v μ)) * b ∈ IntegralGLSubgroup v (Fin n) :=
      mul_mem (mul_mem ((i1 a).1 ha).1 (e' ▸ inv_mem hκ)) ((i1 b).1 hb).1
    obtain ⟨y, h, h1⟩ := D.cusp hc hp hp' (iw' a ha) (iw' b hb) hm (mem_integralGLSubgroup.1 hK).1 (mem_integralGLSubgroup.1 hK).2
    refine ⟨_, mem_unipotentRadicalGL.2 fun s t l => ?_, h1⟩
    change (1 + y) s t = _
    rw [Matrix.add_apply, h s t, add_zero]
    rintro ⟨l1, l2⟩
    simp [l1, l2.not_ge] at l
  · obtain ⟨a, ha, b, hb, w, m, hm⟩ := i2 x
    exact D.int (iw' a ha) (iw' b hb) hm hx
theorem ex_N : ∃ N : ℕ, 1 ≤ N ∧ ‖(N : Fv F v)‖ < 1 := by
  refine ⟨Ideal.absNorm v.asIdeal, by have := NumberField.HeightOneSpectrum.one_lt_absNorm v; omega, ?_⟩
  have := (norm_toCompletion_lt_one_iff₂ (v := v) ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F)).2 (Ideal.absNorm_mem _)
  simpa using this
theorem psi_pow {r : ℝ} (D : Dat (Fv F v) n r) (y : Fv F v) (N : ℕ) : D.ψ y ^ N = D.ψ ((N : Fv F v) * y) := by
  induction N with
  | zero => simpa using (D.triv 0 (by simp)).symm
  | succ N ih => rw [pow_succ, ih, ← D.add]; congr 1; push_cast; ring
theorem psi_root {r : ℝ} (D : Dat (Fv F v) n r) (y : Fv F v) : ∃ N : ℕ, 1 ≤ N ∧ D.ψ y ^ N = 1 := by
  obtain ⟨N, h1, h2⟩ := ex_N (v := v)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (x := 1 / (‖y‖ + 1)) (by positivity) h2
  refine ⟨N ^ m, Nat.one_le_pow _ _ h1, ?_⟩
  rw [psi_pow]
  refine D.triv _ ?_
  rw [norm_mul, Nat.cast_pow, norm_pow]
  have h3 : 0 < ‖y‖ + 1 := by positivity
  rw [lt_div_iff₀ h3] at hm
  nlinarith [norm_nonneg y, pow_nonneg (norm_nonneg (N : Fv F v)) m]
theorem alg_root {z : ℂ} {N : ℕ} (hN : 1 ≤ N) (h : z ^ N = 1) : IsAlgebraic ℚ z :=
  ⟨Polynomial.X ^ N - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by omega) 1, by simp [h]⟩
theorem alg_f {r : ℝ} [V : Val (Fv F v) n r] (D : Dat (Fv F v) n r) (t : SimpleSupercuspidalType v n) (ht : t.χ = D.χ) (x : GLv (Fin n) v) :
    IsAlgebraic ℚ (t.f 0 x) := by
  unfold SimpleSupercuspidalType.f
  split_ifs
  · obtain ⟨N, h1, h2⟩ := psi_root D (trace ((D.g⁻¹).val * ((((t.g ^ (0 : ℤ))⁻¹ * x).val ⟨0, V.hn⟩ ⟨0, V.hn⟩)⁻¹ •
      ((t.g ^ (0 : ℤ))⁻¹ * x).val - 1)))
    refine alg_root h1 (z := conj (t.χ ((t.g ^ (0 : ℤ))⁻¹ * x))) ?_
    rw [← map_pow, ht]
    change conj (D.ψ _ ^ N) = 1
    rw [h2, map_one]
  · exact isAlgebraic_zero
theorem psi_congr {r : ℝ} (D : Dat (Fv F v) n r) {a b : Fv F v} (h : ‖a - b‖ < 1) : D.ψ a = D.ψ b := by
  rw [← sub_add_cancel a b, D.add, D.triv _ h, one_mul]
theorem sum_zero {r : ℝ} (D : Dat (Fv F v) n r) {R : Finset (Fv F v)} (r1 : ∀ r ∈ R, ‖r‖ ≤ 1)
    (r2 : ∀ r ∈ R, ∀ r' ∈ R, ‖r - r'‖ < 1 → r = r') (r3 : ∀ x, ‖x‖ ≤ 1 → ∃ r ∈ R, ‖x - r‖ < 1)
    {x : Fv F v} (hx1 : ‖x‖ ≤ 1) (hx2 : D.ψ x ≠ 1) {y : Fv F v} (hy : ‖y‖ = 1) : ∑ r ∈ R, D.ψ (r * y) = 0 := by
  have y0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy]; exact one_ne_zero)
  set w := x * y⁻¹
  have hw : ‖w‖ ≤ 1 := by rw [norm_mul, norm_inv, hy]; simpa using hx1
  let σ : Fv F v → Fv F v := fun a => if h : ‖a + w‖ ≤ 1 then (r3 _ h).choose else 0
  have hσ : ∀ a ∈ R, σ a ∈ R ∧ ‖a + w - σ a‖ < 1 := fun a ha => by
    have h : ‖a + w‖ ≤ 1 := norm_add_le_of_le_local (r1 a ha) hw
    simp only [σ, dif_pos h]; exact (r3 _ h).choose_spec
  have inj : Set.InjOn σ R := fun a ha b hb e => r2 a ha b hb (by
    have l := (hσ a ha).2; have l' := (hσ b hb).2
    rw [show a - b = (a + w - σ a) - (b + w - σ b) by rw [e]; ring, sub_eq_add_neg]
    exact norm_add_lt_of_lt_local l (by rwa [norm_neg]))
  have im : R.image σ = R := Finset.eq_of_subset_of_card_le (fun a ha => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha; exact (hσ b hb).1) (Finset.card_image_of_injOn inj).ge
  have key : ∑ r ∈ R, D.ψ (r * y) = (∑ r ∈ R, D.ψ (r * y)) * D.ψ x := by
    conv_lhs => rw [← im]
    rw [Finset.sum_image inj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [psi_congr D (b := (a + w) * y) (by
      rw [← sub_mul, norm_mul, hy, mul_one, norm_sub_rev]; exact (hσ a ha).2), ← D.add]
    congr 1; simp only [w]; field_simp
  have : (∑ r ∈ R, D.ψ (r * y)) * (1 - D.ψ x) = 0 := by rw [mul_sub, mul_one, ← key, sub_self]
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (Ne.symm hx2))
theorem exists_units_characterSum_eq_neg_one {r : ℝ} (D : Dat (Fv F v) n r) (hn : 2 ≤ n) : ∃ U : Finset (Fv F v)ˣ, (∀ u ∈ U, ‖u.val‖ = 1) ∧
    ∀ y : Fv F v, ‖y‖ = 1 → ∑ u ∈ U, D.ψ (u.val * y) = -1 := by
  obtain ⟨R, -, r1, r2, r3⟩ := exists_reps v
  obtain ⟨x, hx1, hx2⟩ := D.nt ⟨0, by omega⟩ (fun h => by
    have := D.hσ ⟨0, by omega⟩
    rw [h, zero_add, Nat.mod_eq_of_lt (by omega)] at this
    simp at this)
  obtain ⟨r₀, hr₀, h₀⟩ := r3 0 (by simp)
  rw [zero_sub, norm_neg] at h₀
  have hR : ∀ a ∈ R.erase r₀, ‖a‖ = 1 := fun a ha => by
    obtain ⟨ne, ha⟩ := Finset.mem_erase.1 ha
    refine le_antisymm (r1 a ha) (not_lt.1 fun l => ne (r2 a ha r₀ hr₀ ?_))
    rw [sub_eq_add_neg]; exact norm_add_lt_of_lt_local l (by rwa [norm_neg])
  let φ : Fv F v → (Fv F v)ˣ := fun a => if h : a = 0 then 1 else Units.mk0 a h
  have hφ : ∀ a ∈ R.erase r₀, (φ a).val = a := fun a ha => by
    have : a ≠ 0 := fun e => by simpa [e] using hR a ha
    simp [φ, this]
  refine ⟨(R.erase r₀).image φ, ?_, fun y hy => ?_⟩
  · simp only [Finset.mem_image]; rintro _ ⟨a, ha, rfl⟩; rw [hφ a ha]; exact hR a ha
  · rw [Finset.sum_image (fun a ha b hb e => by rw [← hφ a ha, ← hφ b hb, e])]
    rw [Finset.sum_congr rfl fun a ha => by rw [hφ a ha]]
    have := Finset.add_sum_erase R (fun r => D.ψ (r * y)) hr₀
    rw [sum_zero D r1 r2 r3 hx1 hx2 hy, D.triv (r₀ * y) (by rw [norm_mul, hy, mul_one]; exact h₀)] at this
    linear_combination this
end DedekindConjecture.SimpleSupercuspidalPlace
end
end
section
open Matrix Polynomial
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder
noncomputable section
namespace DedekindConjecture.ArchimedeanRootsGram
variable {n : ℕ}
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
theorem roots_enum (P : ℂ[X]) (hs : P.Separable) (hd : P.natDegree = n) :
    ∃ d : Fin n → ℂ, Function.Injective d ∧ ∀ i, d i ∈ P.roots := by
  have h : P.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hd]
  let e := Finset.equivFinOfCardEq h
  exact ⟨fun i => (e.symm i).1, fun i j hij => e.symm.injective (Subtype.ext hij),
    fun i => Multiset.mem_toFinset.1 (e.symm i).2⟩
theorem exists_mul_eq_mul_diagonal (A : M n) (d : Fin n → ℂ) (hi : Function.Injective d) (hr : ∀ i, d i ∈ A.charpoly.roots) :
    ∃ V : M n, IsUnit V ∧ A * V = V * diagonal d := by
  have h : ∀ i, ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = d i • v := fun i => by
    have h1 := (mem_roots'.1 (hr i)).2
    rw [IsRoot, Matrix.eval_charpoly, ← exists_mulVec_eq_zero_iff] at h1
    obtain ⟨v, h0, hv⟩ := h1
    refine ⟨v, h0, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at hv
    rw [← hv]; ext k; simp [mulVec_diagonal]
  choose v h0 hv using h
  have li : LinearIndependent ℂ v := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) d hi v fun i =>
    ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hv i), h0 i⟩
  refine ⟨(of v)ᵀ, linearIndependent_cols_iff_isUnit.1 li, ?_⟩
  ext k i
  have := congrFun (hv i) k
  simpa [mul_apply, mulVec, dotProduct, diagonal, mul_comm] using this
theorem qr (V : M n) : ∃ U R : M n, Uᴴ * U = 1 ∧ R.IsUpperTriangular ∧ V = U * R := by
  let f : Fin n → EuclideanSpace ℂ (Fin n) := fun j => WithLp.toLp 2 fun i => V i j
  have h : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis h f
  refine ⟨of fun i j => b j i, b.toBasis.toMatrix f, ?_,
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular h f, ?_⟩
  · ext i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    rw [one_apply, ← this]
    simp [mul_apply, PiLp.inner_apply, mul_comm]
  · ext i j
    have := congrArg (fun x : EuclideanSpace ℂ (Fin n) => x i) (b.sum_repr (f j))
    simpa [mul_apply, Module.Basis.toMatrix_apply, mul_comm, f] using this.symm
theorem normal (A V : M n) (d : Fin n → ℂ) (hV : IsUnit V) (h : A * V = V * diagonal d)
    (ht : (A * Aᴴ).trace = (diagonal d * (diagonal d)ᴴ).trace) :
    ∃ U : M n, IsUnit U ∧ A * U = U * diagonal d ∧ Aᴴ * U = U * (diagonal d)ᴴ := by
  obtain ⟨U, R, hU, hR, rfl⟩ := qr V
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have uR : IsUnit R := isUnit_of_mul_isUnit_right hV
  have dR : IsUnit R.det := (isUnit_iff_isUnit_det _).1 uR
  obtain ⟨T, hT⟩ : ∃ T, T = Uᴴ * A * U := ⟨_, rfl⟩
  have e1 : T * R = R * diagonal d := by
    rw [hT, mul_assoc, mul_assoc, h, mul_assoc U, ← mul_assoc, hU, one_mul]
  have tri : T.IsUpperTriangular := by
    have := invertibleOfIsUnitDet R dR
    have : T = R * diagonal d * R⁻¹ := by rw [← e1, mul_nonsing_inv_cancel_right _ _ dR]
    rw [this]
    exact (hR.mul (blockTriangular_diagonal d)).mul (blockTriangular_inv_of_blockTriangular hR)
  have dg : ∀ i, T i i = d i := fun i => by
    have r0 : R i i ≠ 0 := by
      rw [det_of_isUpperTriangular hR] at dR
      exact Finset.prod_ne_zero_iff.1 dR.ne_zero i (Finset.mem_univ _)
    have := congrFun (congrFun e1 i) i
    rw [mul_diagonal, mul_apply, Finset.sum_eq_single i (fun k _ hk => by
      rcases lt_or_gt_of_ne hk with h | h
      · rw [tri h, zero_mul]
      · rw [hR h, mul_zero]) (by simp), mul_comm] at this
    exact mul_left_cancel₀ r0 this
  have tT : (T * Tᴴ).trace = (diagonal d * (diagonal d)ᴴ).trace := by
    rw [← ht, hT]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    rw [trace_mul_comm, ← mul_assoc U, hU', one_mul, mul_assoc, mul_assoc, hU', mul_one]
  have e2 : T - diagonal d = 0 := by
    rw [← trace_mul_conjTranspose_self_eq_zero_iff, conjTranspose_sub, sub_mul, mul_sub, mul_sub, trace_sub,
      trace_sub, trace_sub, tT]
    simp [trace, diagonal_conjTranspose, dg]
  rw [sub_eq_zero, hT] at e2
  refine ⟨U, IsUnit.of_mul_eq_one _ hU', ?_, ?_⟩
  · rw [← e2, ← mul_assoc, ← mul_assoc, hU', one_mul]
  · rw [← e2]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← mul_assoc, hU', one_mul]
theorem eq_mul_diagonal_of_eigenvalues_compatible (X Y U V : M n) (a b a' b' : Fin n → ℂ) (hU : IsUnit U) (h1 : X * U = U * diagonal a)
    (h2 : X * V = V * diagonal b) (h3 : Y * U = U * diagonal a') (h : ∀ i j, a i = b j → a' i = b' j) :
    Y * V = V * diagonal b' := by
  have dU := (isUnit_iff_isUnit_det _).1 hU
  obtain ⟨W, rfl⟩ : ∃ W, V = U * W := ⟨U⁻¹ * V, (mul_nonsing_inv_cancel_left _ _ dU).symm⟩
  rw [← mul_assoc, h1, mul_assoc, mul_assoc] at h2
  have h4 := hU.mul_left_cancel h2
  rw [← mul_assoc, h3, mul_assoc, mul_assoc]
  congr 1
  ext i j
  have := congrFun (congrFun h4 i) j
  rw [diagonal_mul, mul_diagonal] at this ⊢
  by_cases w : W i j = 0
  · simp [w]
  · rw [mul_comm] at this
    rw [h i j (mul_left_cancel₀ w this), mul_comm]
theorem pow_diag {A U : M n} {d : Fin n → ℂ} (h : A * U = U * diagonal d) (k : ℕ) :
    A ^ k * U = U * diagonal fun i => d i ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, diagonal_mul_diagonal]; simp [pow_succ]
theorem mul_diag {A B U : M n} {a b : Fin n → ℂ} (h : A * U = U * diagonal a) (h' : B * U = U * diagonal b) :
    A * B * U = U * diagonal fun i => a i * b i := by
  rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, diagonal_mul_diagonal]
theorem sym_eq (A B U V : M n) (d : Fin n → ℂ) (hU : IsUnit U) (hV : IsUnit V)
    (a1 : A * U = U * diagonal d) (a2 : Aᴴ * U = U * (diagonal d)ᴴ)
    (b1 : B * V = V * diagonal d) (b2 : Bᴴ * V = V * (diagonal d)ᴴ) (hQ : A * Aᴴ = B * Bᴴ)
    (hs : ∀ i j, ‖d i‖ = ‖d j‖ → d j = d i ∨ d j = conj (d i)) (k l : ℕ) :
    A ^ k * Aᴴ ^ l + A ^ l * Aᴴ ^ k = B ^ k * Bᴴ ^ l + B ^ l * Bᴴ ^ k := by
  rw [diagonal_conjTranspose] at a2 b2
  have key : ∀ {A U : M n}, A * U = U * diagonal d → Aᴴ * U = U * diagonal (star d) →
      (A ^ k * Aᴴ ^ l + A ^ l * Aᴴ ^ k) * U =
        U * diagonal fun i => d i ^ k * star d i ^ l + d i ^ l * star d i ^ k := fun a1 a2 => by
    rw [add_mul, mul_diag (pow_diag a1 k) (pow_diag a2 l), mul_diag (pow_diag a1 l) (pow_diag a2 k), ← mul_add,
      diagonal_add]
  refine hV.mul_right_cancel ?_
  rw [key b1 b2]
  refine eq_mul_diagonal_of_eigenvalues_compatible _ _ U V _ _ _ _ hU (mul_diag a1 a2) (hQ ▸ mul_diag b1 b2) (key a1 a2) fun i j h => ?_
  have : ‖d i‖ = ‖d j‖ := by
    have := congrArg norm h
    simpa [mul_self_inj] using this
  rcases hs i j this with e | e
  · simp [e]
  · simp [e]; ring
theorem root (B : Matrix (Fin n) (Fin n) ℝ) (h : B.PosDef) : ∃ x : GL (Fin n) ℝ, B = x.val * x.valᵀ := by
  obtain ⟨y, hy, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp h.isStrictlyPositive
  refine ⟨hy.star.unit, ?_⟩
  simpa [star_eq_conjTranspose] using e
end DedekindConjecture.ArchimedeanRootsGram
end
end
section
open NumberField Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
abbrev RealGeneralLinearGroup (n : ℕ) := GL (Fin n) ℝ
section defs
variable {n : ℕ}
def cyc {A : Type} [CommRing A] (g : Matrix (Fin n) (Fin n) A) (ξ : Fin n → A) : Matrix (Fin n) (Fin n) A :=
  of fun i => ξ ᵥ* g ^ i.val
def dW (l : List (Fin n × Fin n)) (w : RealGeneralLinearGroup n → ℂ) : RealGeneralLinearGroup n → ℂ := l.foldr (fun p f => RamanujanSelberg.elementaryLieDerivative (MonoidHom.id _) p.1 p.2 f) w
def tor (x : Fin n → ℝ) : RealGeneralLinearGroup n := ⟨diagonal fun i => Real.exp (x i), diagonal fun i => Real.exp (-x i),
  by simp [← Real.exp_add], by simp [← Real.exp_add]⟩
def gau (ε : ℝ) (N : ℕ) (x : Fin n → ℝ) : ℝ := Real.exp (∑ i, (((n : ℝ) - 1) / 2 - i.val) * x i) *
  ∏ i : Fin n, ∏ j : Fin n, if j.val = i.val + 1 then Real.exp (ε * |x i - x j|) / (1 + Real.exp (x i - x j)) ^ N else 1
def Sep (P : ℝ[X]) : Prop := P.Separable ∧ ∀ z ∈ P.aroots ℂ, ∀ z' ∈ P.aroots ℂ, ‖z‖ = ‖z'‖ → z' = z ∨ z' = conj z
def Near (c : RealGeneralLinearGroup n) (δ : ℝ) (g : RealGeneralLinearGroup n) : Prop := ∀ i j, |(g.val * g.valᵀ - c.val * c.valᵀ) i j| ≤ δ
def SmR (a : RealGeneralLinearGroup n → ℝ) : Prop := HasCompactSupport a ∧
  ∃ Φ : (Fin n → Fin n → ℝ) → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ g, a g = Φ fun i j => g.val i j
def cvR {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G) (a b : G → ℝ) (g : G) : ℝ := ∫ y, a y * b (y⁻¹ * g) ∂μ
end defs
def GaugeA : Prop := ∀ (n i : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (E : Fin n → Fin n → Module.End ℂ V)
  (lam : Multiset ℂ), i ≤ n → UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E → lam.card = n → (∀ z ∈ lam, z.re = 0) →
  (∀ u v, RamanujanSelberg.capelliColumnDet E u v = (lam.map (u + ·)).prod • v) → ∃ r : List ℂ, (∀ z ∈ r, z.re = (i : ℝ) * ((n : ℝ) - i) / 2) ∧
    ∀ v, ∃ y : Fin n → Fin n → V, (r.map fun z => (∑ a with a.val < i, E a a) - z • (1 : Module.End ℂ V)).prod v =
      ∑ a with a.val < i, ∑ b with i ≤ b.val, E a b (y a b)
def GaugeO : Prop := ∀ (r : List ℂ) (ρ η ε : ℝ), (∀ z ∈ r, z.re = ρ) → 0 < ε → ∃ C : ℝ, ∀ (f : ℝ → ℂ) (B : ℝ),
  ContDiff ℝ ∞ f → (∀ k < r.length, ‖iteratedDeriv k f 0‖ ≤ B) →
  (∀ x ≤ 0, ‖r.foldr (fun z g y => deriv g y - z * g y) f x‖ ≤ B * Real.exp (η * x)) →
  ∀ x ≤ 0, ‖f x‖ ≤ C * B * Real.exp (min η (ρ - ε) * x)
def GaugeL : Prop := ∀ (n : ℕ) (ι : Type) (w : ι → RealGeneralLinearGroup n → ℂ) (σ : ℝ) (lam : Multiset ℂ), σ ≠ 0 → (∀ z ∈ lam, z.re = 0) →
  (∀ a, RamanujanSelberg.InfAt (MonoidHom.id _) (w a) lam) →
  (∀ a u g, SymplecticTransfer.UniT u → w a (u * g) = Complex.exp ((σ * SymplecticTransfer.supA u.val : ℝ) * Complex.I) * w a g) →
  (∀ l, ∃ C, ∀ a g, ‖dW l (w a) g‖ ≤ C) → ∀ ε > (0 : ℝ), ∀ N, ∃ C, ∀ a x, ‖w a (tor x)‖ ≤ C * gau ε N x
def ArchimedeanNormalConjugate : Prop := ∀ (n : ℕ) (γ : RealGeneralLinearGroup n), Sep γ.val.charpoly → ∃ x₀ : RealGeneralLinearGroup n, ∀ g : Matrix (Fin n) (Fin n) ℝ,
  g.charpoly = γ.val.charpoly → g * gᵀ = (x₀⁻¹ * γ * x₀).val * (x₀⁻¹ * γ * x₀).valᵀ →
  ∀ ξ, |(cyc g ξ).det| = |(cyc (x₀⁻¹ * γ * x₀).val ξ).det|
def ArchimedeanOrbitalIntegral₂ : Prop := ∀ (n : ℕ) (γ : RealGeneralLinearGroup n) (ξ : Fin n → ℝ) (s₀ : ℂ), Sep γ.val.charpoly → (cyc γ.val ξ).det ≠ 0 →
  ∃ (c : RealGeneralLinearGroup n) (δ : ℝ) (Φ : (Fin n → ℝ) → ℝ), 0 < δ ∧ ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
    ∀ [MeasurableSpace (RealGeneralLinearGroup n)] [BorelSpace (RealGeneralLinearGroup n)] (μ : Measure (RealGeneralLinearGroup n)) (f : RealGeneralLinearGroup n → ℝ), μ.IsHaarMeasure → Continuous f →
      (∀ g, 0 ≤ f g) → 0 < f c → (∀ g, f g ≠ 0 → Near c δ g) →
      (HasCompactSupport fun x : RealGeneralLinearGroup n => f (x⁻¹ * γ * x) * Φ (ξ ᵥ* x.val)) ∧
      (Differentiable ℂ fun s : ℂ => ∫ x, ((f (x⁻¹ * γ * x) * Φ (ξ ᵥ* x.val) : ℝ) : ℂ) * (|x.val.det| : ℝ) ^ s ∂μ) ∧
      ∫ x, ((f (x⁻¹ * γ * x) * Φ (ξ ᵥ* x.val) : ℝ) : ℂ) * (|x.val.det| : ℝ) ^ s₀ ∂μ ≠ 0
def ArchimedeanTestFunctions : Prop := ∀ (n : ℕ) (c : RealGeneralLinearGroup n) (δ : ℝ), 0 < δ → ∃ α β υ : RealGeneralLinearGroup n → ℝ, SmR α ∧ SmR β ∧ SmR υ ∧
  (∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℝ (Fin n), ∀ g, α (g * k) = α g) ∧
  ∀ [MeasurableSpace (RealGeneralLinearGroup n)] [BorelSpace (RealGeneralLinearGroup n)] (μ : Measure (RealGeneralLinearGroup n)), μ.IsHaarMeasure →
    let f := cvR μ (cvR μ υ α) fun x => cvR μ υ β x⁻¹
    Continuous f ∧ (∀ g, 0 ≤ f g) ∧ 0 < f c ∧ ∀ g, f g ≠ 0 → Near c δ g
def IwasawaRankinSelbergConvergence : Prop := ∀ (n : ℕ) (a b : ℝ), 0 < n → 0 < a → a ≤ b → ∃ (ε : ℝ) (N M : ℕ), 0 < ε ∧
  Integrable fun x : Fin n → ℝ => gau ε N x ^ 2 * Real.exp (-2 * ∑ i, (((n : ℝ) - 1) / 2 - i.val) * x i) *
    (1 + ∑ i with i.val + 1 = n, Real.exp (x i)) ^ (-(M : ℝ)) * (Real.exp (a * ∑ i, x i) + Real.exp (b * ∑ i, x i))
end DedekindConjecture
end
end
section
open Matrix MeasureTheory Topology Filter Set
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture
namespace archb
section conv
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

theorem exists_ne_zero_of_realConv_ne_zero {a b : G → ℝ} {g : G} (h : cvR μ a b g ≠ 0) : ∃ y, a y ≠ 0 ∧ b (y⁻¹ * g) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have e : ∀ y, a y * b (y⁻¹ * g) = 0 := fun y => by
    by_cases hy : a y = 0
    · simp [hy]
    · simp [hc y hy]
  simp [cvR, e]

theorem continuous_realConv {a b : G → ℝ} (ha : Continuous a) (hs : HasCompactSupport a) (hb : Continuous b) :
    Continuous (cvR μ a b) := by
  have hu : Continuous (Function.uncurry fun (g y : G) => a y * b (y⁻¹ * g)) :=
    (ha.comp continuous_snd).mul (hb.comp (continuous_snd.inv.mul continuous_fst))
  have h := continuous_parametric_integral_of_continuous (μ := μ) hu (s := tsupport a) hs
  convert h using 2 with g
  unfold cvR
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro y hy
  simp [image_eq_zero_of_notMem_tsupport hy]

theorem hasCompactSupport_realConv {a b : G → ℝ} (ha : HasCompactSupport a) (hb : HasCompactSupport b) :
    HasCompactSupport (cvR μ a b) := by
  refine HasCompactSupport.intro (ha.isCompact.mul hb.isCompact) fun g hg => ?_
  by_contra h
  obtain ⟨y, h1, h2⟩ := exists_ne_zero_of_realConv_ne_zero μ h
  exact hg (Set.mem_mul.2 ⟨y, subset_tsupport _ h1, y⁻¹ * g, subset_tsupport _ h2, by group⟩)

theorem realConv_nonneg {a b : G → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (g : G) : 0 ≤ cvR μ a b g :=
  integral_nonneg fun y => mul_nonneg (ha _) (hb _)

theorem realConv_pos {a b : G → ℝ} (ha : Continuous a) (hs : HasCompactSupport a) (hb : Continuous b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) {g y : G} (h1 : 0 < a y) (h2 : 0 < b (y⁻¹ * g)) :
    0 < cvR μ a b g := by
  have hc : Continuous fun y => a y * b (y⁻¹ * g) :=
    ha.mul (hb.comp (continuous_inv.mul continuous_const))
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs.mul_right
    (fun y => mul_nonneg (ha0 _) (hb0 _)) (x := y) (mul_pos h1 h2).ne'

theorem abs_f {υ α β : G → ℝ} (cυ : Continuous υ) (cα : Continuous α) (cβ : Continuous β)
    (sυ : HasCompactSupport υ) (sα : HasCompactSupport α)
    (nυ : ∀ x, 0 ≤ υ x) (nα : ∀ x, 0 ≤ α x) (nβ : ∀ x, 0 ≤ β x) {c : G}
    (pυ : 0 < υ 1) (pα : 0 < α c) (pβ : 0 < β 1) :
    Continuous (cvR μ (cvR μ υ α) fun x => cvR μ υ β x⁻¹) ∧
    (∀ g, 0 ≤ cvR μ (cvR μ υ α) (fun x => cvR μ υ β x⁻¹) g) ∧
    0 < cvR μ (cvR μ υ α) (fun x => cvR μ υ β x⁻¹) c ∧
    ∀ g, cvR μ (cvR μ υ α) (fun x => cvR μ υ β x⁻¹) g ≠ 0 →
      ∃ y₁ y₂ z w, υ y₁ ≠ 0 ∧ α y₂ ≠ 0 ∧ υ z ≠ 0 ∧ β w ≠ 0 ∧ g = y₁ * y₂ * w⁻¹ * z⁻¹ := by
  have ca := continuous_realConv μ cυ sυ cα
  have sa := hasCompactSupport_realConv μ sυ sα
  have ch := continuous_realConv μ cυ sυ cβ
  have cb : Continuous fun x => cvR μ υ β x⁻¹ := ch.comp continuous_inv
  have na := realConv_nonneg μ nυ nα
  have nb : ∀ x, 0 ≤ cvR μ υ β x⁻¹ := fun x => realConv_nonneg μ nυ nβ _
  refine ⟨continuous_realConv μ ca sa cb, realConv_nonneg μ na nb, ?_, fun g hg => ?_⟩
  · refine realConv_pos μ ca sa cb na nb (y := c) ?_ ?_
    · exact realConv_pos μ cυ sυ cα nυ nα (y := 1) pυ (by simpa using pα)
    · have : 0 < cvR μ υ β 1 := realConv_pos μ cυ sυ cβ nυ nβ (y := 1) pυ (by simpa using pβ)
      simpa using this
  · obtain ⟨y, h1, h2⟩ := exists_ne_zero_of_realConv_ne_zero μ hg
    obtain ⟨y₁, h3, h4⟩ := exists_ne_zero_of_realConv_ne_zero μ h1
    obtain ⟨z, h5, h6⟩ := exists_ne_zero_of_realConv_ne_zero μ h2
    exact ⟨y₁, y₁⁻¹ * y, z, z⁻¹ * (y⁻¹ * g)⁻¹, h3, h4, h5, h6, by group⟩
end conv
section mat
variable {n : ℕ}
abbrev MM (n : ℕ) := Fin n → Fin n → ℝ
def vl (g : RealGeneralLinearGroup n) : MM n := fun i j => g.val i j
def idM : MM n := fun i j => (1 : Matrix (Fin n) (Fin n) ℝ) i j
def mulSelfTranspose (m : MM n) : MM n := fun i j => ∑ k, m i k * m j k
def GramMatrix₂ (c : RealGeneralLinearGroup n) : MM n := mulSelfTranspose (vl c)

theorem mulSelfTranspose_eq (m : MM n) : mulSelfTranspose m = (of m * (of m)ᵀ : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp [mulSelfTranspose, mul_apply]
theorem mulSelfTranspose_val_apply (g : RealGeneralLinearGroup n) (i j : Fin n) : mulSelfTranspose (vl g) i j = (g.val * g.valᵀ) i j := by
  simp [mulSelfTranspose, vl, mul_apply]
theorem contDiff_mulSelfTranspose : ContDiff ℝ ∞ (mulSelfTranspose : MM n → MM n) :=
  contDiff_pi.2 fun i => contDiff_pi.2 fun j => ContDiff.sum fun k _ =>
    (contDiff_apply_apply ℝ ℝ i k).mul (contDiff_apply_apply ℝ ℝ j k)
theorem continuous_mulSelfTranspose : Continuous (mulSelfTranspose : MM n → MM n) := contDiff_mulSelfTranspose.continuous
theorem det_mulSelfTranspose (m : MM n) : (of (mulSelfTranspose m)).det = (of m).det ^ 2 := by
  rw [mulSelfTranspose_eq]
  change (of m * (of m)ᵀ).det = _
  rw [det_mul, det_transpose, sq]
theorem val_emb : IsEmbedding (Units.val : RealGeneralLinearGroup n → Matrix (Fin n) (Fin n) ℝ) :=
  Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA => (continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det A).1 hA).ne_zero)).continuousWithinAt) fun u => by simp
theorem isEmbedding_realGL_entries : IsEmbedding (vl : RealGeneralLinearGroup n → MM n) := val_emb
theorem continuous_vl : Continuous (vl : RealGeneralLinearGroup n → MM n) := isEmbedding_realGL_entries.continuous
theorem det_cont : Continuous fun m : MM n => (of m).det :=
  (continuous_id.matrix_det : Continuous fun m : Matrix (Fin n) (Fin n) ℝ => m.det)
theorem det_open : IsOpen {m : MM n | (of m).det ≠ 0} := isOpen_ne_fun det_cont continuous_const
theorem range_vl_eq_det_ne_zero : Set.range (vl : RealGeneralLinearGroup n → MM n) = {m | (of m).det ≠ 0} := by
  ext m
  constructor
  · rintro ⟨g, rfl⟩
    exact ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  · intro h
    exact ⟨((isUnit_iff_isUnit_det (of m)).2 (isUnit_iff_ne_zero.2 h)).unit, rfl⟩
theorem isOpenEmbedding_vl : IsOpenEmbedding (vl : RealGeneralLinearGroup n → MM n) := ⟨isEmbedding_realGL_entries, by rw [range_vl_eq_det_ne_zero]; exact det_open⟩
instance : LocallyCompactSpace (RealGeneralLinearGroup n) := isOpenEmbedding_vl.locallyCompactSpace
instance : SecondCountableTopology (RealGeneralLinearGroup n) := isEmbedding_realGL_entries.isInducing.secondCountableTopology
theorem nz_ball (Q : MM n) (h : (of Q).det ≠ 0) : ∃ ε > 0, ∀ X : MM n, dist X Q < ε → (of X).det ≠ 0 := by
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.1 det_open Q h
  exact ⟨ε, he, fun X hX => hb hX⟩
theorem cpt {S : Set (MM n)} (h : IsCompact S) (h' : ∀ x ∈ S, (of x).det ≠ 0) :
    IsCompact {g : RealGeneralLinearGroup n | vl g ∈ S} :=
  isEmbedding_realGL_entries.isInducing.isCompact_preimage' h fun x hx => by rw [range_vl_eq_det_ne_zero]; exact h' x hx
theorem S_cpt (Q : MM n) {r : ℝ} (hr : 0 ≤ r) : IsCompact {m : MM n | dist (mulSelfTranspose m) Q ≤ r} := by
  have hcl : IsClosed {m : MM n | dist (mulSelfTranspose m) Q ≤ r} :=
    isClosed_le (continuous_mulSelfTranspose.dist continuous_const) continuous_const
  refine (isCompact_closedBall (0 : MM n) (‖Q‖ + r + 1)).of_isClosed_subset hcl fun m hm => ?_
  have hm' : dist (mulSelfTranspose m) Q ≤ r := hm
  rw [mem_closedBall_zero_iff]
  have hB : 0 ≤ ‖Q‖ + r + 1 := by positivity
  refine (pi_norm_le_iff_of_nonneg hB).2 fun i => (pi_norm_le_iff_of_nonneg hB).2 fun j => ?_
  have h1 : m i j ^ 2 ≤ mulSelfTranspose m i i := by
    have := Finset.single_le_sum (f := fun k => m i k * m i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    simpa [mulSelfTranspose, sq] using this
  have h2 : ‖mulSelfTranspose m‖ ≤ ‖Q‖ + r := by
    have := norm_add_le Q (mulSelfTranspose m - Q)
    rw [add_sub_cancel, ← dist_eq_norm] at this
    linarith
  have h3 : ‖mulSelfTranspose m i i‖ ≤ ‖mulSelfTranspose m‖ := (norm_le_pi_norm (mulSelfTranspose m i) i).trans (norm_le_pi_norm (mulSelfTranspose m) i)
  have h4 := le_abs_self (mulSelfTranspose m i i)
  rw [Real.norm_eq_abs] at h3 ⊢
  nlinarith [sq_nonneg (|m i j| - 1), sq_abs (m i j)]
end mat
end archb
end DedekindConjecture
end
end
section
open Matrix MeasureTheory Topology Filter Set
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture
namespace archb
variable {n : ℕ}
def matrixBumpOfRadius (x : MM n) (r : ℝ) (hr : 0 < r) : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩

theorem dist_lt_of_bmp_ne_zero {x y : MM n} {r : ℝ} {hr : 0 < r} (h : matrixBumpOfRadius x r hr y ≠ 0) : dist y x < r := by
  have h' : y ∈ Function.support (matrixBumpOfRadius x r hr) := h
  rw [ContDiffBump.support_eq] at h'
  exact h'
theorem bmp_center_eq_one {x : MM n} {r : ℝ} {hr : 0 < r} : matrixBumpOfRadius x r hr x = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (matrixBumpOfRadius x r hr).rIn_pos.le)

theorem smooth_comp_entries_of_det_ne_zero {Φ : MM n → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hd : ∀ m ∈ tsupport Φ, (of m).det ≠ 0) : SmR (fun g : RealGeneralLinearGroup n => Φ (vl g)) :=
  ⟨HasCompactSupport.intro (cpt hc hd) fun g hg => image_eq_zero_of_notMem_tsupport hg, Φ, hΦ, fun _ => rfl⟩

theorem continuous_of_smooth_realGL {a : RealGeneralLinearGroup n → ℝ} (h : SmR a) : Continuous a := by
  obtain ⟨-, Φ, hΦ, e⟩ := h
  have : a = fun g => Φ (vl g) := funext e
  rw [this]
  exact hΦ.continuous.comp continuous_vl

def bumpNearOne (r : ℝ) (hr : 0 < r) (g : RealGeneralLinearGroup n) : ℝ := matrixBumpOfRadius idM r hr (vl g)
def gramMatrixBump (Q : MM n) (r : ℝ) (hr : 0 < r) (g : RealGeneralLinearGroup n) : ℝ := matrixBumpOfRadius Q r hr (mulSelfTranspose (vl g))

theorem smR_ups_of_det_ne_zero {r : ℝ} (hr : 0 < r) (h : ∀ X : MM n, dist X idM ≤ r → (of X).det ≠ 0) : SmR (bumpNearOne (n := n) r hr) :=
  smooth_comp_entries_of_det_ne_zero (Φ := matrixBumpOfRadius idM r hr) (ContDiffBump.contDiff _) (ContDiffBump.hasCompactSupport _) fun m hm => by
    rw [ContDiffBump.tsupport_eq] at hm
    exact h m hm

theorem smR_alp_of_det_ne_zero (Q : MM n) {r : ℝ} (hr : 0 < r) (h : ∀ m : MM n, dist (mulSelfTranspose m) Q ≤ r → (of m).det ≠ 0) :
    SmR (gramMatrixBump Q r hr) := by
  have hsub : Function.support (fun m => matrixBumpOfRadius Q r hr (mulSelfTranspose m)) ⊆ {m : MM n | dist (mulSelfTranspose m) Q ≤ r} :=
    fun m hm => (dist_lt_of_bmp_ne_zero hm).le
  have hcl : IsClosed {m : MM n | dist (mulSelfTranspose m) Q ≤ r} :=
    isClosed_le (continuous_mulSelfTranspose.dist continuous_const) continuous_const
  refine smooth_comp_entries_of_det_ne_zero (Φ := fun m => matrixBumpOfRadius Q r hr (mulSelfTranspose m)) ((ContDiffBump.contDiff _).comp contDiff_mulSelfTranspose)
    (HasCompactSupport.intro (S_cpt Q hr.le) fun m hm => ?_) fun m hm => h m (closure_minimal hsub hcl hm)
  by_contra hc
  exact hm (hsub hc)

theorem tube_abs {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PseudoMetricSpace X]
    {φ : G → X} (hφ : Continuous φ) {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) : ∃ V ∈ 𝓝 (1 : G),
    ∀ a ∈ V, ∀ z ∈ V, ∀ w ∈ V, ∀ y ∈ K, dist (φ (a * y * w⁻¹ * z⁻¹)) (φ y) < ε := by
  let F : (G × G × G) × G → ℝ := fun p => dist (φ (p.1.1 * p.2 * p.1.2.2⁻¹ * p.1.2.1⁻¹)) (φ p.2)
  have c1 : Continuous fun p : (G × G × G) × G => p.1.1 * p.2 * p.1.2.2⁻¹ * p.1.2.1⁻¹ := by fun_prop
  have hF : Continuous F := (hφ.comp c1).dist (hφ.comp continuous_snd)
  obtain ⟨u, v, hu, hv, hsu, hKv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := ((1, 1, 1) : G × G × G))) hK
    (isOpen_lt hF continuous_const : IsOpen {p | F p < ε}) (by
      rintro ⟨p, y⟩ ⟨hp, hy⟩
      obtain rfl : p = (1, 1, 1) := hp
      simpa [F] using hε)
  have h1 : u ∈ 𝓝 (((1 : G), (1 : G), (1 : G))) := hu.mem_nhds (hsu rfl)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨C, hC, D, hD, hCD⟩ := mem_nhds_prod_iff.1 hB
  refine ⟨A ∩ (C ∩ D), inter_mem hA (inter_mem hC hD), fun a ha z hz w hw y hy => ?_⟩
  exact huv (Set.mk_mem_prod (hAB (Set.mk_mem_prod ha.1 (hCD (Set.mk_mem_prod hz.2.1 hw.2.2)))) (hKv hy))

theorem nhds_ball {V : Set (RealGeneralLinearGroup n)} (hV : V ∈ 𝓝 (1 : RealGeneralLinearGroup n)) : ∃ r > 0, ∀ g : RealGeneralLinearGroup n, dist (vl g) idM < r → g ∈ V := by
  have e : vl (1 : RealGeneralLinearGroup n) = idM := by
    ext i j
    simp [vl, idM]
  rw [isEmbedding_realGL_entries.nhds_eq_comap, e] at hV
  obtain ⟨t, ht, hs⟩ := mem_comap.1 hV
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 ht
  exact ⟨r, hr, fun g hg => hs (hb hg)⟩

theorem mul_transpose_eq_one_of_mem_orthogonal {k : RealGeneralLinearGroup n} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℝ (Fin n)) : k.val * k.valᵀ = 1 := by
  induction hk using Subgroup.closure_induction with
  | mem x hx =>
    have h : x.valᵀ * x.val = 1 := by simpa using hx
    exact mul_eq_one_comm.1 h
  | one => simp
  | mul x y _ _ hx hy =>
    rw [Units.val_mul, transpose_mul, mul_assoc, ← mul_assoc y.val, hy, one_mul, hx]
  | inv x _ hx =>
    have h' : (x⁻¹).val = x.valᵀ := Units.inv_eq_of_mul_eq_one_right hx
    rw [h', transpose_transpose]
    exact mul_eq_one_comm.1 hx

theorem alp_mul_right_of_mem_KU (Q : MM n) {r : ℝ} (hr : 0 < r) {k : RealGeneralLinearGroup n} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℝ (Fin n)) (g : RealGeneralLinearGroup n) :
    gramMatrixBump Q r hr (g * k) = gramMatrixBump Q r hr g := by
  have e : mulSelfTranspose (vl (g * k)) = mulSelfTranspose (vl g) := by
    ext i j
    rw [mulSelfTranspose_val_apply, mulSelfTranspose_val_apply, Units.val_mul, transpose_mul, mul_assoc, ← mul_assoc k.val, mul_transpose_eq_one_of_mem_orthogonal hk, one_mul]
  simp only [gramMatrixBump, e]

theorem det_id : (of (idM : MM n)).det = 1 := det_one
theorem det_Q (c : RealGeneralLinearGroup n) : (of (GramMatrix₂ c)).det ≠ 0 := by
  rw [GramMatrix₂, det_mulSelfTranspose]
  exact pow_ne_zero 2 ((isUnit_iff_isUnit_det _).1 c.isUnit).ne_zero

theorem radii (c : RealGeneralLinearGroup n) {δ : ℝ} (hδ : 0 < δ) : ∃ r > 0, r ≤ δ / 2 ∧
    (∀ X : MM n, dist X idM ≤ r → (of X).det ≠ 0) ∧ (∀ m : MM n, dist (mulSelfTranspose m) (GramMatrix₂ c) ≤ r → (of m).det ≠ 0) ∧
    ∀ a z w y : RealGeneralLinearGroup n, dist (vl a) idM < r → dist (vl z) idM < r → dist (vl w) idM < r →
      dist (mulSelfTranspose (vl y)) (GramMatrix₂ c) < r → dist (mulSelfTranspose (vl (a * y * w⁻¹ * z⁻¹))) (GramMatrix₂ c) < δ := by
  obtain ⟨e₁, he₁, h₁⟩ := nz_ball (idM : MM n) (by rw [det_id]; exact one_ne_zero)
  obtain ⟨e₂, he₂, h₂⟩ := nz_ball (GramMatrix₂ c) (det_Q c)
  have hQ : ∀ m : MM n, dist (mulSelfTranspose m) (GramMatrix₂ c) ≤ e₂ / 2 → (of m).det ≠ 0 := fun m hm h0 => by
    refine h₂ (mulSelfTranspose m) (by linarith) ?_
    rw [det_mulSelfTranspose, h0]
    simp
  have hS := S_cpt (GramMatrix₂ c) (r := e₂ / 2) (by positivity)
  obtain ⟨V, hV, hT⟩ := tube_abs (continuous_mulSelfTranspose.comp continuous_vl) (cpt hS hQ) (half_pos hδ)
  obtain ⟨r₀, hr₀, hb⟩ := nhds_ball hV
  have l1 : min (min (e₁ / 2) (e₂ / 2)) (min r₀ (δ / 2)) ≤ e₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : min (min (e₁ / 2) (e₂ / 2)) (min r₀ (δ / 2)) ≤ e₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : min (min (e₁ / 2) (e₂ / 2)) (min r₀ (δ / 2)) ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : min (min (e₁ / 2) (e₂ / 2)) (min r₀ (δ / 2)) ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hpos : 0 < min (min (e₁ / 2) (e₂ / 2)) (min r₀ (δ / 2)) := by positivity
  generalize min (min (e₁ / 2) (e₂ / 2)) (min r₀ (δ / 2)) = r at *
  refine ⟨r, hpos, l4, fun X hX => h₁ X (by linarith), fun m hm => hQ m (hm.trans l2), fun a z w y ha hz hw hy => ?_⟩
  have h : dist (mulSelfTranspose (vl (a * y * w⁻¹ * z⁻¹))) (mulSelfTranspose (vl y)) < δ / 2 := hT a (hb a (ha.trans_le l3)) z (hb z (hz.trans_le l3)) w (hb w (hw.trans_le l3)) y
    (show dist (mulSelfTranspose (vl y)) (GramMatrix₂ c) ≤ e₂ / 2 from hy.le.trans l2)
  have := dist_triangle (mulSelfTranspose (vl (a * y * w⁻¹ * z⁻¹))) (mulSelfTranspose (vl y)) (GramMatrix₂ c)
  linarith

theorem main : ArchimedeanTestFunctions := by
  intro n c δ hδ
  obtain ⟨r, hr, hr2, h₁, h₂, h₃⟩ := radii c hδ
  have sυ := smR_ups_of_det_ne_zero hr h₁
  have sα := smR_alp_of_det_ne_zero (GramMatrix₂ c) hr h₂
  refine ⟨gramMatrixBump (GramMatrix₂ c) r hr, bumpNearOne r hr, bumpNearOne r hr, sα, sυ, sυ, fun k hk g => alp_mul_right_of_mem_KU _ hr hk g, ?_⟩
  intro _ _ μ hμ
  have e1 : vl (1 : RealGeneralLinearGroup n) = idM := by
    ext i j
    simp [vl, idM]
  have pυ : 0 < bumpNearOne (n := n) r hr 1 := by
    simp only [bumpNearOne, e1, bmp_center_eq_one]
    exact one_pos
  have pα : 0 < gramMatrixBump (GramMatrix₂ c) r hr c := by
    have : gramMatrixBump (GramMatrix₂ c) r hr c = 1 := bmp_center_eq_one
    rw [this]
    exact one_pos
  obtain ⟨f1, f2, f3, f4⟩ := abs_f μ (continuous_of_smooth_realGL sυ) (continuous_of_smooth_realGL sα) (continuous_of_smooth_realGL sυ) sυ.1 sα.1 (fun _ => ContDiffBump.nonneg _)
    (fun _ => ContDiffBump.nonneg _) (fun _ => ContDiffBump.nonneg _) pυ pα pυ
  refine ⟨f1, f2, f3, fun g hg => ?_⟩
  obtain ⟨y₁, y₂, z, w, a1, a2, a3, a4, rfl⟩ := f4 g hg
  have h := h₃ y₁ z w y₂ (dist_lt_of_bmp_ne_zero a1) (dist_lt_of_bmp_ne_zero a3) (dist_lt_of_bmp_ne_zero a4) (dist_lt_of_bmp_ne_zero a2)
  intro i j
  have h' := (norm_le_pi_norm _ j).trans (norm_le_pi_norm (mulSelfTranspose (vl (y₁ * y₂ * w⁻¹ * z⁻¹)) - GramMatrix₂ c) i)
  rw [← dist_eq_norm] at h'
  have e2 : (mulSelfTranspose (vl (y₁ * y₂ * w⁻¹ * z⁻¹)) - GramMatrix₂ c) i j =
      ((y₁ * y₂ * w⁻¹ * z⁻¹).val * (y₁ * y₂ * w⁻¹ * z⁻¹).valᵀ - c.val * c.valᵀ) i j := by
    rw [Pi.sub_apply, Pi.sub_apply, Matrix.sub_apply, mulSelfTranspose_val_apply, GramMatrix₂, mulSelfTranspose_val_apply]
  rw [e2, Real.norm_eq_abs] at h'
  exact h'.trans h.le
end archb
theorem archimedeanTestFunctions_holds : ArchimedeanTestFunctions := archb.main
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace ArchimedeanOrbitalIntegral
variable {n : ℕ}

theorem det_ne (x : RealGeneralLinearGroup n) : x.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero

theorem cyc_mul (γ x : RealGeneralLinearGroup n) (ξ : Fin n → ℝ) :
    cyc γ.val ξ * x.val = cyc (x⁻¹ * γ * x).val (ξ ᵥ* x.val) := by
  ext i j
  have hp : (x⁻¹ * γ * x) ^ i.val = x⁻¹ * γ ^ i.val * x := by
    have := conj_pow (a := x⁻¹) (b := γ) (i := i.val)
    simpa using this
  have h : x.val * (x⁻¹ * γ * x).val ^ i.val = γ.val ^ i.val * x.val := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, hp]
    congr 1
    group
  have h2 : (cyc γ.val ξ * x.val) i = cyc (x⁻¹ * γ * x).val (ξ ᵥ* x.val) i := by
    rw [Matrix.mul_apply_eq_vecMul]
    show (ξ ᵥ* γ.val ^ i.val) ᵥ* x.val = (ξ ᵥ* x.val) ᵥ* (x⁻¹ * γ * x).val ^ i.val
    rw [vecMul_vecMul, vecMul_vecMul, h]
  exact congrFun h2 j

theorem cont_cyc : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => cyc q.1 q.2 := by
  refine continuous_matrix fun i j => ?_
  exact (continuous_apply j).comp (continuous_snd.matrix_vecMul (continuous_fst.pow i.val))

theorem closed_charpoly (p : ℝ[X]) : IsClosed {g : Matrix (Fin n) (Fin n) ℝ | g.charpoly = p} := by
  have hev : ∀ (g : Matrix (Fin n) (Fin n) ℝ) (t : ℝ), eval t g.charpoly =
      (Matrix.of fun i j => (if i = j then t else 0) - g i j).det := by
    intro g t
    rw [Matrix.charpoly, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have : {g : Matrix (Fin n) (Fin n) ℝ | g.charpoly = p} =
      ⋂ t : ℝ, {g | (Matrix.of fun i j => (if i = j then t else 0) - g i j).det = eval t p} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ← hev]
    exact ⟨fun h t => by rw [h], fun h => Polynomial.funext h⟩
  rw [this]
  refine isClosed_iInter fun t => isClosed_eq ?_ continuous_const
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  exact continuous_const.sub (continuous_id.matrix_elem i j)

theorem unif_gen {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {h F : X → ℝ}
    (hh : Continuous h) (hF : Continuous F) (h0 : ∀ x ∈ K, h x ≤ 0 → F x = 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ x ∈ K, h x ≤ δ → |F x| ≤ η := by
  have hS : IsCompact (K ∩ {x | η ≤ |F x|}) := hK.inter_right (isClosed_le continuous_const hF.abs)
  rcases (K ∩ {x | η ≤ |F x|}).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    by_contra hc
    have : x ∈ K ∩ {x | η ≤ |F x|} := ⟨hx, (not_le.1 hc).le⟩
    rw [he] at this
    exact this
  · obtain ⟨y, hy, hmin⟩ := hS.exists_isMinOn hne hh.continuousOn
    have hpos : 0 < h y := by
      by_contra hc
      have h1 := h0 y hy.1 (not_lt.1 hc)
      have h2 : η ≤ |F y| := hy.2
      rw [h1, abs_zero] at h2
      linarith
    refine ⟨h y / 2, half_pos hpos, fun x hx hxy => ?_⟩
    by_contra hc
    have h3 : h y ≤ h x := hmin (show x ∈ K ∩ {x | η ≤ |F x|} from ⟨hx, (not_le.1 hc).le⟩)
    linarith

theorem isCompact_charpoly_eq_mul_transpose_bounded (C : Matrix (Fin n) (Fin n) ℝ) (p : ℝ[X]) (ξ₀ : Fin n → ℝ) :
    IsCompact {q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) | q.1.charpoly = p ∧
      (∀ i j, |(q.1 * q.1ᵀ - C) i j| ≤ 1) ∧ ‖q.2 - ξ₀‖ ≤ 1} := by
  have hbox : IsCompact ((Set.pi Set.univ fun i : Fin n => Set.pi Set.univ fun j : Fin n =>
      Set.Icc (-(2 + |C i i|)) (2 + |C i i|)) : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc
  refine (hbox.prod (isCompact_closedBall ξ₀ 1)).of_isClosed_subset ?_ ?_
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ((closed_charpoly p).preimage continuous_fst)
      (IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_) ?_)
    · exact isClosed_le (((continuous_fst.matrix_mul continuous_fst.matrix_transpose).sub
        continuous_const).matrix_elem i j).abs continuous_const
    · exact isClosed_le (continuous_snd.sub continuous_const).norm continuous_const
  · rintro ⟨(g : Matrix (Fin n) (Fin n) ℝ), ζ⟩ ⟨-, hg, hζ⟩
    refine ⟨fun i _ j _ => ?_, by simpa [dist_eq_norm] using hζ⟩
    have hg' : ∀ i j, |(g * gᵀ - C) i j| ≤ 1 := hg
    have h1 := abs_le.1 (hg' i i)
    have h2 : (g * gᵀ) i i = ∑ k, g i k ^ 2 := by
      simp [Matrix.mul_apply, pow_two]
    have h3 : g i j ^ 2 ≤ ∑ k, g i k ^ 2 :=
      Finset.single_le_sum (f := fun k => g i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have h4 : (g * gᵀ - C) i i = (g * gᵀ) i i - C i i := rfl
    rw [h4, h2] at h1
    have h5 := le_abs_self (C i i)
    constructor <;> nlinarith [sq_nonneg (g i j - 1), sq_nonneg (g i j + 1), h1.2]

theorem unif_det (c : RealGeneralLinearGroup n) (p : ℝ[X]) (ξ₀ : Fin n → ℝ) (d₀ : ℝ)
    (hX : ∀ g : Matrix (Fin n) (Fin n) ℝ, g.charpoly = p → g * gᵀ = c.val * c.valᵀ →
      |(cyc g ξ₀).det| = d₀) {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (g : Matrix (Fin n) (Fin n) ℝ) (ζ : Fin n → ℝ), g.charpoly = p →
      (∀ i j, |(g * gᵀ - c.val * c.valᵀ) i j| ≤ δ) → ‖ζ - ξ₀‖ ≤ δ → |(|(cyc g ζ).det| - d₀)| ≤ η := by
  have hc1 : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
      (fun i j => (q.1 * q.1ᵀ - c.val * c.valᵀ) i j : Fin n → Fin n → ℝ) :=
    continuous_pi fun i => continuous_pi fun j => ((continuous_fst.matrix_mul
      continuous_fst.matrix_transpose).sub continuous_const).matrix_elem i j
  obtain ⟨δ, hδ, H⟩ := unif_gen (isCompact_charpoly_eq_mul_transpose_bounded (c.val * c.valᵀ) p ξ₀)
    (h := fun q => ‖(fun i j => (q.1 * q.1ᵀ - c.val * c.valᵀ) i j : Fin n → Fin n → ℝ)‖ + ‖q.2 - ξ₀‖)
    (F := fun q => |(cyc q.1 q.2).det| - d₀)
    (hc1.norm.add (continuous_snd.sub continuous_const).norm)
    ((Continuous.matrix_det cont_cyc).abs.sub continuous_const)
    (by
      rintro ⟨(g : Matrix (Fin n) (Fin n) ℝ), ζ⟩ ⟨hp, -, -⟩ h0
      have hn1 := norm_nonneg (fun i j => (g * gᵀ - c.val * c.valᵀ) i j : Fin n → Fin n → ℝ)
      have hn2 := norm_nonneg (ζ - ξ₀)
      simp only at h0
      have e1 : ‖(fun i j => (g * gᵀ - c.val * c.valᵀ) i j : Fin n → Fin n → ℝ)‖ = 0 := by linarith
      have e2 : ‖ζ - ξ₀‖ = 0 := by linarith
      have e3 := sub_eq_zero.1 (norm_eq_zero.1 e2)
      have e4 := norm_eq_zero.1 e1
      have e5 : g * gᵀ = c.val * c.valᵀ := by
        ext i j
        have := congrFun (congrFun e4 i) j
        exact sub_eq_zero.1 this
      simp only [hX g hp e5, e3, sub_self])
    hη
  refine ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ), min_le_left _ _, fun g ζ hp hg hζ => ?_⟩
  have hm1 := min_le_left 1 (δ / 2)
  have hm2 := min_le_right 1 (δ / 2)
  have hm0 : 0 ≤ min 1 (δ / 2) := (lt_min one_pos (half_pos hδ)).le
  refine H (g, ζ) ⟨hp, fun i j => (hg i j).trans hm1, hζ.trans hm1⟩ ?_
  have hb : ‖(fun i j => (g * gᵀ - c.val * c.valᵀ) i j : Fin n → Fin n → ℝ)‖ ≤ min 1 (δ / 2) :=
    (pi_norm_le_iff_of_nonneg hm0).2 fun i => (pi_norm_le_iff_of_nonneg hm0).2 fun j => by
      simpa using hg i j
  simp only
  linarith

theorem gl_compact {B : Set (Matrix (Fin n) (Fin n) ℝ)} (hB : IsCompact B) {e : ℝ} (he : 0 < e) :
    IsCompact {x : RealGeneralLinearGroup n | x.val ∈ B ∧ e ≤ |x.val.det|} := by
  have hS : IsCompact (B ∩ {m | e ≤ |m.det|}) :=
    hB.inter_right (isClosed_le continuous_const (Continuous.matrix_det continuous_id).abs)
  have hφ : ContinuousOn (fun m : Matrix (Fin n) (Fin n) ℝ =>
      (m, MulOpposite.op (m.det⁻¹ • m.adjugate))) (B ∩ {m | e ≤ |m.det|}) := by
    refine continuousOn_id.prodMk (MulOpposite.continuous_op.comp_continuousOn ?_)
    refine ContinuousOn.smul (ContinuousOn.inv₀ (Continuous.matrix_det continuous_id).continuousOn ?_)
      (Continuous.matrix_adjugate continuous_id).continuousOn
    intro m hm h0
    have h1 : e ≤ |m.det| := hm.2
    simp only [id] at h0
    rw [h0, abs_zero] at h1
    linarith
  have hL := hS.image_of_continuousOn hφ
  have hpre := Units.isClosedEmbedding_embedProduct.isCompact_preimage hL
  convert hpre using 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨x.val, ⟨h1, h2⟩, ?_⟩
    have h3 : (x⁻¹).val = x.val.det⁻¹ • x.val.adjugate := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
    simp [Units.embedProduct_apply, h3]
  · rintro ⟨m, hm, h⟩
    have h4 : m = x.val := congrArg Prod.fst h
    subst h4
    exact hm

theorem W (γ x₀ : RealGeneralLinearGroup n) (ξ : Fin n → ℝ) (hd : (cyc γ.val ξ).det ≠ 0)
    (hX : ∀ g : Matrix (Fin n) (Fin n) ℝ, g.charpoly = γ.val.charpoly →
      g * gᵀ = (x₀⁻¹ * γ * x₀).val * (x₀⁻¹ * γ * x₀).valᵀ →
      ∀ ξ, |(cyc g ξ).det| = |(cyc (x₀⁻¹ * γ * x₀).val ξ).det|) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) :
    ∃ δ, 0 < δ ∧ ∃ Q : Set (RealGeneralLinearGroup n), IsCompact Q ∧ ∀ x : RealGeneralLinearGroup n, Near (x₀⁻¹ * γ * x₀) δ (x⁻¹ * γ * x) →
      ‖ξ ᵥ* x.val - ξ ᵥ* x₀.val‖ ≤ δ → x ∈ Q ∧ |(|x.val.det| / |x₀.val.det| - 1)| ≤ η := by
  have ha : 0 < |(cyc γ.val ξ).det| := abs_pos.2 hd
  have ht₀ : 0 < |x₀.val.det| := abs_pos.2 (det_ne x₀)
  have hdet : ∀ x : RealGeneralLinearGroup n, |(cyc (x⁻¹ * γ * x).val (ξ ᵥ* x.val)).det| =
      |(cyc γ.val ξ).det| * |x.val.det| := fun x => by
    rw [← cyc_mul, Matrix.det_mul, abs_mul]
  obtain ⟨δ, hδ, hδ1, H⟩ := unif_det (x₀⁻¹ * γ * x₀) γ.val.charpoly (ξ ᵥ* x₀.val)
    (|(cyc γ.val ξ).det| * |x₀.val.det|)
    (fun g hg hgg => by rw [hX g hg hgg, hdet]) (η := |(cyc γ.val ξ).det| * |x₀.val.det| * η)
    (mul_pos (mul_pos ha ht₀) h0)
  set a := |(cyc γ.val ξ).det| with ha_def
  set t₀ := |x₀.val.det| with ht₀_def
  have hu : IsUnit (cyc γ.val ξ).det := isUnit_iff_ne_zero.2 hd
  refine ⟨δ, hδ, {x | x.val ∈ (fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => (cyc γ.val ξ)⁻¹ * cyc q.1 q.2) ''
      {q | q.1.charpoly = γ.val.charpoly ∧ (∀ i j, |(q.1 * q.1ᵀ - (x₀⁻¹ * γ * x₀).val * (x₀⁻¹ * γ * x₀).valᵀ) i j| ≤ 1) ∧
        ‖q.2 - ξ ᵥ* x₀.val‖ ≤ 1} ∧ t₀ / 2 ≤ |x.val.det|}, ?_, fun x hN hz => ?_⟩
  · exact gl_compact ((isCompact_charpoly_eq_mul_transpose_bounded _ _ _).image (continuous_const.matrix_mul cont_cyc)) (half_pos ht₀)
  have hch : (x⁻¹ * γ * x).val.charpoly = γ.val.charpoly := by
    simp
  have hb := H _ _ hch hN hz
  rw [hdet x] at hb
  have key : |(|x.val.det| / t₀ - 1)| ≤ η := by
    have e : |x.val.det| / t₀ - 1 = (a * |x.val.det| - a * t₀) / (a * t₀) := by
      field_simp
    rw [e, abs_div, abs_of_pos (mul_pos ha ht₀), div_le_iff₀ (mul_pos ha ht₀)]
    linarith
  refine ⟨⟨⟨((x⁻¹ * γ * x).val, ξ ᵥ* x.val), ⟨hch, fun i j => (hN i j).trans hδ1, hz.trans hδ1⟩, ?_⟩, ?_⟩, key⟩
  · show (cyc γ.val ξ)⁻¹ * cyc (x⁻¹ * γ * x).val (ξ ᵥ* x.val) = x.val
    rw [← cyc_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  · have h3 := (abs_le.1 key).1
    have h4 : 1 / 2 ≤ |x.val.det| / t₀ := by linarith
    rw [le_div_iff₀ ht₀] at h4
    linarith

end ArchimedeanOrbitalIntegral
end DedekindConjecture
end
end
section
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace ArchimedeanOrbitalIntegral
variable {G : Type} [TopologicalSpace G]

theorem cont_pow {t : G → ℝ} (ht : Continuous t) (tpos : ∀ x, 0 < t x) (s : ℂ) :
    Continuous fun x => ((t x : ℝ) : ℂ) ^ s :=
  (Complex.continuous_ofReal.comp ht).cpow continuous_const
    fun x => Or.inl (by simpa using tpos x)

theorem norm_pow_le {t : ℝ} (ht : 0 < t) {L : ℝ} (hL : |Real.log t| ≤ L) {s : ℂ} {R : ℝ} (hs : ‖s‖ ≤ R) :
    ‖(t : ℂ) ^ s‖ ≤ Real.exp (R * L) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, Real.rpow_def_of_pos ht]
  refine Real.exp_le_exp.2 ?_
  have h1 : |s.re| ≤ R := (Complex.abs_re_le_norm s).trans hs
  calc Real.log t * s.re ≤ |Real.log t * s.re| := le_abs_self _
    _ = |Real.log t| * |s.re| := abs_mul _ _
    _ ≤ L * R := mul_le_mul hL h1 (abs_nonneg _) ((abs_nonneg _).trans hL)
    _ = R * L := mul_comm _ _

theorem diff_int [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {F t : G → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (ht : Continuous t) (tpos : ∀ x, 0 < t x) :
    Differentiable ℂ fun s : ℂ => ∫ x, ((F x : ℝ) : ℂ) * ((t x : ℝ) : ℂ) ^ s ∂μ := by
  intro s₀
  have hlog : Continuous fun x => Real.log (t x) := ht.log fun x => (tpos x).ne'
  obtain ⟨L, hL⟩ : ∃ L, ∀ x ∈ tsupport F, |Real.log (t x)| ≤ L := by
    obtain ⟨L, hL⟩ := hFc.isCompact.bddAbove_image hlog.abs.continuousOn
    exact ⟨L, fun x hx => hL ⟨x, hx, rfl⟩⟩
  have hFC : Continuous fun x => ((F x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hF
  have hcs : ∀ {E : Type} [NormedAddCommGroup E] (u : G → E),
      (∀ x, F x = 0 → u x = 0) → HasCompactSupport u := fun u hu =>
    hFc.mono fun x hx h0 => hx (hu x h0)
  have hI : ∀ s : ℂ, Continuous fun x => ((F x : ℝ) : ℂ) * ((t x : ℝ) : ℂ) ^ s :=
    fun s => hFC.mul (cont_pow ht tpos s)
  have hI' : ∀ s : ℂ, Continuous fun x => ((F x : ℝ) : ℂ) * (((Real.log (t x) : ℝ) : ℂ) * ((t x : ℝ) : ℂ) ^ s) :=
    fun s => hFC.mul ((Complex.continuous_ofReal.comp hlog).mul (cont_pow ht tpos s))
  have hFi : Integrable (fun x => |F x|) μ :=
    hF.abs.integrable_of_hasCompactSupport (hcs _ fun x h => by simp [h])
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ) (x₀ := s₀)
    (F := fun s x => ((F x : ℝ) : ℂ) * ((t x : ℝ) : ℂ) ^ s)
    (F' := fun s x => ((F x : ℝ) : ℂ) * (((Real.log (t x) : ℝ) : ℂ) * ((t x : ℝ) : ℂ) ^ s))
    (s := Metric.ball s₀ 1)
    (bound := fun x => |F x| * (|L| * Real.exp ((‖s₀‖ + 1) * L)))
    (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => ((hI s).integrable_of_hasCompactSupport (hcs _ fun x h => by simp [h])).aestronglyMeasurable)
    ((hI s₀).integrable_of_hasCompactSupport (hcs _ fun x h => by simp [h]))
    ((hI' s₀).integrable_of_hasCompactSupport (hcs _ fun x h => by simp [h])).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => ?_)
    (hFi.mul_const _)
    (Eventually.of_forall fun x s hs => ?_)
  · exact this.2.differentiableAt
  · by_cases h0 : F x = 0
    · simp [h0]
    have hx : x ∈ tsupport F := subset_tsupport _ h0
    have hsn : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have h1 : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
      have h2 := norm_sub_norm_le s s₀
      linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact mul_le_mul ((hL x hx).trans (le_abs_self L)) (norm_pow_le (tpos x) (hL x hx) hsn) (norm_nonneg _) (abs_nonneg _)
  · have ht0 : ((t x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (tpos x).ne'
    have h1 : HasDerivAt (fun s : ℂ => ((t x : ℝ) : ℂ) ^ s) (((t x : ℝ) : ℂ) ^ s * Complex.log ((t x : ℝ) : ℂ)) s := by
      simpa using (hasDerivAt_id s).const_cpow (c := ((t x : ℝ) : ℂ)) (Or.inl ht0)
    have h2 := h1.const_mul ((F x : ℝ) : ℂ)
    rw [← Complex.ofReal_log (tpos x).le, mul_comm (((t x : ℝ) : ℂ) ^ s)] at h2
    exact h2

theorem int_ne [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {F t : G → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (ht : Continuous t) (tpos : ∀ x, 0 < t x) (hF0 : ∀ x, 0 ≤ F x) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {s : ℂ} (hre : ∀ x, F x ≠ 0 → 0 < (((t x / t₀ : ℝ) : ℂ) ^ s).re) {y : G} (hy : F y ≠ 0) :
    ∫ x, ((F x : ℝ) : ℂ) * ((t x : ℝ) : ℂ) ^ s ∂μ ≠ 0 := by
  have hr : Continuous fun x => t x / t₀ := ht.div_const _
  have hrp : ∀ x, 0 < t x / t₀ := fun x => div_pos (tpos x) ht₀
  have hFC : Continuous fun x => ((F x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hF
  have hc := cont_pow hr hrp s
  have hsplit : ∀ x, ((F x : ℝ) : ℂ) * ((t x : ℝ) : ℂ) ^ s =
      ((t₀ : ℝ) : ℂ) ^ s * (((F x : ℝ) : ℂ) * ((t x / t₀ : ℝ) : ℂ) ^ s) := fun x => by
    have : ((t x : ℝ) : ℂ) = ((t₀ : ℝ) : ℂ) * ((t x / t₀ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ ht₀.ne']
    rw [this, Complex.mul_cpow_ofReal_nonneg ht₀.le (hrp x).le]
    ring
  simp only [hsplit]
  rw [integral_const_mul]
  have ht0 : ((t₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht₀.ne'
  refine mul_ne_zero (by simp [Complex.cpow_eq_zero_iff, ht0]) ?_
  have hint : Integrable (fun x => ((F x : ℝ) : ℂ) * ((t x / t₀ : ℝ) : ℂ) ^ s) μ :=
    (hFC.mul hc).integrable_of_hasCompactSupport (hFc.mono fun x hx h0 => hx (by simp [h0]))
  have hG : Continuous fun x => F x * (((t x / t₀ : ℝ) : ℂ) ^ s).re := hF.mul (Complex.continuous_re.comp hc)
  have hpos := hG.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := y)
    (hFc.mono fun x hx h0 => hx (by simp [h0]))
    (fun x => by
      by_cases h0 : F x = 0
      · simp [h0]
      · exact mul_nonneg (hF0 x) (hre x h0).le)
    (mul_ne_zero hy (hre y hy).ne')
  intro hz
  have h1 := Complex.reCLM.integral_comp_comm hint
  rw [hz] at h1
  have h2 : ∀ x, Complex.reCLM (((F x : ℝ) : ℂ) * ((t x / t₀ : ℝ) : ℂ) ^ s) = F x * (((t x / t₀ : ℝ) : ℂ) ^ s).re := fun x => by
    simp
  simp only [h2] at h1
  simp only [map_zero] at h1
  linarith

end ArchimedeanOrbitalIntegral
end DedekindConjecture
end
end
section
open Matrix MeasureTheory Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace ArchimedeanOrbitalIntegral

theorem re_near (s : ℂ) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ r : ℝ, |r - 1| ≤ η → 0 < ((r : ℂ) ^ s).re := by
  have hc : ContinuousAt (fun r : ℝ => ((r : ℂ) ^ s).re) 1 := by
    refine Complex.continuous_re.continuousAt.comp ?_
    exact Complex.continuous_ofReal.continuousAt.cpow continuousAt_const (by simp)
  have h1 : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), 0 < ((r : ℂ) ^ s).re :=
    hc.tendsto.eventually (lt_mem_nhds (show (0 : ℝ) < (((1 : ℝ) : ℂ) ^ s).re by simp))
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (ε / 2) (1 / 2), by positivity, min_le_right _ _, fun r hr => H ?_⟩
  rw [Real.dist_eq]
  have := min_le_left (ε / 2) (1 / 2)
  linarith

end ArchimedeanOrbitalIntegral

theorem archimedeanOrbitalIntegral_of_normalConjugate (h : ArchimedeanNormalConjugate) : ArchimedeanOrbitalIntegral₂ := by
  intro n γ ξ s₀ hS hd
  obtain ⟨x₀, hX⟩ := h n γ hS
  obtain ⟨η, h0, h1, hη⟩ := ArchimedeanOrbitalIntegral.re_near s₀
  obtain ⟨δ, hδ, Q, hQ, HW⟩ := ArchimedeanOrbitalIntegral.W γ x₀ ξ hd hX h0 h1
  let b : ContDiffBump (ξ ᵥ* x₀.val) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  refine ⟨x₀⁻¹ * γ * x₀, δ, b, hδ, b.contDiff, b.hasCompactSupport, ?_⟩
  intro _ _ μ f hμ hf hf0 hfc hN
  have hbc : Continuous fun x : RealGeneralLinearGroup n => b (ξ ᵥ* x.val) :=
    b.continuous.comp (Continuous.matrix_vecMul continuous_const Units.continuous_val)
  have hFc0 : Continuous fun x : RealGeneralLinearGroup n => f (x⁻¹ * γ * x) * b (ξ ᵥ* x.val) :=
    (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)).mul hbc
  have hsup : ∀ x : RealGeneralLinearGroup n, f (x⁻¹ * γ * x) * b (ξ ᵥ* x.val) ≠ 0 →
      x ∈ Q ∧ |(|x.val.det| / |x₀.val.det| - 1)| ≤ η := by
    intro x hx
    have a1 := left_ne_zero_of_mul hx
    have a2 : ξ ᵥ* x.val ∈ Function.support b := right_ne_zero_of_mul hx
    rw [b.support_eq] at a2
    have a3 : ‖ξ ᵥ* x.val - ξ ᵥ* x₀.val‖ < δ := by
      simpa [dist_eq_norm] using a2
    exact HW x (hN _ a1) a3.le
  have hcs : HasCompactSupport fun x : RealGeneralLinearGroup n => f (x⁻¹ * γ * x) * b (ξ ᵥ* x.val) :=
    HasCompactSupport.intro hQ fun x hx => by
      by_contra hc
      exact hx (hsup x hc).1
  have ht : Continuous fun x : RealGeneralLinearGroup n => |x.val.det| :=
    (Continuous.matrix_det Units.continuous_val).abs
  have tpos : ∀ x : RealGeneralLinearGroup n, 0 < |x.val.det| := fun x => abs_pos.2 (ArchimedeanOrbitalIntegral.det_ne x)
  refine ⟨hcs, ArchimedeanOrbitalIntegral.diff_int μ hFc0 hcs ht tpos, ?_⟩
  refine ArchimedeanOrbitalIntegral.int_ne μ hFc0 hcs ht tpos (fun x => mul_nonneg (hf0 _) b.nonneg) (tpos x₀)
    (fun x hx => hη _ (hsup x hx).2) (y := x₀) ?_
  have hb1 : b (ξ ᵥ* x₀.val) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hδ).le)
  simp only [hb1, mul_one]
  exact hfc.ne'

end DedekindConjecture

end
end
section
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.WhittakerBoundedFamilies
variable {n : ℕ} {ι V : Type} [AddCommGroup V] [Module ℂ V]
def hv (n k : ℕ) : Fin n → ℝ := fun a => if a.val < k then 1 else 0
def PartialDiagonalOperatorSum (E : Fin n → Fin n → Module.End ℂ V) (k : ℕ) : Module.End ℂ V := ∑ a with a.val < k, E a a
def Bd (ev : V →ₗ[ℂ] ι → (Fin n → ℝ) → ℂ) (F : (Fin n → ℝ) → ℝ) : Prop := ∀ v, ∃ C, 0 ≤ C ∧ ∀ a x, ‖ev v a x‖ ≤ C * F x
structure Dat (E : Fin n → Fin n → Module.End ℂ V) (ev : V →ₗ[ℂ] ι → (Fin n → ℝ) → ℂ) (σ : ℝ) : Prop where
  bd : Bd ev fun _ => 1
  der : ∀ k v a x (t : ℝ), HasDerivAt (fun s : ℝ => ev v a (x + s • hv n k)) (ev (PartialDiagonalOperatorSum E k v) a (x + t • hv n k)) t
  up : ∀ c d : Fin n, c < d → ∀ v a x, ‖ev (E c d v) a x‖ =
    if d.val = c.val + 1 then |σ| * Real.exp (x c - x d) * ‖ev v a x‖ else 0
variable {E : Fin n → Fin n → Module.End ℂ V} {ev : V →ₗ[ℂ] ι → (Fin n → ℝ) → ℂ} {σ : ℝ}
theorem Bd.mono {F G} (h : Bd ev F) (hG : ∀ x, F x ≤ G x) : Bd ev G := fun v =>
  let ⟨C, c0, hC⟩ := h v; ⟨C, c0, fun a x => (hC a x).trans (mul_le_mul_of_nonneg_left (hG x) c0)⟩
theorem Dat.decay (h : Dat E ev σ) (hσ : σ ≠ 0) {F} (hF : Bd ev F) {c d : Fin n} (hcd : d.val = c.val + 1) :
    Bd ev fun x => F x / (1 + Real.exp (x c - x d)) := fun v => by
  obtain ⟨C, c0, hC⟩ := hF v
  obtain ⟨D, d0, hD⟩ := hF (E c d v)
  have s : 0 < |σ| := abs_pos.2 hσ
  refine ⟨C + D / |σ|, by positivity, fun a x => ?_⟩
  have e := h.up c d (Fin.lt_def.2 (by omega)) v a x
  rw [if_pos hcd] at e
  have h1 := hC a x
  have h2 := hD a x
  rw [e, mul_assoc, ← le_div_iff₀' s] at h2
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), add_mul, div_mul_eq_mul_div]
  linarith
theorem Dat.decayN (h : Dat E ev σ) (hσ : σ ≠ 0) {F} (hF : Bd ev F) {c d : Fin n} (hcd : d.val = c.val + 1) (N : ℕ) :
    Bd ev fun x => F x / (1 + Real.exp (x c - x d)) ^ N := by
  induction N with
  | zero => simpa using hF
  | succ N ih => simpa only [pow_succ, div_div] using h.decay hσ ih hcd
theorem Dat.decayS (h : Dat E ev σ) (hσ : σ ≠ 0) {F} (hF : Bd ev F) (N : ℕ) (S : Finset (Fin n × Fin n))
    (hS : ∀ p ∈ S, p.2.val = p.1.val + 1) : Bd ev fun x => F x / ∏ p ∈ S, (1 + Real.exp (x p.1 - x p.2)) ^ N := by
  induction S using Finset.induction_on with
  | empty => simpa using hF
  | insert p S hp ih =>
    have := h.decayN hσ (ih fun q hq => hS q (Finset.mem_insert_of_mem hq)) (hS p (Finset.mem_insert_self _ _)) N
    simpa only [Finset.prod_insert hp, div_div, mul_comm] using this
theorem Dat.iter (h : Dat E ev σ) (k a x) (m : ℕ) (v) :
    iteratedDeriv m (fun s : ℝ => ev v a (x + s • hv n k)) = fun s : ℝ => ev ((PartialDiagonalOperatorSum E k ^ m) v) a (x + s • hv n k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, pow_succ']
    exact funext fun t => (h.der k _ a x t).deriv
theorem Dat.smooth (h : Dat E ev σ) (k a x v) : ContDiff ℝ ∞ fun s : ℝ => ev v a (x + s • hv n k) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ => by
    rw [h.iter]; exact fun t => (h.der k _ a x t).differentiableAt
theorem Dat.fold (h : Dat E ev σ) (k a x v) (r : List ℂ) :
    r.foldr (fun z g y => deriv g y - z * g y) (fun s : ℝ => ev v a (x + s • hv n k)) =
      fun s : ℝ => ev ((r.map fun z => PartialDiagonalOperatorSum E k - z • (1 : Module.End ℂ V)).prod v) a (x + s • hv n k) := by
  induction r with
  | nil => simp
  | cons z r ih =>
    rw [List.foldr_cons, ih]
    funext t
    rw [(h.der k _ a x t).deriv]
    simp
theorem Dat.nil (h : Dat E ev σ) {c d : Fin n} (hcd : d.val = c.val + 1) (y : Fin n → Fin n → V) (a x) :
    ev (∑ p with p.val < d.val, ∑ q with d.val ≤ q.val, E p q (y p q)) a x = ev (E c d (y c d)) a x := by
  simp only [map_sum, Finset.sum_apply]
  have z : ∀ p q : Fin n, p.val < d.val → d.val ≤ q.val → q.val ≠ p.val + 1 → ev (E p q (y p q)) a x = 0 := fun p q h1 h2 h3 => by
    rw [← norm_eq_zero, h.up p q (Fin.lt_def.2 (by omega)), if_neg h3]
  rw [Finset.sum_eq_single_of_mem c (by simp; omega), Finset.sum_eq_single_of_mem d (by simp)]
  · intro q hq hqd
    have : q.val ≠ d.val := fun e => hqd (Fin.ext e)
    exact z c q (by omega) (by simpa using hq) (by omega)
  · intro p hp hpc
    have : p.val ≠ c.val := fun e => hpc (Fin.ext e)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.sum_eq_zero fun q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact z p q hp hq (by omega)
def Alg (E : Fin n → Fin n → Module.End ℂ V) (i : ℕ) : Prop :=
  ∃ r : List ℂ, (∀ z ∈ r, z.re = (i : ℝ) * ((n : ℝ) - i) / 2) ∧
    ∀ v, ∃ y : Fin n → Fin n → V, (r.map fun z => PartialDiagonalOperatorSum E i - z • (1 : Module.End ℂ V)).prod v =
      ∑ a with a.val < i, ∑ b with i ≤ b.val, E a b (y a b)
def rho (n i : ℕ) : ℝ := (i : ℝ) * ((n : ℝ) - i) / 2
theorem add_smul_sub_succ_coord {c d : Fin n} (hcd : d.val = c.val + 1) (x : Fin n → ℝ) (s : ℝ) :
    (x + s • hv n d.val) c - (x + s • hv n d.val) d = x c - x d + s := by
  simp [hv, hcd]; ring
theorem Dat.step (h : Dat E ev σ) (hO : GaugeO) {c d : Fin n} (hcd : d.val = c.val + 1) (hA : Alg E d.val) {ε : ℝ}
    (hε : 0 < ε) {G : (Fin n → ℝ) → ℝ} (G0 : ∀ x, 0 ≤ G x) (hG : ∀ x (s : ℝ), G (x + s • hv n d.val) = G x) {η : ℝ}
    (hF : Bd ev fun x => G x * Real.exp (η * min (x c - x d) 0)) :
    Bd ev fun x => G x * Real.exp (min (η + 1) (rho n d.val - ε) * min (x c - x d) 0) := fun v => by
  obtain ⟨r, hr, hy⟩ := hA
  obtain ⟨y, hy⟩ := hy v
  obtain ⟨C, hC⟩ := hO r _ (η + 1) ε hr hε
  choose B B0 hB using hF
  let M := ∑ k ∈ Finset.range r.length, B ((PartialDiagonalOperatorSum E d.val ^ k) v) + |σ| * B (y c d)
  have s0 : 0 ≤ ∑ k ∈ Finset.range r.length, B ((PartialDiagonalOperatorSum E d.val ^ k) v) := Finset.sum_nonneg fun _ _ => B0 _
  have s1 : 0 ≤ |σ| * B (y c d) := mul_nonneg (abs_nonneg _) (B0 _)
  refine ⟨max (B v) (C * M), le_max_of_le_left (B0 v), fun a x => ?_⟩
  have p0 := fun t => mul_nonneg (G0 x) (Real.exp_pos t).le
  rcases le_total 0 (x c - x d) with h0 | h0
  · have := hB v a x
    simp only [min_eq_right h0, mul_zero] at this ⊢
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (p0 _))
  · let x0 := x + (-(x c - x d)) • hv n d.val
    have e0 : x0 c - x0 d = 0 := by rw [add_smul_sub_succ_coord hcd]; ring
    have g0 : G x0 = G x := hG _ _
    have key := hC (fun s : ℝ => ev v a (x0 + s • hv n d.val)) (M * G x) (h.smooth _ _ _ _) (fun k hk => ?_)
      (fun t ht => ?_) _ h0
    · have e : x0 + (x c - x d) • hv n d.val = x := by simp only [x0, add_assoc, ← add_smul]; simp
      simp only [e] at key
      simp only [min_eq_left h0]
      refine key.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) (p0 _)))
      simp only [rho]; ring
    · rw [h.iter]
      have := hB ((PartialDiagonalOperatorSum E d.val ^ k) v) a x0
      simp only [e0, min_self, mul_zero, Real.exp_zero, mul_one, g0] at this
      simp only [zero_smul, add_zero]
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (G0 x))
      exact (Finset.single_le_sum (f := fun k => B ((PartialDiagonalOperatorSum E d.val ^ k) v)) (fun _ _ => B0 _)
        (Finset.mem_range.2 hk)).trans (le_add_of_nonneg_right s1)
    · rw [h.fold]
      have := hB (y c d) a (x0 + t • hv n d.val)
      simp only [hy, h.nil hcd, h.up c d (Fin.lt_def.2 (by omega)), if_pos hcd]
      simp only [add_smul_sub_succ_coord hcd, e0, zero_add, min_eq_left ht, hG, g0] at this ⊢
      calc _ ≤ |σ| * Real.exp t * (B (y c d) * (G x * Real.exp (η * t))) := by gcongr
        _ = (|σ| * B (y c d)) * (G x * Real.exp ((η + 1) * t)) := by rw [add_mul, one_mul, Real.exp_add]; ring
        _ ≤ M * (G x * Real.exp ((η + 1) * t)) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left s0) (p0 _)
        _ = _ := by ring
theorem Dat.steps (h : Dat E ev σ) (hO : GaugeO) {c d : Fin n} (hcd : d.val = c.val + 1) (hA : Alg E d.val) {ε : ℝ}
    (hε : 0 < ε) {G : (Fin n → ℝ) → ℝ} (G0 : ∀ x, 0 ≤ G x) (hG : ∀ x (s : ℝ), G (x + s • hv n d.val) = G x)
    (hF : Bd ev G) : Bd ev fun x => G x * Real.exp ((rho n d.val - ε) * min (x c - x d) 0) := by
  have : ∀ k : ℕ, Bd ev fun x => G x * Real.exp (min ((k : ℝ) + 1) (rho n d.val - ε) * min (x c - x d) 0) := fun k => by
    induction k with
    | zero => simpa using h.step hO hcd hA hε G0 hG (η := 0) (by simpa using hF)
    | succ k ih =>
      have e : min (min ((k : ℝ) + 1) (rho n d.val - ε) + 1) (rho n d.val - ε) =
          min (((k + 1 : ℕ) : ℝ) + 1) (rho n d.val - ε) := by
        push_cast; simp only [min_def]; split_ifs <;> linarith
      rw [← e]; exact h.step hO hcd hA hε G0 hG ih
  obtain ⟨k, hk⟩ := exists_nat_ge (rho n d.val - ε)
  simpa only [min_eq_right (hk.trans (le_add_of_nonneg_right zero_le_one))] using this k
theorem Dat.all (h : Dat E ev σ) (hO : GaugeO) (hA : ∀ d : Fin n, Alg E d.val) {ε : ℝ} (hε : 0 < ε)
    (S : Finset (Fin n × Fin n)) (hS : ∀ p ∈ S, p.2.val = p.1.val + 1) :
    Bd ev fun x => ∏ p ∈ S, Real.exp ((rho n p.2.val - ε) * min (x p.1 - x p.2) 0) := by
  induction S using Finset.induction_on with
  | empty => simpa using h.bd
  | insert p S hp ih =>
    have hp' := hS p (Finset.mem_insert_self _ _)
    have := h.steps hO hp' (hA _) hε (G := fun x => ∏ p ∈ S, Real.exp ((rho n p.2.val - ε) * min (x p.1 - x p.2) 0))
      (fun x => by positivity) (fun x s => Finset.prod_congr rfl fun q hq => ?_)
      (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
    · simpa only [Finset.prod_insert hp, mul_comm] using this
    · have hq' := hS q (Finset.mem_insert_of_mem hq)
      have ne : q.2.val ≠ p.2.val := fun e => hp (by
        rwa [show p = q from Prod.ext (Fin.ext (by omega)) (Fin.ext e.symm)])
      have : hv n p.2.val q.1 = hv n p.2.val q.2 := by
        simp only [hv]; split_ifs <;> first | rfl | omega
      simp [this]
theorem rho_sum (x : Fin n → ℝ) : ∑ i, (((n : ℝ) - 1) / 2 - i.val) * x i =
    ∑ i : Fin n, ∑ j : Fin n, if j.val = i.val + 1 then rho n j.val * (x i - x j) else 0 := by
  have a : ∀ i : Fin n, (∑ j : Fin n, if j.val = i.val + 1 then rho n j.val * x i else 0) = rho n (i.val + 1) * x i := fun i => by
    by_cases hi : i.val + 1 < n
    · rw [Finset.sum_eq_single ⟨_, hi⟩ (fun j _ hj => if_neg fun e => hj (Fin.ext e)) (by simp)]; simp
    · have e : i.val + 1 = n := by omega
      rw [Finset.sum_eq_zero fun j _ => if_neg (by omega), e]; simp [rho]
  have b : ∀ j : Fin n, (∑ i : Fin n, if j.val = i.val + 1 then rho n j.val * x j else 0) = rho n j.val * x j := fun j => by
    by_cases hj : j.val = 0
    · simp [hj, rho]
    · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩ (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
        if_pos (by simp; omega)]
  have c : ∀ i j : Fin n, (if j.val = i.val + 1 then rho n j.val * (x i - x j) else 0) =
      (if j.val = i.val + 1 then rho n j.val * x i else 0) - if j.val = i.val + 1 then rho n j.val * x j else 0 :=
    fun i j => by split_ifs <;> ring
  simp only [c, Finset.sum_sub_distrib, a]
  rw [Finset.sum_comm]
  simp only [b, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rho]; push_cast; ring
theorem Dat.main (h : Dat E ev σ) (hσ : σ ≠ 0) (hO : GaugeO) (hA : ∀ d : Fin n, Alg E d.val) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    Bd ev (gau ε N) := by
  let S : Finset (Fin n × Fin n) := {p | p.2.val = p.1.val + 1}
  have hS : ∀ p ∈ S, p.2.val = p.1.val + 1 := fun p hp => by simpa [S] using hp
  refine (h.decayS hσ (h.all hO hA hε S hS) N S hS).mono fun x => ?_
  rw [gau, rho_sum, ← Finset.prod_div_distrib, Finset.prod_filter, Fintype.prod_prod_type, Real.exp_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => by split_ifs <;> positivity) fun i _ => ?_
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => by split_ifs <;> positivity) fun j _ => ?_
  split_ifs
  · rw [← mul_div_assoc, ← Real.exp_add]
    have r0 : 0 ≤ rho n j.val := by
      have : (j.val : ℝ) ≤ n := by exact_mod_cast j.2.le
      have : (0 : ℝ) ≤ n - j.val := by linarith
      unfold rho; positivity
    gcongr
    rcases le_total 0 (x i - x j) with h0 | h0
    · rw [min_eq_right h0, mul_zero]; positivity
    · rw [min_eq_left h0, abs_of_nonpos h0]; exact le_of_eq (by ring)
  · simp
end DedekindConjecture.WhittakerBoundedFamilies
end
end
section
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace DedekindConjecture
namespace GaugeIteratedOperatorConvergence

def operatorDatum (r : List ℂ) (f : ℝ → ℂ) : ℝ → ℂ := r.foldr (fun z g y => deriv g y - z * g y) f

lemma opr_cons_eq_deriv_sub (z : ℂ) (r : List ℂ) (f : ℝ → ℂ) :
    operatorDatum (z :: r) f = fun y => deriv (operatorDatum r f) y - z * operatorDatum r f y := rfl

lemma contDiff_opr (r : List ℂ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (operatorDatum r f) := by
  induction r with
  | nil => exact hf
  | cons z r ih =>
    rw [opr_cons_eq_deriv_sub]
    exact ((contDiff_infty_iff_deriv.1 ih).2).sub (contDiff_const.mul ih)

lemma iter_step (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (z : ℂ) (j : ℕ) :
    iteratedDeriv j (fun y => deriv g y - z * g y) 0 =
      iteratedDeriv (j + 1) g 0 - z * iteratedDeriv j g 0 := by
  have h1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have h1' : ContDiffAt ℝ j (deriv g) 0 := (h1.of_le (by exact_mod_cast le_top)).contDiffAt
  have h2' : ContDiffAt ℝ j g 0 := (hg.of_le (by exact_mod_cast le_top)).contDiffAt
  have h3' : ContDiffAt ℝ j (fun y => z * g y) 0 := contDiffAt_const.mul h2'
  rw [iteratedDeriv_fun_sub h1' h3', iteratedDeriv_const_mul z h2', iteratedDeriv_succ']

lemma norm_iteratedDeriv_opr_zero_le (r : List ℂ) : ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → ℂ) (B : ℝ), ContDiff ℝ ∞ f → 0 ≤ B →
    (∀ k < r.length + m, ‖iteratedDeriv k f 0‖ ≤ B) → ∀ j < m, ‖iteratedDeriv j (operatorDatum r f) 0‖ ≤ K * B := by
  induction r with
  | nil =>
    intro m
    refine ⟨1, zero_le_one, fun f B _ _ h j hj => ?_⟩
    rw [one_mul]
    exact h j (by simpa using hj)
  | cons z r ih =>
    intro m
    obtain ⟨K, hK, h⟩ := ih (m + 1)
    refine ⟨(1 + ‖z‖) * K + K * 0, by positivity, fun f B hf hB hd j hj => ?_⟩
    have hd' : ∀ k < r.length + (m + 1), ‖iteratedDeriv k f 0‖ ≤ B := fun k hk =>
      hd k (by simp only [List.length_cons]; omega)
    have a1 := h f B hf hB hd' (j + 1) (by omega)
    have a2 := h f B hf hB hd' j (by omega)
    rw [opr_cons_eq_deriv_sub, iter_step _ (contDiff_opr r f hf)]
    calc _ ≤ ‖iteratedDeriv (j + 1) (operatorDatum r f) 0‖ + ‖z * iteratedDeriv j (operatorDatum r f) 0‖ := norm_sub_le _ _
      _ ≤ K * B + ‖z‖ * (K * B) := by
        rw [norm_mul]
        gcongr
      _ = _ := by ring

lemma step (z : ℂ) (η ε ρ : ℝ) (hz : z.re = ρ) (hε : 0 < ε) (hη : η ≤ ρ - ε) (g : ℝ → ℂ)
    (hg : Differentiable ℝ g) (A B : ℝ) (hA : ‖g 0‖ ≤ A) (hB : 0 ≤ B)
    (h : ∀ x ≤ 0, ‖deriv g x - z * g x‖ ≤ B * Real.exp (η * x)) :
    ∀ x ≤ 0, ‖g x‖ ≤ (A + B / ε) * Real.exp (η * x) := by
  intro x hx
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  set δ := ρ - η with hδ
  have hδε : ε ≤ δ := by rw [hδ]; linarith
  have hδ0 : 0 < δ := hε.trans_le hδε
  let w : ℝ → ℂ := fun s => Complex.exp (z * s) * g (-s)
  let w' : ℝ → ℂ := fun s => Complex.exp (z * s) * (z * g (-s) - deriv g (-s))
  have hw : ∀ s, HasDerivAt w (w' s) s := by
    intro s
    have e1 : HasDerivAt (fun s : ℝ => Complex.exp (z * s)) (Complex.exp (z * s) * z) s := by
      have : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul z
      exact this.cexp
    have e2 : HasDerivAt (fun s : ℝ => g (-s)) (-deriv g (-s)) s := by
      have h := (hg (-s)).hasDerivAt.scomp s (hasDerivAt_neg s)
      have e : (-1 : ℝ) • deriv g (-s) = -deriv g (-s) := by simp
      rw [e] at h
      exact h
    have := e1.mul e2
    refine this.congr_deriv ?_
    simp only [w']
    ring
  let Bf : ℝ → ℝ := fun s => A + B / δ * (Real.exp (δ * s) - 1)
  let Bf' : ℝ → ℝ := fun s => B * Real.exp (δ * s)
  have hBf : ∀ s, HasDerivAt Bf (Bf' s) s := by
    intro s
    have e1 : HasDerivAt (fun s : ℝ => δ * s) δ s := by simpa using (hasDerivAt_id s).const_mul δ
    have := ((e1.exp.sub_const 1).const_mul (B / δ)).const_add A
    refine this.congr_deriv ?_
    simp only [Bf']
    field_simp
  have hn : ∀ s : ℝ, ‖Complex.exp (z * s)‖ = Real.exp (ρ * s) := by
    intro s
    rw [Complex.norm_exp]
    simp [hz]
  have hbound : ∀ s ∈ Ico (0 : ℝ) (-x), ‖w' s‖ ≤ Bf' s := by
    intro s hs
    have h0 := h (-s) (by linarith [hs.1])
    have : ‖z * g (-s) - deriv g (-s)‖ ≤ B * Real.exp (η * -s) := by rwa [norm_sub_rev]
    simp only [w', Bf', norm_mul, hn]
    calc _ ≤ Real.exp (ρ * s) * (B * Real.exp (η * -s)) := by gcongr
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        rw [hδ]; ring
  have hw0 : ‖w 0‖ ≤ Bf 0 := by simpa [w, Bf] using hA
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := w) (f' := w') (a := 0) (b := -x)
    (fun s _ => (hw s).continuousAt.continuousWithinAt) (fun s _ => (hw s).hasDerivWithinAt) hw0 hBf hbound
    (x := -x) ⟨by linarith, le_rfl⟩
  have hw1 : ‖w (-x)‖ = Real.exp (ρ * -x) * ‖g x‖ := by
    simp only [w, norm_mul]
    rw [show ((-x : ℝ) : ℂ) = ((-x : ℝ) : ℂ) from rfl, hn, neg_neg]
  rw [hw1] at key
  have hg1 : ‖g x‖ ≤ Real.exp (ρ * x) * Bf (-x) := by
    have : ‖g x‖ = Real.exp (ρ * x) * (Real.exp (ρ * -x) * ‖g x‖) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [this]
    gcongr
  refine hg1.trans ?_
  have hρ : Real.exp (ρ * x) ≤ Real.exp (η * x) := by
    apply Real.exp_le_exp.2
    nlinarith
  have hmul : Real.exp (ρ * x) * Real.exp (δ * -x) = Real.exp (η * x) := by
    rw [← Real.exp_add]
    congr 1
    rw [hδ]; ring
  have hq : B / δ ≤ B / ε := by gcongr
  have hq0 : 0 ≤ B / δ := by positivity
  simp only [Bf]
  have e1 : Real.exp (ρ * x) * (A + B / δ * (Real.exp (δ * -x) - 1)) =
      A * Real.exp (ρ * x) + B / δ * (Real.exp (η * x) - Real.exp (ρ * x)) := by
    rw [← hmul]; ring
  rw [e1]
  have p0 : 0 < Real.exp (ρ * x) := Real.exp_pos _
  have p1 : 0 < Real.exp (η * x) := Real.exp_pos _
  calc _ ≤ A * Real.exp (η * x) + B / δ * Real.exp (η * x) := by
        have : B / δ * (Real.exp (η * x) - Real.exp (ρ * x)) ≤ B / δ * Real.exp (η * x) := by
          gcongr
          linarith
        have : A * Real.exp (ρ * x) ≤ A * Real.exp (η * x) := by gcongr
        linarith
    _ ≤ A * Real.exp (η * x) + B / ε * Real.exp (η * x) := by gcongr
    _ = _ := by ring

lemma main (r : List ℂ) (ρ η ε : ℝ) (hr : ∀ z ∈ r, z.re = ρ) (hε : 0 < ε) (hη : η ≤ ρ - ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℂ) (B : ℝ), ContDiff ℝ ∞ f → 0 ≤ B →
      (∀ k < r.length, ‖iteratedDeriv k f 0‖ ≤ B) →
      (∀ x ≤ 0, ‖operatorDatum r f x‖ ≤ B * Real.exp (η * x)) → ∀ x ≤ 0, ‖f x‖ ≤ C * B * Real.exp (η * x) := by
  induction r with
  | nil =>
    refine ⟨1, zero_le_one, fun f B _ _ _ h x hx => ?_⟩
    rw [one_mul]
    exact h x hx
  | cons z r ih =>
    obtain ⟨C₀, hC₀, h₀⟩ := ih fun y hy => hr y (List.mem_cons_of_mem _ hy)
    obtain ⟨K, hK, hKi⟩ := norm_iteratedDeriv_opr_zero_le r 1
    have hz : z.re = ρ := hr z List.mem_cons_self
    refine ⟨C₀ * (K + 1 / ε + 1), by positivity, fun f B hf hB hd h x hx => ?_⟩
    have hg := contDiff_opr r f hf
    have h00 : ‖operatorDatum r f 0‖ ≤ K * B := by
      have := hKi f B hf hB (fun k hk => hd k (by simpa using hk)) 0 (by omega)
      simpa using this
    have hs := step z η ε ρ hz hε hη (operatorDatum r f) (hg.differentiable (by simp)) (K * B) B h00 hB
      (fun y hy => h y hy)
    have hC1 : 1 ≤ K + 1 / ε + 1 := by
      have : 0 ≤ 1 / ε := by positivity
      linarith
    have := h₀ f ((K + 1 / ε + 1) * B) hf (by positivity)
      (fun k hk => (hd k (by simp only [List.length_cons]; omega)).trans (le_mul_of_one_le_left hB hC1))
      (fun y hy => (hs y hy).trans (mul_le_mul_of_nonneg_right (by
        have : (K + 1 / ε + 1) * B = K * B + B / ε + B := by ring
        rw [this]
        linarith) (Real.exp_pos _).le)) x hx
    calc _ ≤ _ := this
      _ = _ := by ring

theorem gaugeAll : GaugeO := by
  intro r ρ η ε hr hε
  obtain ⟨C, hC, h⟩ := main r ρ (min η (ρ - ε)) ε hr hε (min_le_right _ _)
  refine ⟨C, fun f B hf hd hb x hx => ?_⟩
  have hB : 0 ≤ B := by
    have := (norm_nonneg _).trans (hb 0 le_rfl)
    simpa using this
  refine h f B hf hB hd (fun y hy => (hb y hy).trans ?_) x hx
  gcongr ?_ * Real.exp ?_
  nlinarith [min_le_left η (ρ - ε)]

end GaugeIteratedOperatorConvergence
end DedekindConjecture
end
end
section
open MeasureTheory Set
noncomputable section
namespace DedekindConjecture
namespace GaugeIteratedOperatorConvergence

lemma integrable_exp_abs {κ : ℝ} (hκ : 0 < κ) : Integrable fun t : ℝ => Real.exp (-κ * |t|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hκ 0).congr_fun (fun t ht => ?_) measurableSet_Iic
    simp only
    rw [abs_of_nonpos ht]
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hκ) 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only
    rw [abs_of_pos ht]

def ph (e k m t : ℝ) : ℝ := Real.exp (e * |t|) * (1 + Real.exp t) ^ (-m) * Real.exp (k * t)

lemma ph_le_exp_neg_mul_abs {κ e k m : ℝ} (hκ : 0 < κ) (he : 0 ≤ e) (h1 : κ + e ≤ k) (h2 : k + e + κ ≤ m) (t : ℝ) :
    ph e k m t ≤ Real.exp (-κ * |t|) := by
  have hb : (0 : ℝ) < 1 + Real.exp t := by positivity
  have hm : 0 ≤ m := by linarith
  unfold ph
  rcases le_total t 0 with ht | ht
  · have q : (1 + Real.exp t) ^ (-m) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.exp_pos t]) (by linarith)
    rw [abs_of_nonpos ht]
    calc _ ≤ Real.exp (e * -t) * 1 * Real.exp (k * t) := by gcongr
      _ = Real.exp (e * -t + k * t) := by rw [mul_one, Real.exp_add]
      _ ≤ _ := by
        apply Real.exp_le_exp.2
        nlinarith
  · have q : (1 + Real.exp t) ^ (-m) ≤ Real.exp (-m * t) := by
      have : Real.exp (-m * t) = (Real.exp t) ^ (-m) := by
        rw [← Real.exp_mul]
        ring_nf
      rw [this]
      exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos t) (by linarith) (by linarith)
    rw [abs_of_nonneg ht]
    calc _ ≤ Real.exp (e * t) * Real.exp (-m * t) * Real.exp (k * t) := by gcongr
      _ = Real.exp (e * t + -m * t + k * t) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by
        apply Real.exp_le_exp.2
        nlinarith

lemma continuous_ph₂ (e k m : ℝ) : Continuous (ph e k m) := by
  unfold ph
  refine ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul ?_).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  exact (continuous_const.add Real.continuous_exp).rpow_const fun t => Or.inl (add_pos one_pos (Real.exp_pos t)).ne'

lemma integrable_ph₂ {κ e k m : ℝ} (hκ : 0 < κ) (he : 0 ≤ e) (h1 : κ + e ≤ k) (h2 : k + e + κ ≤ m) :
    Integrable (ph e k m) := by
  refine (integrable_exp_abs hκ).mono' (continuous_ph₂ e k m).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (by unfold ph; positivity)]
  exact ph_le_exp_neg_mul_abs hκ he h1 h2 t

def Tm (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i ≤ j then 1 else 0

def TailPartialSums {n : ℕ} (y : Fin n → ℝ) : Fin n → ℝ := fun i => ∑ j, if i ≤ j then y j else 0

lemma toLin_eq_tailPartialSums {n : ℕ} (y : Fin n → ℝ) : Matrix.toLin' (Tm n) y = TailPartialSums y := by
  ext i
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Tm, TailPartialSums]

lemma det_tailSumMatrix (n : ℕ) : (Tm n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [Tm]
  · intro i j h
    have : ¬ i ≤ j := not_le.2 h
    simp [Tm, this]

lemma map_tailSumMatrix_volume (n : ℕ) : Measure.map (Matrix.toLin' (Tm n)) volume = (volume : Measure (Fin n → ℝ)) := by
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by simp [det_tailSumMatrix])]
  simp [det_tailSumMatrix]

lemma Xs_sub_succ {n : ℕ} (y : Fin n → ℝ) (i j : Fin n) (h : j.val = i.val + 1) : TailPartialSums y i - TailPartialSums y j = y i := by
  simp only [TailPartialSums]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · have : ¬ j ≤ i := by
      rw [Fin.le_def]
      omega
    simp [this]
  · intro k _ hk
    have hk' : k.val ≠ i.val := fun e => hk (Fin.ext e)
    by_cases h1 : i ≤ k
    · have h2 : j ≤ k := by
        rw [Fin.le_def] at *
        omega
      simp [h1, h2]
    · have h2 : ¬ j ≤ k := by
        rw [Fin.le_def] at *
        omega
      simp [h1, h2]
  · simp

lemma Xs_last_eq_self {n : ℕ} (y : Fin n → ℝ) (l : Fin n) (h : l.val + 1 = n) : TailPartialSums y l = y l := by
  simp only [TailPartialSums]
  rw [Finset.sum_eq_single l]
  · simp
  · intro k _ hk
    rw [if_neg]
    intro h1
    apply hk
    apply Fin.ext
    rw [Fin.le_def] at h1
    omega
  · simp

lemma sum_Xs_eq_weighted_sum {n : ℕ} (y : Fin n → ℝ) : ∑ i, TailPartialSums y i = ∑ j : Fin n, ((j.val : ℝ) + 1) * y j := by
  simp only [TailPartialSums]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.univ.filter fun i : Fin n => i ≤ j) = Finset.Iic j := by
    ext
    simp
  rw [this, Fin.card_Iic]
  push_cast
  ring

def ps (n : ℕ) (ε : ℝ) (N M : ℕ) (c : ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (if i.val + 1 < n then (Real.exp (ε * |t|) / (1 + Real.exp t) ^ N) ^ 2 else (1 + Real.exp t) ^ (-(M : ℝ))) *
    Real.exp (c * ((i.val : ℝ) + 1) * t)

lemma ps_one {n : ℕ} (ε : ℝ) (N M : ℕ) (c : ℝ) (i : Fin n) (h : i.val + 1 < n) :
    ps n ε N M c i = ph (2 * ε) (c * ((i.val : ℝ) + 1)) (2 * N) := by
  funext t
  have hb : (0 : ℝ) < 1 + Real.exp t := by positivity
  have e1 : (1 + Real.exp t) ^ (-(2 * (N : ℝ))) = ((1 + Real.exp t) ^ N)⁻¹ ^ 2 := by
    rw [Real.rpow_neg hb.le, show (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      inv_pow, pow_mul']
  have e2 : Real.exp (2 * ε * |t|) = Real.exp (ε * |t|) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  simp only [ps, ph, if_pos h]
  rw [e1, e2, div_eq_mul_inv, mul_pow]

lemma ps_two {n : ℕ} (ε : ℝ) (N M : ℕ) (c : ℝ) (i : Fin n) (h : ¬ i.val + 1 < n) :
    ps n ε N M c i = ph 0 (c * ((i.val : ℝ) + 1)) M := by
  funext t
  simp [ps, ph, if_neg h]

lemma ps_int {n : ℕ} {a b c : ℝ} {N : ℕ} (ha : 0 < a) (hac : a ≤ c) (hcb : c ≤ b)
    (hN : b * n + a ≤ N) (i : Fin n) : Integrable (ps n (a / 4) N N c i) := by
  have hc : 0 < c := ha.trans_le hac
  have h1 : (1 : ℝ) ≤ (i.val : ℝ) + 1 := by
    have : (0 : ℝ) ≤ i.val := by positivity
    linarith
  have h2 : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have k1 : a ≤ c * ((i.val : ℝ) + 1) := by nlinarith
  have k2 : c * ((i.val : ℝ) + 1) ≤ b * n := by
    have hb : 0 ≤ b := by linarith
    calc _ ≤ b * ((i.val : ℝ) + 1) := by gcongr
      _ ≤ _ := by gcongr
  have hN0 : (0 : ℝ) ≤ N := by positivity
  by_cases h : i.val + 1 < n
  · rw [ps_one _ _ _ _ _ h]
    exact integrable_ph₂ (κ := a / 2) (by positivity) (by positivity) (by linarith) (by linarith)
  · rw [ps_two _ _ _ _ _ h]
    exact integrable_ph₂ (κ := a / 2) (by positivity) le_rfl (by linarith) (by linarith)

def TorusConvergenceIntegrand (n : ℕ) (ε a b : ℝ) (N M : ℕ) (x : Fin n → ℝ) : ℝ :=
  gau ε N x ^ 2 * Real.exp (-2 * ∑ i, (((n : ℝ) - 1) / 2 - i.val) * x i) *
    (1 + ∑ i with i.val + 1 = n, Real.exp (x i)) ^ (-(M : ℝ)) *
      (Real.exp (a * ∑ i, x i) + Real.exp (b * ∑ i, x i))

lemma continuous_gau (n : ℕ) (ε : ℝ) (N : ℕ) : Continuous (gau (n := n) ε N) := by
  unfold gau
  refine (Real.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i))).mul
    (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_)
  split_ifs
  · have hd : Continuous fun x : Fin n → ℝ => x i - x j := (continuous_apply i).sub (continuous_apply j)
    refine Continuous.div (Real.continuous_exp.comp (continuous_const.mul hd.abs))
      ((continuous_const.add (Real.continuous_exp.comp hd)).pow N) fun x => ?_
    have := Real.exp_pos (x i - x j)
    positivity
  · exact continuous_const

lemma continuous_Fx (n : ℕ) (ε a b : ℝ) (N M : ℕ) : Continuous (TorusConvergenceIntegrand n ε a b N M) := by
  unfold TorusConvergenceIntegrand
  have hs : Continuous fun x : Fin n → ℝ => ∑ i, x i := continuous_finsetSum _ fun i _ => continuous_apply i
  refine ((((continuous_gau n ε N).pow 2).mul (Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))))).mul ?_).mul
    ((Real.continuous_exp.comp (continuous_const.mul hs)).add
      (Real.continuous_exp.comp (continuous_const.mul hs)))
  refine (continuous_const.add (continuous_finsetSum _ fun i _ =>
    Real.continuous_exp.comp (continuous_apply i))).rpow_const fun x => Or.inl ?_
  have : 0 ≤ ∑ i with i.val + 1 = n, Real.exp (x i) := Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  exact (add_pos_of_pos_of_nonneg one_pos this).ne'

lemma gauge_Xs_eq_prod_sq {n : ℕ} (ε : ℝ) (N : ℕ) (y : Fin n → ℝ) :
    gau ε N (TailPartialSums y) ^ 2 * Real.exp (-2 * ∑ i, (((n : ℝ) - 1) / 2 - i.val) * TailPartialSums y i) =
      (∏ i : Fin n, if i.val + 1 < n then Real.exp (ε * |y i|) / (1 + Real.exp (y i)) ^ N else 1) ^ 2 := by
  have key : (∏ i : Fin n, ∏ j : Fin n, if j.val = i.val + 1 then
      Real.exp (ε * |TailPartialSums y i - TailPartialSums y j|) / (1 + Real.exp (TailPartialSums y i - TailPartialSums y j)) ^ N else 1) =
      ∏ i : Fin n, if i.val + 1 < n then Real.exp (ε * |y i|) / (1 + Real.exp (y i)) ^ N else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : i.val + 1 < n
    · rw [if_pos h, Finset.prod_eq_single (⟨i.val + 1, h⟩ : Fin n)]
      · rw [if_pos rfl, Xs_sub_succ y i _ rfl]
      · intro j _ hj
        rw [if_neg]
        intro e
        exact hj (Fin.ext e)
      · simp
    · rw [if_neg h]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [if_neg]
      intro e
      have := j.isLt
      omega
  have gen : ∀ L P : ℝ, (Real.exp L * P) ^ 2 * Real.exp (-2 * L) = P ^ 2 := by
    intro L P
    have : Real.exp L ^ 2 * Real.exp (-2 * L) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [mul_pow, mul_right_comm, this, one_mul]
  unfold gau
  rw [key, gen]

lemma prod_ps {n : ℕ} (ε : ℝ) (N M : ℕ) (c : ℝ) (y : Fin n → ℝ) (l : Fin n) (hl : l.val + 1 = n) :
    ∏ i, ps n ε N M c i (y i) =
      (∏ i : Fin n, if i.val + 1 < n then Real.exp (ε * |y i|) / (1 + Real.exp (y i)) ^ N else 1) ^ 2 *
        (1 + Real.exp (y l)) ^ (-(M : ℝ)) * Real.exp (c * ∑ j : Fin n, ((j.val : ℝ) + 1) * y j) := by
  simp only [ps]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have e : ∀ i : Fin n, (if i.val + 1 < n then (Real.exp (ε * |y i|) / (1 + Real.exp (y i)) ^ N) ^ 2
        else (1 + Real.exp (y i)) ^ (-(M : ℝ))) =
      (if i.val + 1 < n then Real.exp (ε * |y i|) / (1 + Real.exp (y i)) ^ N else 1) ^ 2 *
        (if i = l then (1 + Real.exp (y i)) ^ (-(M : ℝ)) else 1) := by
    intro i
    by_cases h : i.val + 1 < n
    · have : i ≠ l := by
        intro e
        rw [e] at h
        omega
      rw [if_pos h, if_pos h, if_neg this, mul_one]
    · have : i = l := Fin.ext (by have := i.isLt; omega)
      rw [if_neg h, if_neg h, if_pos this, one_pow, one_mul]
  rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_pow,
    Finset.prod_ite_eq' Finset.univ l, if_pos (Finset.mem_univ l), Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by ring

lemma Fx_Xs_eq_prod_add_prod {n : ℕ} (ε a b : ℝ) (N M : ℕ) (y : Fin n → ℝ) (l : Fin n) (hl : l.val + 1 = n) :
    TorusConvergenceIntegrand n ε a b N M (TailPartialSums y) = ∏ i, ps n ε N M a i (y i) + ∏ i, ps n ε N M b i (y i) := by
  have hs : ∑ i with i.val + 1 = n, Real.exp (TailPartialSums y i) = Real.exp (y l) := by
    rw [Finset.sum_filter, Finset.sum_eq_single l]
    · rw [if_pos hl, Xs_last_eq_self y l hl]
    · intro k _ hk
      rw [if_neg]
      intro e
      exact hk (Fin.ext (by omega))
    · simp
  unfold TorusConvergenceIntegrand
  rw [gauge_Xs_eq_prod_sq, prod_ps ε N M a y l hl, prod_ps ε N M b y l hl, sum_Xs_eq_weighted_sum, hs]
  ring

theorem convAll : IwasawaRankinSelbergConvergence := by
  intro n a b hn ha hab
  obtain ⟨N, hN⟩ := exists_nat_ge (b * n + a)
  refine ⟨a / 4, N, N, by positivity, ?_⟩
  have h1 : Integrable (TorusConvergenceIntegrand n (a / 4) a b N N ∘ Matrix.toLin' (Tm n)) := by
    have hl : ∃ l : Fin n, l.val + 1 = n := ⟨⟨n - 1, by omega⟩, by simp; omega⟩
    obtain ⟨l, hl⟩ := hl
    have e : TorusConvergenceIntegrand n (a / 4) a b N N ∘ Matrix.toLin' (Tm n) = fun y : Fin n → ℝ =>
        ∏ i, ps n (a / 4) N N a i (y i) + ∏ i, ps n (a / 4) N N b i (y i) := by
      funext y
      simp only [Function.comp, toLin_eq_tailPartialSums]
      exact Fx_Xs_eq_prod_add_prod _ _ _ _ _ y l hl
    rw [e]
    exact (Integrable.fintype_prod fun i => ps_int ha le_rfl hab hN i).add
      (Integrable.fintype_prod fun i => ps_int ha hab le_rfl hN i)
  have h2 := (integrable_map_measure (continuous_Fx n (a / 4) a b N N).aestronglyMeasurable
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' (Tm n))).aemeasurable).2 h1
  rw [map_tailSumMatrix_volume] at h2
  exact h2

end GaugeIteratedOperatorConvergence
end DedekindConjecture
end
end
section
namespace DedekindConjecture

theorem gaugeO : GaugeO := GaugeIteratedOperatorConvergence.gaugeAll

theorem convT : IwasawaRankinSelbergConvergence := GaugeIteratedOperatorConvergence.convAll

end DedekindConjecture

end
section
open Matrix Polynomial
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
namespace DedekindConjecture.ArchimedeanRootsGram
variable {n : ℕ}
def cx (A : Matrix (Fin n) (Fin n) ℝ) : M n := (algebraMap ℝ ℂ).mapMatrix A
theorem complexifyMatrix_mul (A B : Matrix (Fin n) (Fin n) ℝ) : cx (A * B) = cx A * cx B := map_mul _ _ _
theorem complexifyMatrix_add (A B : Matrix (Fin n) (Fin n) ℝ) : cx (A + B) = cx A + cx B := map_add _ _ _
theorem complexifyMatrix_pow (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : cx (A ^ k) = cx A ^ k := map_pow _ _ _
theorem complexifyMatrix_one : cx (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := map_one _
theorem cx_transpose (A : Matrix (Fin n) (Fin n) ℝ) : cx Aᵀ = (cx A)ᴴ := by ext; simp [cx]
theorem eq_of_cx_eq {A B : Matrix (Fin n) (Fin n) ℝ} (h : cx A = cx B) : A = B := by
  ext i j; simpa [cx] using congrFun (congrFun h i) j
theorem charpoly_cx (A : Matrix (Fin n) (Fin n) ℝ) : (cx A).charpoly = A.charpoly.map (algebraMap ℝ ℂ) :=
  Matrix.charpoly_map _ _
theorem cx_pos {A : Matrix (Fin n) (Fin n) ℝ} (h : (cx A).PosDef) : A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (eq_of_cx_eq ?_) fun x hx => ?_
  · rw [conjTranspose_eq_transpose_of_trivial, cx_transpose, h.1]
  · have := h.dotProduct_mulVec_pos (x := fun i => (x i : ℂ)) (fun e => hx (by
      ext i; simpa using congrFun e i))
    rw [← Complex.zero_lt_real]
    convert this using 1
    simp [dotProduct, mulVec, cx]
theorem conj_normal (γ : RealGeneralLinearGroup n) (V : M n) (d : Fin n → ℂ) (hV : IsUnit V) (h : cx γ.val * V = V * diagonal d) :
    ∃ (x : RealGeneralLinearGroup n) (W : M n), IsUnit W ∧ cx (x⁻¹ * γ * x).val * W = W * diagonal d ∧
      (cx (x⁻¹ * γ * x).val)ᴴ * W = W * (diagonal d)ᴴ := by
  have dV := (isUnit_iff_isUnit_det _).1 hV
  obtain ⟨Y, hY⟩ : ∃ Y : M n, Y * V = V * diagonal (star d) :=
    ⟨V * diagonal (star d) * V⁻¹, nonsing_inv_mul_cancel_right _ _ dV⟩
  obtain ⟨V', hV'⟩ : ∃ V' : M n, V' = Vᴴᵀ := ⟨_, rfl⟩
  have h' : cx γ.val * V' = V' * diagonal (star d) := by
    have := congrArg (fun X : M n => Xᴴᵀ) h
    simp only [conjTranspose_mul, transpose_mul, diagonal_conjTranspose, diagonal_transpose, ← cx_transpose, ← hV'] at this
    exact this
  have hY' : Y * V' = V' * diagonal d := eq_mul_diagonal_of_eigenvalues_compatible _ _ V V' _ _ _ _ hV h h' hY fun i j e => by simp [e]
  have key : ∀ {V : M n} {d : Fin n → ℂ}, cx γ.val * V = V * diagonal d → Y * V = V * diagonal (star d) →
      V * Vᴴ * (cx γ.val)ᴴ = Y * (V * Vᴴ) := fun h hY => by
    rw [mul_assoc, ← conjTranspose_mul, h, ← mul_assoc Y, hY, conjTranspose_mul, diagonal_conjTranspose, mul_assoc]
  obtain ⟨B, hB⟩ : ∃ B, cx B = V * Vᴴ + V' * V'ᴴ := ⟨of fun i j => 2 * ((V * Vᴴ) i j).re, by
    ext i j
    have : (V' * V'ᴴ) i j = conj ((V * Vᴴ) i j) := by simp [hV', mul_apply]
    rw [Matrix.add_apply, this, Complex.add_conj]; simp [cx]⟩
  have pB : (cx B).PosDef := hB ▸ (PosDef.mul_conjTranspose_self V (vecMul_injective_iff_isUnit.2 hV)).add_posSemidef
    (posSemidef_self_mul_conjTranspose V')
  obtain ⟨x, rfl⟩ := root B (cx_pos pB)
  have e : cx x.val * (cx x.val)ᴴ * (cx γ.val)ᴴ = Y * (cx x.val * (cx x.val)ᴴ) := by
    rw [← cx_transpose x.val, ← complexifyMatrix_mul, hB, add_mul, mul_add, key h hY, key h' (by simpa using hY')]
  have i1 : cx x.val * cx x⁻¹.val = 1 := by rw [← complexifyMatrix_mul, Units.mul_inv, complexifyMatrix_one]
  have i2 : cx x⁻¹.val * cx x.val = 1 := mul_eq_one_comm.1 i1
  have i3 : (cx x.val)ᴴ * (cx x⁻¹.val)ᴴ = 1 := by rw [← conjTranspose_mul, i2, conjTranspose_one]
  refine ⟨x, cx x⁻¹.val * V, (IsUnit.of_mul_eq_one _ i2).mul hV, ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul, complexifyMatrix_mul, complexifyMatrix_mul, mul_assoc, ← mul_assoc (cx x.val), i1, one_mul, mul_assoc, h,
      mul_assoc]
  · refine (IsUnit.of_mul_eq_one _ i1).mul_left_cancel ?_
    rw [Units.val_mul, Units.val_mul, complexifyMatrix_mul, complexifyMatrix_mul, conjTranspose_mul, conjTranspose_mul]
    simp only [← mul_assoc]
    rw [e, mul_assoc Y, mul_assoc (cx x.val), i3, mul_one, mul_assoc Y, i1, mul_one, one_mul, hY,
      diagonal_conjTranspose]
theorem gram (g : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (k l : Fin n) :
    (cyc g ξ * (cyc g ξ)ᵀ) k l = (ξ ᵥ* (g ^ k.val * gᵀ ^ l.val + g ^ l.val * gᵀ ^ k.val)) ⬝ᵥ ξ / 2 := by
  have : ∀ a b : ℕ, (ξ ᵥ* (g ^ a * gᵀ ^ b)) ⬝ᵥ ξ = (ξ ᵥ* g ^ a) ⬝ᵥ (ξ ᵥ* g ^ b) := fun a b => by
    rw [← vecMul_vecMul, ← dotProduct_mulVec, ← transpose_pow, mulVec_transpose]
  rw [vecMul_add, add_dotProduct, this, this, dotProduct_comm (ξ ᵥ* g ^ l.val), add_self_div_two]
  rfl
end DedekindConjecture.ArchimedeanRootsGram
namespace DedekindConjecture
open ArchimedeanRootsGram
theorem archimedeanNormalConjugate_holds : ArchimedeanNormalConjugate := by
  intro n γ hs
  obtain ⟨d, hi, hr⟩ := roots_enum (n := n) (γ.val.charpoly.map (algebraMap ℝ ℂ)) hs.1.map (by simp)
  obtain ⟨V, hV, h⟩ := exists_mul_eq_mul_diagonal (cx γ.val) d hi (by rwa [charpoly_cx])
  obtain ⟨x, W, hW, c1, c2⟩ := conj_normal γ V d hV h
  refine ⟨x, fun g hg hQ ξ => ?_⟩
  generalize (x⁻¹ * γ * x).val = c at *
  have hQ' : cx g * (cx g)ᴴ = cx c * (cx c)ᴴ := by rw [← cx_transpose, ← cx_transpose, ← complexifyMatrix_mul, ← complexifyMatrix_mul, hQ]
  obtain ⟨V', hV', h'⟩ := exists_mul_eq_mul_diagonal (cx g) d hi (by rwa [charpoly_cx, hg])
  obtain ⟨U, hU, g1, g2⟩ := normal (cx g) V' d hV' h' (by
    have dW := (isUnit_iff_isUnit_det _).1 hW
    have : cx c * (cx c)ᴴ = W * (diagonal d * (diagonal d)ᴴ) * W⁻¹ := by
      rw [← mul_assoc, ← c1, mul_assoc (cx c), ← c2, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ dW]
    rw [hQ', this, trace_mul_comm, nonsing_inv_mul_cancel_left _ _ dW])
  have e : cyc g ξ * (cyc g ξ)ᵀ = cyc c ξ * (cyc c ξ)ᵀ := by
    ext k l
    have := sym_eq _ _ U W d hU hW g1 g2 c1 c2 hQ' (fun i j => hs.2 _ (hr i) _ (hr j)) k l
    simp only [← cx_transpose, ← complexifyMatrix_pow, ← complexifyMatrix_mul, ← complexifyMatrix_add] at this
    rw [ArchimedeanRootsGram.gram, ArchimedeanRootsGram.gram, eq_of_cx_eq this]
  have := congrArg det e
  rw [det_mul, det_mul, det_transpose, det_transpose] at this
  exact abs_eq_iff_mul_self_eq.2 this
end DedekindConjecture
end
end
section
open scoped Classical
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.SimpleSupercuspidalPlace
section alg
variable {K : Type} [Field K] {n : ℕ}
def SuperdiagonalOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) K := of fun i j => if (j : ℕ) = i + 1 then 1 else 0
def CompanionLastRowMatrix (n : ℕ) (P : K[X]) : Matrix (Fin n) (Fin n) K := of fun i j => if (i : ℕ) + 1 = n then -P.coeff j else 0
theorem cyc_row (A : Matrix (Fin n) (Fin n) K) (ξ : Fin n → K) (i j : Fin n) :
    (cyc A ξ * A) i j = (ξ ᵥ* A ^ ((i : ℕ) + 1)) j := by
  rw [pow_succ, ← vecMul_vecMul]; rfl
theorem pow_n (A : Matrix (Fin n) (Fin n) K) (P : K[X]) (hP : P.Monic) (hd : P.natDegree = n) (h0 : aeval A P = 0) :
    A ^ n = -∑ l : Fin n, P.coeff l • A ^ (l : ℕ) := by
  have h1 : P.coeff n = 1 := hd ▸ hP.coeff_natDegree
  rw [aeval_eq_sum_range' (n := n + 1) (by omega), Finset.sum_range_succ, h1, one_smul, Finset.sum_range] at h0
  exact eq_neg_of_add_eq_zero_right h0
theorem cyc_comp (A : Matrix (Fin n) (Fin n) K) (ξ : Fin n → K) (P : K[X]) (hP : P.Monic) (hd : P.natDegree = n)
    (h0 : aeval A P = 0) : (SuperdiagonalOnesMatrix n + CompanionLastRowMatrix n P) * cyc A ξ = cyc A ξ * A := by
  ext i j
  rw [cyc_row, mul_apply]
  by_cases hi : (i : ℕ) + 1 = n
  · have e1 : ∀ l : Fin n, (SuperdiagonalOnesMatrix n + CompanionLastRowMatrix n P : Matrix (Fin n) (Fin n) K) i l = -P.coeff l := fun l => by
      have := l.2
      simp only [SuperdiagonalOnesMatrix, CompanionLastRowMatrix, Matrix.add_apply, of_apply, hi, if_true]
      rw [if_neg (by omega), zero_add]
    simp only [e1, hi, pow_n A P hP hd h0, vecMul_neg, Pi.neg_apply, cyc, of_apply]
    simp [Matrix.vecMul_sum, Matrix.vecMul_smul, Finset.sum_apply, neg_mul, Finset.sum_neg_distrib]
  · have e1 : ∀ l : Fin n, (SuperdiagonalOnesMatrix n + CompanionLastRowMatrix n P : Matrix (Fin n) (Fin n) K) i l = if l = ⟨(i : ℕ) + 1, by omega⟩ then 1 else 0 := fun l => by
      simp only [SuperdiagonalOnesMatrix, CompanionLastRowMatrix, Matrix.add_apply, of_apply, hi, if_false, add_zero, Fin.ext_iff]
    simp only [e1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, cyc, of_apply]
theorem cyc_add_one (B : Matrix (Fin n) (Fin n) K) (ξ : Fin n → K) :
    cyc (B + 1) ξ = (of fun i j : Fin n => ((i : ℕ).choose j : K)) * cyc B ξ := by
  ext i j
  have e : (B + 1) ^ (i : ℕ) = ∑ m ∈ Finset.range n, ((i : ℕ).choose m : K) • B ^ m := by
    rw [(Commute.one_right B).add_pow]
    have t : ∀ m, B ^ m * 1 ^ ((i : ℕ) - m) * (((i : ℕ).choose m : ℕ) : Matrix (Fin n) (Fin n) K) =
        ((i : ℕ).choose m : K) • B ^ m := fun m => by
      rw [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul K]
    simp only [t]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun m _ hm => ?_
    rw [Finset.mem_range] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
  rw [mul_apply]
  simp only [cyc, of_apply, e, Matrix.vecMul_sum, Matrix.vecMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_range]
theorem det_cyc (A : Matrix (Fin n) (Fin n) K) (ξ : Fin n → K) (h : (cyc A ξ).det ≠ 0) : (cyc (A - 1) ξ).det ≠ 0 := by
  have := cyc_add_one (A - 1) ξ
  rw [sub_add_cancel] at this
  rw [this, det_mul] at h
  exact right_ne_zero_of_mul h
def Pn (l : Fin n → K) : K[X] := ∏ i, (X - C (l i - 1))
theorem monic_Pn (l : Fin n → K) : (Pn l).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
theorem natDegree_Pn (l : Fin n → K) : (Pn l).natDegree = n := by
  rw [Pn, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
theorem aeval_sub_one_Pn_eq_zero (A : Matrix (Fin n) (Fin n) K) (l : Fin n → K) (h : A.charpoly = ∏ i, (X - C (l i))) :
    aeval (A - 1) (Pn l) = 0 := by
  have e : Pn l = (∏ i, (X - C (l i))).comp (X + 1) := by
    rw [Pn, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [sub_comp, X_comp, C_comp, map_sub, map_one]; ring
  rw [e, aeval_comp, ← h]
  simpa using aeval_self_charpoly A
theorem comp_form (A : Matrix (Fin n) (Fin n) K) (ξ : Fin n → K) (l : Fin n → K) (h : A.charpoly = ∏ i, (X - C (l i))) :
    (SuperdiagonalOnesMatrix n + CompanionLastRowMatrix n (Pn l)) * cyc (A - 1) ξ = cyc (A - 1) ξ * (A - 1) :=
  cyc_comp _ ξ _ (monic_Pn l) (natDegree_Pn l) (aeval_sub_one_Pn_eq_zero A l h)
end alg
section bd
variable {k : Type} [NormedField k] [IsUltrametricDist k]
theorem coeff_le {ι : Type} (s : Finset ι) (a : ι → k) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (ha : ∀ i, ‖a i‖ ≤ ε) :
    ∀ j, ‖(∏ i ∈ s, (X - C (a i))).coeff j‖ ≤ ε ^ (s.card - j) := by
  induction s using Finset.induction_on with
  | empty => intro j; rcases j with _ | j <;> simp [coeff_one]
  | insert b s hb ih =>
    intro j
    rw [Finset.prod_insert hb, mul_comm, Finset.card_insert_of_notMem hb]
    set p := ∏ i ∈ s, (X - C (a i))
    have hp : ∀ m, ‖p.coeff (m + 1) * a b‖ ≤ ε ^ (s.card - m) := fun m => by
      rw [norm_mul]
      refine (mul_le_mul (ih (m + 1)) (ha b) (norm_nonneg _) (by positivity)).trans ?_
      by_cases c : m + 1 ≤ s.card
      · rw [← pow_succ, show s.card - (m + 1) + 1 = s.card - m by omega]
      · rw [show s.card - (m + 1) = 0 by omega, show s.card - m = 0 by omega]; simpa using h1
    rcases j with _ | m
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg, norm_neg, norm_mul]
      refine (mul_le_mul (ih 0) (ha b) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [← pow_succ]; simp
    · rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((ih m).trans_eq (by congr 1; omega)) ?_)
      rw [norm_neg]; exact (hp m).trans_eq (by congr 1; omega)
end bd
end DedekindConjecture.SimpleSupercuspidalPlace
end
end
