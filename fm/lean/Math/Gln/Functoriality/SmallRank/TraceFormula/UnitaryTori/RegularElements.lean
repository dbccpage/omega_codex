import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.ArchimedeanCharacter
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.CoefficientContinuity
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
section
open scoped TensorProduct
open Matrix Polynomial NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.RegularElementLinearAlgebra
theorem le_minpoly {K : Type} [Field K] {N : ℕ} (M : Matrix (Fin N) (Fin N) K) (hs : M.charpoly.Separable) :
    N ≤ (minpoly K M).natDegree := by
  classical
  let L := AlgebraicClosure K
  set q := minpoly K M
  have hint : IsIntegral K M := Algebra.IsIntegral.isIntegral M
  have hq0 : q ≠ 0 := minpoly.ne_zero hint
  let φ : Matrix (Fin N) (Fin N) K →ₐ[K] Matrix (Fin N) (Fin N) L := AlgHom.mapMatrix (Algebra.ofId K L)
  let ψ : Matrix (Fin N) (Fin N) L →ₐ[K] Module.End L (Fin N → L) := (Matrix.toLinAlgEquiv' (R := L) (n := Fin N)).toAlgHom.restrictScalars K
  set f := ψ (φ M) with hf
  have h0 : aeval f (q.map (algebraMap K L)) = 0 := by
    rw [aeval_map_algebraMap, hf, aeval_algHom_apply, aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]
  have hc : f.charpoly = M.charpoly.map (algebraMap K L) := by
    rw [← Matrix.charpoly_map]
    exact Matrix.charpoly_toLin' _
  have hr : ∀ z ∈ (M.charpoly.map (algebraMap K L)).roots, z ∈ (q.map (algebraMap K L)).roots := fun z hz => by
    have hz' := isRoot_of_mem_roots hz
    rw [← hc] at hz'
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly f z).2 hz' |>.exists_hasEigenvector
    have := Module.End.aeval_apply_of_hasEigenvector (p := q.map (algebraMap K L)) hv
    rw [h0] at this
    have e : (q.map (algebraMap K L)).eval z = 0 := by
      have := this.symm
      simpa [hv.2] using this
    exact (mem_roots (map_ne_zero hq0)).2 e
  have hn : (M.charpoly.map (algebraMap K L)).roots.Nodup := nodup_roots (hs.map)
  have c1 : (M.charpoly.map (algebraMap K L)).roots.card = N := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin]
  calc N = (M.charpoly.map (algebraMap K L)).roots.toFinset.card := by
        rw [Multiset.toFinset_card_of_nodup hn, c1]
    _ ≤ (q.map (algebraMap K L)).roots.toFinset.card := Finset.card_le_card fun z hz =>
        Multiset.mem_toFinset.2 (hr z (Multiset.mem_toFinset.1 hz))
    _ ≤ (q.map (algebraMap K L)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (q.map (algebraMap K L)).natDegree := card_roots' _
    _ = q.natDegree := natDegree_map _
theorem minpoly_separable_of_charpoly_separable {E K B : Type} [Field E] [Field K] [Algebra E K] [Ring B] [Algebra E B] [FiniteDimensional E B] {N : ℕ}
    (f : K ⊗[E] B →ₐ[K] Matrix (Fin N) (Fin N) K) (hf : Function.Injective f) (b : B)
    (hs : (f (1 ⊗ₜ b)).charpoly.Separable) : (minpoly E b).Separable ∧ (minpoly E b).natDegree = N := by
  set M := f (1 ⊗ₜ b)
  have hM : M = ((f.restrictScalars E).comp Algebra.TensorProduct.includeRight) b := rfl
  have hp : IsIntegral E b := Algebra.IsIntegral.isIntegral b
  have hq : minpoly K M ∣ (minpoly E b).map (algebraMap E K) := minpoly.dvd _ _ (by
    rw [aeval_map_algebraMap, hM, aeval_algHom_apply, minpoly.aeval, map_zero])
  have hint : IsIntegral K M := Algebra.IsIntegral.isIntegral M
  have hmon := minpoly.monic hint
  have h1 : N ≤ (minpoly E b).natDegree := (le_minpoly M hs).trans (by
    have := natDegree_le_of_dvd hq (map_ne_zero (minpoly.ne_zero hp))
    rwa [natDegree_map] at this)
  have h2 : (minpoly E b).natDegree ≤ N := by
    set d := (minpoly E b).natDegree with hd'
    have hind : LinearIndependent K (fun i : Fin d => M ^ (i : ℕ)) := by
      have := (UnitaryBaseChange.AdelicMatching.indep_tmul (K := K) b hd'.symm).map' f.toLinearMap (LinearMap.ker_eq_bot.2 hf)
      have e : (fun i : Fin d => M ^ (i : ℕ)) = ⇑f.toLinearMap ∘ fun i : Fin d => (1 : K) ⊗ₜ[E] (b ^ (i : ℕ)) := by
        funext i
        simp [M, ← map_pow, Algebra.TensorProduct.tmul_pow]
      rw [e]; exact this
    have hd : d ≤ (minpoly K M).natDegree := by
      by_contra H
      push Not at H
      have e := aeval_eq_sum_range' H M
      rw [minpoly.aeval, Finset.sum_range (fun i => (minpoly K M).coeff i • M ^ i)] at e
      have := Fintype.linearIndependent_iff.1 hind (fun i => (minpoly K M).coeff i) e.symm ⟨_, H⟩
      rw [hmon.coeff_natDegree] at this
      exact one_ne_zero this
    refine hd.trans ((natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly M) (charpoly_monic M).ne_zero).trans ?_)
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hN := le_antisymm h2 h1
  refine ⟨?_, hN⟩
  rw [UnitaryBaseChange.UnitaryGeometricSide.charpoly_tmul_eq_minpoly_map f hf b hN] at hs
  exact (separable_map _).1 hs
variable {N : ℕ}
theorem diag_of_comm {l : Fin N → ℂ} (hl : Function.Injective l) {A : Matrix (Fin N) (Fin N) ℂ}
    (h : A * diagonal l = diagonal l * A) : ∃ z, A = diagonal z := by
  refine ⟨fun j => A j j, Matrix.ext fun j k => ?_⟩
  by_cases e : j = k
  · subst e; simp
  · have := congrFun (congrFun h j) k
    rw [mul_diagonal, diagonal_mul] at this
    have c : A j k * (l k - l j) = 0 := by linear_combination this
    rw [diagonal_apply_ne _ e]
    exact (mul_eq_zero.1 c).resolve_right fun z => e (hl (sub_eq_zero.1 z).symm)
theorem bdd (M X : Matrix (Fin N) (Fin N) ℂ) (hX : IsUnit X.det) (hM : Mᴴ * X * M = X) (hs : M.charpoly.Separable)
    (h1 : ∀ z, M.charpoly.IsRoot z → ‖z‖ = 1) : ∃ c : ℝ, (∀ R, R * M = M * R → Rᴴ * X * R = X → ∀ a b, ‖R a b‖ ≤ c) ∧
      ∀ R R', R * M = M * R → R' * M = M * R' → R * R' = R' * R := by
  obtain ⟨P, l, hP, hl, hr, hMP⟩ := UnitaryBaseChange.UnitaryGeometricSide.eig M hs
  have n1 : ∀ j, ‖l j‖ = 1 := fun j => h1 _ (hr j)
  have PP : P⁻¹ * P = 1 := nonsing_inv_mul _ hP
  have PP' : P * P⁻¹ = 1 := mul_nonsing_inv _ hP
  have dg : ∀ R, R * M = M * R → ∃ z, P⁻¹ * R * P = diagonal z := fun R h => diag_of_comm hl (by
    calc P⁻¹ * R * P * diagonal l = P⁻¹ * R * (M * P) := by rw [hMP, Matrix.mul_assoc _ P]
      _ = P⁻¹ * (M * R) * P := by simp only [← h, Matrix.mul_assoc]
      _ = P⁻¹ * (M * P) * (P⁻¹ * R * P) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P, PP', Matrix.one_mul]
      _ = diagonal l * (P⁻¹ * R * P) := by rw [hMP, ← Matrix.mul_assoc P⁻¹ P, PP, Matrix.one_mul])
  have rz : ∀ {R z}, P⁻¹ * R * P = diagonal z → R = P * diagonal z * P⁻¹ := fun {R z} e => by
    rw [← e]; simp only [Matrix.mul_assoc]; rw [PP', Matrix.mul_one, ← Matrix.mul_assoc, PP', Matrix.one_mul]
  set Y := Pᴴ * X * P with hY
  have hYd : IsUnit Y.det := by
    rw [hY, det_mul, det_mul, det_conjTranspose]
    exact (hP.star.mul hX).mul hP
  have inv : ∀ {R z}, R * P = P * diagonal z → Rᴴ * X * R = X → (diagonal z)ᴴ * Y * diagonal z = Y := fun {R z} e h => by
    calc (diagonal z)ᴴ * Y * diagonal z = (P * diagonal z)ᴴ * X * (P * diagonal z) := by
          simp only [hY, conjTranspose_mul, Matrix.mul_assoc]
      _ = Pᴴ * (Rᴴ * X * R) * P := by rw [← e]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Y := by rw [h]
  have dE : ∀ (z : Fin N → ℂ) j k, ((diagonal z)ᴴ * Y * diagonal z) j k = star (z j) * Y j k * z k := fun z j k => by
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]; rfl
  have Y0 : ∀ j k, j ≠ k → Y j k = 0 := fun j k e => UnitaryBaseChange.UnitaryGeometricSide.offDiagonal_eq_zero_of_unit_conj hl n1 (by
    have := congrFun (congrFun (inv hMP hM) j) k
    rw [dE] at this
    exact this.symm) e
  have Yd : Y = diagonal fun k => Y k k := Matrix.ext fun j k => by
    by_cases e : j = k
    · subst e; simp
    · rw [Y0 j k e, diagonal_apply_ne _ e]
  have y0 : ∀ k, Y k k ≠ 0 := fun k => by
    have := hYd.ne_zero
    rw [Yd, det_diagonal] at this
    exact (Finset.prod_ne_zero_iff.1 this) k (Finset.mem_univ k)
  refine ⟨∑ a, ∑ b, ∑ k, ‖P a k‖ * ‖P⁻¹ k b‖, fun R h h' a b => ?_, fun R R' h h' => ?_⟩
  · obtain ⟨z, hz⟩ := dg R h
    have e := rz hz
    have RP : R * P = P * diagonal z := by rw [e, Matrix.mul_assoc, PP, Matrix.mul_one]
    have nz : ∀ k, ‖z k‖ = 1 := fun k => by
      have := congrFun (congrFun (inv RP h') k) k
      rw [dE] at this
      have c1 : star (z k) * z k = 1 := mul_right_cancel₀ (y0 k) (by linear_combination this)
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at c1
      have c2 : ‖z k‖ ^ 2 = 1 := by exact_mod_cast c1
      nlinarith [norm_nonneg (z k), sq_nonneg (‖z k‖ - 1)]
    have t1 : ‖R a b‖ ≤ ∑ k, ‖P a k‖ * ‖P⁻¹ k b‖ := by
      rw [e, Matrix.mul_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [mul_diagonal, norm_mul, norm_mul, nz, mul_one]
    refine t1.trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, ∑ k, ‖P a k‖ * ‖P⁻¹ k b‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => ∑ k, ‖P a k‖ * ‖P⁻¹ k b‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ b)
  · obtain ⟨z, hz⟩ := dg R h
    obtain ⟨z', hz'⟩ := dg R' h'
    rw [rz hz, rz hz']
    have e1 : ∀ u v : Fin N → ℂ, P * diagonal u * P⁻¹ * (P * diagonal v * P⁻¹) = P * (diagonal u * diagonal v) * P⁻¹ := fun u v => by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P⁻¹ P, PP, Matrix.one_mul]
    rw [e1, e1, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
end UnitaryBaseChange.RegularElementLinearAlgebra
end
end
section
open scoped TensorProduct
open Matrix Polynomial NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.RegularElementLinearAlgebra
open UnitaryBaseChange.Ct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : UnitaryBaseChange.Arc (E := E) 𝔅 N)
theorem S_sq (i : A.I) : A.S i * A.S i = 1 := UnitaryBaseChange.UnitaryGeometricSide.sgM_mul_self (A.sg i)
theorem form (i : A.I) {t x₀ : 𝔅ˣ} (h : star t * x₀ * t = x₀) :
    (A.ψ i t.val)ᴴ * (A.S i * A.ψ i x₀.val) * A.ψ i t.val = A.S i * A.ψ i x₀.val := by
  have e := congrArg (fun u : 𝔅ˣ => A.S i * A.ψ i u.val) h
  simp only [Units.val_mul, map_mul, Units.coe_star, A.adj] at e
  have SS := S_sq A i
  have : A.S i * (diagonal (fun a => ((A.sg i a : ℤ) : ℂ)) * (A.ψ i t.val)ᴴ * diagonal fun a => ((A.sg i a : ℤ) : ℂ)) =
      (A.ψ i t.val)ᴴ * A.S i := by
    show A.S i * (A.S i * _ * A.S i) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, SS, Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, this] at e
  simpa only [Matrix.mul_assoc] using e
theorem arch_bdd (hN : 0 < N) {γ x₀ : 𝔅ˣ} (hr : IsRegularSemisimpleUnit (E := E) N γ) (he : A.EllI γ) (hx : star γ * x₀ * γ = x₀) :
    ∃ c : ℝ, (∀ t : 𝔅ˣ, Commute t γ → star t * x₀ * t = x₀ → ∀ i a a', ‖A.ψ i t.val a a'‖ ≤ c) ∧
      ∀ t t' : 𝔅ˣ, Commute t γ → Commute t' γ → t * t' = t' * t := by
  have key : ∀ i, ∃ c : ℝ, (∀ t : 𝔅ˣ, Commute t γ → star t * x₀ * t = x₀ → ∀ a a', ‖A.ψ i t.val a a'‖ ≤ c) ∧
      ∀ t t' : 𝔅ˣ, Commute t γ → Commute t' γ → A.ψ i t.val * A.ψ i t'.val = A.ψ i t'.val * A.ψ i t.val := fun i => by
    have cm : ∀ t : 𝔅ˣ, Commute t γ → A.ψ i t.val * A.ψ i γ.val = A.ψ i γ.val * A.ψ i t.val := fun t h => by
      rw [← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul, h.eq]
    have hX : IsUnit (A.S i * A.ψ i x₀.val).det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact (IsUnit.of_mul_eq_one _ (S_sq A i)).mul (x₀.isUnit.map (A.ψ i))
    obtain ⟨c, h1, h2⟩ := bdd (A.ψ i γ.val) _ hX (form A i hx)
      (by rw [UnitaryBaseChange.UnitaryGeometricSide.charpoly_psi A hN i _ hr.2]; exact hr.1.map) (he i)
    exact ⟨c, fun t h h' => h1 _ (cm t h) (form A i h'), fun t t' h h' => h2 _ _ (cm t h) (cm t' h')⟩
  choose c h1 h2 using key
  obtain ⟨C, hC⟩ := Finite.exists_le c
  have := A.simple
  have : Nontrivial (Matrix (Fin N) (Fin N) ℂ) := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    infer_instance
  obtain ⟨i₀⟩ : Nonempty A.I := by
    obtain ⟨i, -⟩ := A.bij.2 (Classical.arbitrary (InfinitePlace E))
    exact ⟨i⟩
  exact ⟨C, fun t h h' i a a' => (h1 i t h h' a a').trans (hC i), fun t t' h h' => Units.ext
    ((A.ψ i₀).injective (by simpa only [map_mul, Units.val_mul] using h2 i₀ t t' h h'))⟩
theorem nrm_stab (b : 𝔅ˣ) : star (twistedNorm₂ b) * b * twistedNorm₂ b = b := by
  simp only [twistedNorm₂, star_mul, star_inv, star_star]
  group
theorem nrm_comm {b t : 𝔅ˣ} (h : star t * b * t = b) : Commute t (twistedNorm₂ b) := by
  have : (star (star t * b * t))⁻¹ * (star t * b * t) = t⁻¹ * ((star b)⁻¹ * b) * t := by
    simp only [star_mul, star_star]; group
  rw [h] at this
  show t * twistedNorm₂ b = twistedNorm₂ b * t
  have e : twistedNorm₂ b = t⁻¹ * twistedNorm₂ b * t := this
  calc t * twistedNorm₂ b = t * (t⁻¹ * twistedNorm₂ b * t) := by rw [← e]
    _ = twistedNorm₂ b * t := by group
variable [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E 𝔅)] [SimpleTraceFormula.LG (FiniteAdelicUnitaryGroup₃ E 𝔅)]
theorem dsc_of_regular_unit (S : SoftAt A) (hN : 0 < N) {b : 𝔅ˣ} (hr : IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ b)) (he : A.EllI (twistedNorm₂ b)) :
    MeetsCompactsFinitely ((twC b).map (rat (E := E))) := fun Q hQ => by
  obtain ⟨c, hc, -⟩ := arch_bdd A hN hr he (nrm_stab b)
  refine (((S.2.2.2.2.2.2.2.2.2 _ c (hQ.image Units.continuous_val)).preimage Units.val_injective.injOn).image
    rat).subset fun t ⟨h1, h2⟩ => ?_
  obtain ⟨y, hy, rfl⟩ := h2
  exact ⟨y, ⟨⟨_, h1, rfl⟩, fun i a a' => hc y (nrm_comm hy) hy i a a'⟩, rfl⟩
theorem comm_H (hN : 0 < N) {b : 𝔅ˣ} (hr : IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ b)) (he : A.EllI (twistedNorm₂ b)) :
    ∀ x ∈ (twC b).map (rat (E := E)), ∀ y ∈ (twC b).map (rat (E := E)), x * y = y * x := by
  obtain ⟨c, -, hc⟩ := arch_bdd A hN hr he (nrm_stab b)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [← map_mul, ← map_mul, hc x y (nrm_comm hx) (nrm_comm hy)]
theorem dsc_of_regular_unitary (S : SoftAt A) (hN : 0 < N) {b : UnitarySubgroupOfUnits 𝔅} (hr : IsRegularSemisimpleUnit (E := E) N b.1) (he : A.EllI b.1) :
    MeetsCompactsFinitely ((Subgroup.centralizer {b}).map (rationalUnitaryInclusion (E := E))) := fun Q hQ => by
  have hb : star b.1 * 1 * b.1 = 1 := by rw [mul_one]; exact b.2
  obtain ⟨c, hc, -⟩ := arch_bdd A hN hr he hb
  have cv : Continuous fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => g.1.val := Units.continuous_val.comp continuous_subtype_val
  refine (((S.2.2.2.2.2.2.2.2.2 _ c (hQ.image cv)).preimage
    (f := fun t : UnitarySubgroupOfUnits 𝔅 => t.1.val) fun x _ y _ e => Subtype.ext (Units.ext e)).image rationalUnitaryInclusion).subset fun t ⟨h1, h2⟩ => ?_
  obtain ⟨y, hy, rfl⟩ := h2
  have hy' : Commute y.1 b.1 := congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 hy)
  exact ⟨y, ⟨⟨_, h1, rfl⟩, fun i a a' => hc y.1 hy' (by rw [mul_one]; exact y.2) i a a'⟩, rfl⟩
theorem comm_G (hN : 0 < N) {b : UnitarySubgroupOfUnits 𝔅} (hr : IsRegularSemisimpleUnit (E := E) N b.1) (he : A.EllI b.1) :
    ∀ x ∈ (Subgroup.centralizer {b}).map (rationalUnitaryInclusion (E := E)), ∀ y ∈ (Subgroup.centralizer {b}).map (rationalUnitaryInclusion (E := E)), x * y = y * x := by
  have hb : star b.1 * 1 * b.1 = 1 := by rw [mul_one]; exact b.2
  obtain ⟨c, -, hc⟩ := arch_bdd A hN hr he hb
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hx' : Commute x.1 b.1 := congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 hx)
  have hy' : Commute y.1 b.1 := congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 hy)
  rw [← map_mul, ← map_mul, show x * y = y * x from Subtype.ext (hc x.1 y.1 hx' hy')]
end UnitaryBaseChange.RegularElementLinearAlgebra
end
end
