import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.EllipticCentraliserCocompact
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.TraceFormula.LocalBaseChangeMatching.TwistedConjugationNorms
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.ArtinMap
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.HermitianSigns
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
section fac
variable {F : Type} [Field F] {N : ℕ}
theorem fr (π : Matrix (Fin N) (Fin N) F) (hπ : π * π = π) (y : Fin N → F)
    (hy : y ∈ LinearMap.range (Matrix.toLin' π)) : π *ᵥ y = y := by
  obtain ⟨z, rfl⟩ := hy
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hπ]
theorem idem_fac (π : Matrix (Fin N) (Fin N) F) (hπ : π * π = π) :
    ∃ (a : ℕ) (B : Matrix (Fin N) (Fin a) F) (L : Matrix (Fin a) (Fin N) F), B * L = π ∧ L * B = 1 := by
  let f := Matrix.toLin' π
  let b := Module.finBasis F (LinearMap.range f)
  let B : Matrix (Fin N) (Fin _) F := Matrix.of fun i k => (b k : Fin N → F) i
  let g := b.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  have hB : ∀ x, B *ᵥ x = ((∑ k, x k • b k : LinearMap.range f) : Fin N → F) := fun x => by
    ext i; simp [B, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨_, B, LinearMap.toMatrix' g, ?_, ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_apply, hB]
    have : ∑ k, g v k • b k = f.rangeRestrict v := by
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_apply]
      exact b.sum_repr _
    rw [this]; rfl
  · refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_one, Matrix.toLin'_apply, hB]
    have : f.rangeRestrict ((∑ k, x k • b k : LinearMap.range f) : Fin N → F) = ∑ k, x k • b k :=
      Subtype.ext (fr π hπ _ (∑ k, x k • b k).2)
    simp only [g, LinearMap.comp_apply, this, LinearEquiv.coe_coe, LinearMap.id_apply]
    rw [← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
theorem trace_fac {a : ℕ} (B : Matrix (Fin N) (Fin a) F) (L : Matrix (Fin a) (Fin N) F) (h : L * B = 1) :
    (B * L).trace = a := by
  rw [Matrix.trace_mul_comm, h, Matrix.trace_one, Fintype.card_fin]
theorem ker_of {a : ℕ} (Aγ π R : Matrix (Fin N) (Fin N) F) (h1 : Aγ * π = 0) (h2 : 1 - π = R * Aγ)
    (B : Matrix (Fin N) (Fin a) F) (L : Matrix (Fin a) (Fin N) F) (hBL : B * L = π) (hLB : L * B = 1) :
    Aγ * B = 0 ∧ ∀ X : Matrix (Fin N) (Fin a) F, Aγ * X = 0 → ∃ c : Matrix (Fin a) (Fin a) F, X = B * c := by
  refine ⟨?_, fun X hX => ⟨L * X, ?_⟩⟩
  · have : B = π * B := by rw [← hBL, Matrix.mul_assoc, hLB, Matrix.mul_one]
    rw [this, ← Matrix.mul_assoc, h1, Matrix.zero_mul]
  · have e : X = π * X + (1 - π) * X := by rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [h2, Matrix.mul_assoc, hX, Matrix.mul_zero, add_zero, ← hBL, Matrix.mul_assoc] at e
    exact e
end fac
section gram
variable {N a : ℕ}
theorem gram_sub (C : Matrix (Fin N) (Fin a) ℂ) (T : Finset (Fin N)) (hT : ∀ r ∉ T, ∀ k, C r k = 0) (f : Fin a ≃ T)
    (l : Fin N → ℂ) : Cᴴ * diagonal l * C =
      (C.submatrix (fun k => (f k).1) id)ᴴ * diagonal (fun k => l (f k)) * C.submatrix (fun k => (f k).1) id := by
  ext i j
  simp only [mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, conjTranspose_apply, submatrix_apply, id]
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun r _ hr => by simp [hT r hr]), ← Finset.sum_coe_sort T]
  exact (Equiv.sum_comp f (fun r : T => star (C r i) * l r * C r j)).symm
theorem gram_sign (C : Matrix (Fin N) (Fin a) ℂ) (L : Matrix (Fin a) (Fin N) ℂ) (hLC : L * C = 1) (T : Finset (Fin N))
    (hT : ∀ r ∉ T, ∀ k, C r k = 0) (hc : T.card = a) (l : Fin N → ℝ) :
    ∃ c : ℝ, 0 < c ∧ (Cᴴ * diagonal (fun r => (l r : ℂ)) * C).det = ((c * ∏ r ∈ T, l r : ℝ) : ℂ) := by
  let f : Fin a ≃ T := (T.equivFinOfCardEq hc).symm
  let C' := C.submatrix (fun k => (f k).1) id
  have hL : L.submatrix id (fun k => (f k).1) * C' = 1 := by
    rw [← hLC]; ext i j
    simp only [mul_apply, submatrix_apply, id, C']
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun r _ hr => by simp [hT r hr]), ← Finset.sum_coe_sort T]
    exact Equiv.sum_comp f (fun r : T => L i r * C r j)
  have d0 : C'.det ≠ 0 := fun z => by
    have := congrArg det hL
    rw [det_mul, z, mul_zero, det_one] at this
    exact zero_ne_one this
  refine ⟨Complex.normSq C'.det, Complex.normSq_pos.2 d0, ?_⟩
  rw [gram_sub C T hT f, det_mul, det_mul, det_conjTranspose, det_diagonal, mul_right_comm, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  rw [← Finset.prod_coe_sort T]
  exact Equiv.prod_comp f (fun r : T => ((l r : ℝ) : ℂ))
end gram
theorem prod_sign {ι : Type} (T : Finset ι) (l : ι → ℝ) (hl : ∀ r ∈ T, l r ≠ 0) :
    0 < (∏ r ∈ T, l r) * (-1) ^ (T.filter fun r => l r < 0).card := by
  have e : ((-1 : ℝ)) ^ (T.filter fun r => l r < 0).card = ∏ r ∈ T, if l r < 0 then -1 else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [e, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun r hr => ?_
  split_ifs with h
  · linarith
  · rw [mul_one]; exact lt_of_le_of_ne (not_lt.1 h) (hl r hr).symm
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
open scoped NumberField Matrix Classical ComplexConjugate
open NumberField Polynomial Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.TwistedConjugacyHermitianForms
variable {N : ℕ}
theorem exists_conj_of_charpoly_eq₂ {F : Type} [Field F] (hN : 0 < N) (a b : GL (Fin N) F) (e : a.val.charpoly = b.val.charpoly)
    (s : a.val.charpoly.Separable) : ∃ y : GL (Fin N) F, b = y * a * y⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.1 (SimpleTraceFormula.EllipticCentraliserCocompact.isConj' hN s e.symm)
  exact ⟨c, hc.symm⟩
theorem mp_eq {F : Type} [Field F] (a : Matrix (Fin N) (Fin N) F) (s : a.charpoly.Separable) : minpoly F a = a.charpoly :=
  (SimpleTraceFormula.Desc.charpoly_eq_minpoly_of_separable a s).symm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem cp_gA_val (w : Pl E) (γ : GL (Fin N) E) : (cp w (gA γ)).val = γ.val.map (algebraMap E (Fv E w)) := by
  rfl
theorem charpoly_cp (w : Pl E) (g : SimpleTraceFormula.GF E N) {P : E[X]} (h : g.val.charpoly = P.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) :
    (cp w g).val.charpoly = P.map (algebraMap E (Fv E w)) := by
  have : (cp w g).val = g.val.map (AutomorphicRepresentationsGL.ev w) := rfl
  rw [this, Matrix.charpoly_map, h, Polynomial.map_map]; rfl
theorem exists_adelic_conj_of_charpoly_eq (hS : SimpleTraceFormula.AdelicGroupProperties) (hN : 0 < N) (γ : GL (Fin N) E) (s : γ.val.charpoly.Separable) (γ' : SimpleTraceFormula.GF E N)
    (h : γ'.val.charpoly = γ.val.charpoly.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) : ∃ y : SimpleTraceFormula.GF E N, γ' = y * gA γ * y⁻¹ := by
  have S := hS E N
  have c1 : ∀ w, (cp w (gA γ)).val.charpoly = γ.val.charpoly.map (algebraMap E (Fv E w)) := fun w => by
    rw [cp_gA_val, Matrix.charpoly_map]
  have : ∀ w : Pl E, ∃ y, cp w γ' = y * cp w (gA γ) * y⁻¹ ∧ (cp w γ' ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) → cp w (gA γ) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) →
      SimpleTraceFormula.AdelicGroupAwayFromS.Good (γ.val.charpoly.map (algebraMap E (Fv E w))) → y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) := fun w => by
    have e := (charpoly_cp w γ' h).trans (c1 w).symm
    by_cases c : cp w γ' ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ∧ cp w (gA γ) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ∧
      SimpleTraceFormula.AdelicGroupAwayFromS.Good (γ.val.charpoly.map (algebraMap E (Fv E w)))
    · obtain ⟨k, hk, e⟩ := SimpleTraceFormula.AdelicGroupAwayFromS.int_conj hN c.2.1 c.1 e (c1 w ▸ c.2.2)
      exact ⟨k, by rw [e]; group, fun _ _ _ => hk⟩
    · obtain ⟨y, hy⟩ := exists_conj_of_charpoly_eq₂ hN _ _ e.symm (c1 w ▸ s.map)
      exact ⟨y, hy, fun a b d => (c ⟨a, b, d⟩).elim⟩
  choose y h1 h2 using this
  obtain ⟨g, hg⟩ := S.glue y (by
    filter_upwards [S.ae γ', S.ae (gA γ), SimpleTraceFormula.AdelicGroupAwayFromS.good_ae s] with w a b c using h2 w a b c)
  exact ⟨g, S.ext _ _ fun w => by rw [map_mul, map_mul, map_inv, hg, h1]⟩
theorem h90 (u : Matrix (Fin N) (Fin N) E) : ∃ t : E, IsUnit (t • (1 : Matrix (Fin N) (Fin N) E) + star t • u) := by
  obtain ⟨δ, d0, d⟩ := UnitaryTraceComparison.CMClassFieldTheory.ex_delta (K := E)
  have ne : ∀ k : ℕ, (k : E) - δ ≠ 0 := fun k h => by
    have e : δ = k := by linear_combination -h
    rw [e, star_natCast] at d
    exact mul_ne_zero two_ne_zero d0 (by rw [e]; linear_combination d)
  have inj : Function.Injective fun k : ℕ => -((k : E) + δ) / (k - δ) := fun a b h => by
    simp only [div_eq_div_iff (ne _) (ne _)] at h
    have : (2 * δ) * ((a : E) - b) = 0 := by linear_combination h
    exact Nat.cast_injective (R := E) (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero d0)))
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finset u.charpoly.roots.toFinset
  rw [Multiset.mem_toFinset, mem_roots u.charpoly_monic.ne_zero, IsRoot, eval_charpoly] at hk
  refine ⟨k + δ, ?_⟩
  have : ((k : E) + δ) • (1 : Matrix (Fin N) (Fin N) E) + star ((k : E) + δ) • u =
      (-((k : E) - δ)) • (Matrix.scalar (Fin N) (-((k : E) + δ) / (k - δ)) - u) := by
    have := ne k
    rw [star_add, star_natCast, d, smul_sub, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_smul, neg_smul _ u,
      sub_neg_eq_add, ← sub_eq_add_neg]
    congr 2; field_simp
  rw [this, isUnit_iff_isUnit_det, det_smul]
  exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (ne k))) hk).isUnit
theorem recip (γ : GL (Fin N) E) (h : IsUnitCircleSeparable N γ.val.charpoly) : γ.val.charpoly = ((star γ)⁻¹).val.charpoly := by
  let φ : E →+* ℂ := Classical.arbitrary _
  refine Polynomial.map_injective φ φ.injective ?_
  have m := fun x : Matrix (Fin N) (Fin N) E => (x.charpoly_monic.map φ)
  refine (eq_of_monic_of_dvd_of_natDegree_le (m _) (m _) ?_ (by simp [natDegree_map])).symm
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots (m _).ne_zero
    ((Multiset.le_iff_subset (nodup_roots h.2.2.1.map)).2 fun z hz => ?_)
  rw [mem_roots (m _).ne_zero] at hz ⊢
  have n1 : z * conj z = 1 := by rw [Complex.mul_conj', h.2.2.2 φ z hz]; simp
  rw [← Matrix.charpoly_map, IsRoot, eval_charpoly] at hz ⊢
  have i : ((star γ)⁻¹).val.map φ * (γ.val.map φ)ᴴ = 1 := by
    have : (γ.val.map φ)ᴴ = (star γ).val.map φ := by
      ext i j; exact (UnitaryTraceComparison.CMClassFieldTheory.emb_star φ _).symm
    rw [this, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have e : Matrix.scalar (Fin N) z - ((star γ)⁻¹).val.map φ =
      (-z) • (((star γ)⁻¹).val.map φ * (Matrix.scalar (Fin N) z - γ.val.map φ)ᴴ) := by
    simp only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      Matrix.mul_sub, i, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, neg_mul, neg_smul]
    rw [show z * star z = 1 from n1, one_smul]; abel
  rw [e, det_smul, det_mul, det_conjTranspose, hz]; simp
theorem exG (hN : 0 < N) {P : E[X]} (h : IsUnitCircleSeparable N P) : ∃ γ : GL (Fin N) E, γ.val.charpoly = P := by
  obtain ⟨m, rfl, s, r⟩ := h
  let B := AdjoinRoot.powerBasis m.ne_zero
  have c : (Algebra.leftMulMatrix B.basis B.gen).charpoly = P := by
    rw [charpoly_leftMulMatrix]; exact AdjoinRoot.minpoly_powerBasis_gen_of_monic m
  have d : (Algebra.leftMulMatrix B.basis B.gen).det ≠ 0 := fun d => by
    have := r (Classical.arbitrary _) 0 (by
      rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_map, ← c]
      rw [det_eq_sign_charpoly_coeff] at d
      rw [(mul_eq_zero.1 d).resolve_left (by simp), map_zero])
    simp at this
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ d, c⟩
theorem exH (hN : 0 < N) (γ : GL (Fin N) E) (h : IsUnitCircleSeparable N γ.val.charpoly) :
    ∃ z : GL (Fin N) E, star z = z ∧ star γ * z * γ = z := by
  obtain ⟨z, hz⟩ := exists_conj_of_charpoly_eq₂ hN _ _ (recip γ h) h.2.2.1
  have f : star γ * z * γ = z := by
    have : z * γ = (star γ)⁻¹ * z := by rw [hz]; group
    rw [mul_assoc, this]; group
  have f' : star γ * star z * γ = star z := by
    have := congrArg star f
    rwa [star_mul, star_mul, star_star, ← mul_assoc] at this
  obtain ⟨t, ht⟩ := h90 (z⁻¹ * star z).val
  have v : (z * ht.unit).val = t • z.val + star t • star z.val := by
    simp [Matrix.mul_add]
  refine ⟨z * ht.unit, Units.ext ?_, Units.ext ?_⟩
  · rw [Units.coe_star, v, star_add, star_smul, star_smul, star_star, star_star, add_comm]
  · have a := congrArg Units.val f
    have a' := congrArg Units.val f'
    simp only [Units.val_mul, Units.coe_star] at a a'
    rw [Units.val_mul, Units.val_mul, v, Units.coe_star, mul_add, add_mul]
    simp only [mul_smul_comm, smul_mul_assoc, a, a']
theorem exRat (hN : 0 < N) {P : E[X]} (h : IsUnitCircleSeparable N P) : ∃ γ z : GL (Fin N) E, γ.val.charpoly = P ∧ z.valᴴ = z.val ∧
    γ.valᴴ * z.val * γ.val = z.val := by
  obtain ⟨γ, rfl⟩ := exG hN h
  obtain ⟨z, a, b⟩ := exH hN γ h
  exact ⟨γ, z, rfl, congrArg Units.val a, congrArg Units.val b⟩
end UnitaryTraceFormula.TwistedConjugacyHermitianForms
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Matrix WithZero
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open SimpleTraceFormula (cp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N a : ℕ}
theorem aeval_mapM {K : Type} [Field K] (f : E →+* K) (M : Matrix (Fin N) (Fin N) E) (p : E[X]) :
    aeval (M.map f) (p.map f) = (aeval M p).map f := by
  rw [aeval_def, eval₂_map, aeval_def]
  rw [show (eval₂ (algebraMap E _) M p).map f = f.mapMatrix (eval₂ (algebraMap E _) M p) from rfl, hom_eval₂]
  congr 1
  ext c i j
  simp [Matrix.algebraMap_matrix_apply, apply_ite f]
theorem kap_w (hU : UnitaryLift.Unr E) (hL : InertPlaceStructure) (w : Pl E) (hw : cP w = w) (Ap : E[X]) (ha : Ap.natDegree = a)
    (γ₀ : GL (Fin N) E) (W γ' : SimpleTraceFormula.GF E N) (hγ : γ' = W * gA γ₀ * W⁻¹) (Hm : Matrix (Fin N) (Fin N) E)
    (hH : (star W * W).val = Hm.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
    (B : Matrix (Fin N) (Fin a) E) (L : Matrix (Fin a) (Fin N) E) (π R : Matrix (Fin N) (Fin N) E) (hBL : B * L = π)
    (hLB : L * B = 1) (h1 : aeval γ₀.val Ap * π = 0) (h2 : 1 - π = R * aeval γ₀.val Ap)
    (hG : (Bᴴ * Hm * B)ᴴ = Bᴴ * Hm * B) (h0 : (Bᴴ * Hm * B).det ≠ 0) :
    kap (K := InertCompletion w hw) (Ap.map (toInertCompletion w hw)) (cp w γ') = ((UnitaryTraceFormula.UnramifiedReciprocity.sg (Bᴴ * Hm * B).det w : ℤˣ) : ℤ) := by
  let f : E →+* InertCompletion w hw := toInertCompletion w hw
  have fs : ∀ c : E, f (star c) = star (f c) := fun c => (DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star (UnitaryLift.cA E) hw c).symm
  have mapH : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) E), (M.map f)ᴴ = Mᴴ.map f := fun M => by
    ext i j; simp [fs]
  let Wk : GL (Fin N) (InertCompletion w hw) := cp w W
  have hWW : Wk.valᴴ * Wk.val = Hm.map f := by
    obtain ⟨-, -, -, -, -, -, hst⟩ := hL E hU w hw
    have e1 : Wk.valᴴ = (cp w (star W)).val := (hst N W).symm
    rw [e1]
    refine (congrArg Units.val (map_mul (cp w) (star W) W)).symm.trans ?_
    change (star W * W).val.map (AutomorphicRepresentationsGL.ev w) = _
    rw [hH, Matrix.map_map]; rfl
  obtain ⟨k1, k2⟩ := ker_of (F := InertCompletion w hw) (aeval (γ₀.val.map f) (Ap.map f)) (π.map f) (R.map f)
    (by rw [aeval_mapM, ← Matrix.map_mul, h1, Matrix.map_zero _ (map_zero f)])
    (by rw [aeval_mapM, ← Matrix.map_mul, ← h2, Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f)])
    (B.map f) (L.map f) (by rw [← Matrix.map_mul, hBL]) (by rw [← Matrix.map_mul, hLB, Matrix.map_one _ (map_zero f) (map_one f)])
  have key := kap_iff (K := InertCompletion w hw) (Ap.map f) (by rw [natDegree_map]; exact ha) (cp w γ') Wk (γ₀.val.map f)
    (by rw [hγ, map_mul, map_mul, map_inv]; simp only [Units.val_mul]; rw [TwistedConjugacyHermitianForms.cp_gA_val]; rfl) (B.map f) k1 k2
  rw [hWW, mapH, ← Matrix.map_mul, ← Matrix.map_mul] at key
  have hG' : ((Bᴴ * Hm * B).map f)ᴴ = (Bᴴ * Hm * B).map f := by rw [mapH, hG]
  have d0 : ((Bᴴ * Hm * B).map f).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (map_ne_zero f).2 h0
  have loc := herm_loc hU hw hG' d0
  unfold kap
  rw [key, loc]
  have e : (Valued.v : Valuation (Fv E w) ℤᵐ⁰) ((Bᴴ * Hm * B).map f).det = w.valuation E (Bᴴ * Hm * B).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact DefiniteUnitaryGroup.v_alg w _
  rw [e, UnitaryTraceFormula.UnramifiedReciprocity.sg]
  split_ifs with hev
  · rw [hev.neg_one_zpow]; rfl
  · rw [(Int.not_even_iff_odd.1 hev).neg_one_zpow]; rfl
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Matrix WithZero
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open SimpleTraceFormula (cp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N a : ℕ}
theorem adelicKappa_eq_neg_one_pow (hU : UnitaryLift.Unr E) (hL : InertPlaceStructure) (Ap : E[X]) (ha : Ap.natDegree = a)
    (γ₀ : GL (Fin N) E) (W : SimpleTraceFormula.GF E N) (γ' : FiniteAdelicUnitaryGroup₂ E N) (hγ : γ'.1 = W * gA γ₀ * W⁻¹) (Hm : Matrix (Fin N) (Fin N) E)
    (hH : (star W * W).val = Hm.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
    (B : Matrix (Fin N) (Fin a) E) (L : Matrix (Fin a) (Fin N) E) (π R : Matrix (Fin N) (Fin N) E) (hBL : B * L = π)
    (hLB : L * B = 1) (h1 : aeval γ₀.val Ap * π = 0) (h2 : 1 - π = R * aeval γ₀.val Ap)
    (hG : (Bᴴ * Hm * B)ᴴ = Bᴴ * Hm * B) (h0 : (Bᴴ * Hm * B).det ≠ 0) :
    adelicKappa Ap γ' = (-1 : ℂ) ^ (Finset.univ.filter fun v : InfinitePlace E => (v.embedding (Bᴴ * Hm * B).det).re < 0).card := by
  have ht : star (Bᴴ * Hm * B).det = (Bᴴ * Hm * B).det := by rw [← det_conjTranspose, hG]
  set t := (Bᴴ * Hm * B).det with htdef
  let T := Finset.univ.filter fun v : InfinitePlace E => (v.embedding t).re < 0
  have hs : ∀ φ : E →+* ℂ, 0 < (φ t).re * if InfinitePlace.mk φ ∈ T then -1 else 1 := fun φ => by
    have := UnitaryBaseChange.Ct.re0 φ ht h0
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, UnitaryBaseChange.Ct.re_mk]
    split_ifs with e
    · linarith
    · simpa using lt_of_le_of_ne (not_lt.1 e) this.symm
  have r := UnitaryTraceFormula.UnramifiedReciprocity.recip hU t h0 ht T hs
  let φ : ℤˣ →* ℂ := (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)
  have φi : Function.Injective φ := fun x y e => Units.ext (Int.cast_injective e)
  have e2 : adelicKappa Ap γ' = φ (∏ᶠ u ∈ {u : ClassFieldsTheory.Pl E | AutomorphyLiftingStatement.conjPlace E u = u}, UnitaryTraceFormula.UnramifiedReciprocity.sg t u) := by
    rw [show (∏ᶠ u ∈ {u : ClassFieldsTheory.Pl E | AutomorphyLiftingStatement.conjPlace E u = u}, UnitaryTraceFormula.UnramifiedReciprocity.sg t u) =
      ∏ᶠ (u) (_ : u ∈ {u : ClassFieldsTheory.Pl E | AutomorphyLiftingStatement.conjPlace E u = u}), UnitaryTraceFormula.UnramifiedReciprocity.sg t u from rfl, MonoidHom.map_finprod_of_injective φ φi]
    unfold adelicKappa
    refine finprod_congr fun w => ?_
    rw [MonoidHom.map_finprod_of_injective φ φi]
    refine finprod_congr fun h => ?_
    rw [kap_w hU hL w h Ap ha γ₀ W γ'.1 hγ Hm hH B L π R hBL hLB h1 h2 hG h0]
    rfl
  have e3 : (∏ᶠ u ∈ {u : ClassFieldsTheory.Pl E | AutomorphyLiftingStatement.conjPlace E u = u}, UnitaryTraceFormula.UnramifiedReciprocity.sg t u) = (-1) ^ T.card :=
    (eq_inv_of_mul_eq_one_right r).trans (Int.units_inv_eq_self _)
  rw [e2, e3, map_pow]
  simp [φ, T]
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
