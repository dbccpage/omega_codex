import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HasseNorm
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section
open scoped NumberField Quaternion Classical TensorProduct
open NumberField Matrix QuadraticAlgebra
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ reE ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.CMFieldEmbedding₂
theorem sq_case {k : Type} [Field k] [CharZero k] {a b r : k} (ha : a ≠ 0) (h : r ^ 2 = a) :
    ∃ x y : k, x ^ 2 - a * y ^ 2 = b := by
  have r0 : r ≠ 0 := by rintro rfl; exact ha (by simpa using h.symm)
  exact ⟨(b + 1) / 2, (b - 1) / (2 * r), by subst h; field_simp; ring⟩
theorem loc {k : Type} [Field k] [CharZero k] {a b : k} (ha : a ≠ 0) (i j : Matrix (Fin 2) (Fin 2) k)
    (hi : i * i = algebraMap k _ a) (hj : j * j = algebraMap k _ b) (hij : i * j + j * i = 0) :
    ∃ x y : k, x ^ 2 - a * y ^ 2 = b := by
  have e1 := congrFun (congrFun hi 0) 0
  have e2 := congrFun (congrFun hj 0) 0
  have e3 := congrFun (congrFun hij 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply] at e1 e2 e3
  by_cases r0 : i 1 0 = 0
  · exact sq_case ha (r := i 0 0) (by rw [← e1, r0]; ring)
  · refine ⟨j 0 0 - j 1 0 * i 0 0 / i 1 0, j 1 0 / i 1 0, ?_⟩
    rw [← e1, ← e2]; field_simp
    linear_combination (-(j 1 0) * i 1 0) * e3
theorem norm_baseChange_quadraticAlgebra {K k : Type} [Field K] [Field k] [Algebra K k] (a : K) (x y : k) :
    Algebra.norm k (x • 1 + y • ((1 : k) ⊗ₜ[K] (ω : QuadraticAlgebra K a 0))) = x ^ 2 - algebraMap K k a * y ^ 2 := by
  let B := (QuadraticAlgebra.basis a (0 : K)).baseChange k
  have h : Algebra.leftMulMatrix B ((1 : k) ⊗ₜ[K] (ω : QuadraticAlgebra K a 0)) = !![0, algebraMap K k a; 1, 0] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul,
      Module.Basis.baseChange_repr_tmul]
    fin_cases i <;> fin_cases j <;> simp [QuadraticAlgebra.basis, Algebra.smul_def]
  rw [Algebra.norm_eq_matrix_det B, map_add, map_smul, map_smul, map_one, h, Matrix.det_fin_two]
  simp; ring
theorem hasse {K : Type} [Field K] [NumberField K] (hK : IsEmpty (K →+* ℝ)) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ w : Pl K, ∃ x y : Fv K w, x ^ 2 - algebraMap K _ a * y ^ 2 = algebraMap K _ b) :
    ∃ x y : K, x ^ 2 - a * y ^ 2 = b := by
  by_cases hs : ∃ r, r ^ 2 = a
  · obtain ⟨r, hr⟩ := hs
    exact sq_case ha hr
  have : Fact (∀ r : K, r ^ 2 ≠ a + 0 * r) := ⟨fun r hr => hs ⟨r, by simpa using hr⟩⟩
  have : Algebra.IsQuadraticExtension K (QuadraticAlgebra K a 0) := ⟨QuadraticAlgebra.finrank_eq_two _ _⟩
  obtain ⟨y, hy⟩ := ClassFieldsTheory.hasseNorm K (QuadraticAlgebra K a 0) inferInstance b hb (fun w => by
    obtain ⟨x, y, e⟩ := h w
    exact ⟨_, (norm_baseChange_quadraticAlgebra a x y).trans e⟩) fun φ => hK.elim φ
  refine ⟨y.re, y.im, ?_⟩
  rw [← hy, ← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid K _).symm y]
  refine ((congrArg _ ?_).trans (norm_baseChange_quadraticAlgebra (k := K) a y.re y.im)).symm
  apply (Algebra.TensorProduct.lid K _).injective
  ext <;> simp
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem exists_realPlace_eq_embedding (φ : F →+* ℝ) : ∃ w : RP F, reE w = φ := by
  have h : ComplexEmbedding.IsReal (Complex.ofRealHom.comp φ) := by ext x; simp
  refine ⟨⟨InfinitePlace.mk _, InfinitePlace.isReal_mk_iff.2 h⟩, ?_⟩
  ext x
  apply Complex.ofReal_injective
  rw [reE, InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal h]; rfl
theorem nonempty_realPlaces : Nonempty (RP F) :=
  let ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  ⟨⟨w, IsTotallyReal.isReal w⟩⟩
theorem ternary_form_represents_totally_negative {a b δ : F} (ha : ∀ w, reE w a < 0) (hb : ∀ w, reE w b < 0) (hδ : ∀ w, reE w δ < 0)
    (i j : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F)) (hi : i * i = algebraMap F _ a) (hj : j * j = algebraMap F _ b)
    (hij : i * j + j * i = 0) : ∃ X Y Z : F, a * X ^ 2 + b * Y ^ 2 - a * b * Z ^ 2 = δ := by
  obtain ⟨w⟩ := nonempty_realPlaces (F := F)
  have : Fact (∀ r : F, r ^ 2 ≠ δ + 0 * r) := ⟨fun r hr => by
    have := hδ w
    rw [show δ = r ^ 2 by simpa using hr.symm, map_pow] at this
    exact absurd this (not_lt.2 (sq_nonneg _))⟩
  let E := QuadraticAlgebra F δ 0
  have : NumberField E := NumberField.of_module_finite F E
  have a0 : a ≠ 0 := fun h => by simpa [h] using ha w
  have b0 : b ≠ 0 := fun h => by simpa [h] using hb w
  have inj := (algebraMap F E).injective
  obtain ⟨x, y, e⟩ := hasse (K := E) ⟨fun φ => by
      obtain ⟨w, hw⟩ := exists_realPlace_eq_embedding (φ.comp (algebraMap F E))
      have := hδ w
      rw [hw, RingHom.comp_apply, show algebraMap F E δ = ω * ω from omega_mul_omega_eq_mk.symm, map_mul] at this
      exact absurd this (not_lt.2 (mul_self_nonneg _))⟩
    ((map_ne_zero _).2 a0 : algebraMap F E a ≠ 0) ((map_ne_zero _).2 b0 : algebraMap F E b ≠ 0) fun u => by
      have : CharZero (Fv E u) := charZero_of_injective_algebraMap (algebraMap E _).injective
      let ψ : FiniteAdeles₄ F →+* Fv E u := (UnitaryTraceComparison.CMClassFieldTheory.fu u).comp (ev _)
      have hψ : ∀ c : F, ψ.mapMatrix (algebraMap F (Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F)) c) =
          algebraMap (Fv E u) _ (algebraMap E (Fv E u) (algebraMap F E c)) := fun c => by
        refine Matrix.ext fun p q => ?_
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
        split_ifs
        · exact (UnitaryTraceComparison.CMClassFieldTheory.ex_algebraMap_fu u).2 c
        · exact map_zero _
      exact loc ((map_ne_zero _).2 ((map_ne_zero _).2 a0)) (ψ.mapMatrix i) (ψ.mapMatrix j)
        (by rw [← map_mul, hi, hψ]) (by rw [← map_mul, hj, hψ]) (by rw [← map_mul, ← map_mul, ← map_add, hij, map_zero])
  have e1 := congrArg QuadraticAlgebra.re e
  have e2 := congrArg QuadraticAlgebra.im e
  simp [E, sq] at e1 e2
  have N0 : x.im ^ 2 - a * y.im ^ 2 ≠ 0 := fun h => by
    have h1 := congrArg (reE w) h
    have h2 := congrArg (reE w) e1
    simp only [map_sub, map_mul, map_pow, map_add, map_zero] at h1 h2
    have p1 := ha w
    have p2 := hb w
    have q1 : reE w x.im ^ 2 = 0 := by nlinarith [sq_nonneg (reE w x.im), sq_nonneg (reE w y.im)]
    have q2 : reE w y.im ^ 2 = 0 := by
      rw [q1, zero_sub, neg_eq_zero, mul_eq_zero] at h1; exact h1.resolve_left p1.ne
    rw [pow_eq_zero_iff two_ne_zero] at q1 q2
    rw [q1, q2] at h2
    nlinarith [sq_nonneg (reE w x.re), sq_nonneg (reE w y.re)]
  have e3 : x.re * x.im - a * (y.re * y.im) = 0 := by
    apply mul_left_cancel₀ (two_ne_zero (α := F)); linear_combination e2
  refine ⟨(y.re * x.im - x.re * y.im) / (x.im ^ 2 - a * y.im ^ 2), x.im / (x.im ^ 2 - a * y.im ^ 2),
    y.im / (x.im ^ 2 - a * y.im ^ 2), ?_⟩
  field_simp
  linear_combination (-(x.im ^ 2 - a * y.im ^ 2)) * e1 + (x.re * x.im - a * (y.re * y.im)) * e3
end QuaternionJacquetLanglands.CMFieldEmbedding₂
open QuaternionJacquetLanglands.CMFieldEmbedding₂
theorem QuaternionJacquetLanglands.emb : QuaternionJacquetLanglands.Alg → QuaternionJacquetLanglands.CMExtensionsEmbedInQuaternion := by
  intro hA F _ _ _ Q t n h
  obtain ⟨fd, h1, -, h3, -⟩ := hA F Q
  let T : Q.D →ₗ[F] F := (1 / 2 : F) • (LinearMap.trace F Q.D ∘ₗ (LinearMap.mul F Q.D))
  have hT : ∀ d, T d = Q.trd d := fun d => by simp [T, QuaternionJacquetLanglands.Quat.trd, div_eq_inv_mul]; rfl
  have cm : ∀ x y, T (x * y) = T (y * x) := fun x y => by
    rw [hT, hT, QuaternionJacquetLanglands.Quat.trd, QuaternionJacquetLanglands.Quat.trd, LinearMap.mulLeft_mul, LinearMap.mulLeft_mul]
    exact congrArg (· / 2) (LinearMap.trace_comp_comm' _ _)
  have sq : ∀ d, T d = 0 → d * d = algebraMap F _ (-Q.reducedNorm₂ d) := fun d hd => by
    have := (h1 d).2.2.1
    rw [← hT, hd, zero_smul, sub_zero] at this
    rw [map_neg]; exact eq_neg_of_add_eq_zero_left this
  have ng : ∀ d ≠ 0, ∀ w, reE w (-Q.reducedNorm₂ d) < 0 := fun d hd w => by
    rw [map_neg, ((h1 d).2.2.2.2.1 w).1, neg_lt_zero]
    exact lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.2 ((map_ne_zero _).2 hd)).symm
  have Ta : ∀ c : F, T (algebraMap F _ c) = 2 * c := fun c => by rw [hT, (h3 c).1]
  obtain ⟨i, hi, i0⟩ := (Submodule.ne_bot_iff _).1 (T.ker_ne_bot_of_finrank_lt (by simp [Q.dim]))
  obtain ⟨j, hj, j0⟩ := (Submodule.ne_bot_iff _).1
    ((T.prod (T ∘ₗ LinearMap.mulLeft F i)).ker_ne_bot_of_finrank_lt (by simp [Q.dim]))
  have hi : T i = 0 := hi
  have hk : T (i * j) = 0 := congrArg Prod.snd hj
  have hj : T j = 0 := congrArg Prod.fst hj
  have hij : i * j + j * i = 0 := by
    have e : i * j + j * i = algebraMap F _ (-Q.reducedNorm₂ (i + j) - -Q.reducedNorm₂ i - -Q.reducedNorm₂ j) := by
      rw [map_sub, map_sub, ← sq i hi, ← sq j hj, ← sq _ (by rw [map_add, hi, hj, add_zero])]; noncomm_ring
    have := congrArg T e
    rw [map_add, cm j i, hk, Ta, add_zero] at this
    rw [e, (mul_eq_zero.1 this.symm).resolve_left two_ne_zero, map_zero]
  obtain ⟨X, Y, Z, e⟩ := ternary_form_represents_totally_negative (ng i i0) (ng j j0) h (Q.ι i) (Q.ι j) (by rw [← map_mul, sq i hi, AlgHom.commutes])
    (by rw [← map_mul, sq j hj, AlgHom.commutes]) (by rw [← map_mul, ← map_mul, ← map_add, hij, map_zero])
  let B : QuaternionAlgebra.Basis Q.D (-Q.reducedNorm₂ i) 0 (-Q.reducedNorm₂ j) :=
    { i := i, j := j, k := i * j
      i_mul_i := by rw [sq i hi, Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]
      j_mul_j := by rw [sq j hj, Algebra.algebraMap_eq_smul_one]
      i_mul_j := rfl
      j_mul_i := by rw [zero_smul, zero_sub]; exact eq_neg_of_add_eq_zero_right hij }
  have tl : ∀ q, T (B.liftHom q) = 2 * q.re := fun q => by
    simp [QuaternionAlgebra.Basis.lift, B, Ta, hi, hj, hk]
  refine ⟨B.liftHom ⟨t / 2, X / 2, Y / 2, Z / 2⟩, ?_, ?_⟩
  · rw [← hT, tl]; field_simp
  · rw [QuaternionJacquetLanglands.Quat.reducedNorm₂, ← map_mul, ← hT, ← hT, tl, tl]
    simp only [QuaternionAlgebra.mk_mul_mk]
    linear_combination (-1 / 4 : F) * e
end
end
section
open scoped NumberField Quaternion Classical TensorProduct
open NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ reE)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.AdelicConjugation₂
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
section cm
variable {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem star_alg (a : F) : star (algebraMap F L a) = algebraMap F L a :=
  (IsCMField.complexConj_eq_self_iff L _).2 ((mem_maximalRealSubfield_iff _).2 fun φ =>
    RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap F L))) a)
theorem liesOver_conjPlace {v u} (h : PlaceLiesOverAlong₂ (algebraMap F L) v u) : PlaceLiesOverAlong₂ (algebraMap F L) v (conjPlace L u) := by
  ext a
  change IsCMField.ringOfIntegersComplexConj L (RingOfIntegers.mapRingHom _ a) ∈ u.asIdeal ↔ a ∈ v.asIdeal
  rw [← h, Ideal.mem_comap]
  exact iff_of_eq (congrArg _ (RingOfIntegers.ext (star_alg (a : F))))
theorem adelicConj_baseAdele (C : AdConj L) (a : FiniteAdeles₄ F) : C.c (FiniteAdeleInclusion₃ F L a) = FiniteAdeleInclusion₃ F L a := by
  refine IsDedekindDomain.FiniteAdeleRing.ext _ fun u => ?_
  obtain ⟨u, rfl⟩ : ∃ t, conjPlace L t = u := ⟨_, cPl_cPl u⟩
  obtain ⟨g, hg⟩ := (liesOver_conjPlace (liesOver_placeBelow₂ (algebraMap F L) u)).ex
  rw [Ph_apply_place hg (liesOver_conjPlace (liesOver_placeBelow₂ _ u)), c_apply C rfl]
  have e2 : Ex (starRingEnd L) (cw C (rfl : conjPlace L u = _)) := ⟨continuous_localConj _ _, cw_algebraMap_eq_algebraMap_star _ _⟩
  have e3 := e2.comp (ex_algebraMap_fu (E := F) u)
  rw [show (starRingEnd L).comp (algebraMap F L) = algebraMap F L from RingHom.ext star_alg] at e3
  exact RingHom.congr_fun (e3.uniq hg) _
theorem gen (hd : Module.finrank F L = 2) : ∃ (δ : F) (s : L), s * s = algebraMap F L δ ∧ star s = -s ∧
    (∀ w, reE w δ < 0) ∧ ∀ x : L, ∃ a b : F, x = algebraMap F L a + algebraMap F L b * s := by
  obtain ⟨x, hx⟩ : ∃ x : L, star x ≠ x := by
    by_contra! h
    exact IsCMField.complexConj_ne_one L (AlgEquiv.ext h)
  obtain ⟨s, s0, hs⟩ : ∃ s : L, s ≠ 0 ∧ star s = -s :=
    ⟨x - star x, sub_ne_zero.2 hx.symm, by rw [star_sub, star_star, neg_sub]⟩
  have key : ∀ a b : F, star (algebraMap F L a + algebraMap F L b * s) = algebraMap F L a + algebraMap F L b * s →
      b = 0 := fun a b h => by
    rw [star_add, star_mul', star_alg, star_alg, hs] at h
    have : (2 : L) * (algebraMap F L b * s) = 0 := by linear_combination -h
    simpa [s0] using this
  have li : LinearIndependent F ![(1 : L), s] := LinearIndependent.pair_iff.2 fun a b h => by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
    obtain rfl := key a b (by rw [h, star_zero])
    simpa using h
  have sp : ∀ x : L, ∃ a b : F, x = algebraMap F L a + algebraMap F L b * s := fun x => by
    let B := basisOfLinearIndependentOfCardEqFinrank li (by simp [hd])
    refine ⟨B.repr x 0, B.repr x 1, ?_⟩
    have := B.sum_repr x
    rw [Fin.sum_univ_two, Algebra.smul_def, Algebra.smul_def] at this
    simpa [B] using this.symm
  obtain ⟨δ, b, e⟩ := sp (s * s)
  obtain rfl := key δ b (by rw [← e, star_mul', hs, neg_mul_neg])
  rw [map_zero, zero_mul, add_zero] at e
  refine ⟨δ, s, e, hs, fun w => ?_, sp⟩
  have : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hd
  let φ := ComplexEmbedding.lift L w.1.embedding
  have h1 : φ s * φ s = (reE w δ : ℝ) := by
    rw [← map_mul, e, ComplexEmbedding.lift_algebraMap_apply, reE, InfinitePlace.embedding_of_isReal_apply]
  have h2 : (starRingEnd ℂ) (φ s) = -φ s := by
    rw [← IsCMField.complexEmbedding_complexConj, ← map_neg, ← hs]; rfl
  have h3 : ((reE w δ : ℝ) : ℂ) = -(Complex.normSq (φ s) : ℝ) := by
    rw [← Complex.mul_conj, h2, ← h1]; ring
  have h4 : reE w δ = -Complex.normSq (φ s) := by exact_mod_cast h3
  rw [h4, neg_lt_zero]
  exact Complex.normSq_pos.2 ((map_ne_zero _).2 s0)
theorem nrm (hd : Module.finrank F L = 2) (hU : UnitarySimilitudeShimura.Unr L) : ∃ δ : F, (∀ w, reE w δ < 0) ∧
    ∃ x y : FiniteAdeles₄ F, x ^ 2 - algebraMap F _ δ * y ^ 2 = -1 := by
  obtain ⟨δ, s, e, hs, hδ, sp⟩ := gen hd
  obtain ⟨C⟩ := adConjExists L
  obtain ⟨k, hk⟩ := ad_norm C hU (-1) (by simp) fun u _ => by
    have : ((-1 : (Ad L)ˣ).val u) = -1 := rfl
    rw [this]; simp
  have pa : ∀ a : F, FiniteAdeleInclusion₃ F L (algebraMap F _ a) = algebraMap L _ (algebraMap F L a) := fun a =>
    IsDedekindDomain.FiniteAdeleRing.ext _ fun u => (ex_algebraMap_fu u).2 a
  have inj : Function.Injective (FiniteAdeleInclusion₃ F L) := fun a b h => by
    have : AdeleTensorHom F L (a ⊗ₜ 1) = AdeleTensorHom F L (b ⊗ₜ 1) := by rw [Ps_tmul, Ps_tmul, h]
    exact Algebra.TensorProduct.includeLeft_injective (S := F) (algebraMap F L).injective (Ps_bij.1 this)
  have dec : ∀ z, ∃ x y : FiniteAdeles₄ F, AdeleTensorHom F L z = FiniteAdeleInclusion₃ F L x + FiniteAdeleInclusion₃ F L y * algebraMap L _ s := fun z => by
    induction z with
    | zero => exact ⟨0, 0, by simp⟩
    | add p q a b =>
      obtain ⟨x, y, a⟩ := a
      obtain ⟨x', y', b⟩ := b
      exact ⟨x + x', y + y', by rw [map_add, a, b, map_add, map_add]; ring⟩
    | tmul p q =>
      obtain ⟨a, b, rfl⟩ := sp q
      exact ⟨p * algebraMap F _ a, p * algebraMap F _ b, by
        rw [Ps_tmul, map_add, map_mul, map_mul, map_mul, pa, pa]; ring⟩
  obtain ⟨z, hz⟩ := (Ps_bij (E := F) (K := L)).2 k
  obtain ⟨x, y, h⟩ := dec z
  refine ⟨δ, hδ, x, y, inj ?_⟩
  rw [← hz, h, map_add, map_mul, adelicConj_baseAdele, adelicConj_baseAdele, C.ext, show IsCMField.complexConj L s = -s from hs, map_neg] at hk
  rw [map_sub, map_mul, map_pow, map_pow, pa, ← e, map_mul, map_neg, map_one]
  have hk' : (-1 : Ad L) = _ := hk
  linear_combination -hk'
end cm
def toH {δ : F} (r : F →+* ℝ) (c : ℝ) (hc : c * c = -r δ) : ℍ[F,δ,0,-1] →+* ℍ[ℝ,-1,0,-1] where
  toFun q := ⟨r q.re, c * r q.imI, r q.imJ, c * r q.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp [mul_add]
  map_mul' p q := by
    ext <;> simp
    · linear_combination (r p.imI * r q.imI + r p.imK * r q.imK) * hc
    · ring
    · linear_combination (r p.imI * r q.imK - r p.imK * r q.imI) * hc
    · ring
theorem toQuaternion_algebraMap {δ : F} (r : F →+* ℝ) (c : ℝ) (hc : c * c = -r δ) (a : F) :
    toH r c hc (algebraMap F _ a) = ((r a : ℝ) : ℍ[ℝ]) := by
  change (⟨r a, c * r 0, r 0, c * r 0⟩ : ℍ[ℝ,-1,0,-1]) = ⟨r a, 0, 0, 0⟩
  rw [map_zero, mul_zero]
theorem unit_or {δ : F} (hδ : ∀ w, reE w δ < 0) (q : ℍ[F,δ,0,-1]) : IsUnit q ∨ q = 0 := by
  obtain ⟨w⟩ := CMFieldEmbedding₂.nonempty_realPlaces (F := F)
  by_cases h : q.re ^ 2 - δ * q.imI ^ 2 + q.imJ ^ 2 - δ * q.imK ^ 2 = 0
  · right
    have h1 := congrArg (reE w) h
    simp only [map_sub, map_add, map_mul, map_pow, map_zero] at h1
    have p := hδ w
    have a1 := sq_nonneg (reE w q.re)
    have a2 := mul_nonneg (neg_pos.2 p).le (sq_nonneg (reE w q.imI))
    have a3 := sq_nonneg (reE w q.imJ)
    have a4 := mul_nonneg (neg_pos.2 p).le (sq_nonneg (reE w q.imK))
    have b1 : reE w q.re ^ 2 = 0 := by linarith
    have b2 : reE w δ * reE w q.imI ^ 2 = 0 := by linarith
    have b3 : reE w q.imJ ^ 2 = 0 := by linarith
    have b4 : reE w δ * reE w q.imK ^ 2 = 0 := by linarith
    have p0 : δ ≠ 0 := fun h => by simp [h] at p
    simp [p0] at b1 b2 b3 b4
    ext <;> simpa
  · left
    refine ⟨⟨q, (q.re ^ 2 - δ * q.imI ^ 2 + q.imJ ^ 2 - δ * q.imK ^ 2)⁻¹ • star q, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, inv_smul_eq_iff₀ h]; ext <;> simp <;> ring
    · rw [smul_mul_assoc, inv_smul_eq_iff₀ h]; ext <;> simp <;> ring
theorem central {δ : F} : Algebra.IsCentral F ℍ[F,δ,0,-1] := ⟨fun q hq => by
  have h1 := Subalgebra.mem_center_iff.1 hq ⟨0, 1, 0, 0⟩
  have h2 := Subalgebra.mem_center_iff.1 hq ⟨0, 0, 1, 0⟩
  simp only [QuaternionAlgebra.ext_iff] at h1 h2
  simp at h1 h2
  have a : q.imI = 0 := by linear_combination (-1 / 2 : F) * h2.2
  have b : q.imJ = 0 := by linear_combination (1 / 2 : F) * h1.2
  have c : q.imK = 0 := by linear_combination (1 / 2 : F) * h2.1
  exact Algebra.mem_bot.2 ⟨q.re, by ext <;> simp [a, b, c]⟩⟩
def spl {A : Type} [CommRing A] [Algebra F A] {δ : F} {x y : A} (h : x ^ 2 - algebraMap F A δ * y ^ 2 = -1) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) A) δ 0 (-1) where
  i := !![0, algebraMap F A δ; 1, 0]
  j := !![x, -algebraMap F A δ * y; y, -x]
  k := !![algebraMap F A δ * y, -algebraMap F A δ * x; x, -algebraMap F A δ * y]
  i_mul_i := by ext p q; fin_cases p <;> fin_cases q <;> simp [Algebra.smul_def, Matrix.algebraMap_matrix_apply]
  j_mul_j := by
    ext p q; fin_cases p <;> fin_cases q <;> simp
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  i_mul_j := by ext p q; fin_cases p <;> fin_cases q <;> simp <;> exact Algebra.smul_def _ _
  j_mul_i := by ext p q; fin_cases p <;> fin_cases q <;> simp [mul_comm]
theorem spl_span {A : Type} [CommRing A] [Algebra F A] {δ : F} (h0 : δ ≠ 0) {x y : A}
    (h : x ^ 2 - algebraMap F A δ * y ^ 2 = -1) : Submodule.span A (Set.range (spl h).liftHom) = ⊤ := by
  refine eq_top_iff.2 fun m _ => ?_
  obtain ⟨u, hu⟩ : ∃ u : A, 2 * u = 1 :=
    ⟨algebraMap F A 2⁻¹, by rw [← map_ofNat (algebraMap F A) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]⟩
  obtain ⟨e, he⟩ : ∃ e : A, algebraMap F A δ * e = 1 :=
    ⟨algebraMap F A δ⁻¹, by rw [← map_mul, mul_inv_cancel₀ h0, map_one]⟩
  have mem : ∀ q, (spl h).liftHom q ∈ Submodule.span A (Set.range (spl h).liftHom) := fun q =>
    Submodule.subset_span ⟨q, rfl⟩
  have m1 := mem ⟨1, 0, 0, 0⟩
  have mi := mem ⟨0, 1, 0, 0⟩
  have mj := mem ⟨0, 0, 1, 0⟩
  have mk := mem ⟨0, 0, 0, 1⟩
  simp only [QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift, one_smul, zero_smul, map_one,
    map_zero, add_zero, zero_add] at m1 mi mj mk
  set d := algebraMap F A δ with hd
  set P := u * (m 0 0 - m 1 1)
  set R := u * (m 1 0 - e * m 0 1)
  have : m = (u * (m 0 0 + m 1 1)) • (1 : Matrix (Fin 2) (Fin 2) A) + (u * (m 1 0 + e * m 0 1)) • (spl h).i +
      (d * y * R - x * P) • (spl h).j + (y * P - x * R) • (spl h).k := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [spl, ← hd, P, R]
    · linear_combination (-m 0 0) * hu + (u * (m 0 0 - m 1 1)) * h
    · linear_combination (-m 0 1) * hu - 2 * u * m 0 1 * he - d * (u * (m 1 0 - e * m 0 1)) * h
    · linear_combination (-m 1 0) * hu + (u * (m 1 0 - e * m 0 1)) * h
    · linear_combination (-m 1 1) * hu - (u * (m 0 0 - m 1 1)) * h
  rw [this]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ m1) (Submodule.smul_mem _ _ mi))
    (Submodule.smul_mem _ _ mj)) (Submodule.smul_mem _ _ mk)
end QuaternionJacquetLanglands.AdelicConjugation₂
open QuaternionJacquetLanglands.AdelicConjugation₂
theorem QuaternionJacquetLanglands.exQ : QuaternionJacquetLanglands.ExQ := by
  intro F L _ _ _ _ _ _ _ hd hU
  obtain ⟨δ, hδ, x, y, h⟩ := nrm hd hU
  obtain ⟨w⟩ := QuaternionJacquetLanglands.CMFieldEmbedding₂.nonempty_realPlaces (F := F)
  have h0 : δ ≠ 0 := fun e => by simpa [e] using hδ w
  exact ⟨{ D := ℍ[F,δ,0,-1]
           dr := DivisionRing.ofIsUnitOrEqZero (unit_or hδ)
           alg := (inferInstance : Algebra F ℍ[F,δ,0,-1])
           central := central
           dim := QuaternionAlgebra.finrank_eq_four _ _ _
           ι := (spl h).liftHom
           span := spl_span h0 h
           φ := fun w => toH (reE w) _ (Real.mul_self_sqrt (neg_pos.2 (hδ w)).le)
           φ_alg := fun w a => toQuaternion_algebraMap _ _ _ a }⟩
end
end
