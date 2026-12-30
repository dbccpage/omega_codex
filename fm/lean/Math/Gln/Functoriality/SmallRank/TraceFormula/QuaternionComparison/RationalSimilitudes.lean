import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.MainInvolution
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.SimilitudeGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.StrongApproximation
import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.IntegralElements
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
open AutomorphicRepresentationsGL (RP reE)
open scoped Topology
namespace HilbertGaloisRepresentation.RationalSimilitudes
open QuaternionJacquetLanglands.IdelicHilbertNinety (span_form det_form)
variable {d : CMQuaternionData}

abbrev QuaternionSpan (d : CMQuaternionData) : Submodule d.K (Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.K)) :=
  Submodule.span d.K (Set.range fun x : d.Q.D => (d.Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K))

theorem tr_adj {R : Type} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A.adjugate * B).trace = (A + B).det - A.det - B.det := by
  simp [det_fin_two, adjugate_fin_two, trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring

theorem scal_eq {R : Type} [CommRing R] (a : R) : Matrix.scalar (Fin 2) a = a • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

theorem conj_form {s : d.K} (hs : star s = -s) (d1 d2 : d.Q.D) :
    (QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q d1 + s • QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q d2).map d.C.c =
      QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q d1 + (-s) • QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q d2 := by
  refine Matrix.ext fun i j => ?_
  have h1 : ∀ x, d.C.c (QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q x i j) = QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q x i j := fun x => QuaternionJacquetLanglands.AdelicConjugation₂.adelicConj_baseAdele d.C _
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]
  rw [Algebra.smul_def, Algebra.smul_def, map_add, map_mul, d.C.ext, h1, h1,
    show IsCMField.complexConj d.K s = -s from hs]

theorem adj_S2 {g : FiniteAdelicGL2 d.K} {ν : (RationalFiniteAdeles d.K)ˣ} (h : S2 d g ν) :
    (g.val.map d.C.c).adjugate * g.val = Matrix.scalar (Fin 2) ((ν : RationalFiniteAdeles d.K) : FiniteAdeles₄ d.K) := by
  have hv := congrArg Units.val h
  set Yc := g.val.map d.C.c
  set a := GeneralLinearGroup.det (GeneralLinearGroup.map d.C.c.toRingHom g)
  have ha : (a : FiniteAdeles₄ d.K) = Yc.det := rfl
  change ((GeneralLinearGroup.scalar (Fin 2) a⁻¹).val * Yc) * (GeneralLinearGroup.scalar (Fin 2) (rationalIdeleInclusion ν)).val = g.val at hv
  rw [← hv]
  change Yc.adjugate * ((Matrix.scalar (Fin 2) ((a⁻¹ : (FiniteAdeles₄ d.K)ˣ) : FiniteAdeles₄ d.K)) * Yc *
    Matrix.scalar (Fin 2) ((ν : RationalFiniteAdeles d.K) : FiniteAdeles₄ d.K)) = _
  rw [scal_eq, scal_eq]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, adjugate_mul, smul_smul, ← ha]
  rw [mul_assoc, Units.inv_mul, mul_one]

theorem nu_rat (hA : QuaternionJacquetLanglands.Alg) (g : G2 d) (hg : g.1.val ∈ QuaternionSpan d) :
    ∃ r : ℚ, ((nu g : RationalFiniteAdeles d.K) : FiniteAdeles₄ d.K) = algebraMap d.K (FiniteAdeles₄ d.K) (r : d.K) := by
  obtain ⟨δ, s, e, hs, -, sp⟩ := QuaternionJacquetLanglands.AdelicConjugation₂.gen (F := d.F) (L := d.K) d.two
  obtain ⟨d1, d2, hm⟩ := span_form d.Q e sp hg
  have htr := congrArg Matrix.trace (adj_S2 (S2_nu g))
  rw [tr_adj, hm, conj_form hs] at htr
  obtain ⟨n1, h1⟩ := det_form hA d.Q (-s) d1 d2
  obtain ⟨n2, h2⟩ := det_form hA d.Q s d1 d2
  obtain ⟨n3, h3⟩ := det_form hA d.Q s (d1 + d1) 0
  have hsum : QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q d1 + (-s) • QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q d2 + (QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q d1 + s • QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q d2) =
      QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q (d1 + d1) + s • QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q 0 := by
    rw [map_zero, smul_zero, add_zero, map_add, neg_smul]; abel
  rw [hsum, h1, h2, h3] at htr
  set x := ((nu g : RationalFiniteAdeles d.K) : FiniteAdeles₄ d.K)
  have h2x : (2 : FiniteAdeles₄ d.K) * x = algebraMap d.K (FiniteAdeles₄ d.K) (n3 - n1 - n2) := by
    rw [map_sub, map_sub, htr]; simp [Matrix.scalar_apply]
  have hx : x = algebraMap d.K (FiniteAdeles₄ d.K) ((n3 - n1 - n2) / 2) := by
    rw [div_eq_mul_inv, map_mul, ← h2x, mul_comm (2 : FiniteAdeles₄ d.K), mul_assoc, ← map_ofNat (algebraMap d.K (FiniteAdeles₄ d.K)) 2,
      ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one, mul_one]
  obtain ⟨r, hr⟩ := UnitarySimilitudeShimura.Ex.exists_rat_of_mem_rationalFiniteAdeles₂ (x := (n3 - n1 - n2) / 2) (by rw [← hx]; exact (nu g : RationalFiniteAdeles d.K).2)
  exact ⟨r, by rw [hx, hr, eq_ratCast]⟩

end HilbertGaloisRepresentation.RationalSimilitudes

namespace HilbertGaloisRepresentation.RationalSimilitudes
open QuaternionJacquetLanglands.IdelicHilbertNinety (span_form det_form)
variable {d : CMQuaternionData}

theorem map_c_smul (k : d.K) (M : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.K)) :
    (k • M).map d.C.c = star k • M.map d.C.c := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, d.C.ext]; rfl

theorem map_c_c (M : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.K)) : (M.map d.C.c).map d.C.c = M :=
  Matrix.ext fun _ _ => d.C.invol _

theorem map_c_J (f : d.Q.D) : (QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q f).map d.C.c = QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q f :=
  Matrix.ext fun _ _ => QuaternionJacquetLanglands.AdelicConjugation₂.adelicConj_baseAdele d.C _

theorem smul_eq {k k' : d.K} {Y : FiniteAdelicGL2 d.K} (h : k • Y.val = k' • Y.val) : k = k' := by
  have h1 : (k - k') • Y.val = 0 := by rw [sub_smul, h, sub_self]
  have h2 : (k - k') • (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.K)) = 0 := by
    have := congrArg (· * (Y⁻¹).val) h1
    simpa [Matrix.smul_mul] using this
  have h3 := congrFun (congrFun h2 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, Algebra.smul_def, mul_one] at h3
  exact sub_eq_zero.1 ((map_eq_zero_iff _ (algebraMap d.K (FiniteAdeles₄ d.K)).injective).1 h3)

theorem adjugate_smul_fin_two_adele (k : d.K) (M : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.K)) : (k • M).adjugate = k • M.adjugate := by
  rw [← algebraMap_smul (FiniteAdeles₄ d.K) k M, adjugate_smul]
  simp [algebraMap_smul]

theorem det_J (hA : QuaternionJacquetLanglands.Alg) (f : d.Q.D) : (QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q f).det =
    algebraMap d.K (FiniteAdeles₄ d.K) (algebraMap d.F d.K (d.Q.reducedNorm₂ f)) := by
  obtain ⟨-, h1, -⟩ := hA d.F d.Q
  have : (QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q f).det = UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K (d.Q.ι f).det :=
    (RingHom.map_det (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) (d.Q.ι f)).symm
  rw [this, (h1 f).2.1, QuaternionJacquetLanglands.IdelicHilbertNinety.pa]

theorem lam_ex (hA : QuaternionJacquetLanglands.Alg) (g : G2 d) (hg : g.1.val ∈ QuaternionSpan d) {r : ℚ}
    (hr : ((nu g : RationalFiniteAdeles d.K) : FiniteAdeles₄ d.K) = algebraMap d.K (FiniteAdeles₄ d.K) (r : d.K)) :
    ∃ l : d.K, l * star l = 1 ∧ g.1.val = l • g.1.val.map d.C.c := by
  obtain ⟨δ, s, e, hs, -, sp⟩ := QuaternionJacquetLanglands.AdelicConjugation₂.gen (F := d.F) (L := d.K) d.two
  set Y := g.1.val with hY
  set Yc := Y.map d.C.c with hYc
  have key : Yc.adjugate * Y = (r : d.K) • (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.K)) := by
    rw [adj_S2 (S2_nu g), hr, scal_eq, algebraMap_smul]
  obtain ⟨d1, d2, hm⟩ := span_form d.Q e sp hg
  obtain ⟨n, hn⟩ := det_form hA d.Q s d1 d2
  rw [← hm] at hn
  have hnc : Yc.det = algebraMap d.K (FiniteAdeles₄ d.K) (star n) := by
    have := RingHom.map_det d.C.c.toRingHom Y
    rw [hn] at this
    exact this.symm.trans (d.C.ext n)
  have E : star n • Y = (r : d.K) • Yc := by
    have h : Yc * (Yc.adjugate * Y) = Yc * ((r : d.K) • (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.K))) := by rw [key]
    rw [← mul_assoc, mul_adjugate, hnc, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one] at h
    rwa [algebraMap_smul] at h
  have n0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    exact not_isUnit_zero (hn ▸ (Matrix.isUnit_iff_isUnit_det _).1 g.1.isUnit)
  have hst : star (r : d.K) = r := map_ratCast (starRingEnd d.K) r
  have E2 : n • Yc = (r : d.K) • Y := by
    have := congrArg (Matrix.map · d.C.c) E
    simp only [map_c_smul, star_star, hst, hYc, map_c_c] at this
    exact this
  have hnn : (star n * n) • Y = ((r : d.K) * r) • Y := by
    rw [mul_smul, mul_smul, smul_comm (star n) n Y, E, smul_comm n (r : d.K) Yc, E2]
  have hnn' : star n * n = (r : d.K) * r := smul_eq (Y := g.1) hnn
  have sn0 : star n ≠ 0 := star_ne_zero.2 n0
  refine ⟨(r : d.K) / star n, ?_, ?_⟩
  · rw [star_div₀, star_star, hst, div_mul_div_comm, ← hnn']
    exact div_self (mul_ne_zero sn0 n0)
  · rw [div_eq_mul_inv, mul_comm, mul_smul, ← E, smul_smul, inv_mul_cancel₀ sn0, one_smul]

theorem dec (hA : QuaternionJacquetLanglands.Alg) (g : G2 d) (hg : g.1.val ∈ QuaternionSpan d) : ∃ (x : d.Q.Dˣ) (z : d.Kˣ) (r : ℚ),
    g.1.val = (z : d.K) • (d.Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) ∧
    algebraMap d.F d.K (d.Q.reducedNorm₂ x) * (z * star (z : d.K)) = r := by
  obtain ⟨δ, s, e, hs, hδ, sp⟩ := QuaternionJacquetLanglands.AdelicConjugation₂.gen (F := d.F) (L := d.K) d.two
  have s0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := QuaternionJacquetLanglands.CMFieldEmbedding₂.nonempty_realPlaces (F := d.F)
    have : δ = 0 := (algebraMap d.F d.K).injective (by rw [← e]; simp)
    simpa [this] using hδ w
  obtain ⟨r, hr⟩ := nu_rat hA g hg
  obtain ⟨l, hl, hY⟩ := lam_ex hA g hg hr
  obtain ⟨t, t0, ht⟩ := QuaternionJacquetLanglands.IdelicHilbertNinety.h90 s0 hs (l := star l) (by rw [star_star, mul_comm]; exact hl)
  have ht' : t = l * star t := by
    have := congrArg star ht
    rwa [star_star, star_mul', star_star] at this
  have st0 : star t ≠ 0 := star_ne_zero.2 t0
  have hx : t⁻¹ • g.1.val ∈ QuaternionSpan d := Submodule.smul_mem _ _ hg
  have hfix : (t⁻¹ • g.1.val).map d.C.c = t⁻¹ • g.1.val := by
    rw [map_c_smul, star_inv₀]
    conv_rhs => rw [hY, smul_smul]
    congr 1
    have e1 : t * (star t)⁻¹ = l := by rw [mul_inv_eq_iff_eq_mul₀ st0]; exact ht'
    rw [← e1, ← mul_assoc, inv_mul_cancel₀ t0, one_mul]
  obtain ⟨f1, f2, hf⟩ := span_form d.Q e sp hx
  rw [hf, conj_form hs] at hfix
  have h2 : (s + s) • QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q f2 = 0 := by
    have h3 := add_left_cancel hfix
    calc _ = s • QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q f2 - (-s) • QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q f2 := by module
      _ = 0 := by rw [h3, sub_self]
  have f20 : f2 = 0 := by
    have := (smul_eq_zero.1 h2).resolve_left (by simpa [← two_mul] using s0)
    exact (QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q).injective (this.trans (map_zero _).symm)
  rw [f20, map_zero, smul_zero, add_zero] at hf
  have hYJ : g.1.val = t • QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q f1 := by rw [← hf, smul_smul, mul_inv_cancel₀ t0, one_smul]
  have f10 : f1 ≠ 0 := by
    rintro rfl
    rw [map_zero, smul_zero] at hYJ
    have := smul_eq (Y := g.1) (k := 1) (k' := 0) (by rw [one_smul, zero_smul]; exact hYJ)
    exact one_ne_zero this
  refine ⟨Units.mk0 f1 f10, Units.mk0 t t0, r, hYJ, ?_⟩
  have key := adj_S2 (S2_nu g)
  rw [hYJ, map_c_smul, map_c_J, adjugate_smul_fin_two_adele, hr, scal_eq, algebraMap_smul, Matrix.smul_mul, Matrix.mul_smul,
    adjugate_mul, det_J hA, algebraMap_smul, smul_smul, smul_smul] at key
  have := smul_eq (Y := 1) key
  simp only [Units.val_mk0]
  rw [← this]; ring

end HilbertGaloisRepresentation.RationalSimilitudes
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
open AutomorphicRepresentationsGL (RP reE)
open scoped Topology
namespace HilbertGaloisRepresentation.RationalSimilitudes
variable {d : CMQuaternionData}

theorem reducedNorm_pos_at_real_place (hA : QuaternionJacquetLanglands.Alg) (x : d.Q.Dˣ) (w : RP d.F) : 0 < reE w (d.Q.reducedNorm₂ x) := by
  obtain ⟨-, h1, -⟩ := hA d.F d.Q
  rw [((h1 x).2.2.2.2.1 w).1]
  have h0 : d.Q.φ w x ≠ 0 := (map_ne_zero_iff _ (d.Q.φ w).injective).2 x.ne_zero
  exact lt_of_le_of_ne (Quaternion.normSq_nonneg) (Ne.symm (mt Quaternion.normSq_eq_zero.1 h0))

theorem pos_of (hA : QuaternionJacquetLanglands.Alg) (x : d.Q.Dˣ) (z : d.Kˣ) (r : ℚ)
    (h : algebraMap d.F d.K (d.Q.reducedNorm₂ x) * (z * star (z : d.K)) = r) : 0 < r := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace d.K) := inferInstance
  set φ := w.embedding
  set ψ : d.F →+* ℂ := φ.comp (algebraMap d.F d.K) with hψ
  have hre : ComplexEmbedding.IsReal ψ := IsTotallyReal.complexEmbedding_isReal ψ
  let wF : RP d.F := ⟨InfinitePlace.mk ψ, InfinitePlace.isReal_mk_iff.2 hre⟩
  have hE : ((reE wF (d.Q.reducedNorm₂ x) : ℝ) : ℂ) = ψ (d.Q.reducedNorm₂ x) := by
    refine (InfinitePlace.embedding_of_isReal_apply wF.2 _).trans ?_
    rcases InfinitePlace.embedding_mk_eq ψ with e | e
    · change (InfinitePlace.mk ψ).embedding _ = _; rw [e]
    · change (InfinitePlace.mk ψ).embedding _ = _; rw [e, ComplexEmbedding.isReal_iff.1 hre]
  have h2 := congrArg φ h
  rw [map_mul, map_mul, map_ratCast] at h2
  change ψ (d.Q.reducedNorm₂ x) * (φ z * φ (IsCMField.complexConj d.K z)) = _ at h2
  rw [IsCMField.complexEmbedding_complexConj, Complex.mul_conj, ← hE] at h2
  have h3 : reE wF (d.Q.reducedNorm₂ x) * Complex.normSq (φ z) = (r : ℝ) := by exact_mod_cast h2
  have h4 : 0 < Complex.normSq (φ z) := Complex.normSq_pos.2 ((map_ne_zero_iff _ φ.injective).2 z.ne_zero)
  exact_mod_cast h3 ▸ mul_pos (reducedNorm_pos_at_real_place hA x wF) h4

def IsRationalSimilitudeForm (g : FiniteAdelicGL2 d.K) (c : ℚ) : Prop := ∃ (x : d.Q.Dˣ) (z : d.Kˣ), g.val = (z : d.K) • QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q x ∧
  algebraMap d.F d.K (d.Q.reducedNorm₂ x) * (z * star (z : d.K)) = c

theorem quaternion_nrd_one (hA : QuaternionJacquetLanglands.Alg) : d.Q.reducedNorm₂ 1 = 1 := by
  obtain ⟨-, -, -, h3, -⟩ := hA d.F d.Q
  simpa using (h3 1).2

theorem isRationalSimilitudeForm_one (hA : QuaternionJacquetLanglands.Alg) : IsRationalSimilitudeForm (1 : FiniteAdelicGL2 d.K) 1 :=
  ⟨1, 1, by simp [map_one], by simp [quaternion_nrd_one hA]⟩

theorem isRationalSimilitudeForm_mul (hA : QuaternionJacquetLanglands.Alg) {g h : FiniteAdelicGL2 d.K} {c c' : ℚ} (hg : IsRationalSimilitudeForm g c) (hh : IsRationalSimilitudeForm h c') : IsRationalSimilitudeForm (g * h) (c * c') := by
  obtain ⟨-, -, h2, -⟩ := hA d.F d.Q
  obtain ⟨x, z, e, n⟩ := hg
  obtain ⟨x', z', e', n'⟩ := hh
  refine ⟨x * x', z * z', ?_, ?_⟩
  · rw [Units.val_mul, e, e', Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul, Units.val_mul, map_mul]
  · rw [Units.val_mul, (h2 _ _).1, map_mul, Units.val_mul, star_mul', Rat.cast_mul, ← n, ← n']; ring

theorem isRationalSimilitudeForm_inv (hA : QuaternionJacquetLanglands.Alg) {g : FiniteAdelicGL2 d.K} {c : ℚ} (hg : IsRationalSimilitudeForm g c) : IsRationalSimilitudeForm g⁻¹ c⁻¹ := by
  obtain ⟨-, -, h2, -⟩ := hA d.F d.Q
  obtain ⟨x, z, e, n⟩ := hg
  refine ⟨x⁻¹, z⁻¹, ?_, ?_⟩
  · refine Units.inv_eq_of_mul_eq_one_right ?_
    have hJ : QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q x * QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q (x⁻¹ : d.Q.Dˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [e, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJ, Units.val_inv_eq_inv_val, mul_inv_cancel₀ z.ne_zero, one_smul]
  · have h1 : algebraMap d.F d.K (d.Q.reducedNorm₂ (x⁻¹ : d.Q.Dˣ)) * algebraMap d.F d.K (d.Q.reducedNorm₂ x) = 1 := by
      rw [← map_mul, ← (h2 _ _).1, Units.inv_mul, quaternion_nrd_one hA, map_one]
    rw [Units.val_inv_eq_inv_val z, star_inv₀, Rat.cast_inv, ← n, mul_inv, mul_inv, eq_inv_of_mul_eq_one_left h1]

theorem memD (hA : QuaternionJacquetLanglands.Alg) (g : G2 d) : g ∈ D2 d ↔ ∃ (x : d.Q.Dˣ) (z : d.Kˣ) (c : ℚ), 0 < c ∧
    g.1.val = (z : d.K) • (d.Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) ∧
    algebraMap d.F d.K (d.Q.reducedNorm₂ x) * (z * star (z : d.K)) = c := by
  constructor
  · intro h
    suffices H : ∃ c : ℚ, 0 < c ∧ IsRationalSimilitudeForm g.1 c by
      obtain ⟨c, hc, x, z, e, n⟩ := H
      exact ⟨x, z, c, hc, e, n⟩
    induction h using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨x, z, r, e, n⟩ := dec hA g hg
      exact ⟨r, pos_of hA x z r n, x, z, e, n⟩
    | one => exact ⟨1, one_pos, isRationalSimilitudeForm_one hA⟩
    | mul g h _ _ hg hh =>
      obtain ⟨c, hc, f⟩ := hg
      obtain ⟨c', hc', f'⟩ := hh
      exact ⟨c * c', mul_pos hc hc', isRationalSimilitudeForm_mul hA f f'⟩
    | inv g _ hg =>
      obtain ⟨c, hc, f⟩ := hg
      exact ⟨c⁻¹, inv_pos.2 hc, isRationalSimilitudeForm_inv hA f⟩
  · rintro ⟨x, z, c, -, e, -⟩
    refine Subgroup.subset_closure ?_
    change g.1.val ∈ QuaternionSpan d
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

end HilbertGaloisRepresentation.RationalSimilitudes

namespace HilbertGaloisRepresentation.RationalSimilitudes
variable {d : CMQuaternionData}

def rho (c : ℚ) (hc : c ≠ 0) : (RationalFiniteAdeles d.K)ˣ where
  val := ⟨algebraMap d.K (Ad d.K) (c : d.K), UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem c⟩
  inv := ⟨algebraMap d.K (Ad d.K) ((c⁻¹ : ℚ) : d.K), UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem c⁻¹⟩
  val_inv := Subtype.ext (by simp [← map_mul, hc])
  inv_val := Subtype.ext (by simp [← map_mul, hc])

theorem S2_of_fix {g : FiniteAdelicGL2 d.K} {ν : (RationalFiniteAdeles d.K)ˣ} (h1 : GeneralLinearGroup.map d.C.c.toRingHom g = g)
    (h2 : GeneralLinearGroup.det g = rationalIdeleInclusion ν) : S2 d g ν := by
  change GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (GeneralLinearGroup.map d.C.c.toRingHom g))⁻¹ *
    GeneralLinearGroup.map d.C.c.toRingHom g * sc (rationalIdeleInclusion ν) = _
  rw [h1, h2, mul_assoc, ← sc_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem nu_form (hA : QuaternionJacquetLanglands.Alg) {g : G2 d} {c : ℚ} (h : IsRationalSimilitudeForm g.1 c) :
    ((nu g : RationalFiniteAdeles d.K) : FiniteAdeles₄ d.K) = algebraMap d.K (FiniteAdeles₄ d.K) (c : d.K) := by
  obtain ⟨x, z, e, n⟩ := h
  have key := adj_S2 (S2_nu g)
  rw [e, map_c_smul, map_c_J, adjugate_smul_fin_two_adele, scal_eq, Matrix.smul_mul, Matrix.mul_smul, adjugate_mul, det_J hA,
    algebraMap_smul, smul_smul, smul_smul] at key
  have h3 := congrFun (congrFun key 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Algebra.smul_def, mul_one, Algebra.algebraMap_self,
    RingHom.id_apply] at h3
  rw [← h3, ← n]; congr 1; ring

theorem elt (hA : QuaternionJacquetLanglands.Alg) (hE : QuaternionJacquetLanglands.CMExtensionsEmbedInQuaternion) {c : ℚ} (hc : 0 < c) : ∃ δ ∈ D2 d, nu δ = rho c hc.ne' := by
  obtain ⟨-, h1, -, h3, -⟩ := hA d.F d.Q
  have hr : ∀ w : RP d.F, reE w ((0 : d.F) ^ 2 - 4 * (c : d.F)) < 0 := fun w => by
    have : reE w (c : d.F) = (c : ℝ) := map_ratCast _ c
    rw [map_sub, map_pow, map_mul, this, map_zero, map_ofNat]
    have : (0 : ℝ) < c := by exact_mod_cast hc
    linarith
  obtain ⟨x₀, -, hn⟩ := hE d.F d.Q 0 c hr
  have x0 : x₀ ≠ 0 := by
    rintro rfl
    have := (h3 0).2
    rw [map_zero] at this
    rw [this] at hn
    have hc' : (c : d.F) ≠ 0 := by exact_mod_cast hc.ne'
    exact hc' (by rw [← hn]; simp)
  let x : d.Q.Dˣ := Units.mk0 x₀ x0
  let g₀ : FiniteAdelicGL2 d.K := QuaternionJacquetLanglands.bc d.F d.K (d.Q.u x)
  have hv : g₀.val = QuaternionJacquetLanglands.IdelicHilbertNinety.J d.K d.Q x₀ := rfl
  have hS : S2 d g₀ (rho c hc.ne') := S2_of_fix (QuaternionJacquetLanglands.IdelicHilbertNinety.map_conj_baseChange d.C _) (Units.ext (by
    change g₀.val.det = _
    rw [hv, det_J hA, hn, map_ratCast (algebraMap d.F d.K) c]; rfl))
  refine ⟨⟨g₀, mem_G2.2 ⟨_, hS⟩⟩, Subgroup.subset_closure ?_, nu_eq hS⟩
  exact Submodule.subset_span ⟨x₀, rfl⟩

theorem nu_dec (ν : (RationalFiniteAdeles d.K)ˣ) : ∃ (c : ℚ) (hc : 0 < c) (e : (RationalFiniteAdeles d.K)ˣ), ν = rho c hc.ne' * e ∧
    ∀ u : Pl d.K, Valued.v (((e : RationalFiniteAdeles d.K) : Ad d.K) u) = 1 := by
  obtain ⟨q, q0, hq⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.exists_rat_valuation_eq_rationalFiniteAdeles_unit ν
  have hc : 0 < |q| := abs_pos.2 q0
  refine ⟨|q|, hc, (rho |q| hc.ne')⁻¹ * ν, by group, fun u => ?_⟩
  have h1 : (((((rho |q| hc.ne')⁻¹ * ν : (RationalFiniteAdeles d.K)ˣ) : RationalFiniteAdeles d.K) : Ad d.K)) u =
      ((|q|⁻¹ : ℚ) : Ew d.K u) * (((ν : RationalFiniteAdeles d.K) : Ad d.K)) u := by
    change (algebraMap d.K (Ad d.K) ((|q|⁻¹ : ℚ) : d.K) * ((ν : RationalFiniteAdeles d.K) : Ad d.K)) u = _
    rw [ad_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply]
  have h2 : Valued.v ((|q| : ℚ) : Ew d.K u) = Valued.v (q : Ew d.K u) := by
    rcases abs_choice q with h | h <;> rw [h]
    rw [Rat.cast_neg, Valuation.map_neg]
  have q0' : (q : Ew d.K u) ≠ 0 := by exact_mod_cast q0
  have v0 : Valued.v (q : Ew d.K u) ≠ 0 := (Valuation.ne_zero_iff _).2 q0'
  rw [h1, map_mul, hq, Rat.cast_inv, map_inv₀, h2, inv_mul_cancel₀ v0]

end HilbertGaloisRepresentation.RationalSimilitudes
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
open AutomorphicRepresentationsGL (RP reE)
open scoped Topology
namespace HilbertGaloisRepresentation.RationalSimilitudes
variable {d : CMQuaternionData}

theorem fin_T (K' : Subgroup (G2 d)) (ho : IsOpen (K' : Set (G2 d))) : ∃ T : Finset (RationalFiniteAdeles d.K)ˣ,
    ∀ e : (RationalFiniteAdeles d.K)ˣ, (∀ u : Pl d.K, Valued.v (((e : RationalFiniteAdeles d.K) : Ad d.K) u) = 1) → ∃ τ ∈ T, dgG (τ⁻¹ * e) ∈ K' := by
  obtain ⟨O, hO, hOK⟩ := isOpen_induced_iff.1 ho
  have hK : ∀ g : G2 d, g.1 ∈ O ↔ g ∈ K' := fun g => by
    rw [← SetLike.mem_coe, ← hOK]; rfl
  have hQ : IsClosed (RationalFiniteAdeles d.K : Set (Ad d.K)) := Subring.isClosed_topologicalClosure _
  let QR : Set (Ad d.K)ˣ := {u | (u : Ad d.K) ∈ RationalFiniteAdeles d.K ∧ ((u⁻¹ : (Ad d.K)ˣ) : Ad d.K) ∈ RationalFiniteAdeles d.K}
  have hcl : IsClosed QR := (hQ.preimage Units.continuous_val).inter (hQ.preimage Units.continuous_coe_inv)
  have hc : IsCompact (UnitarySimilitudeShimura.AdelicSimilitudeGroup.IntegralIdeles d.K ∩ QR) := UnitarySimilitudeShimura.AdelicSimilitudeGroup.isCompact_Uh.inter_right hcl
  let U : (Ad d.K)ˣ → Set (Ad d.K)ˣ := fun x => {y | dg (x⁻¹ * y) ∈ O}
  have hU : ∀ x ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.IntegralIdeles d.K ∩ QR, U x ∈ nhds x := fun x _ => by
    refine (hO.preimage (continuous_dg₂.comp (continuous_const.mul continuous_id))).mem_nhds ?_
    change dg (x⁻¹ * x) ∈ O
    rw [inv_mul_cancel, map_one]
    exact (hK 1).2 (one_mem _)
  obtain ⟨t, ht, hcov⟩ := hc.elim_nhds_subcover U hU
  have hf : ∀ x, x ∈ QR → ∃ e : (RationalFiniteAdeles d.K)ˣ, rationalIdeleInclusion e = x := fun x h =>
    ⟨⟨⟨x, h.1⟩, ⟨_, h.2⟩, Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩, Units.ext rfl⟩
  choose! f hf' using hf
  refine ⟨t.image f, fun e he => ?_⟩
  have h1 : rationalIdeleInclusion e ∈ UnitarySimilitudeShimura.AdelicSimilitudeGroup.IntegralIdeles d.K ∩ QR := ⟨fun v => he v, (e : RationalFiniteAdeles d.K).2, ((e⁻¹ : (RationalFiniteAdeles d.K)ˣ) : RationalFiniteAdeles d.K).2⟩
  obtain ⟨x, hx, hxU⟩ := Set.mem_iUnion₂.1 (hcov h1)
  refine ⟨f x, Finset.mem_image_of_mem _ hx, (hK _).1 ?_⟩
  have e1 : (dgG ((f x)⁻¹ * e)).1 = dg (x⁻¹ * rationalIdeleInclusion e) := by
    have e0 : rationalIdeleInclusion ((f x)⁻¹ * e) = (rationalIdeleInclusion (f x))⁻¹ * rationalIdeleInclusion e := by simp only [rationalIdeleInclusion, map_mul, map_inv]
    rw [val_dgG_eq_dg_qu, e0, hf' x (ht x hx).2]
  rw [e1]; exact hxU

theorem iU_mem_D2 {u : QuaternionJacquetLanglands.U2 d.C} (h : u ∈ d.Δ) : iU u ∈ D2 d :=
  (Subgroup.closure_le ((D2 d).comap iU)).2 (fun _ hu => Subgroup.subset_closure hu) h

def ConjugationStableSubgroup (K' : Subgroup (G2 d)) (T : Finset (RationalFiniteAdeles d.K)ˣ) : Subgroup (QuaternionJacquetLanglands.U2 d.C) where
  carrier := {u | ∀ τ ∈ T, (dgG τ)⁻¹ * iU u * dgG τ ∈ K'}
  one_mem' := fun τ _ => by simp [one_mem]
  mul_mem' := fun {a b} ha hb τ hτ => by
    have := K'.mul_mem (ha τ hτ) (hb τ hτ)
    rw [map_mul]; convert this using 1; group
  inv_mem' := fun {a} ha τ hτ => by
    have := K'.inv_mem (ha τ hτ)
    rw [map_inv]; convert this using 1; group

theorem isOpen_Uc {K' : Subgroup (G2 d)} (ho : IsOpen (K' : Set (G2 d))) (T : Finset (RationalFiniteAdeles d.K)ˣ) :
    IsOpen (ConjugationStableSubgroup K' T : Set (QuaternionJacquetLanglands.U2 d.C)) := by
  have : (ConjugationStableSubgroup K' T : Set (QuaternionJacquetLanglands.U2 d.C)) = ⋂ τ ∈ T, (fun u => (dgG τ)⁻¹ * iU u * dgG τ) ⁻¹' (K' : Set (G2 d)) := by
    ext u; simp [ConjugationStableSubgroup]
  rw [this]
  exact isOpen_biInter_finset fun τ _ => ho.preimage ((continuous_const.mul continuous_iU).mul continuous_const)

theorem f1 (hA : QuaternionJacquetLanglands.Alg) (hE : QuaternionJacquetLanglands.CMExtensionsEmbedInQuaternion) (K : HilbertGaloisRepresentation.A.AdelicUnitaryGroupFacts d) (K' : Subgroup (G2 d)) (ho : IsOpen (K' : Set (G2 d))) :
    ∃ X : Finset (G2 d), ∀ x, ∃ γ ∈ D2 d, ∃ a ∈ X, ∃ b ∈ K', x = γ * a * b := by
  obtain ⟨T, hT⟩ := fin_T K' ho
  obtain ⟨Y, hY⟩ := K.cls (ConjugationStableSubgroup K' T) (isOpen_Uc ho T)
  refine ⟨(Y ×ˢ T).image fun p => iU p.1 * dgG p.2, fun g => ?_⟩
  obtain ⟨c, hc, e, hν, he⟩ := nu_dec (nu g)
  obtain ⟨τ, hτ, hv⟩ := hT e he
  obtain ⟨δ₀, hδ₀, hn⟩ := elt (d := d) hA hE hc
  set v := τ⁻¹ * e
  set h : G2 d := δ₀⁻¹ * g * (dgG v)⁻¹ * (dgG τ)⁻¹ with hh
  have h1 : nu h = 1 := by
    simp only [hh, map_mul, map_inv, nu_dgG_eq_self, hν, hn, v]; group
  obtain ⟨δ', hδ', y, hy, u, hu, e1⟩ := hY ⟨h.1, (nu_one_iff h).1 h1⟩
  have e2 : h = iU δ' * iU y * iU u := by
    rw [← map_mul, ← map_mul, ← e1]; rfl
  refine ⟨δ₀ * iU δ', (D2 d).mul_mem hδ₀ (iU_mem_D2 hδ'), iU y * dgG τ,
    Finset.mem_image.2 ⟨(y, τ), Finset.mem_product.2 ⟨hy, hτ⟩, rfl⟩,
    (dgG τ)⁻¹ * iU u * dgG τ * dgG v, K'.mul_mem (hu τ hτ) hv, ?_⟩
  calc g = δ₀ * h * dgG τ * dgG v := by rw [hh]; group
    _ = _ := by rw [e2]; group

end HilbertGaloisRepresentation.RationalSimilitudes

namespace HilbertGaloisRepresentation.RationalSimilitudes
variable {d : CMQuaternionData}

abbrev nA (g : G2 d) : Ad d.K := ((nu g : RationalFiniteAdeles d.K) : Ad d.K)

theorem continuous_nA : Continuous (nA (d := d)) := by
  have h1 : Continuous fun g : G2 d => g.1.val := Units.continuous_val.comp continuous_subtype_val
  have h2 : Continuous fun g : G2 d => (g.1.val.map d.C.c).adjugate * g.1.val :=
    ((h1.matrix_map (cont_c d.C)).matrix_adjugate).mul h1
  convert h2.matrix_elem 0 0 using 2 with g
  rw [adj_S2 (S2_nu g)]; simp [Matrix.scalar_apply]

theorem similitudeNorm_mul (g h : G2 d) : nA (g * h) = nA g * nA h := by simp [nA, map_mul]

theorem similitudeNorm_one : nA (1 : G2 d) = 1 := by simp [nA]

theorem nu_one_of {g : G2 d} (h : nA g = 1) : nu g = 1 := Units.ext (Subtype.ext h)

theorem nu_closed : IsClosed {g : G2 d | nA g = 1} := isClosed_eq continuous_nA continuous_const

theorem sphere_open (u : Pl d.K) : IsOpen {x : Ew d.K u | Valued.v x = 1} := by
  refine isOpen_iff_mem_nhds.2 fun c hc => ?_
  have hb : IsOpen {y : Ew d.K u | Valued.v (y - c) < 1} :=
    (UnitarySimilitudeShimura.AdelicSimilitudeGroup.ball_open u).preimage (continuous_id.sub continuous_const)
  refine Filter.mem_of_superset (hb.mem_nhds (by simp)) fun y hy => ?_
  have h1 : Valued.v (y - c) < Valued.v c := by rw [show Valued.v c = 1 from hc]; exact hy
  have := Valuation.map_add_eq_of_lt_left _ h1
  rw [add_sub_cancel] at this
  exact this.trans hc

def UnitSimilitudeSubgroup (u : Pl d.K) : Subgroup (G2 d) where
  carrier := {g | Valued.v (nA g u) = 1}
  one_mem' := by
    change Valued.v (nA (1 : G2 d) u) = 1
    rw [similitudeNorm_one]; exact map_one Valued.v
  mul_mem' := fun {a b} ha hb => by
    change Valued.v (nA (a * b) u) = 1
    rw [similitudeNorm_mul, ad_mul, map_mul, show Valued.v (nA a u) = 1 from ha, show Valued.v (nA b u) = 1 from hb, one_mul]
  inv_mem' := fun {a} ha => by
    have h1 : nA a⁻¹ * nA a = 1 := by rw [← similitudeNorm_mul, inv_mul_cancel, similitudeNorm_one]
    have h2 := congrArg (fun x : Ad d.K => Valued.v (x u)) h1
    simp only [ad_mul, map_mul] at h2
    rw [show Valued.v (nA a u) = 1 from ha, mul_one] at h2
    exact h2.trans (map_one Valued.v)

theorem isOpen_Zu (u : Pl d.K) : IsOpen (UnitSimilitudeSubgroup (d := d) u : Set (G2 d)) :=
  (sphere_open u).preimage ((cont_eval u).comp continuous_nA)

theorem similitudeNorm_pow (g : G2 d) (n : ℕ) : nA (g ^ n) = nA g ^ n := by
  induction n with
  | zero => simp [similitudeNorm_one]
  | succ n ih => rw [pow_succ, similitudeNorm_mul, ih, pow_succ]

theorem rat_one {c : ℚ} (hc : 0 < c) (h : ∀ u : Pl d.K, Valued.v ((c : d.K) : Ew d.K u) = 1) : c = 1 := by
  have hv : ∀ u : Pl d.K, u.valuation d.K (c : d.K) = 1 := fun u => by
    rw [← v_alg]; exact h u
  have hv' : ∀ u : Pl d.K, u.valuation d.K ((c⁻¹ : ℚ) : d.K) = 1 := fun u => by
    rw [Rat.cast_inv, map_inv₀, hv, inv_one]
  obtain ⟨m, rfl⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_int (k := d.K) (UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_of_val hv)
  obtain ⟨m', hm'⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_int (k := d.K) (UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_of_val hv')
  have m0 : (m : ℚ) ≠ 0 := hc.ne'
  have h1 : m * m' = 1 := by
    have : (m : ℚ) * m' = 1 := by rw [← hm', mul_inv_cancel₀ m0]
    exact_mod_cast this
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h1) with e | e
  · simp [e]
  · rw [e] at hc; norm_num at hc

theorem nu_rat_one {K' : Subgroup (G2 d)} (hK : IsCompact (K' : Set (G2 d))) {b : G2 d} (hb : b ∈ K') {c : ℚ}
    (hc : 0 < c) (h : nA b = algebraMap d.K (Ad d.K) (c : d.K)) : c = 1 := by
  refine rat_one (d := d) hc fun u => ?_
  have : CompactSpace K' := isCompact_iff_compactSpace.1 hK
  have hfin : Finite (K' ⧸ (UnitSimilitudeSubgroup (d := d) u).subgroupOf K') :=
    Subgroup.quotient_finite_of_isOpen _ ((isOpen_Zu u).preimage continuous_subtype_val)
  have hi : ((UnitSimilitudeSubgroup (d := d) u).subgroupOf K').index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi ⟨b, hb⟩
  have h1 : Valued.v (nA (b ^ n) u) = 1 := hn
  rw [similitudeNorm_pow, h, ← map_pow, ← Rat.cast_pow, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply, Rat.cast_pow, map_pow] at h1
  have h2 : Valued.v ((c : d.K) : Ew d.K u) = Valued.v (c : Ew d.K u) := by
    rw [← UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply]; rfl
  rw [h2]
  exact (pow_eq_one_iff.1 h1).resolve_right n0.ne'

end HilbertGaloisRepresentation.RationalSimilitudes
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
open AutomorphicRepresentationsGL (RP reE)
open scoped Topology
namespace HilbertGaloisRepresentation.RationalSimilitudes
variable {d : CMQuaternionData}

def ConjugateLevelInUnitary (K' : Subgroup (G2 d)) (σ : G2 d) : Subgroup (QuaternionJacquetLanglands.U2 d.C) :=
  K'.comap ((MulAut.conj σ⁻¹).toMonoidHom.comp iU)

theorem mem_Wc_iff_conj_mem {K' : Subgroup (G2 d)} {σ : G2 d} {u : QuaternionJacquetLanglands.U2 d.C} : u ∈ ConjugateLevelInUnitary K' σ ↔ σ⁻¹ * iU u * σ ∈ K' := by
  simp [ConjugateLevelInUnitary, Subgroup.mem_comap]

theorem isInducing_iU : Topology.IsInducing (iU (d := d)) :=
  Topology.IsInducing.of_comp continuous_iU continuous_subtype_val Topology.IsInducing.subtypeVal

theorem nA_iU_eq_one (u : QuaternionJacquetLanglands.U2 d.C) : nA (iU u) = 1 := by
  have : nu (iU u) = 1 := (nu_one_iff _).2 u.2
  simp [nA, this]

theorem isOpen_Wc₂ {K' : Subgroup (G2 d)} (ho : IsOpen (K' : Set (G2 d))) (σ : G2 d) :
    IsOpen (ConjugateLevelInUnitary K' σ : Set (QuaternionJacquetLanglands.U2 d.C)) := by
  have : (ConjugateLevelInUnitary K' σ : Set (QuaternionJacquetLanglands.U2 d.C)) = (fun u => σ⁻¹ * iU u * σ) ⁻¹' (K' : Set (G2 d)) := by
    ext u; exact mem_Wc_iff_conj_mem
  rw [this]
  exact ho.preimage ((continuous_const.mul continuous_iU).mul continuous_const)

theorem isCompact_Wc {K' : Subgroup (G2 d)} (hK : IsCompact (K' : Set (G2 d))) (σ : G2 d) :
    IsCompact (ConjugateLevelInUnitary K' σ : Set (QuaternionJacquetLanglands.U2 d.C)) := by
  rw [isInducing_iU.isCompact_iff]
  have : iU '' (ConjugateLevelInUnitary K' σ : Set (QuaternionJacquetLanglands.U2 d.C)) = ((fun k => σ * k * σ⁻¹) '' (K' : Set (G2 d))) ∩ {g | nA g = 1} := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨_, mem_Wc_iff_conj_mem.1 hu, by group⟩, nA_iU_eq_one u⟩
    · rintro ⟨⟨k, hk, rfl⟩, h⟩
      refine ⟨⟨_, (nu_one_iff _).1 (nu_one_of h)⟩, mem_Wc_iff_conj_mem.2 ?_, Subtype.ext rfl⟩
      have e : iU ⟨(σ * k * σ⁻¹).1, (nu_one_iff _).1 (nu_one_of h)⟩ = σ * k * σ⁻¹ := Subtype.ext rfl
      have e2 : σ⁻¹ * (σ * k * σ⁻¹) * σ = k := by group
      rw [e, e2]; exact hk
  rw [this]
  exact (hK.image ((continuous_const.mul continuous_id).mul continuous_const)).inter_right nu_closed

theorem Δ_of (hA : QuaternionJacquetLanglands.Alg) {u : QuaternionJacquetLanglands.U2 d.C} (h : iU u ∈ D2 d) : u ∈ d.Δ := by
  obtain ⟨x, z, c, -, e, -⟩ := (memD hA _).1 h
  refine Subgroup.subset_closure ?_
  change u.1.val ∈ QuaternionSpan d
  rw [show u.1.val = (iU u).1.val from rfl, e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

theorem nu_of_D2 (hA : QuaternionJacquetLanglands.Alg) {K' : Subgroup (G2 d)} (hK : IsCompact (K' : Set (G2 d))) {b : G2 d} (hb : b ∈ K')
    {x : G2 d} (hδ : x * b * x⁻¹ ∈ D2 d) : nu b = 1 := by
  obtain ⟨y, z, c, hc, e, n⟩ := (memD hA _).1 hδ
  have hn := nu_form hA (g := x * b * x⁻¹) (c := c) ⟨y, z, e, n⟩
  have h1 : nu (x * b * x⁻¹) = nu b := by
    rw [map_mul, map_mul, map_inv, mul_comm (nu x), mul_assoc, mul_inv_cancel, mul_one]
  rw [h1] at hn
  have := nu_rat_one hK hb hc hn
  subst this
  exact nu_one_of (by simpa [nA] using hn)

theorem f2 (hA : QuaternionJacquetLanglands.Alg) (K : HilbertGaloisRepresentation.A.AdelicUnitaryGroupFacts d) {K' : Subgroup (G2 d)} (hK : IsCompact (K' : Set (G2 d))) (x : G2 d) :
    {b | b ∈ K' ∧ x * b * x⁻¹ ∈ D2 d}.Finite := by
  set σ := dgG (nu x) with hσ
  have hxσ : nu (x * σ⁻¹) = 1 := by simp [hσ, map_mul, map_inv, nu_dgG_eq_self]
  let h₀ : QuaternionJacquetLanglands.U2 d.C := ⟨(x * σ⁻¹).1, (nu_one_iff _).1 hxσ⟩
  have hh : iU h₀ = x * σ⁻¹ := Subtype.ext rfl
  refine ((K.fin (ConjugateLevelInUnitary K' σ) (isCompact_Wc hK σ) h₀).image fun u => σ⁻¹ * iU u * σ).subset ?_
  rintro b ⟨hb, hδ⟩
  have hb1 := nu_of_D2 hA hK hb hδ
  have hu : nu (σ * b * σ⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, hb1, mul_one, mul_inv_cancel]
  let u₀ : QuaternionJacquetLanglands.U2 d.C := ⟨(σ * b * σ⁻¹).1, (nu_one_iff _).1 hu⟩
  have hu₀ : iU u₀ = σ * b * σ⁻¹ := Subtype.ext rfl
  have e1 : σ⁻¹ * iU u₀ * σ = b := by rw [hu₀]; group
  refine ⟨u₀, ⟨mem_Wc_iff_conj_mem.2 (e1.symm ▸ hb), Δ_of hA ?_⟩, e1⟩
  have e2 : iU (h₀ * u₀ * h₀⁻¹) = x * b * x⁻¹ := by
    rw [map_mul, map_mul, map_inv, hh, hu₀]; group
  rw [e2]; exact hδ

end HilbertGaloisRepresentation.RationalSimilitudes

namespace HilbertGaloisRepresentation.RationalSimilitudes
variable {d : CMQuaternionData}

theorem cpt_int {A : Set (Ad d.K)} (hA : IsCompact A) : ∃ S : Finset (Pl d.K), ∀ a ∈ A, ∀ u ∉ S, Valued.v (a u) ≤ 1 := by
  let U : Ad d.K → Set (Ad d.K) := fun a => {y | ∀ w, Valued.v ((y - a) w) ≤ 1}
  have hU : ∀ a ∈ A, U a ∈ 𝓝 a := fun a _ => by
    refine (hat_open.preimage (continuous_id.sub continuous_const)).mem_nhds ?_
    intro w
    change Valued.v ((a - a : Ad d.K) w) ≤ 1
    rw [sub_self]
    exact (map_zero Valued.v).le.trans zero_le_one
  obtain ⟨t, -, hcov⟩ := hA.elim_nhds_subcover U hU
  refine ⟨t.biUnion fun a => (ad_ae a).toFinset, fun b hb u hu => ?_⟩
  obtain ⟨a, ha, hba⟩ := Set.mem_iUnion₂.1 (hcov hb)
  have h1 : Valued.v (a u) ≤ 1 := by
    by_contra h
    exact hu (Finset.mem_biUnion.2 ⟨a, ha, (ad_ae a).mem_toFinset.2 h⟩)
  have h2 : b u = (b - a) u + a u := by rw [ad_sub]; ring
  rw [h2]
  exact Valuation.map_add_le _ (hba u) h1

theorem inv_ent (g : G2 d) (u : Pl d.K) (i j : Fin 2) : (((g.1)⁻¹).val i j) u = ((p2 d u g)⁻¹).val i j := by
  rw [← map_inv]; rfl

theorem one_u (u : Pl d.K) (i j : Fin 2) :
    ((1 : Matrix (Fin 2) (Fin 2) (Ad d.K)) i j) u = (1 : Matrix (Fin 2) (Fin 2) (Ew d.K u)) i j := by
  by_cases e : i = j
  · subst e; simp only [Matrix.one_apply_eq]; rfl
  · simp only [Matrix.one_apply_ne e]; rfl

theorem K_int {K' : Subgroup (G2 d)} (hK : IsCompact (K' : Set (G2 d))) :
    ∃ S : Finset (Pl d.K), ∀ g ∈ K', ∀ u ∉ S, p2 d u g ∈ KOs u 2 := by
  have c1 : ∀ p : Fin 2 × Fin 2, Continuous fun g : G2 d => g.1.val p.1 p.2 := fun p =>
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _
  have c2 : ∀ p : Fin 2 × Fin 2, Continuous fun g : G2 d => ((g.1)⁻¹).val p.1 p.2 := fun p =>
    (Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)).matrix_elem _ _
  have hc : IsCompact (⋃ p : Fin 2 × Fin 2, ((fun g : G2 d => g.1.val p.1 p.2) '' (K' : Set (G2 d)) ∪
      (fun g : G2 d => ((g.1)⁻¹).val p.1 p.2) '' (K' : Set (G2 d)))) :=
    isCompact_iUnion fun p => (hK.image (c1 p)).union (hK.image (c2 p))
  obtain ⟨S, hS⟩ := cpt_int hc
  refine ⟨S, fun g hg u hu => Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · exact hS _ (Set.mem_iUnion.2 ⟨(i, j), Or.inl ⟨g, hg, rfl⟩⟩) u hu
  · rw [← inv_ent]
    exact hS _ (Set.mem_iUnion.2 ⟨(i, j), Or.inr ⟨g, hg, rfl⟩⟩) u hu

theorem exists_finset_integral_matrix_mem_nhds_one {W : Set (Matrix (Fin 2) (Fin 2) (Ad d.K))} (hW : W ∈ 𝓝 1) : ∃ F : Finset (Pl d.K), ∀ X : Matrix (Fin 2) (Fin 2) (Ad d.K),
    (∀ u ∈ F, ∀ i j, (X - 1) i j u = 0) → (∀ u i j, Valued.v ((X - 1) i j u) ≤ 1) → X ∈ W := by
  let Ψ : (Fin 2 × Fin 2 → Ad d.K) → Matrix (Fin 2) (Fin 2) (Ad d.K) := fun f => 1 + Matrix.of fun i j => f (i, j)
  have hΨ : Continuous Ψ := continuous_const.add (continuous_matrix fun i j => continuous_apply (i, j))
  have h0 : Ψ 0 = 1 := by ext i j : 2; simp [Ψ]
  have : Ψ ⁻¹' W ∈ 𝓝 (0 : Fin 2 × Fin 2 → Ad d.K) := hΨ.continuousAt.preimage_mem_nhds (by rw [h0]; exact hW)
  rw [nhds_pi, Filter.mem_pi] at this
  obtain ⟨I, -, t, ht, hsub⟩ := this
  obtain ⟨F, hF⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.exists_finset_integral_mem_of_mem_nhds_zero (Filter.iInter_mem.2 fun p => ht p)
  refine ⟨F, fun X h1 h2 => ?_⟩
  have e : X = Ψ fun p => (X - 1) p.1 p.2 := by ext i j : 2; simp [Ψ]
  rw [e]
  exact hsub fun p _ => Set.mem_iInter.1 (hF _ (fun u hu => h1 u hu _ _) fun u => h2 u _ _) p

theorem isInd : Topology.IsInducing fun x : G2 d => (x.1.val, ((x.1)⁻¹).val) := by
  have h1 := Units.isInducing_embedProduct (M := Matrix (Fin 2) (Fin 2) (Ad d.K))
  have h2 := Topology.IsInducing.subtypeVal (t := (G2 d : Set (FiniteAdelicGL2 d.K)))
  have h3 : Topology.IsInducing (Prod.map (id : Matrix (Fin 2) (Fin 2) (Ad d.K) → _) MulOpposite.unop) :=
    ((Homeomorph.refl (Matrix (Fin 2) (Fin 2) (Ad d.K))).prodCongr
      (MulOpposite.opHomeomorph (M := Matrix (Fin 2) (Fin 2) (Ad d.K))).symm).isInducing
  exact h3.comp (h1.comp h2)

theorem diff_int {x : Matrix (Fin 2) (Fin 2) (Ad d.K)} {u : Pl d.K} (h : ∀ i j, Valued.v (x i j u) ≤ 1) (i j : Fin 2) :
    Valued.v ((x - 1) i j u) ≤ 1 := by
  have h1 : Valued.v (((1 : Matrix (Fin 2) (Fin 2) (Ad d.K)) i j) u) ≤ 1 := by
    by_cases e : i = j
    · subst e; simp only [Matrix.one_apply_eq]; exact (map_one Valued.v).le
    · simp only [Matrix.one_apply_ne e]; exact (map_zero Valued.v).le.trans zero_le_one
  rw [Matrix.sub_apply, ad_sub]
  exact Valuation.map_sub_le _ (h i j) h1

theorem mem_open_subgroup_of_one_on_finset_of_integral {K' : Subgroup (G2 d)} (ho : IsOpen (K' : Set (G2 d))) : ∃ F : Finset (Pl d.K), ∀ g : G2 d,
    (∀ u ∈ F, p2 d u g = 1) → (∀ u, UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (p2 d u g).val ∧ UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ ((p2 d u g)⁻¹).val) → g ∈ K' := by
  have h := ho.mem_nhds K'.one_mem
  rw [isInd.nhds_eq_comap, Filter.mem_comap] at h
  obtain ⟨S, hS, hsub⟩ := h
  simp only [OneMemClass.coe_one, Units.val_one, inv_one] at hS
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hS
  obtain ⟨A, hA, B, hB, hAB⟩ := hS
  obtain ⟨F₁, h₁⟩ := exists_finset_integral_matrix_mem_nhds_one hA
  obtain ⟨F₂, h₂⟩ := exists_finset_integral_matrix_mem_nhds_one hB
  refine ⟨F₁ ∪ F₂, fun g h1 h2 => hsub (hAB ⟨h₁ _ (fun u hu i j => ?_) (fun u => diff_int (h2 u).1), h₂ _ (fun u hu i j => ?_) (fun u => ?_)⟩)⟩
  · have := congrArg (fun x : GLw u 2 => x.val i j) (h1 u (Finset.mem_union_left _ hu))
    rw [Matrix.sub_apply, ad_sub, one_u, sub_eq_zero]
    exact this
  · have := congrArg (fun x : GLw u 2 => (x⁻¹).val i j) (h1 u (Finset.mem_union_right _ hu))
    rw [Matrix.sub_apply, ad_sub, one_u, sub_eq_zero, inv_ent]
    simpa using this
  · exact diff_int fun i j => by rw [inv_ent]; exact (h2 u).2 i j

theorem int_scal {u : Pl d.K} {x : GLw u 2} {a : Ew d.K u} (hx : x.val = Matrix.scalar (Fin 2) a) (ha : Valued.v a = 1) :
    UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ x.val ∧ UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (x⁻¹).val := by
  have a0 : a ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [ha]; exact one_ne_zero)
  have hi : (x⁻¹).val = Matrix.scalar (Fin 2) a⁻¹ := Units.inv_eq_of_mul_eq_one_right (by
    rw [hx, ← map_mul, mul_inv_cancel₀ a0, map_one])
  have key : ∀ b : Ew d.K u, Valued.v b = 1 → UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (Matrix.scalar (Fin 2) b) := fun b hb i j => by
    by_cases e : i = j
    · subst e; simp [Matrix.scalar_apply, hb]
    · simp [Matrix.scalar_apply, e]
  exact ⟨hx ▸ key a ha, hi ▸ key _ (by rw [map_inv₀, ha, inv_one])⟩

theorem good (K : HilbertGaloisRepresentation.A.AdelicUnitaryGroupFacts d) {K' : Subgroup (G2 d)} (ho : IsOpen (K' : Set (G2 d))) (hc : IsCompact (K' : Set (G2 d))) :
    ∀ᶠ w in Filter.cofinite, SplitE d.E₀ w → IsGoodSimilitudeLevel d K' w := by
  have hg := K.good (ConjugateLevelInUnitary K' 1) ⟨isOpen_Wc₂ ho 1, isCompact_Wc hc 1⟩
  obtain ⟨S, hS⟩ := K_int hc
  obtain ⟨F, hF⟩ := mem_open_subgroup_of_one_on_finset_of_integral ho
  filter_upwards [hg, S.finite_toSet.compl_mem_cofinite, (UnitarySimilitudeShimura.AdelicSimilitudeGroup.placesOverPrimesBelow_finite F.finite_toSet).compl_mem_cofinite]
    with w h1 h2 h3 hs
  refine ⟨fun g hg => hS g hg w h2, fun i hi h hh => ?_, fun a c ha hcz => hF c (fun u hu => ?_) fun u => ?_⟩
  · let j : GLw w 2 →* QuaternionJacquetLanglands.U2 d.C := MonoidHom.codRestrict ((G2 d).subtype.comp i) _
      fun h => (S2_one_iff _).1 (hi h).2.1
    have := mem_Wc_iff_conj_mem.1 ((h1 j (UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hs) fun h => ⟨(hi h).1, (hi h).2.2⟩).2.2 h hh)
    have e : iU (j h) = i h := Subtype.ext rfl
    simpa [e] using this
  · have hn : ¬ _root_.UnitarySimilitudeShimura.Opp d.E₀ w u := fun ho => UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_notin h3 ho hu
    refine Units.ext ((hcz u).trans ?_)
    rw [if_neg hn, map_one]; rfl
  · by_cases ho' : _root_.UnitarySimilitudeShimura.Opp d.E₀ w u
    · have e := hcz u
      rw [if_pos ho'] at e
      obtain ⟨⟨p, hp, hpw, hpu⟩, -⟩ := ho'
      exact int_scal e (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_unit_same hp hpu hpw ha)
    · have e := hcz u
      rw [if_neg ho'] at e
      exact int_scal e (map_one Valued.v)

end HilbertGaloisRepresentation.RationalSimilitudes

namespace HilbertGaloisRepresentation
theorem similitudeGroupFactsForAll_of_hypotheses (hA : QuaternionJacquetLanglands.Alg) (hE : QuaternionJacquetLanglands.CMExtensionsEmbedInQuaternion) (hK : HilbertGaloisRepresentation.A.AllAdelicUnitaryGroupFacts) : SimilitudeGroupFactsForAll := fun d => {
  mem := fun _ => RationalSimilitudes.mem_G2
  memD := RationalSimilitudes.memD hA
  top := RationalSimilitudes.top
  inc := RationalSimilitudes.inc (hK d)
  cz := RationalSimilitudes.cz
  fin := fun K' ho hc => ⟨⟨RationalSimilitudes.f1 hA hE (hK d) K' ho, RationalSimilitudes.f2 hA (hK d) hc⟩, RationalSimilitudes.good (hK d) ho hc⟩ }
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Cl
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr)
theorem eG_snd_val_of_rational (δ : A.G) {b : A.B} (h : δ.1.val = 1 ⊗ₜ[d.K] b) : (t.eG δ).2.val = 1 ⊗ₜ[d.K] b := by
  rw [t.G_s]
  change pr A.B s δ.1.val = _
  rw [h]; simp [pr]
theorem p2_eG_val_of_rational (δ : A.G) {b : A.B} (h : δ.1.val = 1 ⊗ₜ[d.K] b) (u : Pl d.K) (hu : u ≠ s) (hu' : u ≠ conjPlace d.K s) :
    (p2 d u (t.eG δ).1.1).val = A.ψ u hu hu' (1 ⊗ₜ[d.K] b) := by
  rw [t.G_u δ u hu hu', TwistedShimuraCohomology.cw, h]; simp [pr]
theorem p2_val (g : G2 d) (u : Pl d.K) : (p2 d u g).val = g.1.val.map (DefiniteUnitaryGroup.ev u) := rfl
theorem eΓ_s (g : G2 d) : (t.eΓ g).2.val = g.1.val.map (DefiniteUnitaryGroup.ev s) := by rw [t.Γ_s]; rfl
theorem eΓ_u (g : G2 d) (u : Pl d.K) (hu : u ≠ s) (hu' : u ≠ conjPlace d.K s) :
    (p2 d u (t.eΓ g).1.1).val = g.1.val.map (DefiniteUnitaryGroup.ev u) := by rw [t.Γ_u g u hu hu']; rfl
theorem H_ext {h h' : H2 d s} {ν : (RationalFiniteAdeles d.K)ˣ} (e : S2 d h.1.1 ν) (e' : S2 d h'.1.1 ν)
    (hu : ∀ u, u ≠ s → u ≠ conjPlace d.K s → p2 d u h.1 = p2 d u h'.1) : h = h' := by
  refine Subtype.ext (Subtype.ext (RationalSimilitudes.ext_of_components fun u => ?_))
  by_cases h1 : u = s
  · subst h1; exact h.2.trans h'.2.symm
  by_cases h2 : u = conjPlace d.K s
  · subst h2
    have a := congrArg (SimpleTraceFormula.cp (conjPlace d.K s)) e
    have a' := congrArg (SimpleTraceFormula.cp (conjPlace d.K s)) e'
    rw [map_mul, RationalSimilitudes.cp_theta_eq_one rfl h.1.1 h.2, one_mul] at a
    rw [map_mul, RationalSimilitudes.cp_theta_eq_one rfl h'.1.1 h'.2, one_mul] at a'
    exact a.symm.trans a'
  · exact hu u h1 h2
theorem H_conj {η h h' : H2 d s} {ν : (RationalFiniteAdeles d.K)ˣ} (e : S2 d h.1.1 ν) (e' : S2 d h'.1.1 ν)
    (hu : ∀ u, u ≠ s → u ≠ conjPlace d.K s → p2 d u η.1 * p2 d u h.1 * (p2 d u η.1)⁻¹ = p2 d u h'.1) :
    η * h * η⁻¹ = h' := by
  have c : S2 d (η * h * η⁻¹ : H2 d s).1.1 ν := by
    have := RationalSimilitudes.S2_mul (RationalSimilitudes.S2_mul (RationalSimilitudes.S2_nu η.1) e) (RationalSimilitudes.S2_inv (RationalSimilitudes.S2_nu η.1))
    rwa [mul_comm (RationalSimilitudes.nu η.1), mul_inv_cancel_right] at this
  refine H_ext c e' fun u h1 h2 => ?_
  rw [← hu u h1 h2]; simp only [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv]
theorem mem_Δ (hU : A.Uni) (y : H2 d s × A.LocalAlgebraUnits) : y ∈ t.Δ ↔ ∃ (x : A.B0ˣ) (z : d.Kˣ) (c : ℚ), 0 < c ∧
    (t.eG.symm y).1.val = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x) ∧
    algebraMap d.F d.K (A.reducedNorm₂ x) * (z * star (z : d.K)) = c := by
  rw [InvolutiveAlgebraData.Tr.Δ, Subgroup.mem_map_equiv]; exact hU.2 _
theorem mem_Δ' (hK : SimilitudeGroupFacts d) (y : H2 d s × GLw s 2) : y ∈ t.Δ' ↔ ∃ (x : d.Q.Dˣ) (z : d.Kˣ) (c : ℚ), 0 < c ∧
    (t.eΓ.symm y).1.val = (z : d.K) • (d.Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) ∧
    algebraMap d.F d.K (d.Q.reducedNorm₂ x) * (z * star (z : d.K)) = c := by
  rw [InvolutiveAlgebraData.Tr.Δ', Subgroup.mem_map_equiv]; exact hK.memD _
def cu (c : ℚ) (h : c ≠ 0) : (RationalFiniteAdeles d.K)ˣ :=
  ⟨⟨algebraMap d.K (Ad d.K) (c : d.K), UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem c⟩, ⟨algebraMap d.K (Ad d.K) ((c⁻¹ : ℚ) : d.K), UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _⟩,
    Subtype.ext (by simp [← map_mul, h]), Subtype.ext (by simp [← map_mul, h])⟩
theorem val_cu_eq_algebraMap (c : ℚ) (h : c ≠ 0) : (((cu c h : (RationalFiniteAdeles d.K)ˣ) : RationalFiniteAdeles d.K) : Ad d.K) = algebraMap d.K (Ad d.K) (c : d.K) := rfl
theorem cp_theta_congr {w u : Pl d.K} (h : conjPlace d.K w = u) {g g' : FiniteAdelicGL2 d.K} (e : SimpleTraceFormula.cp w g = SimpleTraceFormula.cp w g') :
    SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C g) = SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C g') := by
  have := RationalSimilitudes.cp_theta_eq_one h (g⁻¹ * g') (by rw [map_mul, map_inv, e, inv_mul_cancel])
  rw [map_mul, map_mul, map_inv, map_inv] at this
  exact (inv_mul_eq_one.1 this)
theorem mkE (hs : conjPlace d.K s ≠ s) (T Z : FiniteAdelicGL2 d.K) : ∃ E : FiniteAdelicGL2 d.K, SimpleTraceFormula.cp s E = 1 ∧ SimpleTraceFormula.cp (conjPlace d.K s) E = SimpleTraceFormula.cp (conjPlace d.K s) Z ∧
    ∀ u, u ≠ s → u ≠ conjPlace d.K s → SimpleTraceFormula.cp u E = SimpleTraceFormula.cp u T := by
  refine ⟨T * QuaternionJacquetLanglands.localToFiniteAdelicGL2 s (SimpleTraceFormula.cp s T)⁻¹ * QuaternionJacquetLanglands.localToFiniteAdelicGL2 (conjPlace d.K s) ((SimpleTraceFormula.cp (conjPlace d.K s) T)⁻¹ * SimpleTraceFormula.cp (conjPlace d.K s) Z), ?_, ?_, fun u h1 h2 => ?_⟩
  · rw [map_mul, map_mul, QuaternionJacquetLanglands.QuaternionStrongApproximation.localComponent_localEmbedding_self₂, QuaternionJacquetLanglands.QuaternionStrongApproximation.localComponent_localEmbedding_eq_one hs.symm]; simp
  · rw [map_mul, map_mul, QuaternionJacquetLanglands.QuaternionStrongApproximation.localComponent_localEmbedding_self₂, QuaternionJacquetLanglands.QuaternionStrongApproximation.localComponent_localEmbedding_eq_one hs]; simp
  · rw [map_mul, map_mul, QuaternionJacquetLanglands.QuaternionStrongApproximation.localComponent_localEmbedding_eq_one h1, QuaternionJacquetLanglands.QuaternionStrongApproximation.localComponent_localEmbedding_eq_one h2]; simp
theorem mkS {E T : FiniteAdelicGL2 d.K} {ν : (RationalFiniteAdeles d.K)ˣ} (cs : SimpleTraceFormula.cp s E = 1) (cc : SimpleTraceFormula.cp (conjPlace d.K s) E = SimpleTraceFormula.cp (conjPlace d.K s) (RationalSimilitudes.sc (RationalSimilitudes.rationalIdeleInclusion ν)))
    (co : ∀ u, u ≠ s → u ≠ conjPlace d.K s → SimpleTraceFormula.cp u E = SimpleTraceFormula.cp u T)
    (hT : ∀ u, u ≠ s → u ≠ conjPlace d.K s → SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C T * RationalSimilitudes.sc (RationalSimilitudes.rationalIdeleInclusion ν)) = SimpleTraceFormula.cp u T) : S2 d E ν := by
  refine RationalSimilitudes.ext_of_components fun u => ?_
  by_cases h1 : u = s
  · subst h1
    have e1 : SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C E) = SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C (RationalSimilitudes.sc (RationalSimilitudes.rationalIdeleInclusion ν))) := cp_theta_congr (cPl_cPl u) cc
    have e2 : d.C.u (RationalSimilitudes.rationalIdeleInclusion ν) = RationalSimilitudes.rationalIdeleInclusion ν := Units.ext (RationalSimilitudes.adelic_conj_eq_self_of_mem_QA (ν : RationalFiniteAdeles d.K).2)
    change SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C E * RationalSimilitudes.sc (RationalSimilitudes.rationalIdeleInclusion ν)) = SimpleTraceFormula.cp u E
    have e3 : RationalSimilitudes.sc (RationalSimilitudes.rationalIdeleInclusion ν)⁻¹ * RationalSimilitudes.sc (RationalSimilitudes.rationalIdeleInclusion ν) = 1 := by
      simp only [RationalSimilitudes.sc]; rw [← map_mul, inv_mul_cancel, map_one]
    rw [map_mul, e1, ← map_mul, RationalSimilitudes.θ_sc, e2, cs, e3, map_one]
  by_cases h2 : u = conjPlace d.K s
  · subst h2
    rw [map_mul, RationalSimilitudes.cp_theta_eq_one rfl E cs, one_mul, cc]
  · have n1 : conjPlace d.K u ≠ s := fun e => h2 (by rw [← e, cPl_cPl])
    have n2 : conjPlace d.K u ≠ conjPlace d.K s := fun e => h1 (by rw [← cPl_cPl u, e, cPl_cPl])
    have e1 : SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C E) = SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C T) := cp_theta_congr (cPl_cPl u) (co _ n1 n2)
    rw [map_mul, e1, ← map_mul]
    exact (hT u h1 h2).trans (co u h1 h2).symm
theorem mkH (hs : conjPlace d.K s ≠ s) (T : FiniteAdelicGL2 d.K) (ν : (RationalFiniteAdeles d.K)ˣ)
    (hT : ∀ u, u ≠ s → u ≠ conjPlace d.K s → SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C T * RationalSimilitudes.sc (RationalSimilitudes.rationalIdeleInclusion ν)) = SimpleTraceFormula.cp u T) :
    ∃ η : H2 d s, S2 d η.1.1 ν ∧ ∀ u, u ≠ s → u ≠ conjPlace d.K s → p2 d u η.1 = SimpleTraceFormula.cp u T := by
  obtain ⟨E, cs, cc, co⟩ := mkE (s := s) hs T (RationalSimilitudes.sc (RationalSimilitudes.rationalIdeleInclusion ν))
  have hS := mkS cs cc co hT
  exact ⟨⟨⟨E, RationalSimilitudes.mem_G2.2 ⟨ν, hS⟩⟩, cs⟩, hS, co⟩
end Cl
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Cl
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s}
theorem det_smul_one_add_smul_fin_two {R : Type} [CommRing R] (a b : R) (M : Matrix (Fin 2) (Fin 2) R) :
    (a • (1 : Matrix (Fin 2) (Fin 2) R) + b • M).det = a ^ 2 + a * b * M.trace + b ^ 2 * M.det := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul]
  ring
section Q
variable (hA : QuaternionJacquetLanglands.Alg)
include hA
theorem q_tr (x : d.Q.D) : (d.Q.ι x).trace = algebraMap d.F _ (d.Q.trd x) := ((hA d.F d.Q).2.1 x).1
theorem q_det (x : d.Q.D) : (d.Q.ι x).det = algebraMap d.F _ (d.Q.reducedNorm₂ x) := ((hA d.F d.Q).2.1 x).2.1
theorem q_mul (a b : d.Q.D) : d.Q.reducedNorm₂ (a * b) = d.Q.reducedNorm₂ a * d.Q.reducedNorm₂ b := ((hA d.F d.Q).2.2.1 a b).1
theorem q_one : d.Q.reducedNorm₂ 1 = 1 := by
  have := ((hA d.F d.Q).2.2.2.1 1).2
  simpa using this
theorem q_alg (a : d.F) : d.Q.trd (algebraMap d.F _ a) = 2 * a ∧ d.Q.reducedNorm₂ (algebraMap d.F _ a) = a ^ 2 :=
  (hA d.F d.Q).2.2.2.1 a
theorem commute_iff_exists_eq_algebraMap_add_smul {x : d.Q.D} (h : x ∉ (algebraMap d.F d.Q.D).range) (y : d.Q.D) :
    Commute y x ↔ ∃ a b : d.F, y = algebraMap d.F _ a + b • x := ((hA d.F d.Q).2.2.2.2.2 x h).1 y
theorem reducedNorm_add_smul_definite (x : d.Q.D) (a b : d.F) : d.Q.reducedNorm₂ (algebraMap d.F _ a + b • x) =
    a ^ 2 + a * b * d.Q.trd x + b ^ 2 * d.Q.reducedNorm₂ x := by
  apply (algebraMap d.F (FiniteAdeles₄ d.F)).injective
  have e : d.Q.ι (algebraMap d.F _ a + b • x) = algebraMap d.F (FiniteAdeles₄ d.F) a • (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)) +
      algebraMap d.F (FiniteAdeles₄ d.F) b • d.Q.ι x := by
    rw [map_add, map_smul, AlgHom.commutes, algebraMap_smul, Algebra.algebraMap_eq_smul_one, algebraMap_smul]
  rw [← q_det hA, e, det_smul_one_add_smul_fin_two, q_tr hA, q_det hA]
  simp only [map_add, map_mul, map_pow]
theorem q_conj (x : d.Q.D) (y : d.Q.Dˣ) : d.Q.trd (y * x * y⁻¹.val) = d.Q.trd x ∧ d.Q.reducedNorm₂ (y * x * y⁻¹.val) = d.Q.reducedNorm₂ x := by
  constructor
  · apply (algebraMap d.F (FiniteAdeles₄ d.F)).injective
    rw [← q_tr hA, ← q_tr hA, map_mul, map_mul, Matrix.trace_mul_comm, ← map_mul, ← map_mul, ← mul_assoc, Units.inv_mul, one_mul]
  · rw [q_mul hA, q_mul hA, mul_comm (d.Q.reducedNorm₂ y.val), mul_assoc, ← q_mul hA, mul_comm (d.Q.reducedNorm₂ x), Units.mul_inv, q_one hA, one_mul]
end Q
def mq : d.Q.D →+* Matrix (Fin 2) (Fin 2) (Ad d.K) := (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K).mapMatrix.comp (d.Q.ι : d.Q.D →+* _)
theorem mq_eq_map_Ph (x : d.Q.D) : mq x = (d.Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) := rfl
def mw (u : Pl d.K) : d.Q.D →+* Matrix (Fin 2) (Fin 2) (Ew d.K u) := (DefiniteUnitaryGroup.ev u).toRingHom.mapMatrix.comp mq
theorem mw_eq_map_ev (u : Pl d.K) (x : d.Q.D) : mw u x = (mq x).map (DefiniteUnitaryGroup.ev u) := rfl
theorem mw_injective (u : Pl d.K) : Function.Injective (mw (d := d) u) := RingHom.injective _
theorem map_ev_smul_mq (u : Pl d.K) (z : d.K) (x : d.Q.D) : ((z • mq x).map (DefiniteUnitaryGroup.ev u)) = algebraMap d.K (Ew d.K u) z • mw u x := by
  refine Matrix.ext fun i j => ?_
  change DefiniteUnitaryGroup.ev u (z • mq x i j) = _
  rw [map_smul]; exact (algebraMap_smul (Ew d.K u) z (mw u x i j)).symm
theorem trace_mw (hA : QuaternionJacquetLanglands.Alg) (u : Pl d.K) (x : d.Q.D) : (mw u x).trace = fu d u (d.Q.trd x) := by
  have : (mw u x).trace = ((DefiniteUnitaryGroup.ev u).toRingHom.comp (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K)) (d.Q.ι x).trace := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; rfl
  rw [this, q_tr hA, RingHom.comp_apply, QuaternionJacquetLanglands.IdelicHilbertNinety.pa]
  exact AlgHom.commutes (DefiniteUnitaryGroup.ev u) _
theorem det_mw (hA : QuaternionJacquetLanglands.Alg) (u : Pl d.K) (x : d.Q.D) : (mw u x).det = fu d u (d.Q.reducedNorm₂ x) := by
  have : (mw u x).det = ((DefiniteUnitaryGroup.ev u).toRingHom.comp (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K)) (d.Q.ι x).det := by
    rw [RingHom.map_det]; rfl
  rw [this, q_det hA, RingHom.comp_apply, QuaternionJacquetLanglands.IdelicHilbertNinety.pa]
  exact AlgHom.commutes (DefiniteUnitaryGroup.ev u) _
theorem mq_injective : Function.Injective (mq (d := d)) := RingHom.injective _
theorem mq_algebraMap (a : d.F) : mq (algebraMap d.F d.Q.D a) = algebraMap d.K (Ad d.K) (algebraMap d.F d.K a) • 1 := by
  rw [mq_eq_map_Ph, AlgHom.commutes]
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.algebraMap_matrix_apply, QuaternionJacquetLanglands.IdelicHilbertNinety.pa]
  · simp [Matrix.algebraMap_matrix_apply, h]
def rΓ (x : d.Q.Dˣ) (z : d.Kˣ) : FiniteAdelicGL2 d.K :=
  Units.map mq.toMonoidHom x * RationalSimilitudes.sc (Units.map (algebraMap d.K (Ad d.K)).toMonoidHom z)
theorem rΓ_val (x : d.Q.Dˣ) (z : d.Kˣ) : (rΓ x z).val = (z : d.K) • mq x.val := by
  refine Matrix.ext fun i j => ?_
  change (mq x.val * Matrix.scalar (Fin 2) (algebraMap d.K (Ad d.K) z)) i j = _
  rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.smul_apply, Algebra.smul_def, mul_comm]
theorem S2_r (hA : QuaternionJacquetLanglands.Alg) (x : d.Q.Dˣ) (z : d.Kˣ) {c : ℚ} (h0 : c ≠ 0)
    (hc : algebraMap d.F d.K (d.Q.reducedNorm₂ x) * (z * star (z : d.K)) = c) : S2 d (rΓ x z) (cu c h0) := by
  rw [Cg.S2_iff, rΓ_val]
  have e0 : ∀ i j, d.C.c (mq x.val i j) = mq x.val i j := fun i j => Cg.adelic_conj_adeleMap d.C _
  have e1 : ((z : d.K) • mq x.val).map d.C.c = algebraMap d.K (Ad d.K) (star (z : d.K)) • mq x.val := by
    refine Matrix.ext fun i j => ?_
    change d.C.c ((z : d.K) • mq x.val i j) = algebraMap d.K (Ad d.K) (star (z : d.K)) * mq x.val i j
    rw [Algebra.smul_def, map_mul, d.C.ext, e0]; rfl
  have e2 : (mq x.val).det = algebraMap d.K (Ad d.K) (algebraMap d.F d.K (d.Q.reducedNorm₂ x)) := by
    rw [mq_eq_map_Ph, ← QuaternionJacquetLanglands.IdelicHilbertNinety.pa, ← q_det hA, RingHom.map_det]; rfl
  have e3 : (z : d.K) • mq x.val = algebraMap d.K (Ad d.K) z • mq x.val := (algebraMap_smul _ _ _).symm
  have e4 : algebraMap d.K (Ad d.K) (c : d.K) = algebraMap d.K (Ad d.K) (star (z : d.K)) * algebraMap d.K (Ad d.K) z *
      algebraMap d.K (Ad d.K) (algebraMap d.F d.K (d.Q.reducedNorm₂ x)) := by rw [← hc, map_mul, map_mul]; ring
  have e5 : Fintype.card (Fin 2) - 1 = 1 := rfl
  rw [e1, e3, Matrix.adjugate_smul, smul_mul_smul_comm, Matrix.adjugate_mul, e2, val_cu_eq_algebraMap, e4, e5, pow_one, smul_smul,
    Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
theorem a_inj : Function.Injective A.i := RingHom.injective _
theorem cayley_trd_sub_mul_self_eq_nrd (x : A.B0) : (algebraMap d.F A.B0 (A.trd x) - x) * x = algebraMap d.F A.B0 (A.reducedNorm₂ x) := by
  rw [sub_mul, Algebra.commutes, ← mul_sub]; exact A.cay x
theorem reducedNorm_add_smul_algebra (x : A.B0) (a b : d.F) : A.reducedNorm₂ (algebraMap d.F _ a + b • x) = a ^ 2 + a * b * A.trd x + b ^ 2 * A.reducedNorm₂ x := by
  apply (algebraMap d.F A.B0).injective
  have t1 : A.trd (algebraMap d.F _ a + b • x) = 2 * a + b * A.trd x := by
    rw [map_add, map_smul, Algebra.algebraMap_eq_smul_one, map_smul, A.reducedTraceOne]; simp [mul_comm]
  have hx := A.cay x
  rw [← A.cay, t1]
  simp only [Algebra.algebraMap_eq_smul_one] at hx ⊢
  have h2 : x * x = A.trd x • x - A.reducedNorm₂ x • (1 : A.B0) := by
    rw [← hx, mul_sub, mul_smul_comm, mul_one]; abel
  simp only [add_mul, mul_add, sub_eq_add_neg, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_neg, h2]
  module
theorem star_b (x : A.B0) (z : d.K) : star (z • A.i x) * A.C.b0 * (z • A.i x) =
    algebraMap d.K A.B (algebraMap d.F d.K (A.reducedNorm₂ x) * (z * star z)) * A.C.b0 := by
  rw [star_smul, smul_mul_assoc, A.bar, smul_mul_assoc, mul_smul_comm, mul_assoc, ← map_mul, cayley_trd_sub_mul_self_eq_nrd, A.i_alg, smul_smul]
  rw [← Algebra.commutes, ← smul_mul_assoc, Algebra.smul_def, ← map_mul]
  congr 2; ring
theorem inc_inj : Function.Injective (fun b : A.B => (1 ⊗ₜ[d.K] b : Ad d.K ⊗[d.K] A.B)) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap d.K (Ad d.K)).injective
theorem sim_r {y : UnitaryTraceComparison.FiniteAdelicUnits d.K A.B} {x : A.B0} {z : d.K} {c : ℚ} (h0 : c ≠ 0) (hy : y.val = 1 ⊗ₜ[d.K] (z • A.i x))
    (hc : algebraMap d.F d.K (A.reducedNorm₂ x) * (z * star z) = c) : TwistedShimuraCohomology.Sim A.C (A.C.b0 : A.B) y (cu c h0) := by
  rw [TwistedShimuraCohomology.Sim, hy, dagger_tmul₂, map_one, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, star_b, hc,
    one_mul, one_mul, val_cu_eq_algebraMap, ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
theorem exG {x : A.B0ˣ} {z : d.Kˣ} {c : ℚ} (h0 : c ≠ 0)
    (hc : algebraMap d.F d.K (A.reducedNorm₂ x) * (z * star (z : d.K)) = c) : ∃ δ : A.G, δ.1.val = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x) := by
  let hu : A.Bˣ := Units.map (algebraMap d.K A.B).toMonoidHom z * Units.map A.i.toMonoidHom x
  have e : (UnitaryTraceComparison.rationalToFiniteAdelicUnits hu).val = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x) := by
    change 1 ⊗ₜ[d.K] (algebraMap d.K A.B z * A.i x) = _
    rw [Algebra.smul_def]
  exact ⟨⟨UnitaryTraceComparison.rationalToFiniteAdelicUnits hu, cu c h0, sim_r h0 e hc⟩, e⟩
theorem exΓ (hA : QuaternionJacquetLanglands.Alg) {x : d.Q.Dˣ} {z : d.Kˣ} {c : ℚ} (h0 : c ≠ 0)
    (hc : algebraMap d.F d.K (d.Q.reducedNorm₂ x) * (z * star (z : d.K)) = c) : ∃ g : G2 d, g.1.val = (z : d.K) • mq x.val :=
  ⟨⟨rΓ x z, RationalSimilitudes.mem_G2.2 ⟨_, S2_r hA x z h0 hc⟩⟩, rΓ_val x z⟩
variable (t : A.Tr)
theorem S2_eG_of_rational {δ : A.G} {x : A.B0} {z : d.K} {c : ℚ} (h0 : c ≠ 0) (hy : δ.1.val = 1 ⊗ₜ[d.K] (z • A.i x))
    (hc : algebraMap d.F d.K (A.reducedNorm₂ x) * (z * star z) = c) : S2 d (t.eG δ).1.1.1 (cu c h0) :=
  (t.G_ν δ _).1 (sim_r h0 hy hc)
theorem eΓ_S2 (hA : QuaternionJacquetLanglands.Alg) {g : G2 d} {x : d.Q.Dˣ} {z : d.Kˣ} {c : ℚ} (h0 : c ≠ 0) (hg : g.1.val = (z : d.K) • mq x.val)
    (hc : algebraMap d.F d.K (d.Q.reducedNorm₂ x) * (z * star (z : d.K)) = c) : S2 d (t.eΓ g).1.1.1 (cu c h0) := by
  have e : g.1 = rΓ x z := Units.ext (hg.trans (rΓ_val x z).symm)
  exact (t.Γ_ν g _).1 (e ▸ S2_r hA x z h0 hc)
end Cl
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace SimilitudeLocalConditions
variable {d : CMQuaternionData} {s : Pl d.K}
def IsSimilitudeAway (s : Pl d.K) (E : FiniteAdelicGL2 d.K) (ν : (Ad d.K)ˣ) : Prop :=
  ∀ u, u ≠ s → u ≠ conjPlace d.K s → SimpleTraceFormula.cp u (QuaternionJacquetLanglands.θ d.C E * GeneralLinearGroup.scalar _ ν) = SimpleTraceFormula.cp u E
theorem IsSimilitudeAway.mul {E E' : FiniteAdelicGL2 d.K} {ν ν' : (Ad d.K)ˣ} (h : IsSimilitudeAway s E ν) (h' : IsSimilitudeAway s E' ν') : IsSimilitudeAway s (E * E') (ν * ν') := fun u a b => by
  have e : QuaternionJacquetLanglands.θ d.C (E * E') * GeneralLinearGroup.scalar _ (ν * ν') =
      (QuaternionJacquetLanglands.θ d.C E * RationalSimilitudes.sc ν) * (QuaternionJacquetLanglands.θ d.C E' * RationalSimilitudes.sc ν') := by
    rw [map_mul, map_mul]
    simp only [RationalSimilitudes.sc, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    exact (RationalSimilitudes.sc_comm _ _).symm
  rw [e]
  exact (map_mul _ _ _).trans ((congrArg₂ _ (h u a b) (h' u a b)).trans (map_mul _ _ _).symm)
theorem IsSimilitudeAway.inv {E : FiniteAdelicGL2 d.K} {ν : (Ad d.K)ˣ} (h : IsSimilitudeAway s E ν) : IsSimilitudeAway s E⁻¹ ν⁻¹ := fun u a b => by
  have a1 : QuaternionJacquetLanglands.θ d.C E⁻¹ = (QuaternionJacquetLanglands.θ d.C E)⁻¹ := map_inv _ _
  have a2 : (RationalSimilitudes.sc ν)⁻¹ = RationalSimilitudes.sc ν⁻¹ := (map_inv _ _).symm
  have e : QuaternionJacquetLanglands.θ d.C E⁻¹ * GeneralLinearGroup.scalar _ ν⁻¹ = (QuaternionJacquetLanglands.θ d.C E * RationalSimilitudes.sc ν)⁻¹ := by
    rw [_root_.mul_inv_rev, a1, a2]
    exact (RationalSimilitudes.sc_comm _ _).symm
  rw [e]
  exact (map_inv _ _).trans ((congrArg _ (h u a b)).trans (map_inv _ _).symm)
theorem LS_of_components_eq_cF {E : FiniteAdelicGL2 d.K} {P : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)} {n : (FiniteAdeles₄ d.F)ˣ}
    (h : ∀ u, u ≠ s → u ≠ conjPlace d.K s → (SimpleTraceFormula.cp u E).val = cF d u P)
    (hd : ∀ u, u ≠ s → u ≠ conjPlace d.K s → (cF d u P).det = DefiniteUnitaryGroup.ev u (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K n)) : IsSimilitudeAway s E (aA d n) := fun u a b => by
  have n1 : conjPlace d.K u ≠ s := fun e => b (by rw [← e, cPl_cPl])
  have n2 : conjPlace d.K u ≠ conjPlace d.K s := fun e => a (by rw [← cPl_cPl u, e, cPl_cPl])
  have hc : SimpleTraceFormula.cp u (GeneralLinearGroup.map d.C.c.toRingHom E) = SimpleTraceFormula.cp u E := by
    rw [RationalSimilitudes.cp_map_conj (cPl_cPl u)]
    refine Units.ext (Matrix.ext fun i j => ?_)
    have e1 := congrFun (congrFun (h _ n1 n2) i) j
    have e2 := congrFun (congrFun (h u a b) i) j
    change cw d.C (cPl_cPl u) ((SimpleTraceFormula.cp (conjPlace d.K u) E).val i j) = (SimpleTraceFormula.cp u E).val i j
    rw [e1, e2]
    change cw d.C (cPl_cPl u) ((UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K (P i j)) (conjPlace d.K u)) = (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K (P i j)) u
    rw [← c_apply d.C (cPl_cPl u), Cg.adelic_conj_adeleMap]
  have hdet : Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom (GeneralLinearGroup.det (GeneralLinearGroup.map d.C.c.toRingHom E)) =
      Units.map (AutomorphicRepresentationsGL.ev u).toMonoidHom (aA d n) := by
    have := AutomorphicRepresentationsGL.det_map' (AutomorphicRepresentationsGL.ev u) (GeneralLinearGroup.map d.C.c.toRingHom E)
    rw [← this]
    refine Units.ext ?_
    change (SimpleTraceFormula.cp u (GeneralLinearGroup.map d.C.c.toRingHom E)).val.det = _
    rw [hc, h u a b, hd u a b]; rfl
  change SimpleTraceFormula.cp u (GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (GeneralLinearGroup.map d.C.c.toRingHom E))⁻¹ *
    GeneralLinearGroup.map d.C.c.toRingHom E * RationalSimilitudes.sc (aA d n)) = _
  rw [map_mul, map_mul, hc, RationalSimilitudes.component_sc_eq_scalar, RationalSimilitudes.component_sc_eq_scalar, map_inv, hdet, mul_assoc, Cg.sc_comm, ← mul_assoc, ← map_mul, inv_mul_cancel,
    map_one, one_mul]
theorem aF_eq_aA_map_algebraMap (a : d.Fˣ) : rationalUnitsToIdeles d a = aA d (Units.map (algebraMap d.F (FiniteAdeles₄ d.F)).toMonoidHom a) :=
  Units.ext (QuaternionJacquetLanglands.IdelicHilbertNinety.pa (a : d.F)).symm
theorem trace_cF (u : Pl d.K) (X : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)) :
    (cF d u X).trace = DefiniteUnitaryGroup.ev u (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K X.trace) := by
  simp [cF, Matrix.trace_fin_two]
theorem det_cF_eq_ev_adeleMap_det (u : Pl d.K) (X : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)) :
    (cF d u X).det = DefiniteUnitaryGroup.ev u (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K X.det) := by
  simp [cF, Matrix.det_fin_two]
theorem ev_alg (u : Pl d.K) (a : d.F) : DefiniteUnitaryGroup.ev u (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K (algebraMap d.F _ a)) = fu d u a := by
  rw [QuaternionJacquetLanglands.IdelicHilbertNinety.pa]; exact (DefiniteUnitaryGroup.ev u).commutes _
theorem mat_ext {X Y : Matrix (Fin 2) (Fin 2) (Ad d.K)} (h : ∀ u, X.map (DefiniteUnitaryGroup.ev u) = Y.map (DefiniteUnitaryGroup.ev u)) : X = Y :=
  Matrix.ext fun i j => IsDedekindDomain.FiniteAdeleRing.ext _ fun u => congrFun (congrFun (h u) i) j
def pt {R : Type} [CommRing R] (e : R) (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := e • M + (1 - e) • 1
theorem pt_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (e : R) (M : Matrix (Fin 2) (Fin 2) R) :
    (pt e M).map f = pt (f e) (M.map f) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pt]
theorem pt_one {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : pt 1 M = M := by simp [pt]
theorem pt_zero {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : pt 0 M = 1 := by simp [pt]
theorem mkU (hs : conjPlace d.K s ≠ s) (M N : Matrix (Fin 2) (Fin 2) (Ad d.K))
    (h : ∀ u, u ≠ s → u ≠ conjPlace d.K s → M.map (DefiniteUnitaryGroup.ev u) * N.map (DefiniteUnitaryGroup.ev u) = 1 ∧ N.map (DefiniteUnitaryGroup.ev u) * M.map (DefiniteUnitaryGroup.ev u) = 1) :
    ∃ E : FiniteAdelicGL2 d.K, ∀ u, u ≠ s → u ≠ conjPlace d.K s → (SimpleTraceFormula.cp u E).val = M.map (DefiniteUnitaryGroup.ev u) := by
  let ep : Ad d.K := AutomorphicRepresentationsGL.upd s (AutomorphicRepresentationsGL.upd (conjPlace d.K s) 1 0) 0
  have e0 : ∀ u, u = s ∨ u = conjPlace d.K s → DefiniteUnitaryGroup.ev u ep = 0 := by
    rintro u (rfl | rfl)
    · exact AutomorphicRepresentationsGL.ev_update_self _ _ _
    · exact (AutomorphicRepresentationsGL.ev_update_ne hs _ _).trans (AutomorphicRepresentationsGL.ev_update_self _ _ _)
  have e1 : ∀ u, u ≠ s → u ≠ conjPlace d.K s → DefiniteUnitaryGroup.ev u ep = 1 := fun u a b =>
    (AutomorphicRepresentationsGL.ev_update_ne a _ _).trans ((AutomorphicRepresentationsGL.ev_update_ne b _ _).trans (map_one (AutomorphicRepresentationsGL.ev u)))
  have key : ∀ (X : Matrix (Fin 2) (Fin 2) (Ad d.K)) u, u ≠ s → u ≠ conjPlace d.K s → (pt ep X).map (DefiniteUnitaryGroup.ev u) = X.map (DefiniteUnitaryGroup.ev u) := by
    intro X u a b
    have := pt_map (DefiniteUnitaryGroup.ev u).toRingHom ep X
    change (pt ep X).map (DefiniteUnitaryGroup.ev u) = pt (DefiniteUnitaryGroup.ev u ep) (X.map (DefiniteUnitaryGroup.ev u)) at this
    rw [this, e1 u a b, pt_one]
  have key0 : ∀ (X : Matrix (Fin 2) (Fin 2) (Ad d.K)) u, u = s ∨ u = conjPlace d.K s → (pt ep X).map (DefiniteUnitaryGroup.ev u) = 1 := by
    intro X u a
    have := pt_map (DefiniteUnitaryGroup.ev u).toRingHom ep X
    change (pt ep X).map (DefiniteUnitaryGroup.ev u) = pt (DefiniteUnitaryGroup.ev u ep) (X.map (DefiniteUnitaryGroup.ev u)) at this
    rw [this, e0 u a, pt_zero]
  have mm : ∀ X Y : Matrix (Fin 2) (Fin 2) (Ad d.K), (∀ u, u ≠ s → u ≠ conjPlace d.K s → X.map (DefiniteUnitaryGroup.ev u) * Y.map (DefiniteUnitaryGroup.ev u) = 1) →
      pt ep X * pt ep Y = 1 := fun X Y hXY => mat_ext fun u => by
    have o : (1 : Matrix (Fin 2) (Fin 2) (Ad d.K)).map (DefiniteUnitaryGroup.ev u) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
    have m : (pt ep X * pt ep Y).map (DefiniteUnitaryGroup.ev u) = (pt ep X).map (DefiniteUnitaryGroup.ev u) * (pt ep Y).map (DefiniteUnitaryGroup.ev u) :=
      Matrix.map_mul (f := (DefiniteUnitaryGroup.ev u).toRingHom)
    rw [o, m]
    by_cases c : u = s ∨ u = conjPlace d.K s
    · rw [key0 _ _ c, key0 _ _ c, one_mul]
    · rw [not_or] at c
      rw [key _ _ c.1 c.2, key _ _ c.1 c.2, hXY u c.1 c.2]
  exact ⟨⟨pt ep M, pt ep N, mm _ _ fun u a b => (h u a b).1, mm _ _ fun u a b => (h u a b).2⟩, fun u a b => key M u a b⟩
theorem exP (hs : conjPlace d.K s ≠ s) {P P' : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)} {a : d.Fˣ}
    (h : ∀ u, u ≠ s → u ≠ conjPlace d.K s → cF d u P * cF d u P' = 1 ∧ cF d u P' * cF d u P = 1)
    (hd : ∀ u, u ≠ s → u ≠ conjPlace d.K s → (cF d u P).det = fu d u a) :
    ∃ E : FiniteAdelicGL2 d.K, (∀ u, u ≠ s → u ≠ conjPlace d.K s → (SimpleTraceFormula.cp u E).val = cF d u P) ∧ IsSimilitudeAway s E (rationalUnitsToIdeles d a) := by
  obtain ⟨E, hE⟩ := mkU hs (P.map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K)) (P'.map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K)) h
  refine ⟨E, hE, ?_⟩
  rw [aF_eq_aA_map_algebraMap]
  exact LS_of_components_eq_cF hE fun u a' b => (hd u a' b).trans (ev_alg u _).symm
theorem LS_bc_det (y : FiniteAdelicGL2 d.F) : IsSimilitudeAway s (QuaternionJacquetLanglands.bc d.F d.K y) (aA d (GeneralLinearGroup.det y)) :=
  LS_of_components_eq_cF (P := y.val) (fun _ _ _ => rfl) fun u _ _ => det_cF_eq_ev_adeleMap_det u _
theorem trace_det_embedding_Q_eq_trd_nrd (hA : QuaternionJacquetLanglands.Alg) (x : d.Q.D) : HasTraceDetAway d s (d.Q.ι x) (d.Q.trd x) (d.Q.reducedNorm₂ x) := fun u _ _ => by
  rw [trace_cF, det_cF_eq_ev_adeleMap_det, ((hA d.F d.Q).2.1 x).1, ((hA d.F d.Q).2.1 x).2.1, ev_alg, ev_alg]
  exact ⟨rfl, rfl⟩
theorem trace_det_embedding_B0_eq_trd_nrd (A : InvolutiveAlgebraData d s) (x : A.B0) : HasTraceDetAway d s (A.ι x) (A.trd x) (A.reducedNorm₂ x) := fun u h h' =>
  ⟨(A.ι_loc u h h' x).2.1, (A.ι_loc u h h' x).2.2⟩
theorem core (hA : QuaternionJacquetLanglands.Alg) (hC : AdelicConjugacy) (hN : IdeleNormDecomposition) (hs : SplitE d.E₀ s) (A : InvolutiveAlgebraData d s) {x : A.B0} {x' : d.Q.D}
    (ht : A.trd x = d.Q.trd x') (hn : A.reducedNorm₂ x = d.Q.reducedNorm₂ x')
    (h0 : d.Q.trd x' ^ 2 - 4 * d.Q.reducedNorm₂ x' ≠ 0) (h1 : ¬ IsSquare (fu d s (d.Q.trd x' ^ 2 - 4 * d.Q.reducedNorm₂ x'))) :
    ∃ (a : d.Fˣ) (W : FiniteAdelicGL2 d.K), (∀ φ, 0 < reF d φ a) ∧ IsSimilitudeAway s W (rationalUnitsToIdeles d a) ∧ ∀ u, u ≠ s → u ≠ conjPlace d.K s →
      (SimpleTraceFormula.cp u W).val * cF d u (d.Q.ι x') = cF d u (A.ι x) * (SimpleTraceFormula.cp u W).val := by
  have tq := trace_det_embedding_Q_eq_trd_nrd (s := s) hA x'
  have ta := trace_det_embedding_B0_eq_trd_nrd A x
  rw [ht, hn] at ta
  obtain ⟨y, hy⟩ := hC d s _ _ _ _ h0 tq ta
  obtain ⟨a, T, ha, hT⟩ := hN d s _ _ _ (GeneralLinearGroup.det y)⁻¹ hs tq h1
  refine ⟨a, QuaternionJacquetLanglands.bc d.F d.K y * T, ha, ?_, fun u h h' => ?_⟩
  · have : IsSimilitudeAway s T (rationalUnitsToIdeles d a * aA d (GeneralLinearGroup.det y)⁻¹) := fun u h h' => (hT u h h').2
    have e := (LS_bc_det (s := s) y).mul this
    rwa [map_inv, mul_comm (rationalUnitsToIdeles d a), ← mul_assoc, mul_inv_cancel, one_mul] at e
  · have c1 : (SimpleTraceFormula.cp u (QuaternionJacquetLanglands.bc d.F d.K y)).val = cF d u y.val := rfl
    rw [map_mul, Units.val_mul, c1, mul_assoc, (hT u h h').1.eq, ← mul_assoc, hy u h h', mul_assoc]
end SimilitudeLocalConditions
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP reE)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace SimilitudeLocalConditions
variable {d : CMQuaternionData} {s : Pl d.K}
theorem quad_parts {μ : ℂ} {T N : ℝ} (h : μ ^ 2 - T * μ + N = 0) :
    μ.re ^ 2 - μ.im ^ 2 - T * μ.re + N = 0 ∧ 2 * μ.re * μ.im - T * μ.im = 0 := by
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_im] at a b
  constructor <;> nlinarith
theorem quad_neg {μ : ℂ} {T N : ℝ} (h2 : star μ * μ = N) (h : μ ^ 2 - T * μ + N = 0) (hn : N ≠ 0)
    (hd : T ^ 2 - 4 * N ≠ 0) : T ^ 2 - 4 * N < 0 := by
  obtain ⟨a, b⟩ := quad_parts h
  have c : μ.re ^ 2 + μ.im ^ 2 = N := by
    have := congrArg Complex.re h2
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re] at this
    nlinarith
  have e1 : (2 * μ.re - T) * μ.re = 0 := by nlinarith
  have e2 : (2 * μ.re - T) * μ.im = 0 := by nlinarith
  have e3 : 2 * μ.re - T = 0 := by
    by_contra hc
    have r0 := (mul_eq_zero.1 e1).resolve_left hc
    have i0 := (mul_eq_zero.1 e2).resolve_left hc
    exact hn (by rw [← c, r0, i0]; ring)
  have e4 : T ^ 2 - 4 * N = -4 * μ.im ^ 2 := by
    have : T = 2 * μ.re := by linarith
    rw [this, ← c]; ring
  rw [e4] at hd ⊢
  have : 0 < μ.im ^ 2 := lt_of_le_of_ne (sq_nonneg _) fun e => hd (by rw [← e]; ring)
  linarith
theorem quad_rev {μ : ℂ} {T N : ℝ} (h : μ ^ 2 - T * μ + N = 0) (hd : T ^ 2 - 4 * N < 0) :
    star μ ≠ μ ∧ star μ * μ = N ∧ (star μ) ^ 2 - T * star μ + N = 0 := by
  obtain ⟨a, b⟩ := quad_parts h
  have i0 : μ.im ≠ 0 := fun e => by
    rw [e] at a
    nlinarith [sq_nonneg (2 * μ.re - T)]
  have e3 : 2 * μ.re - T = 0 := by
    have : (2 * μ.re - T) * μ.im = 0 := by nlinarith
    exact (mul_eq_zero.1 this).resolve_right i0
  have c : μ.re ^ 2 + μ.im ^ 2 = N := by
    have : T = 2 * μ.re := by linarith
    rw [this] at a; nlinarith
  refine ⟨fun e => i0 (Complex.conj_eq_iff_im.1 e), ?_, ?_⟩
  · apply Complex.ext
    · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]; nlinarith
    · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]; ring
  · have e := congrArg star h
    simpa [star_pow] using e
def rF (φ : d.K →+* ℂ) : d.F →+* ℝ where
  toFun := reF d φ
  map_one' := by simp [reF]
  map_zero' := by simp [reF]
  map_mul' := Ch.realEmbedding_mul φ
  map_add' a b := by simp [reF]
theorem rF_eq_reF (φ : d.K →+* ℂ) (a : d.F) : rF φ a = reF d φ a := rfl
theorem re_of_emb (φ : d.K →+* ℂ) : ∃ w : RP d.F, ∀ a, reF d φ a = reE w a := by
  set ψ : d.F →+* ℂ := φ.comp (algebraMap d.F d.K) with hψ
  have hre : ComplexEmbedding.IsReal ψ := IsTotallyReal.complexEmbedding_isReal ψ
  let wF : RP d.F := ⟨InfinitePlace.mk ψ, InfinitePlace.isReal_mk_iff.2 hre⟩
  refine ⟨wF, fun a => ?_⟩
  have hE : ((reE wF a : ℝ) : ℂ) = ψ a := by
    refine (InfinitePlace.embedding_of_isReal_apply wF.2 _).trans ?_
    rcases InfinitePlace.embedding_mk_eq ψ with e | e
    · change (InfinitePlace.mk ψ).embedding _ = _; rw [e]
    · change (InfinitePlace.mk ψ).embedding _ = _; rw [e, ComplexEmbedding.isReal_iff.1 hre]
  change (ψ a).re = _
  rw [← hE, Complex.ofReal_re]
theorem emb_of_re (w : RP d.F) : ∃ φ : d.K →+* ℂ, ∀ a, reE w a = reF d φ a := by
  let _ := (w.1.embedding).toAlgebra
  have : Algebra.IsAlgebraic d.F d.K := Algebra.IsAlgebraic.tower_top (K := ℚ) d.F
  let φ : d.K →ₐ[d.F] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom, fun a => ?_⟩
  have h1 : ((reE w a : ℝ) : ℂ) = w.1.embedding a := InfinitePlace.embedding_of_isReal_apply w.2 _
  have h2 : φ (algebraMap d.F d.K a) = w.1.embedding a := φ.commutes a
  change _ = (φ (algebraMap d.F d.K a)).re
  rw [h2, ← h1, Complex.ofReal_re]
theorem disc_ne {F R : Type} [Field F] [CharZero F] [DivisionRing R] [Algebra F R] {x : R} {t n : F}
    (h : x * x - t • x + algebraMap F R n = 0) (hx : x ∉ (algebraMap F R).range) : t ^ 2 - 4 * n ≠ 0 := fun h0 => hx <| by
  have e : (x - (t / 2) • (1 : R)) * (x - (t / 2) • (1 : R)) = 0 := by
    have hn : n = t ^ 2 / 4 := by linear_combination -h0 / 4
    rw [Algebra.algebraMap_eq_smul_one, hn] at h
    rw [← h]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have e2 := mul_self_eq_zero.1 e
  exact ⟨t / 2, by rw [Algebra.algebraMap_eq_smul_one]; exact (sub_eq_zero.1 e2).symm⟩
variable {A : InvolutiveAlgebraData d s}
theorem cayley_hamilton_quaternion (x : A.B0) : x * x - A.trd x • x + algebraMap d.F A.B0 (A.reducedNorm₂ x) = 0 := by
  have hx := A.cay x
  rw [← hx, mul_sub, Algebra.smul_def, Algebra.commutes]; abel
theorem disc_B {x : A.B0} (hx : x ∉ (algebraMap d.F A.B0).range) : A.trd x ^ 2 - 4 * A.reducedNorm₂ x ≠ 0 :=
  disc_ne (cayley_hamilton_quaternion x) hx
theorem discriminant_neg_at_definite_place {x : A.B0} (hx : x ∉ (algebraMap d.F A.B0).range) (φ : d.K →+* ℂ)
    (hφ : InfinitePlace.mk φ ≠ InfinitePlace.mk (Ch.p0 A)) : reF d φ (A.trd x ^ 2 - 4 * A.reducedNorm₂ x) < 0 := by
  have y0 : algebraMap d.F A.B0 (-A.trd x) + (2 : d.F) • x ≠ 0 := fun h => hx
    ⟨A.trd x / 2, by
      have e : (2 : d.F) • x = algebraMap d.F A.B0 (A.trd x) := by
        rw [map_neg] at h; exact (neg_add_eq_zero.1 h).symm
      rw [Algebra.algebraMap_eq_smul_one] at e ⊢
      rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]⟩
  have h := A.reducedNormPos φ hφ _ y0
  rw [Cl.reducedNorm_add_smul_algebra] at h
  have e : (-A.trd x) ^ 2 + -A.trd x * 2 * A.trd x + 2 ^ 2 * A.reducedNorm₂ x = -(A.trd x ^ 2 - 4 * A.reducedNorm₂ x) := by ring
  rw [e, ← rF_eq_reF, map_neg, neg_pos] at h
  exact h
section arch
variable (A)
abbrev M0 (x : A.B0) : Matrix (Fin 2) (Fin 2) ℂ := A.I.ψ (A.i x)
abbrev H0 : Matrix (Fin 2) (Fin 2) ℂ := A.I.ψ A.C.b0
abbrev q0 (y : Fin 2 → ℂ) : ℂ := star y ⬝ᵥ (H0 A *ᵥ y)
variable {A}
theorem H_herm : (H0 A)ᴴ = H0 A := by rw [← A.I.arch.2, A.C.herm]
theorem M_tr (x : A.B0) : (M0 A x).trace = (reF d (Ch.p0 A) (A.trd x) : ℂ) := (A.det _ _ A.I.arch x).2
theorem M_det (x : A.B0) : (M0 A x).det = (reF d (Ch.p0 A) (A.reducedNorm₂ x) : ℂ) := (A.det _ _ A.I.arch x).1
theorem M_H (x : A.B0) : (M0 A x)ᴴ * H0 A * M0 A x = (reF d (Ch.p0 A) (A.reducedNorm₂ x) : ℂ) • H0 A := by
  have e := Cl.star_b x (1 : d.K)
  simp only [one_smul, star_one, mul_one] at e
  have e2 := congrArg A.I.ψ e
  rw [map_mul, map_mul, map_mul, A.I.arch.2, A.I.arch.1] at e2
  rw [e2, Ch.phi_F (Ch.p0 A), Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
theorem q_scale (x : A.B0) (y : Fin 2 → ℂ) : q0 A (M0 A x *ᵥ y) = (reF d (Ch.p0 A) (A.reducedNorm₂ x) : ℂ) * q0 A y := by
  rw [q0, Ch.qf, M_H, smul_mulVec, dotProduct_smul, smul_eq_mul]
theorem q_smul (μ : ℂ) (y : Fin 2 → ℂ) : q0 A (μ • y) = star μ * μ * q0 A y := by
  simp only [q0, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring
theorem det_sub (M : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) : (M - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = μ ^ 2 - M.trace * μ + M.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
theorem eig_iff (M : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    (∃ y : Fin 2 → ℂ, y ≠ 0 ∧ M *ᵥ y = μ • y) ↔ μ ^ 2 - M.trace * μ + M.det = 0 := by
  rw [← det_sub, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
theorem nrd_ne_zero_of_not_mem_range {x : A.B0} (hx : x ∉ (algebraMap d.F A.B0).range) : A.reducedNorm₂ x ≠ 0 := fun h => hx <| by
  have x0 : x ≠ 0 := fun e => hx ⟨0, by rw [e, map_zero]⟩
  have := A.cay x
  rw [h, map_zero] at this
  have e := (mul_eq_zero.1 this).resolve_left x0
  exact ⟨_, (sub_eq_zero.1 e)⟩
theorem neg_p0 {x : A.B0} (hx : x ∉ (algebraMap d.F A.B0).range) {y : Fin 2 → ℂ} {μ : ℂ} (hy : M0 A x *ᵥ y = μ • y)
    (hq : 0 < (q0 A y).re) : reF d (Ch.p0 A) (A.trd x ^ 2 - 4 * A.reducedNorm₂ x) < 0 := by
  have q0' : q0 A y ≠ 0 := fun e => by rw [e] at hq; simp at hq
  have y0 : y ≠ 0 := fun e => q0' (by simp [q0, e])
  have h1 := q_scale x y
  rw [hy, q_smul] at h1
  have h2 : star μ * μ = (reF d (Ch.p0 A) (A.reducedNorm₂ x) : ℂ) := mul_right_cancel₀ q0' h1
  have h3 := (eig_iff _ μ).1 ⟨y, y0, hy⟩
  rw [M_tr, M_det] at h3
  have hne := Ch.realEmbedding_ne_zero (Ch.p0 A) (nrd_ne_zero_of_not_mem_range hx)
  have hd := Ch.realEmbedding_ne_zero (Ch.p0 A) (disc_B hx)
  rw [← rF_eq_reF] at hd ⊢
  rw [← rF_eq_reF] at h2 h3 hne
  rw [← rF_eq_reF] at h3
  simp only [map_sub, map_mul, map_pow, map_ofNat] at hd ⊢
  exact quad_neg h2 h3 hne hd
theorem gram (H : Matrix (Fin 2) (Fin 2) ℂ) (v y : Fin 2 → ℂ) :
    (star v ⬝ᵥ (H *ᵥ v)) * (star y ⬝ᵥ (H *ᵥ y)) - (star v ⬝ᵥ (H *ᵥ y)) * (star y ⬝ᵥ (H *ᵥ v)) =
      H.det * (star (v 0 * y 1 - v 1 * y 0) * (v 0 * y 1 - v 1 * y 0)) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, det_fin_two, Pi.star_apply, star_sub, star_mul']
  ring
theorem q_ne {x : A.B0} (hd : reF d (Ch.p0 A) (A.trd x ^ 2 - 4 * A.reducedNorm₂ x) < 0) {μ : ℂ}
    (hμ : μ ^ 2 - (reF d (Ch.p0 A) (A.trd x) : ℂ) * μ + (reF d (Ch.p0 A) (A.reducedNorm₂ x) : ℂ) = 0) :
    ∃ y : Fin 2 → ℂ, M0 A x *ᵥ y = μ • y ∧ (q0 A y).re ≠ 0 := by
  rw [← rF_eq_reF] at hd
  simp only [map_sub, map_mul, map_pow, map_ofNat] at hd
  obtain ⟨n1, n2, n3⟩ := quad_rev (T := rF (Ch.p0 A) (A.trd x)) (N := rF (Ch.p0 A) (A.reducedNorm₂ x)) hμ hd
  have r := fun ν => (eig_iff (M0 A x) ν).2
  rw [M_tr, M_det] at r
  obtain ⟨y, y0, hy⟩ := r μ hμ
  obtain ⟨y', y'0, hy'⟩ := r (star μ) n3
  refine ⟨y, hy, fun hq => ?_⟩
  have q00 : star y ⬝ᵥ (H0 A *ᵥ y) = 0 := Complex.ext hq (Ch.q_im H_herm y)
  have hN : (reF d (Ch.p0 A) (A.reducedNorm₂ x) : ℂ) = star μ * μ := n2.symm
  have m0 : μ ≠ 0 := fun e => n1 (by rw [e, star_zero])
  have b0 : star y ⬝ᵥ (H0 A *ᵥ y') = 0 := by
    have e := Ch.qf (M0 A x) (H0 A) y y'
    rw [M_H, hy, hy', smul_mulVec, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, hN, dotProduct_smul] at e
    simp only [smul_eq_mul] at e
    have e2 : star μ * (star μ - μ) * (star y ⬝ᵥ (H0 A *ᵥ y')) = 0 := by linear_combination e
    exact (mul_eq_zero.1 e2).resolve_left (mul_ne_zero (star_ne_zero.2 m0) (sub_ne_zero.2 n1))
  have id2 := gram (H0 A) y y'
  rw [q00, b0, zero_mul, zero_mul, sub_zero, eq_comm, mul_eq_zero, mul_eq_zero, star_eq_zero, or_self] at id2
  have D0 := id2.resolve_left fun e => by have := A.ind; rw [e] at this; simp at this
  have pr : ∀ i, y' i • y = y i • y' := fun i => by
    funext j
    fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination D0 | linear_combination -D0
  refine y'0 (funext fun i => ?_)
  have e1 := congrArg (M0 A x *ᵥ ·) (pr i)
  simp only [mulVec_smul, hy, hy'] at e1
  have e2 : (y' i * (μ - star μ)) • y = 0 := by
    have e3 : y i • star μ • y' = star μ • y' i • y := by rw [pr i, smul_comm]
    rw [e3] at e1
    rw [show y' i * (μ - star μ) = y' i * μ - star μ * y' i by ring, sub_smul, ← smul_smul, ← smul_smul, e1, sub_self]
  have e4 := (smul_eq_zero.1 e2).resolve_right y0
  exact (mul_eq_zero.1 e4).resolve_right (sub_ne_zero.2 n1.symm)
end arch
end SimilitudeLocalConditions
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP reE)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace SimilitudeLocalConditions
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s}
theorem conj_l {R : Type} [CommRing R] {W E : GL (Fin 2) R} {X Y Z : Matrix (Fin 2) (Fin 2) R} (h : W.val * X = Y * W.val)
    (h2 : Z * E.val = E.val * X) : (W * E⁻¹).val * Z = Y * (W * E⁻¹).val := by
  have e1 : E⁻¹.val * E.val = 1 := Units.inv_mul E
  have e2 : E.val * E⁻¹.val = 1 := Units.mul_inv E
  have e3 : E⁻¹.val * Z = X * E⁻¹.val := by
    calc E⁻¹.val * Z = E⁻¹.val * (Z * (E.val * E⁻¹.val)) := by rw [e2, mul_one]
      _ = E⁻¹.val * (E.val * X) * E⁻¹.val := by rw [← mul_assoc Z, h2]; simp only [mul_assoc]
      _ = _ := by rw [← mul_assoc, e1, one_mul]
  rw [Units.val_mul, mul_assoc, e3, ← mul_assoc, h, mul_assoc]
theorem conj_r {R : Type} [CommRing R] {W E : GL (Fin 2) R} {X Y Z : Matrix (Fin 2) (Fin 2) R} (h : W.val * X = Y * W.val)
    (h2 : Y * E.val = E.val * Z) : (E⁻¹ * W).val * X = Z * (E⁻¹ * W).val := by
  have e1 : E⁻¹.val * E.val = 1 := Units.inv_mul E
  have e2 : E.val * E⁻¹.val = 1 := Units.mul_inv E
  have e3 : E⁻¹.val * Y = Z * E⁻¹.val := by
    calc E⁻¹.val * Y = E⁻¹.val * (Y * (E.val * E⁻¹.val)) := by rw [e2, mul_one]
      _ = E⁻¹.val * (E.val * Z) * E⁻¹.val := by rw [← mul_assoc Y, h2]; simp only [mul_assoc]
      _ = _ := by rw [← mul_assoc, e1, one_mul]
  rw [Units.val_mul, mul_assoc, h, ← mul_assoc, e3, mul_assoc]
theorem psi_one_tmul_smul (t : d.K) (b : A.B) (u : Pl d.K) (h : u ≠ s) (h' : u ≠ conjPlace d.K s) :
    A.ψ u h h' (1 ⊗ₜ[d.K] (t • b)) = algebraMap d.K (Ew d.K u) t • A.ψ u h h' (1 ⊗ₜ[d.K] b) := by
  rw [TensorProduct.tmul_smul, ← algebraMap_smul (Ew d.K u) t, map_smul]
theorem conj_fin (hA : QuaternionJacquetLanglands.Alg) (t : A.Tr) (hs : conjPlace d.K s ≠ s) {δ : A.G} {g : G2 d} {x : A.B0} {x' : d.Q.Dˣ} {z : d.Kˣ}
    {c : ℚ} (h0 : c ≠ 0) (hδ : δ.1.val = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x)) (hg : g.1.val = (z : d.K) • Cl.mq x'.val)
    (hc : algebraMap d.F d.K (A.reducedNorm₂ x) * (z * star (z : d.K)) = c)
    (hc' : algebraMap d.F d.K (d.Q.reducedNorm₂ x') * (z * star (z : d.K)) = c) {V : FiniteAdelicGL2 d.K} (hV : IsSimilitudeAway s V 1)
    (hV' : ∀ u, u ≠ s → u ≠ conjPlace d.K s → (SimpleTraceFormula.cp u V).val * cF d u (d.Q.ι x') = cF d u (A.ι x) * (SimpleTraceFormula.cp u V).val) :
    ∃ η : H2 d s, (t.eG δ).1 = η * (t.eΓ g).1 * η⁻¹ := by
  obtain ⟨η, -, h2⟩ := Cl.mkH hs V 1 (fun u a b => by simpa [RationalSimilitudes.rationalIdeleInclusion] using hV u a b)
  refine ⟨η, (Cl.H_conj (Cl.eΓ_S2 t hA h0 hg hc') (Cl.S2_eG_of_rational t h0 hδ hc) fun u a b => ?_).symm⟩
  rw [mul_inv_eq_iff_eq_mul]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, Cl.eΓ_u t g u a b, Cl.p2_eG_val_of_rational t δ hδ u a b, h2 u a b, hg, psi_one_tmul_smul, (A.ι_loc u a b x).1,
    Cl.map_ev_smul_mq, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg _ (hV' u a b)
theorem mem_Del {δ : A.G} {g : A.Bˣ} (h : UnitaryTraceComparison.rationalToFiniteAdelicUnits g = δ.1) : δ ∈ TwistedShimuraCohomology.Del A.B A.C :=
  Subgroup.mem_subgroupOf.2 ⟨g, h⟩
theorem not_central {w : Pl d.K} {v : Over d.K w} {γ : A.G} (hγ : γ ∈ DominantEigenlineElements A.C A.I v) {x : A.B0} {z : d.K}
    (hv : γ.1.val = 1 ⊗ₜ[d.K] (z • A.i x)) : x ∉ (algebraMap d.F A.B0).range := by
  rintro ⟨f, rfl⟩
  obtain ⟨g, tt, n, lam, u, y, e1, e2, -⟩ := hγ
  have hb : (g : A.B) = algebraMap d.K A.B (z * algebraMap d.F d.K f) := by
    rw [map_mul, ← Algebra.smul_def, ← A.i_alg]
    exact Cl.inc_inj ((congrArg Units.val e1).trans hv)
  rw [hb, minpoly.eq_X_sub_C] at e2
  have := congrArg natDegree e2
  rw [natDegree_X_sub_C, show (X ^ 2 - C tt * X + C n : d.K[X]).natDegree = 2 by compute_degree!] at this
  omega
theorem eig_div {x : A.B0} {z : d.Kˣ} {y : Fin 2 → ℂ} {l : ℂ} {g : A.B} (hg : g = (z : d.K) • A.i x)
    (h : A.I.ψ g *ᵥ y = l • y) : M0 A x *ᵥ y = (l / Ch.p0 A z) • y := by
  have z0 : Ch.p0 A z ≠ 0 := (_root_.map_ne_zero _).2 z.ne_zero
  rw [hg, Ch.psi_smul A A.I.arch, smul_mulVec] at h
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ z0, one_smul]
theorem disc_neg {x : A.B0} (hx : x ∉ (algebraMap d.F A.B0).range) (h0 : reF d (Ch.p0 A) (A.trd x ^ 2 - 4 * A.reducedNorm₂ x) < 0)
    (φ : d.K →+* ℂ) : reF d φ (A.trd x ^ 2 - 4 * A.reducedNorm₂ x) < 0 := by
  by_cases c : InfinitePlace.mk φ = InfinitePlace.mk (Ch.p0 A)
  · rw [Ch.realEmbedding_eq_of_infinitePlace_eq c]; exact h0
  · exact discriminant_neg_at_definite_place hx φ c
theorem exD (hA : QuaternionJacquetLanglands.Alg) (hs : conjPlace d.K s ≠ s) (e : d.Q.Dˣ) {a : d.Fˣ} (he : d.Q.reducedNorm₂ e = a) :
    ∃ E : FiniteAdelicGL2 d.K, (∀ u, u ≠ s → u ≠ conjPlace d.K s → (SimpleTraceFormula.cp u E).val = Cl.mw u e) ∧ IsSimilitudeAway s E (rationalUnitsToIdeles d a) := by
  refine exP (P := d.Q.ι e) (P' := d.Q.ι (e⁻¹ : d.Q.Dˣ)) hs (fun u _ _ => ?_) fun u _ _ => ?_
  · exact ⟨(map_mul (Cl.mw u) _ _).symm.trans (by rw [Units.mul_inv, map_one]),
      (map_mul (Cl.mw u) _ _).symm.trans (by rw [Units.inv_mul, map_one])⟩
  · rw [← he]; exact Cl.det_mw hA u _
theorem _root_.HilbertGaloisRepresentation.mEx (hA : QuaternionJacquetLanglands.Alg) (hE : QuaternionJacquetLanglands.CMExtensionsEmbedInQuaternion) (hC : AdelicConjugacy) (hN : IdeleNormDecomposition) : MEx := by
  intro d s A t w v hs _ _ hK hU γ hγ
  obtain ⟨δ, hδ, rfl⟩ := hγ
  have hs' : conjPlace d.K s ≠ s := (hK.cz s 1 hs one_ne_zero).1
  obtain ⟨g, tt, n, lam, u, y, e1, -, -, -, -, e6, e7⟩ := id hδ
  obtain ⟨x, z, c, c0, hv, hc⟩ := (hU.2 δ).1 (mem_Del e1)
  have hb : (g : A.B) = (z : d.K) • A.i x := Cl.inc_inj ((congrArg Units.val e1).trans hv)
  have hx := not_central hδ hv
  have hneg := disc_neg hx (neg_p0 hx (eig_div hb e6) e7)
  have hreal : ∀ {m : d.F}, (∀ φ, reF d φ m < 0) → ∀ w : RP d.F, reE w m < 0 := fun h w => by
    obtain ⟨φ, hφ⟩ := emb_of_re (d := d) w
    rw [hφ]; exact h φ
  obtain ⟨x', ht, hn⟩ := hE d.F d.Q _ _ (hreal hneg)
  obtain ⟨a, W, ha, hW, hcn⟩ := core hA hC hN hs A ht.symm hn.symm (by rw [ht, hn]; exact disc_B hx)
    (by rw [ht, hn]; exact (A.sn x hx).2.1)
  obtain ⟨e, -, he⟩ := hE d.F d.Q 0 a fun w => by
    obtain ⟨φ, hφ⟩ := emb_of_re (d := d) w
    have h1 : 0 < reE w a := by rw [hφ]; exact ha φ
    simp only [map_sub, map_mul, map_pow, map_zero, map_ofNat]
    linarith
  have z0 : d.Q.reducedNorm₂ 0 = 0 := by simpa using (Cl.q_alg hA (d := d) 0).2
  have e0 : e ≠ 0 := by rintro rfl; exact a.ne_zero (he.symm.trans z0)
  have x'0 : x' ≠ 0 := by rintro rfl; exact nrd_ne_zero_of_not_mem_range hx (hn.symm.trans z0)
  let eu : d.Q.Dˣ := Units.mk0 e e0
  let x2 : d.Q.Dˣ := eu * Units.mk0 x' x'0 * eu⁻¹
  have hcj : d.Q.trd x2 = d.Q.trd x' ∧ d.Q.reducedNorm₂ x2 = d.Q.reducedNorm₂ x' := Cl.q_conj hA x' eu
  have hc2 : algebraMap d.F d.K (d.Q.reducedNorm₂ x2) * (z * star (z : d.K)) = c := by rw [hcj.2, hn]; exact hc
  obtain ⟨E, hE1, hE2⟩ := exD hA hs' eu he
  obtain ⟨g', hg'⟩ := Cl.exΓ hA (x := x2) (z := z) c0.ne' hc2
  have hV : IsSimilitudeAway s (W * E⁻¹) 1 := by
    have := hW.mul hE2.inv
    rwa [mul_inv_cancel] at this
  obtain ⟨η, hη⟩ := conj_fin hA t hs' c0.ne' hv hg' hc hc2 hV fun u a b => by
    have e3 : Cl.mw u x2.val * Cl.mw u eu.val = Cl.mw u eu.val * Cl.mw u x' := by
      rw [← map_mul, ← map_mul]
      congr 1
      change eu.val * x' * eu⁻¹.val * eu.val = _
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [map_mul, map_inv]
    exact conj_l (hcn u a b) (by rw [hE1 u a b]; exact e3)
  refine ⟨t.eΓ g', ⟨δ, hδ, rfl⟩, (Cl.mem_Δ' t hK _).2 ⟨x2, z, c, c0, ?_, hc2⟩, ⟨x, x2, z, ?_, ?_, ?_, ?_⟩, η, hη⟩
  · rw [t.eΓ.symm_apply_apply]; exact hg'
  · rw [t.eG.symm_apply_apply]; exact hv
  · rw [t.eΓ.symm_apply_apply]; exact hg'
  · rw [hcj.1, ht]
  · rw [hcj.2, hn]
end SimilitudeLocalConditions
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP reE)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace SimilitudeLocalConditions
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s}
theorem M_mul (a b : A.B0) : M0 A (a * b) = M0 A a * M0 A b := by simp only [M0, map_mul]
theorem M_one : M0 A 1 = 1 := by simp only [M0, map_one]
theorem A_conj (e : A.B0ˣ) (x : A.B0) : A.trd (e * x * e⁻¹.val) = A.trd x ∧ A.reducedNorm₂ (e * x * e⁻¹.val) = A.reducedNorm₂ x := by
  constructor
  · apply (rF (Ch.p0 A)).injective
    apply Complex.ofReal_injective
    change (reF d (Ch.p0 A) _ : ℂ) = (reF d (Ch.p0 A) _ : ℂ)
    rw [← M_tr, ← M_tr, M_mul, M_mul, Matrix.trace_mul_comm, ← M_mul, ← M_mul, ← mul_assoc, Units.inv_mul, one_mul]
  · rw [map_mul, map_mul, mul_comm (A.reducedNorm₂ e.val), mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
theorem eig_conj (e : A.B0ˣ) {x : A.B0} {y : Fin 2 → ℂ} {μ : ℂ} (hy : M0 A x *ᵥ y = μ • y)
    (h : 0 < reF d (Ch.p0 A) (A.reducedNorm₂ e) * (q0 A y).re) :
    ∃ y' : Fin 2 → ℂ, M0 A (e * x * e⁻¹.val) *ᵥ y' = μ • y' ∧ 0 < (q0 A y').re := by
  refine ⟨M0 A e *ᵥ y, ?_, ?_⟩
  · have : M0 A (e * x * e⁻¹.val) * M0 A e = M0 A e * M0 A x := by
      rw [← M_mul, ← M_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [mulVec_mulVec, this, ← mulVec_mulVec, hy, mulVec_smul]
  · rw [q_scale, Complex.re_ofReal_mul]; exact h
theorem reducedNorm_zero₃ : A.reducedNorm₂ 0 = 0 := by
  have := A.cay 0
  rw [zero_mul, eq_comm, map_eq_zero] at this
  exact this
theorem sign {x : A.B0} (hd : reF d (Ch.p0 A) (A.trd x ^ 2 - 4 * A.reducedNorm₂ x) < 0) {μ : ℂ}
    (hμ : μ ^ 2 - (reF d (Ch.p0 A) (A.trd x) : ℂ) * μ + (reF d (Ch.p0 A) (A.reducedNorm₂ x) : ℂ) = 0) :
    ∃ x₂, A.trd x₂ = A.trd x ∧ A.reducedNorm₂ x₂ = A.reducedNorm₂ x ∧ ∃ y : Fin 2 → ℂ, M0 A x₂ *ᵥ y = μ • y ∧ 0 < (q0 A y).re := by
  obtain ⟨y, hy, hq⟩ := q_ne hd hμ
  rcases lt_or_gt_of_ne hq with hq | hq
  · obtain ⟨e, he⟩ := A.neg
    have e0 : e ≠ 0 := by
      rintro rfl
      rw [reducedNorm_zero₃] at he
      simp [reF] at he
    obtain ⟨y', h1, h2⟩ := eig_conj (Units.mk0 e e0) hy (mul_pos_of_neg_of_neg he hq)
    exact ⟨_, (A_conj _ x).1, (A_conj _ x).2, y', h1, h2⟩
  · exact ⟨x, rfl, rfl, y, hy, hq⟩
theorem root_ex {w : Pl d.K} (v : Over d.K w) {t n : d.K} (ht : t ≠ 0)
    (hv : w.valuation d.K n < w.valuation d.K t ^ 2) :
    ∃ (lam : Qb) (u : (ClosureValuationRing v.P)ˣ), aeval lam (X ^ 2 - C t * X + C n : d.K[X]) = 0 ∧ lam = t * ClosureValuationRing.toQ v.P u := by
  set m : d.K := n / t ^ 2 with hm
  have hm' : m * t ^ 2 = n := by rw [hm]; field_simp
  have hvt : w.valuation d.K t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  have hlt : w.valuation d.K m < 1 := by
    rw [hm, map_div₀, map_pow]
    exact (div_lt_one₀ (zero_lt_iff.2 (pow_ne_zero 2 hvt))).2 hv
  let p : d.K[X] := X ^ 2 - X + C m
  have c1 : p.coeff 1 = -1 := by simp [p, coeff_X]
  have c0 : p.coeff 0 = m := by simp [p, coeff_X, coeff_C]
  obtain ⟨μ, ⟨hμ, u, hu⟩, -⟩ := UnitarySimilitudeShimura.IntegralAtPlaceElements.unit_root v 1 p (by simp only [p]; monicity!) (by simp only [p]; compute_degree!)
    (by rw [c1, Valuation.map_neg, map_one]) (fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [c0]; exact hlt)
  refine ⟨t * μ, u, ?_, by rw [hu]⟩
  simp only [p, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] at hμ ⊢
  have e : algebraMap d.K Qb n = algebraMap d.K Qb m * (t : Qb) ^ 2 := by
    rw [← hm', map_mul, map_pow]; rfl
  rw [e]
  change ((t : Qb) * μ) ^ 2 - (t : Qb) * ((t : Qb) * μ) + algebraMap d.K Qb m * (t : Qb) ^ 2 = 0
  linear_combination (t : Qb) ^ 2 * hμ
theorem aeval_g (x : A.B0) (z : d.K) : aeval (z • A.i x) (X ^ 2 - C (z * algebraMap d.F d.K (A.trd x)) * X +
    C (z ^ 2 * algebraMap d.F d.K (A.reducedNorm₂ x)) : d.K[X]) = 0 := by
  have hc : A.i x * A.i x = algebraMap d.F d.K (A.trd x) • A.i x - algebraMap d.F d.K (A.reducedNorm₂ x) • (1 : A.B) := by
    have := congrArg A.i (A.cay x)
    rw [map_mul, map_sub, A.i_alg, A.i_alg, mul_sub, ← Algebra.commutes, ← Algebra.smul_def] at this
    rw [Algebra.smul_def _ (1 : A.B), mul_one, ← this]; abel
  have e3 : aeval (z • A.i x) (X ^ 2 - C (z * algebraMap d.F d.K (A.trd x)) * X + C (z ^ 2 * algebraMap d.F d.K (A.reducedNorm₂ x)) : d.K[X]) =
      (z • A.i x) * (z • A.i x) - (z * algebraMap d.F d.K (A.trd x)) • (z • A.i x) + (z ^ 2 * algebraMap d.F d.K (A.reducedNorm₂ x)) • (1 : A.B) := by
    simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, pow_two, Algebra.smul_def, mul_one]
  rw [e3, smul_mul_smul_comm, hc]
  module
theorem irreducible_and_monic_quadratic_of_not_isSquare {L : Type} [Field L] [CharZero L] {b c : L} (hd : ¬ IsSquare (b ^ 2 - 4 * c)) :
    Irreducible (X ^ 2 - C b * X + C c : L[X]) ∧ (X ^ 2 - C b * X + C c : L[X]).Monic := by
  have hm : (X ^ 2 - C b * X + C c : L[X]).Monic := by monicity!
  have h2 : (X ^ 2 - C b * X + C c : L[X]).natDegree = 2 := by compute_degree!
  refine ⟨(Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hm (by omega) (by omega)).2 ?_, hm⟩
  refine Multiset.eq_zero_of_forall_notMem fun r hr => hd ?_
  have := (Polynomial.mem_roots'.1 hr).2
  simp [IsRoot] at this
  exact ⟨2 * r - b, by linear_combination (-4 : L) * this⟩
theorem ell_sq {L : Type} [Field L] [CharZero L] {M : Matrix (Fin 2) (Fin 2) L} (h : Irreducible M.charpoly) :
    ¬ IsSquare (M.trace ^ 2 - 4 * M.det) := by
  rintro ⟨r, hr⟩
  rw [Matrix.charpoly_fin_two] at h
  have hroot : IsRoot (X ^ 2 - C M.trace * X + C M.det : L[X]) ((M.trace + r) / 2) := by
    simp [IsRoot]
    linear_combination -hr / 4
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root h hroot
  have h2 : (X ^ 2 - C M.trace * X + C M.det : L[X]).degree = 2 := by compute_degree!
  rw [h1] at h2
  norm_num at h2
theorem charpoly_separable_of_discr_ne_zero {L : Type} [Field L] [CharZero L] {M : Matrix (Fin 2) (Fin 2) L} (h : M.trace ^ 2 - 4 * M.det ≠ 0) :
    M.charpoly.Separable := by
  rw [Matrix.charpoly_fin_two, Polynomial.separable_def]
  set b := M.trace
  set c := M.det
  have hi : C (b ^ 2 - 4 * c)⁻¹ * (C b ^ 2 - 4 * C c) = (1 : L[X]) := by
    rw [show (C b ^ 2 - 4 * C c : L[X]) = C (b ^ 2 - 4 * c) by simp only [map_sub, map_mul, map_pow, map_ofNat], ← C_mul, inv_mul_cancel₀ h, C_1]
  refine ⟨-4 * C (b ^ 2 - 4 * c)⁻¹, C (b ^ 2 - 4 * c)⁻¹ * (2 * X - C b), ?_⟩
  simp
  linear_combination hi
end SimilitudeLocalConditions
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP reE)
open UnitarySimilitudeShimura (RationalFiniteAdeles IsArch Inf Opp SplitE Far Over ClosureValuationRing GLw KOs)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace SimilitudeLocalConditions
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s}
theorem localFactor_mul (u : Pl d.K) (h : u ≠ s) (h' : u ≠ conjPlace d.K s) (a b : A.B0) :
    cF d u (A.ι (a * b)) = cF d u (A.ι a) * cF d u (A.ι b) := by
  rw [← (A.ι_loc u h h' _).1, ← (A.ι_loc u h h' a).1, ← (A.ι_loc u h h' b).1, ← map_mul (A.ψ u h h'),
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul A.i]
theorem cF_embedding_one (u : Pl d.K) (h : u ≠ s) (h' : u ≠ conjPlace d.K s) : cF d u (A.ι 1) = 1 := by
  rw [← (A.ι_loc u h h' _).1, map_one A.i, ← Algebra.TensorProduct.one_def, map_one]
theorem exB (hs : conjPlace d.K s ≠ s) (e : A.B0ˣ) {a : d.Fˣ} (he : A.reducedNorm₂ e = a) :
    ∃ E : FiniteAdelicGL2 d.K, (∀ u, u ≠ s → u ≠ conjPlace d.K s → (SimpleTraceFormula.cp u E).val = cF d u (A.ι e)) ∧ IsSimilitudeAway s E (rationalUnitsToIdeles d a) := by
  refine exP (P := A.ι e) (P' := A.ι (e⁻¹ : A.B0ˣ)) hs (fun u h h' => ?_) fun u h h' => ?_
  · rw [← localFactor_mul u h h', ← localFactor_mul u h h', Units.mul_inv, Units.inv_mul, cF_embedding_one u h h']
    exact ⟨rfl, rfl⟩
  · rw [← he]; exact (A.ι_loc u h h' _).2.2
theorem mem_Eset_of_eigenvector {w : Pl d.K} (v : Over d.K w) {x : A.B0ˣ} {z : d.Kˣ} {δ : A.G} {t₁ n₁ : d.K} {lam : Qb} {u : (ClosureValuationRing v.P)ˣ}
    {y : Fin 2 → ℂ} {μ : ℂ} (hδ : δ.1.val = 1 ⊗ₜ[d.K] ((z : d.K) • A.i x))
    (h1 : t₁ = z * algebraMap d.F d.K (A.trd x)) (h2 : n₁ = z ^ 2 * algebraMap d.F d.K (A.reducedNorm₂ x))
    (hi : ¬ IsSquare (t₁ ^ 2 - 4 * n₁)) (hv : w.valuation d.K n₁ < w.valuation d.K t₁ ^ 2)
    (hl : aeval lam (X ^ 2 - C t₁ * X + C n₁ : d.K[X]) = 0) (hu : lam = t₁ * ClosureValuationRing.toQ v.P u)
    (hy : M0 A x *ᵥ y = μ • y) (hμ : A.I.φ lam = Ch.p0 A z * μ) (hq : 0 < (q0 A y).re) : δ ∈ DominantEigenlineElements A.C A.I v := by
  let g : A.Bˣ := Units.map (algebraMap d.K A.B).toMonoidHom z * Units.map A.i.toMonoidHom x
  have hg : (g : A.B) = (z : d.K) • A.i x := (Algebra.smul_def _ _).symm
  have e1 : UnitaryTraceComparison.rationalToFiniteAdelicUnits g = δ.1 := Units.ext (by rw [hδ, ← hg]; rfl)
  obtain ⟨ir, mo⟩ := irreducible_and_monic_quadratic_of_not_isSquare hi
  have e2 : minpoly d.K (g : A.B) = X ^ 2 - C t₁ * X + C n₁ := by
    refine (minpoly.eq_of_irreducible_of_monic ir ?_ mo).symm
    rw [hg, h1, h2]; exact aeval_g _ _
  refine ⟨g, t₁, n₁, lam, u, y, e1, e2, hv, by rw [e2]; exact hl, hu, ?_, hq⟩
  rw [hg, Ch.psi_smul A A.I.arch, smul_mulVec, hy, smul_smul, hμ]
theorem _root_.HilbertGaloisRepresentation.mBack (hA : QuaternionJacquetLanglands.Alg) (hC : AdelicConjugacy) (hN : IdeleNormDecomposition) : EllipticClassesAreMatched := by
  intro d s A t w v hs hw hw' hK hU γ' hγ' hDom
  have hs' : conjPlace d.K s ≠ s := (hK.cz s 1 hs one_ne_zero).1
  obtain ⟨x', z, c, c0, hg, hc⟩ := (Cl.mem_Δ' t hK γ').1 hγ'
  obtain ⟨g, rfl⟩ : ∃ g, t.eΓ g = γ' := ⟨_, t.eΓ.apply_symm_apply γ'⟩
  rw [t.eΓ.symm_apply_apply] at hg
  set tq := d.Q.trd x' with htq
  set nq := d.Q.reducedNorm₂ x' with hnq
  set t₁ : d.K := z * algebraMap d.F d.K tq with ht₁
  set n₁ : d.K := z ^ 2 * algebraMap d.F d.K nq with hn₁
  have hmat : ∀ u, g.1.val.map (DefiniteUnitaryGroup.ev u) = algebraMap d.K (Ew d.K u) z • Cl.mw u x'.val := fun u => by
    rw [hg]; exact Cl.map_ev_smul_mq u z x'.val
  have htr : ∀ u, (g.1.val.map (DefiniteUnitaryGroup.ev u)).trace = algebraMap d.K (Ew d.K u) t₁ := fun u => by
    rw [hmat, Matrix.trace_smul, Cl.trace_mw hA, smul_eq_mul, ht₁, map_mul]; rfl
  have hdt : ∀ u, (g.1.val.map (DefiniteUnitaryGroup.ev u)).det = algebraMap d.K (Ew d.K u) n₁ := fun u => by
    rw [hmat, Matrix.det_smul, Cl.det_mw hA, Fintype.card_fin, hn₁, map_mul, map_pow]; rfl
  have hval : w.valuation d.K n₁ < w.valuation d.K t₁ ^ 2 := by
    have h : (p2 d w (t.eΓ g).1.1).val = g.1.val.map (DefiniteUnitaryGroup.ev w) := Cl.eΓ_u t g w hw hw'
    rw [Dom, h, hdt, htr] at hDom
    have e := fun a : d.K => HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w a
    rw [← e, ← e]; exact hDom
  have ht0 : t₁ ≠ 0 := fun e => by
    rw [e, map_zero, zero_pow two_ne_zero] at hval
    exact not_lt_zero hval
  have hΔ₁ : t₁ ^ 2 - 4 * n₁ ≠ 0 := fun e => by
    have e4 : w.valuation d.K (4 : d.K) ≤ 1 := by
      have e7 : algebraMap (𝓞 d.K) d.K 4 = 4 := map_ofNat _ 4
      exact (congrArg (w.valuation d.K) e7).symm.trans_le (w.valuation_le_one (K := d.K) (4 : 𝓞 d.K))
    have e5 : t₁ ^ 2 = 4 * n₁ := sub_eq_zero.1 e
    have e6 : w.valuation d.K t₁ ^ 2 ≤ w.valuation d.K n₁ := by
      rw [← map_pow, e5, map_mul]
      exact mul_le_of_le_one_left' e4
    exact absurd hval (not_lt.2 e6)
  have hdisc : t₁ ^ 2 - 4 * n₁ = (z : d.K) ^ 2 * algebraMap d.F d.K (tq ^ 2 - 4 * nq) := by
    rw [ht₁, hn₁]; simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
  have hΔ : tq ^ 2 - 4 * nq ≠ 0 := fun e => hΔ₁ (by rw [hdisc, e, map_zero, mul_zero])
  have hsp : (t.eΓ g).2.val = g.1.val.map (DefiniteUnitaryGroup.ev s) := Cl.eΓ_s t g
  have hd2 : ((t.eΓ g).2.val.trace ^ 2 - 4 * (t.eΓ g).2.val.det) = algebraMap d.K (Ew d.K s) (t₁ ^ 2 - 4 * n₁) := by
    rw [hsp, htr, hdt]; simp only [map_sub, map_mul, map_pow, map_ofNat]
  refine ⟨charpoly_separable_of_discr_ne_zero (by rw [hd2]; exact (map_ne_zero_iff _ (algebraMap d.K (Ew d.K s)).injective).2 hΔ₁), fun hE => ?_⟩
  have hsq₁ := ell_sq hE
  rw [hd2] at hsq₁
  have hsq : ¬ IsSquare (fu d s (tq ^ 2 - 4 * nq)) := fun ⟨r, hr⟩ => hsq₁ ⟨algebraMap d.K (Ew d.K s) z * r, by
    rw [hdisc, map_mul, map_pow]
    change _ * fu d s _ = _
    rw [hr]; ring⟩
  have hsqK : ¬ IsSquare (t₁ ^ 2 - 4 * n₁) := fun ⟨r, hr⟩ => hsq₁ ⟨algebraMap d.K (Ew d.K s) r, by rw [hr, map_mul]⟩
  have hnc : x'.val ∉ (algebraMap d.F d.Q.D).range := by
    rintro ⟨f, hf⟩
    refine hΔ ?_
    rw [htq, hnq, ← hf, (Cl.q_alg hA f).1, (Cl.q_alg hA f).2]; ring
  have hneg : ∀ φ, reF d φ (tq ^ 2 - 4 * nq) < 0 := fun φ => by
    obtain ⟨u, hu⟩ := re_of_emb (d := d) φ
    rw [hu]; exact (((hA d.F d.Q).2.1 x').2.2.2.2.2.1 hnc) u
  obtain ⟨x, ht, hn⟩ := A.emb tq nq hneg hsq
  obtain ⟨lam, u, hl, hu⟩ := root_ex v ht0 hval
  have z0 : Ch.p0 A z ≠ 0 := (_root_.map_ne_zero _).2 z.ne_zero
  obtain ⟨μ, hμ⟩ : ∃ μ, A.I.φ lam = Ch.p0 A z * μ := ⟨A.I.φ lam / Ch.p0 A z, by field_simp⟩
  have hq2 : μ ^ 2 - (reF d (Ch.p0 A) (A.trd x) : ℂ) * μ + (reF d (Ch.p0 A) (A.reducedNorm₂ x) : ℂ) = 0 := by
    have e := congrArg A.I.φ hl
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_zero] at e
    have e1 : ∀ a : d.K, A.I.φ (algebraMap d.K Qb a) = Ch.p0 A a := fun _ => rfl
    rw [e1, e1, hμ, ht₁, hn₁, map_mul, map_mul, map_pow, Ch.phi_F, Ch.phi_F, ← ht, ← hn] at e
    refine mul_left_cancel₀ (pow_ne_zero 2 z0) ?_
    rw [mul_zero, ← e]; ring
  obtain ⟨x₂, ht₂, hn₂, y, hy, hq⟩ := sign (x := x) (by rw [ht, hn]; exact hneg _) hq2
  obtain ⟨a, W, ha, hW, hcn⟩ := core hA hC hN hs A (x := x₂) (x' := x'.val) (ht₂.trans ht) (hn₂.trans hn) hΔ hsq
  obtain ⟨e, he⟩ := A.nrm a ha
  have e0 : e ≠ 0 := by rintro rfl; exact a.ne_zero (he.symm.trans reducedNorm_zero₃)
  let eu : A.B0ˣ := Units.mk0 e e0
  obtain ⟨htc, hnc'⟩ := A_conj eu⁻¹ x₂
  have hpos : 0 < reF d (Ch.p0 A) (A.reducedNorm₂ (eu⁻¹ : A.B0ˣ).val) := by
    have e1 : A.reducedNorm₂ (eu⁻¹ : A.B0ˣ).val * a = 1 := by
      rw [← he, ← map_mul]
      exact (congrArg A.reducedNorm₂ (Units.inv_mul eu)).trans (map_one _)
    have e2 := congrArg (rF (Ch.p0 A)) e1
    rw [map_mul, map_one] at e2
    exact (mul_pos_iff_of_pos_right (ha _)).1 (by rw [← rF_eq_reF, ← rF_eq_reF, e2]; exact one_pos)
  obtain ⟨y₃, hy₃, hq₃⟩ := eig_conj eu⁻¹ hy (mul_pos hpos hq)
  have hn₃ := hnc'.trans (hn₂.trans hn)
  have ht₃ := htc.trans (ht₂.trans ht)
  have nq0 : nq ≠ 0 := fun e => c0.ne' (by
    rw [e, map_zero, zero_mul] at hc
    exact_mod_cast hc.symm)
  have x₃0 : (eu⁻¹ : A.B0ˣ).val * x₂ * (eu⁻¹ : A.B0ˣ)⁻¹.val ≠ 0 := fun e => nq0 (by rw [← hn₃, e, reducedNorm_zero₃])
  let xu : A.B0ˣ := Units.mk0 _ x₃0
  have hc₃ : algebraMap d.F d.K (A.reducedNorm₂ xu) * (z * star (z : d.K)) = c := by
    change algebraMap d.F d.K (A.reducedNorm₂ ((eu⁻¹ : A.B0ˣ).val * x₂ * (eu⁻¹ : A.B0ˣ)⁻¹.val)) * _ = _
    rw [hn₃]; exact hc
  obtain ⟨δ, hδ⟩ := Cl.exG (x := xu) (z := z) c0.ne' hc₃
  have mem : δ ∈ DominantEigenlineElements A.C A.I v := mem_Eset_of_eigenvector v (x := xu) (z := z) hδ (by change _ = _ * algebraMap _ _ (A.trd (_ * _ * _)); rw [ht₃])
    (by change _ = _ * algebraMap _ _ (A.reducedNorm₂ (_ * _ * _)); rw [hn₃]) hsqK hval hl hu hy₃ hμ hq₃
  obtain ⟨E, hE1, hE2⟩ := exB hs' eu he
  have hV : IsSimilitudeAway s (E⁻¹ * W) 1 := by
    have := hE2.inv.mul hW
    rwa [inv_mul_cancel] at this
  obtain ⟨η, hη⟩ := conj_fin hA t hs' (x := xu.val) (x' := x') c0.ne' hδ hg hc₃ hc hV fun u a b => by
    rw [map_mul, map_inv]
    refine conj_r (hcn u a b) ?_
    rw [hE1 u a b, ← localFactor_mul u a b, ← localFactor_mul u a b]
    congr 2
    change x₂ * eu.val = eu.val * ((eu⁻¹ : A.B0ˣ).val * x₂ * (eu⁻¹ : A.B0ˣ)⁻¹.val)
    simp [mul_assoc]
  refine ⟨t.eG δ, ⟨δ, mem, rfl⟩, hγ', ⟨xu, x', z, ?_, ?_, ht₃, hn₃⟩, η, hη⟩
  · rw [t.eG.symm_apply_apply]; exact hδ
  · rw [t.eΓ.symm_apply_apply]; exact hg
end SimilitudeLocalConditions
end HilbertGaloisRepresentation
end
end
