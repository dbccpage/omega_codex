import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.ClassSet
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
section
open scoped NumberField Classical Topology Quaternion
open NumberField Matrix Filter
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP reE)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace UnitaryQuadraticExtension
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  (C : AdConj L)
theorem finiteAdeleMap_algebraMap (a : F) : UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L (algebraMap F (FiniteAdeles₄ F) a) = algebraMap L (FiniteAdeles₄ L) (algebraMap F L a) :=
  IsDedekindDomain.FiniteAdeleRing.ext _ fun u => (UnitaryTraceComparison.CMClassFieldTheory.ex_algebraMap_fu u).2 a
theorem algebraMap_finiteAdele_injective : Function.Injective (algebraMap L (FiniteAdeles₄ L)) := (algebraMap L (FiniteAdeles₄ L)).injective
theorem c_alg (a : L) : C.c (algebraMap L (FiniteAdeles₄ L) a) = algebraMap L (FiniteAdeles₄ L) (star a) := C.ext a
variable {C} (hfix : ∀ x, C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L).range)
include hfix
theorem conj_finiteAdeleMap (x : FiniteAdeles₄ F) : C.c (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L x) = UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L x := (hfix _).2 ⟨x, rfl⟩
theorem star_F (a : F) : star (algebraMap F L a) = algebraMap F L a := by
  apply algebraMap_finiteAdele_injective
  have := conj_finiteAdeleMap hfix (algebraMap F (FiniteAdeles₄ F) a)
  rwa [finiteAdeleMap_algebraMap, c_alg] at this
theorem ex_rho [IsTotallyReal F] (h2 : Module.finrank F L = 2) : ∃ (ρ : L) (δ₀ : F), ρ ≠ 0 ∧ star ρ = -ρ ∧
    ρ * ρ = algebraMap F L δ₀ ∧ (∀ a : L, ∃ s t : F, a = algebraMap F L s + algebraMap F L t * ρ) ∧
    ∀ w : RP F, reE w δ₀ < 0 := by
  obtain ⟨b, hb⟩ : ∃ b : L, star b ≠ b := by
    by_contra! h
    exact IsCMField.complexConj_ne_one (K := L) (AlgEquiv.ext h)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = b - star b := ⟨_, rfl⟩
  have r0 : ρ ≠ 0 := by rw [hρ]; exact sub_ne_zero.2 hb.symm
  have rs : star ρ = -ρ := by rw [hρ]; simp
  have h20 : (2 : L) ≠ 0 := two_ne_zero
  have li : LinearIndependent F ![(1 : L), ρ] := LinearIndependent.pair_iff.2 fun s t h => by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
    have h' := congrArg star h
    rw [star_add, star_mul', star_F hfix, star_F hfix, rs, star_zero] at h'
    have ht : algebraMap F L t = 0 := by
      have : 2 * (algebraMap F L t * ρ) = 0 := by linear_combination h - h'
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h20)).resolve_right r0
    have hs : algebraMap F L s = 0 := by rwa [ht, zero_mul, add_zero] at h
    exact ⟨(map_eq_zero _).1 hs, (map_eq_zero _).1 ht⟩
  have sp : ∀ a : L, ∃ s t : F, a = algebraMap F L s + algebraMap F L t * ρ := fun a => by
    have e := li.span_eq_top_of_card_eq_finrank' (by simp [h2])
    have : a ∈ Submodule.span F (Set.range ![(1 : L), ρ]) := by rw [e]; trivial
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at this
    obtain ⟨s, t, h⟩ := Submodule.mem_span_pair.1 this
    exact ⟨s, t, by rw [← h, Algebra.smul_def, Algebra.smul_def, mul_one]⟩
  obtain ⟨s, t, e⟩ := sp (ρ * ρ)
  have ht : algebraMap F L t = 0 := by
    have h' := congrArg star e
    rw [star_mul', rs, star_add, star_mul', star_F hfix, star_F hfix, rs] at h'
    have : 2 * (algebraMap F L t * ρ) = 0 := by linear_combination h' - e
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h20)).resolve_right r0
  rw [ht, zero_mul, add_zero] at e
  refine ⟨ρ, s, r0, rs, e, sp, fun w => ?_⟩
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  let _ : Algebra F ℂ := (w.1.embedding).toAlgebra
  let ψ : L →ₐ[F] ℂ := IsAlgClosed.lift
  have e1 : ψ ρ * ψ ρ = ((reE w s : ℝ) : ℂ) := by
    rw [← map_mul, e, ψ.commutes, Cl.re_coe]; rfl
  have e2 : (starRingEnd ℂ) (ψ ρ) = - ψ ρ := by
    have := IsCMField.complexEmbedding_complexConj L (ψ : L →+* ℂ) ρ
    rw [show IsCMField.complexConj L ρ = star ρ from rfl, rs, map_neg] at this
    exact this.symm
  have z0 : ψ ρ ≠ 0 := (map_ne_zero_iff _ ψ.toRingHom.injective).2 r0
  have hre : (ψ ρ).re = 0 := by
    have := congrArg Complex.re e2
    simp at this
    linarith
  have him : (ψ ρ).im ≠ 0 := fun h => z0 (Complex.ext hre h)
  have := congrArg Complex.re e1
  simp [Complex.mul_re, hre] at this
  have p : 0 < (ψ ρ).im * (ψ ρ).im := mul_self_pos.2 him
  linarith
end UnitaryQuadraticExtension
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Classical Topology Quaternion
open NumberField Matrix Filter
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP reE ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace UnitaryQuadraticExtension
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  (C : AdConj L)
abbrev AdelicMatrixTwo (L : Type) [Field L] [NumberField L] : Type := Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ L)
def fco (e' : Module.Basis (Fin 4) (FiniteAdeles₄ F) (Cl.FiniteAdeleMatrices F)) (i : Fin 4) (n : AdelicMatrixTwo L) : FiniteAdeles₄ L :=
  ∑ a, ∑ b, n a b * UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L (e'.repr (Matrix.single a b 1) i)
theorem baseChangeCoord_map (e' : Module.Basis (Fin 4) (FiniteAdeles₄ F) (Cl.FiniteAdeleMatrices F)) (i : Fin 4) (m : Cl.FiniteAdeleMatrices F) :
    fco e' i (m.map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L)) = UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L (e'.repr m i) := by
  have : e'.repr m i = ∑ a, ∑ b, m a b * e'.repr (Matrix.single a b 1) i := by
    change e'.coord i m = _
    conv_lhs => rw [Matrix.matrix_eq_sum_single m]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have : Matrix.single a b (m a b) = m a b • Matrix.single a b (1 : FiniteAdeles₄ F) := by simp [Matrix.smul_single]
    rw [this, map_smul, smul_eq_mul]; rfl
  rw [this, fco]
  simp only [map_sum, map_mul, Matrix.map_apply]
theorem continuous_baseChangeCoord (e' : Module.Basis (Fin 4) (FiniteAdeles₄ F) (Cl.FiniteAdeleMatrices F)) (i : Fin 4) : Continuous (fco (L := L) e' i) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (continuous_id.matrix_elem a b).mul continuous_const
variable [IsTotallyReal F] (hA : Alg) (Q : Quat F)
include hA
theorem lat (A' : Set (AdelicMatrixTwo L)) (hA' : IsCompact A') (R : ℝ) :
    {x : Q.D | (Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) ∈ A' ∧ ∀ w, Quaternion.normSq (Q.φ w x) ≤ R}.Finite := by
  obtain ⟨e, e', he, hb⟩ := Cl.data hA Q
  have hS : IsCompact (⋃ i, fco (L := L) e' i '' A') :=
    isCompact_iUnion fun i => hA'.image (continuous_baseChangeCoord e' i)
  obtain ⟨M, hM, hM'⟩ := DefiniteUnitaryGroup.den_cpt (DefiniteUnitaryGroup.finiteIntegralAdeles L).toAddSubgroup DefiniteUnitaryGroup.isOpen_finiteIntegralAdeles DefiniteUnitaryGroup.den_ad hS
  have hf := Cl.fin0 Q.ι e e' he Q.φ Q.φ_alg hb (Cl.isCompact_quaternionPolyball (|R| + 1)) (Cl.isCompact_integralAdelicLattice e') M hM
  refine hf.subset fun x hx => ⟨fun w => ?_, ?_⟩
  · rw [Cl.archimedeanEmbedding_apply]
    exact Cl.nb ((hx.2 w))
  · have e1 : M • Q.ι x = Q.ι (M • x) := by simp
    rw [e1, SetLike.mem_coe, Cl.rational_mem_integralAdelicLattice_iff Q.ι e e' he]
    intro i
    have h1 := hM' _ (Set.mem_iUnion.2 ⟨i, _, hx.1, rfl⟩)
    rw [baseChangeCoord_map, Cl.repr_j Q.ι e e' he, finiteAdeleMap_algebraMap, ← map_nsmul] at h1
    have h2 : IsIntegral ℤ (M • algebraMap F L (e.repr x i)) := (DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff _).1 h1
    rw [← map_nsmul, CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F L).injective] at h2
    rw [map_nsmul, Finsupp.smul_apply]; exact h2
omit hA
abbrev uL (a : Lˣ) : (FiniteAdeles₄ L)ˣ := Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a
theorem val_baseChange_unit_mul_scalar (d : Q.Dˣ) (a : Lˣ) : (bc F L (Q.u d) * GeneralLinearGroup.scalar _ (uL a)).val =
    algebraMap L (FiniteAdeles₄ L) a.val • (Q.ι d.val).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) := by
  ext i j
  rw [Units.val_mul]
  simp [GeneralLinearGroup.scalar, bc, Quat.u, Matrix.mul_diagonal, mul_comm]
theorem map_quaternionMatrix_smul (c : F) (x : Q.D) : (Q.ι (c • x)).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) =
    algebraMap L (FiniteAdeles₄ L) (algebraMap F L c) • (Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) := by
  refine Matrix.ext fun i j => ?_
  rw [map_smul]
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Algebra.smul_def, map_mul, finiteAdeleMap_algebraMap]
variable {C} (hfix : ∀ x, C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L).range)
  (hUz : ∀ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), bc F L d * GeneralLinearGroup.scalar _ z ∈ U2 C ↔
    bcI F L (GeneralLinearGroup.det d) * (z * C.u z) = 1)
  (hΔ : ∀ g : U2 C, g ∈ Q.ΔU C ↔ ∃ (d : Q.Dˣ) (a : (L : Type)ˣ),
    g.1 = bc F L (Q.u d) * GeneralLinearGroup.scalar _ (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a))
include hA hUz in
theorem nrm {d : Q.Dˣ} {a : Lˣ} (h : bc F L (Q.u d) * GeneralLinearGroup.scalar _ (uL a) ∈ U2 C) :
    algebraMap F L (Q.reducedNorm₂ d.val) * (a.val * star a.val) = 1 := by
  have e := congrArg Units.val ((hUz _ _).1 h)
  apply algebraMap_finiteAdele_injective
  have h1 : (GeneralLinearGroup.det (Q.u d)).val = algebraMap F (FiniteAdeles₄ F) (Q.reducedNorm₂ d.val) := ((hA F Q).2.1 d.val).2.1
  rw [map_mul, map_mul, ← c_alg, map_one, ← finiteAdeleMap_algebraMap, ← h1]
  exact e
include hA hfix hUz hΔ in
theorem disc (h2 : Module.finrank F L = 2) (A : Set (U2 C)) (hAc : IsCompact A) : (A ∩ Q.ΔU C).Finite := by
  obtain ⟨ρ, δ₀, r0, rs, rr, sp, neg⟩ := ex_rho hfix h2
  have hv : Continuous fun g : U2 C => g.1.val := Units.continuous_val.comp continuous_subtype_val
  have hc : Continuous fun g : U2 C => g.1.val.map C.c := hv.matrix_map (DefiniteUnitaryGroup.cont_c C)
  let p1 : U2 C → AdelicMatrixTwo L := fun g => g.1.val + g.1.val.map C.c
  let p2 : U2 C → AdelicMatrixTwo L := fun g => algebraMap L (FiniteAdeles₄ L) ρ • (g.1.val - g.1.val.map C.c)
  have c1 : Continuous p1 := hv.add hc
  have c2 : Continuous p2 := continuous_matrix fun i j => continuous_const.mul ((hv.matrix_elem i j).sub (hc.matrix_elem i j))
  let R : ℝ := 4 + 4 * ∑ w : RP F, |reE w δ₀|
  have T1 := lat hA Q (p1 '' A) (hAc.image c1) R
  have T2 := lat hA Q (p2 '' A) (hAc.image c2) R
  let G : Q.D × Q.D → AdelicMatrixTwo L := fun p => algebraMap L (FiniteAdeles₄ L) (1 / 2) • ((Q.ι p.1).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) +
    algebraMap L (FiniteAdeles₄ L) ρ⁻¹ • (Q.ι p.2).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L))
  refine (((T1.prod T2).image G).preimage (f := fun g : U2 C => g.1.val)
    (fun x _ y _ h => Subtype.ext (Units.ext h))).subset ?_
  rintro δ ⟨hδA, hδ⟩
  obtain ⟨d, a, e⟩ := (hΔ δ).1 hδ
  obtain ⟨s, t, ea⟩ := sp a.val
  have hB : ∀ x : Q.D, ((Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L)).map C.c = (Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) := fun x =>
    Matrix.ext fun i j => conj_finiteAdeleMap hfix _
  have e1 : δ.1.val = algebraMap L (FiniteAdeles₄ L) a.val • (Q.ι d.val).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) := by
    rw [e]; exact val_baseChange_unit_mul_scalar Q d a
  have e2 : δ.1.val.map C.c = algebraMap L (FiniteAdeles₄ L) (star a.val) • (Q.ι d.val).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) := by
    rw [e1]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, c_alg]
    rw [conj_finiteAdeleMap hfix]
  have sa : star a.val = algebraMap F L s - algebraMap F L t * ρ := by
    rw [ea, star_add, star_mul', star_F hfix, star_F hfix, rs]; ring
  have hn := nrm hA Q hUz (d := d) (a := a) (by rw [← e]; exact δ.2)
  have hF : Q.reducedNorm₂ d.val * (s ^ 2 - t ^ 2 * δ₀) = 1 := by
    apply (algebraMap F L).injective
    rw [map_one, ← hn, sa, ea, map_mul, map_sub, map_mul, map_pow, map_pow, ← rr]
    ring
  have h1 := (hA F Q).2.1
  have hnd : ∀ (c : F), Q.reducedNorm₂ (c • d.val) = c ^ 2 * Q.reducedNorm₂ d.val := fun c => by
    rw [Algebra.smul_def, ((hA F Q).2.2.1 _ _).1, ((hA F Q).2.2.2.1 c).2]
  have bd : ∀ w, reE w (Q.reducedNorm₂ d.val) * (reE w s) ^ 2 ≤ 1 ∧
      reE w (Q.reducedNorm₂ d.val) * (reE w t) ^ 2 * (- reE w δ₀) ≤ 1 ∧ 0 < - reE w δ₀ := fun w => by
    have hp : 0 < reE w (Q.reducedNorm₂ d.val) := by
      rw [((h1 d.val).2.2.2.2.1 w).1]
      exact lt_of_le_of_ne (Quaternion.normSq_nonneg) (Ne.symm (by simp))
    have hw := congrArg (reE w) hF
    simp only [map_mul, map_sub, map_pow, map_one] at hw
    have hd := neg w
    have q1 : 0 ≤ reE w (Q.reducedNorm₂ d.val) * (reE w s) ^ 2 := by positivity
    have q2 : 0 ≤ reE w (Q.reducedNorm₂ d.val) * (reE w t) ^ 2 * (- reE w δ₀) :=
      mul_nonneg (by positivity) (by linarith)
    exact ⟨by nlinarith, by nlinarith, by linarith⟩
  have hR : ∀ w, 0 ≤ |reE w δ₀| ∧ |reE w δ₀| ≤ ∑ w : RP F, |reE w δ₀| := fun w =>
    ⟨abs_nonneg _, Finset.single_le_sum (f := fun w : RP F => |reE w δ₀|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ w)⟩
  have hx : (Q.ι ((2 * s) • d.val)).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) = p1 δ := by
    simp only [p1]
    rw [map_quaternionMatrix_smul, e2, e1, ← add_smul, ← map_add, sa, ea]
    congr 2
    simp only [map_mul, map_ofNat]; ring
  have hy : (Q.ι ((2 * t * δ₀) • d.val)).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) = p2 δ := by
    simp only [p2]
    rw [map_quaternionMatrix_smul, e2, e1, ← sub_smul, ← map_sub, sa, ea, smul_smul, ← map_mul]
    congr 2
    simp only [map_mul, map_ofNat, ← rr]; ring
  refine ⟨((2 * s) • d.val, (2 * t * δ₀) • d.val), ⟨⟨⟨δ, hδA, hx.symm⟩, fun w => ?_⟩, ⟨⟨δ, hδA, hy.symm⟩, fun w => ?_⟩⟩, ?_⟩
  · rw [← ((h1 _).2.2.2.2.1 w).1, hnd]
    obtain ⟨b1, -, -⟩ := bd w
    simp only [map_mul, map_pow, map_ofNat]
    have := hR w
    simp only [R]
    nlinarith
  · rw [← ((h1 _).2.2.2.2.1 w).1, hnd]
    obtain ⟨-, b2, b3⟩ := bd w
    simp only [map_mul, map_pow, map_ofNat]
    have h3 := hR w
    have h4 : |reE w δ₀| = - reE w δ₀ := abs_of_neg (by linarith)
    simp only [R]
    rw [h4] at h3
    have h5 := mul_le_mul_of_nonneg_right b2 b3.le
    nlinarith
  · have k1 : algebraMap L (FiniteAdeles₄ L) ρ⁻¹ * algebraMap L (FiniteAdeles₄ L) ρ = 1 := by
      rw [← map_mul, inv_mul_cancel₀ r0, map_one]
    have k2 : algebraMap L (FiniteAdeles₄ L) (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap L (FiniteAdeles₄ L)) 2, ← map_mul]; norm_num
    simp only [G]
    rw [hx, hy]
    refine Matrix.ext fun i j => ?_
    simp only [p1, p2, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Matrix.map_apply]
    linear_combination (δ.1.val i j) * k2 + (algebraMap L (FiniteAdeles₄ L) (1 / 2)) * (δ.1.val i j - C.c (δ.1.val i j)) * k1
end UnitaryQuadraticExtension
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Classical Topology Quaternion
open NumberField Matrix Filter
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP reE ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace UnitaryQuadraticExtension
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  {C : AdConj L} [IsTotallyReal F] (hA : Alg) (Q : Quat F)
  (hΔ : ∀ g : U2 C, g ∈ Q.ΔU C ↔ ∃ (d : Q.Dˣ) (a : (L : Type)ˣ),
    g.1 = bc F L (Q.u d) * GeneralLinearGroup.scalar _ (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a))
include hA hΔ
theorem c8b {δ : U2 C} (hδ : δ ∈ Q.ΔU C) : ∃ t n : L, δ.1.val.trace = algebraMap L _ t ∧ δ.1.val.det = algebraMap L _ n := by
  obtain ⟨d, a, e⟩ := (hΔ δ).1 hδ
  have e1 : δ.1.val = algebraMap L (FiniteAdeles₄ L) a.val • (Q.ι d.val).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) := by
    rw [e]; exact val_baseChange_unit_mul_scalar Q d a
  have h1 := (hA F Q).2.1 d.val
  refine ⟨a.val * algebraMap F L (Q.trd d.val), a.val ^ 2 * algebraMap F L (Q.reducedNorm₂ d.val), ?_, ?_⟩
  · rw [e1, Matrix.trace_smul, smul_eq_mul, map_mul, ← finiteAdeleMap_algebraMap, ← h1.1]
    simp [Matrix.trace_fin_two]
  · rw [e1, Matrix.det_smul, map_mul, map_pow, ← finiteAdeleMap_algebraMap, ← h1.2.1, RingHom.map_det]
    simp
theorem c8a {δ : U2 C} (hδ : δ ∈ Q.ΔU C) (w : Pl L) (hw : pw C w δ = 1) : δ = 1 := by
  obtain ⟨d, a, e⟩ := (hΔ δ).1 hδ
  have e1 : δ.1.val = algebraMap L (FiniteAdeles₄ L) a.val • (Q.ι d.val).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) := by
    rw [e]; exact val_baseChange_unit_mul_scalar Q d a
  have h1 := (hA F Q).2.1 d.val
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (Fv L w), B = fun i j => UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L (Q.ι d.val i j) w := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Fv L w, α = algebraMap L (FiniteAdeles₄ L) a.val w := ⟨_, rfl⟩
  have hw' : ∀ i j, α * B i j = (1 : Matrix (Fin 2) (Fin 2) (Fv L w)) i j := fun i j => by
    have := congrArg (fun g : GLv (Fin 2) w => g.val i j) hw
    simp only [pw, MonoidHom.comp_apply, Subgroup.coe_subtype] at this
    have h2 : (SimpleTraceFormula.cp w δ.1).val i j = δ.1.val i j w := rfl
    rw [h2, e1] at this
    rw [hα, hB]
    exact this
  have a0 : α ≠ 0 := fun h => by simpa [h] using hw' 0 0
  have t1 : B 0 0 + B 1 1 = algebraMap L (FiniteAdeles₄ L) (algebraMap F L (Q.trd d.val)) w := by
    have := congrArg (fun x => UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L x w) h1.1
    simp only [Matrix.trace_fin_two, map_add, finiteAdeleMap_algebraMap] at this
    rw [hB]; exact this
  have c2 : (2 : Fv L w) ≠ 0 := by
    have : CharZero (Fv L w) := charZero_of_injective_algebraMap (algebraMap L (Fv L w)).injective
    exact two_ne_zero
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : F, t₀ = Q.trd d.val / 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Fv L w, τ = algebraMap L (FiniteAdeles₄ L) (algebraMap F L t₀) w := ⟨_, rfl⟩
  have t2 : τ + τ = algebraMap L (FiniteAdeles₄ L) (algebraMap F L (Q.trd d.val)) w := by
    have : Q.trd d.val = t₀ + t₀ := by rw [ht₀]; ring
    rw [this, hτ, map_add, map_add]; rfl
  have b1 : B 0 0 = B 1 1 := mul_left_cancel₀ a0 (by rw [hw', hw']; simp)
  have b2 : B 0 1 = 0 := (mul_eq_zero.1 ((hw' 0 1).trans (by simp))).resolve_left a0
  have b3 : B 1 0 = 0 := (mul_eq_zero.1 ((hw' 1 0).trans (by simp))).resolve_left a0
  have b4 : B 0 0 = τ := by
    have : 2 * B 0 0 = 2 * τ := by linear_combination t1 - t2 + b1
    exact mul_left_cancel₀ c2 this
  have k : ∀ i j, B i j = if i = j then τ else 0 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [b2, b3, b4, ← b1]
  have kk : ∀ i j, UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L (Q.ι d.val i j) w = B i j := fun i j => by rw [hB]
  have h0 : d.val - algebraMap F Q.D t₀ = 0 := by
    refine ((hA F Q).2.1 _).2.2.2.2.2.2 (WeilDeligneTheory.A.und (algebraMap F L) w) (Matrix.ext fun i j => ?_)
    have z : UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L (Q.ι (d.val - algebraMap F Q.D t₀) i j) w = 0 := ?_
    · exact (UnitaryTraceComparison.CMClassFieldTheory.fu (E := F) w).injective (z.trans (map_zero (UnitaryTraceComparison.CMClassFieldTheory.fu (E := F) w)).symm)
    rw [map_sub, AlgHom.commutes, Matrix.sub_apply, Matrix.algebraMap_matrix_apply, map_sub]
    by_cases h : i = j
    · rw [if_pos h, finiteAdeleMap_algebraMap]
      have := k i j
      rw [if_pos h] at this
      change UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L (Q.ι d.val i j) w - algebraMap L (FiniteAdeles₄ L) (algebraMap F L t₀) w = 0
      rw [kk, this, hτ, sub_self]
    · rw [if_neg h, map_zero, sub_zero]
      have := k i j
      rw [if_neg h] at this
      rw [kk, this]
  have hd : d.val = algebraMap F Q.D t₀ := sub_eq_zero.1 h0
  have hβ : a.val * algebraMap F L t₀ = 1 := by
    apply (toV w).injective
    have := (hw' 0 0).trans (by simp : (1 : Matrix (Fin 2) (Fin 2) (Fv L w)) 0 0 = 1)
    rw [b4, hτ, hα] at this
    rw [map_mul, map_one]
    exact this
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  rw [e1, hd, AlgHom.commutes]
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp only [if_true, finiteAdeleMap_algebraMap, ← map_mul, hβ, map_one]
    simp
  · simp [h]
end UnitaryQuadraticExtension
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Classical Topology Quaternion
open NumberField Matrix Filter
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP reE ev IdeleGroup₃)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace UnitaryQuadraticExtension
section cl
variable {L : Type} [Field L] [NumberField L]
theorem cont_sc {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (GeneralLinearGroup.scalar (Fin 2) (R := A)) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_diagonal (A := fun (z : Aˣ) (_ : Fin 2) => z.val)
      (continuous_pi fun _ => Units.continuous_val),
    Continuous.matrix_diagonal (A := fun (z : Aˣ) (_ : Fin 2) => (z⁻¹).val)
      (continuous_pi fun _ => Units.continuous_coe_inv)⟩
theorem idele_cl (V : Subgroup (FiniteAdeles₄ L)ˣ) (hV : IsOpen (V : Set (FiniteAdeles₄ L)ˣ)) :
    ∃ Z : Finset (FiniteAdeles₄ L)ˣ, ∀ z, ∃ (a : Lˣ), ∃ z₀ ∈ Z, ∃ κ ∈ V, z = uL a * z₀ * κ := by
  obtain ⟨Cc, hC, -, h⟩ := AutomorphicRepresentationsGL.idele1_cpt (K := L)
  obtain ⟨Z, hZ⟩ := (hC.image continuous_snd).elim_finite_subcover (fun a : (FiniteAdeles₄ L)ˣ => {h | a⁻¹ * h ∈ V})
    (fun a => hV.preimage (continuous_const_mul _)) fun h _ => Set.mem_iUnion.2 ⟨h, by simp [one_mem]⟩
  refine ⟨Z, fun z => ?_⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : IdeleGroup₃ L, x₀ = (1, z) := ⟨_, rfl⟩
  have d : (AutomorphicRepresentationsGL.dK L : ℝ) ≠ 0 := by exact_mod_cast (AutomorphicRepresentationsGL.dK_pos (K := L)).ne'
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = -(Real.log (AutomorphicRepresentationsGL.abI x₀) / AutomorphicRepresentationsGL.dK L) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := h (AutomorphicRepresentationsGL.aI τ * x₀) (by
    rw [AutomorphicRepresentationsGL.ideleNorm_mul₃, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, hτ, mul_neg, mul_div_cancel₀ _ d, Real.exp_neg, Real.exp_log (AutomorphicRepresentationsGL.ideleNorm_pos₂ _),
      inv_mul_cancel₀ (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne'])
  have h1 : uL q * z ∈ Prod.snd '' Cc := ⟨_, hq, by
    rw [hx₀]
    show IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 L) L q * (1 * z) = _
    rw [one_mul]; rfl⟩
  obtain ⟨z₀, hz₀, hk⟩ := Set.mem_iUnion₂.1 (hZ h1)
  exact ⟨q⁻¹, z₀, hz₀, _, hk, by
    rw [show uL q⁻¹ = (uL q)⁻¹ from map_inv _ _]
    group⟩
end cl
section sim
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  (C : AdConj L) (Q : Quat F)
def bt : Q.Dˣ × Lˣ →* FiniteAdelicGL2 L where
  toFun p := bc F L (Q.u p.1) * GeneralLinearGroup.scalar _ (uL p.2)
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [mul_assoc (bc F L _) (bc F L _), ← mul_assoc (bc F L (Q.u q.1)), sc_comm (uL p.2) (bc F L (Q.u q.1))]
    simp only [mul_assoc]
def muA : Q.Dˣ × Lˣ →* (FiniteAdeles₄ L)ˣ where
  toFun p := bcI F L (GeneralLinearGroup.det (Q.u p.1)) * (uL p.2 * C.u (uL p.2))
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    ac_rfl
variable {C} (hfix : ∀ x, C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L).range)
include hfix
theorem map_conj_baseChange₂ (d : FiniteAdelicGL2 F) : GeneralLinearGroup.map C.c.toRingHom (bc F L d) = bc F L d :=
  Units.ext (Matrix.ext fun _ _ => conj_finiteAdeleMap hfix _)
theorem unitaryInvolution_mul_scalar_similitude (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ) : θ C (bc F L d * GeneralLinearGroup.scalar _ z) *
    GeneralLinearGroup.scalar _ (bcI F L (GeneralLinearGroup.det d) * (z * C.u z)) =
    bc F L d * GeneralLinearGroup.scalar _ z := by
  have hd : GeneralLinearGroup.det (bc F L d) = bcI F L (GeneralLinearGroup.det d) := det_map _ _
  have hz : GeneralLinearGroup.map C.c.toRingHom (GeneralLinearGroup.scalar (Fin 2) z) =
    GeneralLinearGroup.scalar _ (C.u z) := map_sc _ _
  have hn : nm (GeneralLinearGroup.scalar (Fin 2) (C.u z)) = GeneralLinearGroup.scalar (Fin 2) (C.u z)⁻¹ := by
    rw [detInvMul_apply, det_sc, ← map_mul]
    congr 1
    group
  rw [map_mul, th_def, th_def, map_conj_baseChange₂ hfix, hz, hn, detInvMul_apply, hd, ← sc_comm, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  congr 2
  rw [mul_left_comm (C.u z)⁻¹, inv_mul_cancel_left, mul_left_comm, inv_mul_cancel, mul_one]
omit hfix
def eF : (𝓞 F)ˣ →* Lˣ := Units.map ((algebraMap F L).comp (algebraMap (𝓞 F) F)).toMonoidHom
theorem val_integerUnitInclusion (η : (𝓞 F)ˣ) : (eF η : Lˣ).val = algebraMap F L (η.val : F) := rfl
theorem sc_KL (z : (FiniteAdeles₄ L)ˣ) : GeneralLinearGroup.scalar _ z ∈ productLevelSubgroup (fun w : Pl L => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) ↔
    z.val ∈ DefiniteUnitaryGroup.finiteIntegralAdeles L ∧ (z⁻¹).val ∈ DefiniteUnitaryGroup.finiteIntegralAdeles L := by
  have e : ∀ (y : (FiniteAdeles₄ L)ˣ) (w : Pl L) i j, (SimpleTraceFormula.cp w (GeneralLinearGroup.scalar (Fin 2) y)).val i j =
      if i = j then y.val w else 0 := fun y w i j => by
    by_cases h : i = j
    · subst h
      simp [SimpleTraceFormula.cp, GeneralLinearGroup.scalar]; rfl
    · simp [SimpleTraceFormula.cp, GeneralLinearGroup.scalar, h]
  have e' : ∀ (w : Pl L), (SimpleTraceFormula.cp w (GeneralLinearGroup.scalar (Fin 2) z))⁻¹ = SimpleTraceFormula.cp w (GeneralLinearGroup.scalar (Fin 2) z⁻¹) :=
    fun w => by simp only [map_inv]
  rw [mem_prod_integralGL2_iff]
  constructor
  · intro h
    refine ⟨fun w => (nle _).1 ?_, fun w => (nle _).1 ?_⟩
    · have := (SymplecticTransfer.mem_integralGLSubgroup.1 (h w)).1 0 0
      rwa [e, if_pos rfl] at this
    · have := (SymplecticTransfer.mem_integralGLSubgroup.1 (h w)).2 0 0
      rwa [e', e, if_pos rfl] at this
  · rintro ⟨h1, h2⟩ w
    refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [e]; split_ifs
      · exact (nle _).2 (h1 w)
      · simp
    · rw [e', e]; split_ifs
      · exact (nle _).2 (h2 w)
      · simp
theorem scalar_integerUnit_mem_prod_integralGL2 (η : (𝓞 F)ˣ) : GeneralLinearGroup.scalar _ (uL (eF η : Lˣ)) ∈ productLevelSubgroup (fun w : Pl L => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) := by
  have k : ∀ η : (𝓞 F)ˣ, (uL (eF η : Lˣ)).val ∈ DefiniteUnitaryGroup.finiteIntegralAdeles L := fun η => by
    show algebraMap L (FiniteAdeles₄ L) (algebraMap F L (η.val : F)) ∈ _
    rw [DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff]
    exact (RingOfIntegers.isIntegral_coe η.val).map (IsScalarTower.toAlgHom ℤ F L)
  refine (sc_KL _).2 ⟨k η, ?_⟩
  have : (uL (eF η : Lˣ))⁻¹ = uL (eF η⁻¹ : Lˣ) := by simp only [map_inv]
  rw [this]; exact k _
theorem th_KL {g : FiniteAdelicGL2 L} (h : g ∈ productLevelSubgroup (fun w : Pl L => SymplecticTransfer.IntegralGLSubgroup w (Fin 2))) :
    θ C g ∈ productLevelSubgroup (fun w : Pl L => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) :=
  mem_prod_integralGL2_iff.2 fun w => by
    rw [localComponent_unitaryInvolution C (conjPlace_conjPlace₉ w)]; exact tw_K C _ (mem_prod_integralGL2_iff.1 h _)
variable [IsTotallyReal F] (hA : Alg)
include hA
theorem val_similitudeIdele (p : Q.Dˣ × Lˣ) : (muA C Q p).val =
    algebraMap L (FiniteAdeles₄ L) (algebraMap F L (Q.reducedNorm₂ p.1.val) * (p.2.val * star p.2.val)) := by
  have h1 : (GeneralLinearGroup.det (Q.u p.1)).val = algebraMap F (FiniteAdeles₄ F) (Q.reducedNorm₂ p.1.val) := ((hA F Q).2.1 p.1.val).2.1
  rw [map_mul, map_mul, ← c_alg, ← finiteAdeleMap_algebraMap, ← h1]
  rfl
include hfix
theorem unit_of (h2 : Module.finrank F L = 2) {p : Q.Dˣ × Lˣ}
    (hp : GeneralLinearGroup.scalar _ (muA C Q p) ∈ productLevelSubgroup (fun w : Pl L => SymplecticTransfer.IntegralGLSubgroup w (Fin 2))) :
    ∃ ε : (𝓞 F)ˣ, muA C Q p = uL (eF ε : Lˣ) := by
  obtain ⟨ρ, δ₀, r0, rs, rr, sp, -⟩ := ex_rho hfix h2
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = algebraMap F L (Q.reducedNorm₂ p.1.val) * (p.2.val * star p.2.val) := ⟨_, rfl⟩
  have hst : star μ = μ := by
    rw [hμ, star_mul', star_F hfix, star_mul', star_star, mul_comm (star p.2.val)]
  obtain ⟨s, t, e⟩ := sp μ
  have ht : algebraMap F L t = 0 := by
    have h' := congrArg star e
    rw [hst, star_add, star_mul', star_F hfix, star_F hfix, rs] at h'
    have : 2 * (algebraMap F L t * ρ) = 0 := by linear_combination h' - e
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left two_ne_zero)).resolve_right r0
  rw [ht, zero_mul, add_zero] at e
  have hv : (muA C Q p).val = algebraMap L (FiniteAdeles₄ L) (algebraMap F L s) := by rw [val_similitudeIdele Q hA, ← hμ, e]
  have s0 : s ≠ 0 := fun h => by
    rw [h, map_zero, map_zero] at hv
    exact (muA C Q p).ne_zero hv
  have hi : ((muA C Q p)⁻¹).val = algebraMap L (FiniteAdeles₄ L) (algebraMap F L s⁻¹) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hv, ← map_mul, ← map_mul, mul_inv_cancel₀ s0, map_one, map_one])
  obtain ⟨q1, q2⟩ := (sc_KL _).1 hp
  rw [hv, DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff, CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F L).injective] at q1
  rw [hi, DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff, CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F L).injective] at q2
  obtain ⟨s', hs'⟩ : ∃ s' : 𝓞 F, (s' : F) = s := ⟨⟨s, q1⟩, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : 𝓞 F, (t' : F) = s⁻¹ := ⟨⟨s⁻¹, q2⟩, rfl⟩
  refine ⟨⟨s', t', RingOfIntegers.ext (by simp [hs', ht', s0]), RingOfIntegers.ext (by simp [hs', ht', s0])⟩, Units.ext ?_⟩
  rw [hv]
  show _ = algebraMap L (FiniteAdeles₄ L) (algebraMap F L (s' : F))
  rw [hs']
theorem similitudeIdele_integerUnit_eq_sq (η : (𝓞 F)ˣ) : muA C Q (1, eF η) = uL (eF η : Lˣ) ^ 2 := by
  refine Units.ext ?_
  rw [val_similitudeIdele Q hA]
  have : star (eF η : Lˣ).val = (eF η : Lˣ).val := by rw [val_integerUnitInclusion, star_F hfix]
  simp only [Units.val_one, this]
  have h1 := ((hA F Q).2.2.2.1 1).2
  rw [map_one] at h1
  rw [h1]; simp [sq]
end sim
end UnitaryQuadraticExtension
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Classical Topology Quaternion
open NumberField Matrix Filter
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP reE ev IdeleGroup₃)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace UnitaryQuadraticExtension
theorem mul_mul_mul_rearrange_of_commute {G : Type} [Group G] (x y k s t r : G) (h1 : y * s = s * y) (h2 : k * s = s * k) (h3 : k * t = t * k) :
    x * y * k * (s * t * r) = x * s * (y * t) * (k * r) := by
  simp only [mul_assoc]
  have : k * (s * (t * r)) = s * (t * (k * r)) := by
    rw [← mul_assoc k, h2, mul_assoc, ← mul_assoc k t, h3, mul_assoc]
  rw [this, ← mul_assoc y s, h1, mul_assoc]
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  {C : AdConj L} (Q : Quat F) [IsTotallyReal F] (hA : Alg) (hC : Cls)
  (hcont : Continuous (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L)) (hfix : ∀ x, C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L).range)
  (hUz : ∀ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), bc F L d * GeneralLinearGroup.scalar _ z ∈ U2 C ↔
    bcI F L (GeneralLinearGroup.det d) * (z * C.u z) = 1)
  (hΔ : ∀ g : U2 C, g ∈ Q.ΔU C ↔ ∃ (d : Q.Dˣ) (a : (L : Type)ˣ),
    g.1 = bc F L (Q.u d) * GeneralLinearGroup.scalar _ (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a))
  (hdz : ∀ g : U2 C, ∃ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), g.1 = bc F L d * GeneralLinearGroup.scalar _ z)
include hC hcont hdz in
theorem fin1 : ∃ M : Finset (FiniteAdelicGL2 L), ∀ x : U2 C, ∃ m ∈ M, ∃ p, ∃ κ ∈ productLevelSubgroup (fun w : Pl L => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)),
    x.1 = bt Q p * m * κ := by
  obtain ⟨X, hX⟩ := (hC F Q).1 ((productLevelSubgroup fun w : Pl L => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)).comap (bc F L))
    (isOpen_prod_integralGL2.preimage (cont_map _ hcont))
  obtain ⟨Z, hZ⟩ := idele_cl ((productLevelSubgroup fun w : Pl L => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)).comap (GeneralLinearGroup.scalar (Fin 2)))
    (isOpen_prod_integralGL2.preimage cont_sc)
  refine ⟨(X ×ˢ Z).image fun q => bc F L q.1 * GeneralLinearGroup.scalar _ q.2, fun x => ?_⟩
  obtain ⟨d, z, e⟩ := hdz x
  obtain ⟨γ, ⟨g0, rfl⟩, y, hy, k, hk, e2⟩ := hX d
  obtain ⟨a, z₀, hz₀, κ, hκ, e3⟩ := hZ z
  refine ⟨_, Finset.mem_image.2 ⟨(y, z₀), Finset.mem_product.2 ⟨hy, hz₀⟩, rfl⟩, (g0, a), _, mul_mem hk hκ, ?_⟩
  rw [e, e2, e3]
  simp only [map_mul]
  exact mul_mul_mul_rearrange_of_commute _ _ _ _ _ _ (sc_comm _ _) (sc_comm _ _) (sc_comm _ _)
include hC hcont hdz in
theorem fin2 : ∃ X₁ : Finset (U2 C), ∀ x : U2 C, ∃ x₀ ∈ X₁, ∃ p, ∃ κ ∈ productLevelSubgroup (fun w : Pl L => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)),
    x.1 = bt Q p * x₀.1 * κ := by
  obtain ⟨M, hM⟩ := fin1 Q hC hcont hdz
  choose m hm p κ hκ e using hM
  refine ⟨M.image (Function.invFun m), fun x => ?_⟩
  have hy : m (Function.invFun m (m x)) = m x := Function.invFun_eq ⟨x, rfl⟩
  refine ⟨Function.invFun m (m x), Finset.mem_image.2 ⟨m x, hm x, rfl⟩, p x * (p (Function.invFun m (m x)))⁻¹,
    (κ (Function.invFun m (m x)))⁻¹ * κ x, mul_mem (inv_mem (hκ _)) (hκ x), ?_⟩
  have e1 := e (Function.invFun m (m x))
  rw [hy] at e1
  rw [e x, map_mul, map_inv, e1]
  group
include hA hC hcont hdz hfix in
theorem fin3 (h2 : Module.finrank F L = 2) : ∃ (X₁ : Finset (U2 C)) (R : Finset (𝓞 F)ˣ), ∀ x : U2 C, ∃ x₀ ∈ X₁,
    ∃ r ∈ R, ∃ p, ∃ κ ∈ productLevelSubgroup (fun w : Pl L => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)),
    x.1 = bt Q p * x₀.1 * κ ∧ muA C Q p = uL (eF r : Lˣ) := by
  obtain ⟨X₁, hX⟩ := fin2 Q hC hcont hdz
  obtain ⟨R, hR⟩ := Cl.sq_fin (F := F)
  refine ⟨X₁, R, fun x => ?_⟩
  obtain ⟨x₀, hx₀, p, κ, hκ, e⟩ := hX x
  have hs : GeneralLinearGroup.scalar _ (muA C Q p) ∈ productLevelSubgroup (fun w : Pl L => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) := by
    have hθb : θ C (bt Q p) = bt Q p * (GeneralLinearGroup.scalar _ (muA C Q p))⁻¹ :=
      eq_mul_inv_of_mul_eq (unitaryInvolution_mul_scalar_similitude hfix (Q.u p.1) (uL p.2))
    have h := congrArg (θ C) e
    rw [map_mul, map_mul, show θ C x.1 = x.1 from x.2, show θ C x₀.1 = x₀.1 from x₀.2, hθb, e] at h
    have hc := sc_comm (muA C Q p)⁻¹ x₀.1
    rw [map_inv] at hc
    have h' : bt Q p * x₀.1 * κ = bt Q p * x₀.1 * ((GeneralLinearGroup.scalar _ (muA C Q p))⁻¹ * θ C κ) := by
      rw [h, mul_assoc (bt Q p) _ x₀.1, ← hc]; simp only [mul_assoc]
    have hk := mul_left_cancel h'
    rw [eq_inv_mul_iff_mul_eq] at hk
    rw [eq_mul_inv_of_mul_eq hk]
    exact mul_mem (th_KL hκ) (inv_mem hκ)
  obtain ⟨ε, hε⟩ := unit_of Q hfix hA h2 hs
  obtain ⟨r, hr, a, ha⟩ := hR ε
  have hb1 : bt Q (1, eF a) = GeneralLinearGroup.scalar _ (uL (eF a : Lˣ)) := by
    simp [bt]
  refine ⟨x₀, hx₀, r, hr, p * (1, eF a)⁻¹, GeneralLinearGroup.scalar _ (uL (eF a : Lˣ)) * κ,
    mul_mem (scalar_integerUnit_mem_prod_integralGL2 a) hκ, ?_, ?_⟩
  · rw [e, map_mul, map_inv, hb1]
    have hc := sc_comm (uL (eF a : Lˣ)) x₀.1
    calc bt Q p * x₀.1 * κ = bt Q p * (GeneralLinearGroup.scalar _ (uL (eF a : Lˣ)))⁻¹ *
        (x₀.1 * GeneralLinearGroup.scalar _ (uL (eF a : Lˣ))) * κ := by rw [hc]; group
      _ = _ := by group
  · rw [map_mul, map_inv, similitudeIdele_integerUnit_eq_sq Q hfix hA, hε, ha]
    simp only [uL, map_mul, map_pow]
    group
include hA hC hcont hdz hfix hUz hΔ in
theorem finite_doubleCoset_integralUnitaryLevel (h2 : Module.finrank F L = 2) :
    ∃ X : Finset (U2 C), ∀ x, ∃ δ ∈ Q.ΔU C, ∃ y ∈ X, ∃ k ∈ IntegralUnitaryLevel C, x = δ * y * k := by
  obtain ⟨X₁, R, hX⟩ := fin3 Q hA hC hcont hfix hdz h2
  choose x₀ hx₀ r hr p κ hκ e hm using hX
  let T : U2 C → U2 C × (𝓞 F)ˣ := fun x => (x₀ x, r x)
  refine ⟨(X₁ ×ˢ R).image (Function.invFun T), fun x => ?_⟩
  have hy : T (Function.invFun T (T x)) = T x := Function.invFun_eq ⟨x, rfl⟩
  have e1 : x₀ (Function.invFun T (T x)) = x₀ x := congrArg Prod.fst hy
  have e2 : r (Function.invFun T (T x)) = r x := congrArg Prod.snd hy
  have hq : muA C Q (p x * (p (Function.invFun T (T x)))⁻¹) = 1 := by
    rw [map_mul, map_inv, hm, hm, e2, mul_inv_cancel]
  have hU : bt Q (p x * (p (Function.invFun T (T x)))⁻¹) ∈ U2 C := (hUz _ _).2 hq
  have hD : (⟨_, hU⟩ : U2 C) ∈ Q.ΔU C := (hΔ _).2 ⟨_, _, rfl⟩
  refine ⟨_, hD, Function.invFun T (T x), Finset.mem_image.2 ⟨T x, Finset.mem_product.2 ⟨hx₀ x, hr x⟩, rfl⟩,
    (Function.invFun T (T x))⁻¹ * (⟨_, hU⟩ : U2 C)⁻¹ * x, ?_, by group⟩
  rw [IntegralUnitaryLevel, Subgroup.mem_subgroupOf]
  have : ((Function.invFun T (T x))⁻¹ * (⟨_, hU⟩ : U2 C)⁻¹ * x : U2 C).1 =
      (κ (Function.invFun T (T x)))⁻¹ * κ x := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [e x, e (Function.invFun T (T x)), e1, map_mul, map_inv]
    group
  rw [this]
  exact mul_mem (inv_mem (hκ _)) (hκ x)
omit [IsTotallyReal F] in
theorem cl_open (hX : ∃ X : Finset (U2 C), ∀ x, ∃ δ ∈ Q.ΔU C, ∃ y ∈ X, ∃ k ∈ IntegralUnitaryLevel C, x = δ * y * k)
    (K : Subgroup (U2 C)) (hK : IsOpen (K : Set (U2 C))) :
    ∃ X : Finset (U2 C), ∀ x, ∃ δ ∈ Q.ΔU C, ∃ y ∈ X, ∃ k ∈ K, x = δ * y * k := by
  obtain ⟨X₀, h0⟩ := hX
  obtain ⟨t, ht⟩ := (isCompact_integralUnitaryLevel C).elim_finite_subcover (fun a : U2 C => {h | a⁻¹ * h ∈ K})
    (fun a => hK.preimage (continuous_const_mul _)) fun h _ => Set.mem_iUnion.2 ⟨h, by simp [one_mem]⟩
  refine ⟨(X₀ ×ˢ t).image fun q => q.1 * q.2, fun x => ?_⟩
  obtain ⟨δ, hδ, y, hy, k, hk, e⟩ := h0 x
  obtain ⟨a, ha, hk'⟩ := Set.mem_iUnion₂.1 (ht hk)
  exact ⟨δ, hδ, y * a, Finset.mem_image.2 ⟨(y, a), Finset.mem_product.2 ⟨hy, ha⟩, rfl⟩, a⁻¹ * k, hk', by
    rw [e]; group⟩
end UnitaryQuadraticExtension
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
theorem uSoft (hA : Alg) (hC : Cls) (hH : AdelicHilbert90) : UnitaryGroupLatticeProperties := by
  intro F L _ _ _ _ _ C Q hemb h2
  obtain ⟨-, hcont, -, hfix, -, -, hUz, hdz, hΔ, -⟩ := hH F L C Q hemb h2
  have hdz' : ∀ g : U2 C, ∃ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), g.1 = bc F L d * GeneralLinearGroup.scalar _ z :=
    fun g => by
      obtain ⟨d, z, e, -⟩ := hdz g
      exact ⟨d, z, e⟩
  refine ⟨UnitaryQuadraticExtension.isOpen_integralUnitaryLevel C, UnitaryQuadraticExtension.isCompact_integralUnitaryLevel C, fun g => UnitaryQuadraticExtension.mem_KU_iff C, fun g g' h => UnitaryQuadraticExtension.unitary_ext_of_components C h,
    fun w g h => UnitaryQuadraticExtension.pw_cPl_eq_one C h, fun w g h => UnitaryQuadraticExtension.pw_cPl_mem_integral C h,
    fun K hK => UnitaryQuadraticExtension.cl_open Q (UnitaryQuadraticExtension.finite_doubleCoset_integralUnitaryLevel Q hA hC hcont hfix hUz hΔ hdz' h2) K hK,
    fun A hA' => UnitaryQuadraticExtension.disc (hA := hA) (Q := Q) (hfix := hfix) (hUz := hUz) (hΔ := hΔ) h2 A hA',
    fun δ hδ => ⟨fun w hw => UnitaryQuadraticExtension.c8a (hA := hA) (Q := Q) (hΔ := hΔ) hδ w hw,
      UnitaryQuadraticExtension.c8b (hA := hA) (Q := Q) (hΔ := hΔ) hδ⟩,
    fun w g => UnitaryQuadraticExtension.ex_a C w g, fun w hs => ⟨⟨_, UnitaryQuadraticExtension.isI_iw C hs⟩, fun i hi => ⟨?_, fun g hg => UnitaryQuadraticExtension.eq_splitPlaceEmbedding_component C hi hg,
      fun g h hg => UnitaryQuadraticExtension.commute_of_isI_of_pw_eq_one C hi g h hg, fun h hh => UnitaryQuadraticExtension.I_K C hi hh⟩⟩⟩
  rw [UnitaryQuadraticExtension.I_eq C hs hi]
  exact UnitaryQuadraticExtension.continuous_splitEmbedding C hs
end QuaternionJacquetLanglands
end
end
