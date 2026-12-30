import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.RationalPointsInSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.GeometricSums
import Gln.Functoriality.SmallRank.Analysis.DiscreteGroupSums.AlmostEverywhereSummable
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Submodularity
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
section
open Matrix Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TranslateSummability
abbrev G2 (R : Type) [CommRing R] := GL (Fin 2) R
section ring
variable {R S : Type} [CommRing R] [CommRing S]
theorem mul_e (x y : G2 R) (i j : Fin 2) : (x * y).val i j = x.val i 0 * y.val 0 j + x.val i 1 * y.val 1 j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
theorem up_inv (x : G2 R) (h : x.val 1 0 = 0) : (x⁻¹).val 1 0 = 0 ∧ x.val 0 0 * (x⁻¹).val 0 0 = 1 ∧ x.val 1 1 * (x⁻¹).val 1 1 = 1 := by
  have e1 := fun i j => mul_e x x⁻¹ i j
  simp only [mul_inv_cancel, Units.val_one] at e1
  have a00 := (e1 0 0).symm; have a11 := (e1 1 1).symm; have a10 := (e1 1 0).symm
  simp only [h, Matrix.one_apply_eq, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), zero_mul, zero_add] at a00 a11 a10
  have z : (x⁻¹).val 1 0 = 0 := by
    calc (x⁻¹).val 1 0 = (x.val 1 1 * (x⁻¹).val 1 1) * (x⁻¹).val 1 0 := by rw [a11, one_mul]
      _ = (x⁻¹).val 1 1 * (x.val 1 1 * (x⁻¹).val 1 0) := by ring
      _ = 0 := by rw [a10, mul_zero]
  refine ⟨z, ?_, a11⟩
  rw [z, mul_zero, add_zero] at a00
  exact a00
variable (R) in
def upperTriangularSubgroup₃ : Subgroup (G2 R) where
  carrier := {x | x.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    have hx' : x.val 1 0 = 0 := hx
    have hy' : y.val 1 0 = 0 := hy
    show (x * y).val 1 0 = 0
    rw [mul_e, hx', hy']; ring
  inv_mem' {x} hx := (up_inv x hx).1
theorem mem_b {x : G2 R} : x ∈ upperTriangularSubgroup₃ R ↔ x.val 1 0 = 0 := Iff.rfl
variable (R) in
def diagonalSubgroup₂ : Subgroup (G2 R) where
  carrier := {x | x.val 0 1 = 0 ∧ x.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    obtain ⟨p, p'⟩ := hx
    obtain ⟨r, r'⟩ := hy
    exact ⟨by rw [mul_e, p, r]; ring, by rw [mul_e, p', r']; ring⟩
  inv_mem' {x} hx := by
    obtain ⟨p, p'⟩ := hx
    obtain ⟨i1, i2, i3⟩ := up_inv x p'
    refine ⟨?_, i1⟩
    have e2 := mul_e x⁻¹ x 0 1
    simp only [inv_mul_cancel, Units.val_one, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), p, mul_zero, zero_add] at e2
    calc (x⁻¹).val 0 1 = (x⁻¹).val 0 1 * (x.val 1 1 * (x⁻¹).val 1 1) := by rw [i3, mul_one]
      _ = ((x⁻¹).val 0 1 * x.val 1 1) * (x⁻¹).val 1 1 := by ring
      _ = 0 := by rw [← e2, zero_mul]
theorem diagonalSubgroup_le_triangularSubgroup : diagonalSubgroup₂ R ≤ upperTriangularSubgroup₃ R := fun x h => h.2
theorem diagonalSubgroup_mul_comm {x y : G2 R} (hx : x ∈ diagonalSubgroup₂ R) (hy : y ∈ diagonalSubgroup₂ R) : x * y = y * x := by
  obtain ⟨p, p'⟩ := hx
  obtain ⟨r, r'⟩ := hy
  refine Units.ext (Matrix.ext fun i j => ?_)
  have := mul_e x y i j
  have := mul_e y x i j
  fin_cases i <;> fin_cases j <;> simp [mul_e, p, p', r, r', mul_comm]
def dd (x : upperTriangularSubgroup₃ R) : G2 R :=
  ⟨!![x.1.val 0 0, 0; 0, x.1.val 1 1], !![(x.1⁻¹).val 0 0, 0; 0, (x.1⁻¹).val 1 1],
    by
      obtain ⟨-, a, b⟩ := up_inv x.1 x.2
      rw [Matrix.mul_fin_two, a, b]; simp [Matrix.one_fin_two],
    by
      obtain ⟨-, a, b⟩ := up_inv x.1 x.2
      have a' : (x.1⁻¹).val 0 0 * x.1.val 0 0 = 1 := by rw [mul_comm]; exact a
      have b' : (x.1⁻¹).val 1 1 * x.1.val 1 1 = 1 := by rw [mul_comm]; exact b
      rw [Matrix.mul_fin_two, a', b']; simp [Matrix.one_fin_two]⟩
open Classical in
def diagonalPartOrOne (x : G2 R) : G2 R := if h : x ∈ upperTriangularSubgroup₃ R then dd ⟨x, h⟩ else 1
theorem diagonalPart_val {x : G2 R} (h : x ∈ upperTriangularSubgroup₃ R) : (diagonalPartOrOne x).val = !![x.val 0 0, 0; 0, x.val 1 1] := by
  rw [diagonalPartOrOne, dif_pos h]; rfl
theorem diagonalPart_mem (x : G2 R) (h : x ∈ upperTriangularSubgroup₃ R) : diagonalPartOrOne x ∈ diagonalSubgroup₂ R := by
  refine ⟨?_, ?_⟩ <;> rw [diagonalPart_val h] <;> simp
theorem diagonalPart_eq_self_of_diagonal {x : G2 R} (h : x ∈ diagonalSubgroup₂ R) : diagonalPartOrOne x = x := by
  refine Units.ext ?_
  rw [diagonalPart_val (diagonalSubgroup_le_triangularSubgroup h)]
  refine Matrix.ext fun i j => ?_
  obtain ⟨p, p'⟩ := h
  fin_cases i <;> fin_cases j <;> simp [p, p']
theorem diagonalPart_mul {x y : G2 R} (hx : x ∈ upperTriangularSubgroup₃ R) (hy : y ∈ upperTriangularSubgroup₃ R) : diagonalPartOrOne (x * y) = diagonalPartOrOne x * diagonalPartOrOne y := by
  refine Units.ext ?_
  rw [Units.val_mul, diagonalPart_val ((upperTriangularSubgroup₃ R).mul_mem hx hy), diagonalPart_val hx, diagonalPart_val hy, Matrix.mul_fin_two]
  have hx' : x.val 1 0 = 0 := hx
  have hy' : y.val 1 0 = 0 := hy
  simp [mul_e, hx', hy']
theorem diagonalPart_map (f : R →+* S) {x : G2 R} (h : x ∈ upperTriangularSubgroup₃ R) :
    diagonalPartOrOne (GeneralLinearGroup.map f x) = GeneralLinearGroup.map f (diagonalPartOrOne x) := by
  have h' : GeneralLinearGroup.map f x ∈ upperTriangularSubgroup₃ S := by
    show f (x.val 1 0) = 0
    rw [mem_b.1 h, map_zero]
  refine Units.ext ?_
  rw [diagonalPart_val h']
  show _ = (diagonalPartOrOne x).val.map f
  rw [diagonalPart_val h]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp
theorem map_mem_d (f : R →+* S) {x : G2 R} (h : x ∈ diagonalSubgroup₂ R) : GeneralLinearGroup.map f x ∈ diagonalSubgroup₂ S := by
  obtain ⟨p, p'⟩ := h
  refine ⟨?_, ?_⟩
  · show f (x.val 0 1) = 0
    rw [p, map_zero]
  · show f (x.val 1 0) = 0
    rw [p', map_zero]
theorem map_mem_b (f : R →+* S) {x : G2 R} (h : x ∈ upperTriangularSubgroup₃ R) : GeneralLinearGroup.map f x ∈ upperTriangularSubgroup₃ S := by
  show f (x.val 1 0) = 0
  rw [mem_b.1 h, map_zero]
theorem diagonalPart_conj {D x c : G2 R} (hD : D ∈ diagonalSubgroup₂ R) (hx : x ∈ upperTriangularSubgroup₃ R) (hc : c ∈ diagonalSubgroup₂ R) :
    diagonalPartOrOne (D⁻¹ * (x * c) * D) = diagonalPartOrOne x * c := by
  have hD' := diagonalSubgroup_le_triangularSubgroup hD
  have hc' := diagonalSubgroup_le_triangularSubgroup hc
  rw [diagonalPart_mul ((upperTriangularSubgroup₃ R).mul_mem ((upperTriangularSubgroup₃ R).inv_mem hD') ((upperTriangularSubgroup₃ R).mul_mem hx hc')) hD', diagonalPart_mul ((upperTriangularSubgroup₃ R).inv_mem hD') ((upperTriangularSubgroup₃ R).mul_mem hx hc'),
    diagonalPart_mul hx hc', diagonalPart_eq_self_of_diagonal hc, diagonalPart_eq_self_of_diagonal hD, diagonalPart_eq_self_of_diagonal ((diagonalSubgroup₂ R).inv_mem hD)]
  have h1 : diagonalPartOrOne x * c ∈ diagonalSubgroup₂ R := (diagonalSubgroup₂ R).mul_mem (diagonalPart_mem x hx) hc
  rw [diagonalSubgroup_mul_comm ((diagonalSubgroup₂ R).inv_mem hD) h1, mul_assoc, inv_mul_cancel, mul_one]
end ring
section top
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
theorem continuousOn_diagonalPart : ContinuousOn (diagonalPartOrOne (R := R)) (upperTriangularSubgroup₃ R : Set (G2 R)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  show Continuous fun x : (upperTriangularSubgroup₃ R : Set (G2 R)) => diagonalPartOrOne x.1
  have hv : ∀ i j, Continuous fun x : (upperTriangularSubgroup₃ R : Set (G2 R)) => x.1.val i j := fun i j =>
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  have hi : ∀ i j, Continuous fun x : (upperTriangularSubgroup₃ R : Set (G2 R)) => (x.1⁻¹).val i j := fun i j =>
    (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_elem i j
  have e : (fun x : (upperTriangularSubgroup₃ R : Set (G2 R)) => diagonalPartOrOne x.1) = fun x => dd ⟨x.1, x.2⟩ := by
    funext x
    exact dif_pos x.2
  rw [e, Units.continuous_iff]
  refine ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [hv 0 0, continuous_const, continuous_const, hv 1 1]
  · fin_cases i <;> fin_cases j
    exacts [hi 0 0, continuous_const, continuous_const, hi 1 1]
theorem isClosed_triangularSubgroup [T2Space R] : IsClosed (upperTriangularSubgroup₃ R : Set (G2 R)) :=
  isClosed_eq (Units.continuous_val.matrix_elem 1 0) continuous_const
end top
end TranslateSummability
end LocallySymmetricDeRham
end
end
section
open Matrix Topology NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TranslateSummability
variable {K : Type} [Field K] [NumberField K] (v : Pl K)
abbrev HA (K : Type) [Field K] [NumberField K] := AutomorphicRepresentationsGL.GA K (Fin 2)
def nF (x : Fv K v) : G2 (Fv K v) := ⟨!![1, x; 0, 1], !![1, -x; 0, 1],
  by simp [Matrix.mul_fin_two, Matrix.one_fin_two], by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩
theorem localUnipotent_add₂ (x y : Fv K v) : nF v (x + y) = nF v x * nF v y := by
  refine Units.ext ?_
  simp [nF, Matrix.mul_fin_two, add_comm]
def InverseUniformiserDiagonal : G2 (Fv K v) := (UnitaryTraceFormula.tk v 2 1)⁻¹
theorem heckeElement_val_eq_uniformiser : (UnitaryTraceFormula.tk v 2 1).val = !![(SymplecticTransfer.unif v).val, 0; 0, 1] := by
  show Matrix.diagonal _ = _
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
theorem heckeElement_mem_diagonalSubgroup : UnitaryTraceFormula.tk v 2 1 ∈ diagonalSubgroup₂ (Fv K v) := by
  refine ⟨?_, ?_⟩ <;> rw [heckeElement_val_eq_uniformiser] <;> simp
theorem DF_mem : InverseUniformiserDiagonal v ∈ diagonalSubgroup₂ (Fv K v) := (diagonalSubgroup₂ _).inv_mem (heckeElement_mem_diagonalSubgroup v)
theorem conj_localUnipotent (x : Fv K v) : InverseUniformiserDiagonal v * nF v x * (InverseUniformiserDiagonal v)⁻¹ = nF v ((SymplecticTransfer.unif v).val⁻¹ * x) := by
  have h : nF v x * UnitaryTraceFormula.tk v 2 1 = UnitaryTraceFormula.tk v 2 1 * nF v ((SymplecticTransfer.unif v).val⁻¹ * x) := by
    refine Units.ext ?_
    have : (SymplecticTransfer.unif v).val ≠ 0 := (SymplecticTransfer.unif v).ne_zero
    simp [nF, heckeElement_val_eq_uniformiser, this, mul_comm]
    field_simp
  rw [InverseUniformiserDiagonal, inv_inv, mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]
def adelicInverseUniformiserDiagonal : HA K := finitePlaceEmbeddingGL v (InverseUniformiserDiagonal v)
def nV (x : Fv K v) : HA K := finitePlaceEmbeddingGL v (nF v x)
theorem conj_adelicUnipotent (x : Fv K v) : adelicInverseUniformiserDiagonal v * nV v x * (adelicInverseUniformiserDiagonal v)⁻¹ = nV v ((SymplecticTransfer.unif v).val⁻¹ * x) := by
  rw [adelicInverseUniformiserDiagonal, nV, nV, ← conj_localUnipotent, map_mul, map_mul, map_inv]
theorem conj_pow_adelicUnipotent (m : ℕ) (x : Fv K v) : adelicInverseUniformiserDiagonal v ^ m * nV v (((SymplecticTransfer.unif v).val) ^ m * x) * (adelicInverseUniformiserDiagonal v ^ m)⁻¹ = nV v x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have : adelicInverseUniformiserDiagonal v ^ (m + 1) * nV v ((SymplecticTransfer.unif v).val ^ (m + 1) * x) * (adelicInverseUniformiserDiagonal v ^ (m + 1))⁻¹ =
        adelicInverseUniformiserDiagonal v ^ m * (adelicInverseUniformiserDiagonal v * nV v ((SymplecticTransfer.unif v).val ^ (m + 1) * x) * (adelicInverseUniformiserDiagonal v)⁻¹) * (adelicInverseUniformiserDiagonal v ^ m)⁻¹ := by
      rw [pow_succ]; group
    rw [this, conj_adelicUnipotent]
    have h2 : (SymplecticTransfer.unif v).val⁻¹ * ((SymplecticTransfer.unif v).val ^ (m + 1) * x) = (SymplecticTransfer.unif v).val ^ m * x := by
      have : (SymplecticTransfer.unif v).val ≠ 0 := (SymplecticTransfer.unif v).ne_zero
      rw [pow_succ]; field_simp
    rw [h2, ih]
def IntegralUnipotentSet : Set (HA K) := nV v '' Metric.closedBall 0 1
theorem continuous_localUnipotent : Continuous (nF v) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [continuous_const, continuous_id, continuous_const, continuous_const]
  · fin_cases i <;> fin_cases j
    exacts [continuous_const, continuous_neg, continuous_const, continuous_const]
theorem continuous_nV : Continuous (nV (K := K) v) := (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v).comp (continuous_localUnipotent v)
theorem isCompact_VV : IsCompact (IntegralUnipotentSet (K := K) v) := (isCompact_closedBall _ _).image (continuous_nV v)
open Classical in
theorem cover : ∃ T1 : Finset (HA K), (T1.card : ℝ) ≤ SymplecticTransfer.qv v ∧
    ∀ x ∈ IntegralUnipotentSet v, ∃ t ∈ T1, ∃ y ∈ IntegralUnipotentSet v, adelicInverseUniformiserDiagonal v * x * (adelicInverseUniformiserDiagonal v)⁻¹ = t * y := by
  obtain ⟨R, hc, -, -, hR⟩ := LocalHarmonicAnalysis.Four.exists_R v 1
  refine ⟨R.image fun r => nV v ((SymplecticTransfer.unif v).val⁻¹ * r), ?_, ?_⟩
  · refine le_trans ?_ (le_of_eq (hc.trans (pow_one _)))
    exact_mod_cast Finset.card_image_le
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    obtain ⟨r, hr, hxr⟩ := hR x hx'
    have hn : ‖((SymplecticTransfer.unif v).val)⁻¹‖ = SymplecticTransfer.qv v := by
      rw [norm_inv, SymplecticTransfer.norm_unif, inv_inv]
    have hq := SymplecticTransfer.residueCard_pos₃ v
    refine ⟨_, Finset.mem_image_of_mem _ hr, nV v ((SymplecticTransfer.unif v).val⁻¹ * (x - r)), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, hn]
      rw [pow_one] at hxr
      calc _ ≤ SymplecticTransfer.qv v * (SymplecticTransfer.qv v)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hq.ne'
    · rw [conj_adelicUnipotent, nV, nV, nV, ← map_mul, ← localUnipotent_add₂]
      congr 2
      ring
end TranslateSummability
end LocallySymmetricDeRham
end
end
section
open Matrix Topology NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TranslateSummability
section ring
variable {R : Type} [CommRing R]
theorem rad_iff (g : Matrix (Fin 2) (Fin 2) R) :
    SymplecticTransfer.Rad (fun a : Fin 2 => if a ≤ 0 then (1 : ℤ) else 0) g ↔ g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 1 0 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 0 (by simp), by simpa using h 1 1 (by simp), by simpa using h 1 0 (by simp)⟩
  · rintro ⟨p, q, r⟩ a b hab
    fin_cases a <;> fin_cases b <;> simp_all
variable (R) in
def usub : Subgroup (G2 R) where
  carrier := {x | x.val 0 0 = 1 ∧ x.val 1 1 = 1 ∧ x.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    obtain ⟨p, p', p''⟩ := hx
    obtain ⟨r, r', r''⟩ := hy
    exact ⟨by rw [mul_e, p, r, r'']; ring, by rw [mul_e, p', r', p'']; ring, by rw [mul_e, p'', r'']; ring⟩
  inv_mem' {x} hx := by
    obtain ⟨p, p', p''⟩ := hx
    obtain ⟨i1, i2, i3⟩ := up_inv x p''
    rw [p, one_mul] at i2
    rw [p', one_mul] at i3
    exact ⟨i2, i3, i1⟩
theorem mem_usub_of_diagonalPart_eq_one {z : G2 R} (h : z ∈ upperTriangularSubgroup₃ R) (h1 : diagonalPartOrOne z = 1) : z ∈ usub R := by
  have e := diagonalPart_val h
  rw [h1] at e
  have a := congrFun (congrFun e 0) 0
  have b := congrFun (congrFun e 1) 1
  simp at a b
  exact ⟨a.symm, b.symm, h⟩
theorem usub_le_triangularSubgroup : usub R ≤ upperTriangularSubgroup₃ R := fun x h => h.2.2
theorem diagonalPart_eq_one_of_mem_usub {z : G2 R} (h : z ∈ usub R) : diagonalPartOrOne z = 1 := by
  refine Units.ext ?_
  rw [diagonalPart_val (usub_le_triangularSubgroup h), h.1, h.2.1]
  simp [Matrix.one_fin_two]
end ring
variable {K : Type} [Field K] [NumberField K] (v : Pl K)
variable (K) in
def AdelicUnipotentRadical₄ : Subgroup (HA K) := AutomorphicRepresentationsGL.adelicUnipotentRadical K _ fun a => if a ≤ (0 : Fin 2) then 1 else 0
theorem U_snd {u : HA K} (hu : u ∈ AdelicUnipotentRadical₄ K) : u.2 ∈ usub (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := by
  induction hu using Subgroup.closure_induction with
  | mem g hg => exact (rad_iff _).1 hg.2.2
  | one => exact (usub _).one_mem
  | mul x y _ _ hx hy => exact (usub _).mul_mem hx hy
  | inv x _ hx => exact (usub _).inv_mem hx
def pv (x : HA K) : Fv K v := (AutomorphicRepresentationsGL.Loc.cp v x.2).val 0 1
theorem continuous_localProjection₄ : Continuous (pv (K := K) v) :=
  (Units.continuous_val.comp ((AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v).comp continuous_snd)).matrix_elem 0 1
theorem cp_eq_nF_pv_of_mem_Uz {u : HA K} (hu : u ∈ AdelicUnipotentRadical₄ K) : AutomorphicRepresentationsGL.Loc.cp v u.2 = nF v (pv v u) := by
  obtain ⟨p, q, r⟩ := U_snd hu
  have ev : ∀ i j, (AutomorphicRepresentationsGL.Loc.cp v u.2).val i j = AutomorphicRepresentationsGL.ev v (u.2.val i j) := fun _ _ => rfl
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j
  · show (AutomorphicRepresentationsGL.Loc.cp v u.2).val 0 0 = 1
    rw [ev, p, map_one]
  · rfl
  · show (AutomorphicRepresentationsGL.Loc.cp v u.2).val 1 0 = 0
    rw [ev, r, map_zero]
  · show (AutomorphicRepresentationsGL.Loc.cp v u.2).val 1 1 = 1
    rw [ev, q, map_one]
theorem aV_fst_eq_one : (adelicInverseUniformiserDiagonal v : HA K).1 = 1 := rfl
theorem a_comm (y : HA K) (hy : AutomorphicRepresentationsGL.Loc.cp v y.2 = 1) : adelicInverseUniformiserDiagonal v * y = y * adelicInverseUniformiserDiagonal v := by
  refine Prod.ext ?_ (AutomorphicRepresentationsGL.Loc.gl_ext fun w => ?_)
  · show (adelicInverseUniformiserDiagonal v).1 * y.1 = y.1 * (adelicInverseUniformiserDiagonal v).1
    rw [aV_fst_eq_one, one_mul, mul_one]
  · show AutomorphicRepresentationsGL.Loc.cp w ((adelicInverseUniformiserDiagonal v).2 * y.2) = AutomorphicRepresentationsGL.Loc.cp w (y.2 * (adelicInverseUniformiserDiagonal v).2)
    rw [map_mul, map_mul]
    by_cases h : w = v
    · subst h; rw [hy, one_mul, mul_one]
    · rw [adelicInverseUniformiserDiagonal, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h, one_mul, mul_one]
theorem hU (R : Set (HA K)) (hR : IsCompact R) (hRU : R ⊆ AdelicUnipotentRadical₄ K) : ∃ (m : ℕ) (Y : Set (HA K)), IsCompact Y ∧
    (∀ y ∈ Y, adelicInverseUniformiserDiagonal v * y = y * adelicInverseUniformiserDiagonal v) ∧ ∀ r ∈ R, ∃ x ∈ IntegralUnipotentSet v, ∃ y ∈ Y, r = adelicInverseUniformiserDiagonal v ^ m * x * (adelicInverseUniformiserDiagonal v ^ m)⁻¹ * y := by
  obtain ⟨C, hC⟩ := hR.exists_bound_of_continuousOn (continuous_localProjection₄ v).continuousOn
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (SymplecticTransfer.one_lt_residueCard₇ v)
  have hc : Continuous fun r : HA K => (nV v (pv v r))⁻¹ * r :=
    ((continuous_nV v).comp (continuous_localProjection₄ v)).inv.mul continuous_id
  refine ⟨m, _, hR.image hc, ?_, fun r hr => ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    refine a_comm v _ ?_
    show AutomorphicRepresentationsGL.Loc.cp v ((nV v (pv v r)).2⁻¹ * r.2) = 1
    rw [map_mul, map_inv, cp_eq_nF_pv_of_mem_Uz v (hRU hr), nV, AutomorphicRepresentationsGL.Loc.cp_jF_snd, inv_mul_cancel]
  · refine ⟨nV v ((SymplecticTransfer.unif v).val ^ m * pv v r), ⟨_, ?_, rfl⟩, _, ⟨r, hr, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, norm_pow, SymplecticTransfer.norm_unif, inv_pow]
      have hq : 0 < SymplecticTransfer.qv v ^ m := pow_pos (SymplecticTransfer.residueCard_pos₃ v) m
      rw [inv_mul_le_iff₀ hq, mul_one]
      exact (hC r hr).trans hm.le
    · rw [conj_pow_adelicUnipotent, mul_inv_cancel_left]
end TranslateSummability
end LocallySymmetricDeRham
end
end
section
open Matrix Topology NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL rationalToAdelicGL₄ scA aI)
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TranslateSummability
variable {K : Type} [Field K] [NumberField K] (v : Pl K)
variable (K) in
def AdelicUpperTriangular : Subgroup (HA K) :=
  ((Subgroup.pi Set.univ fun _ => upperTriangularSubgroup₃ ℝ).prod (Subgroup.pi Set.univ fun _ => upperTriangularSubgroup₃ ℂ)).prod (upperTriangularSubgroup₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ K))
variable (K) in
def AdelicDiagonal : Subgroup (HA K) :=
  ((Subgroup.pi Set.univ fun _ => diagonalSubgroup₂ ℝ).prod (Subgroup.pi Set.univ fun _ => diagonalSubgroup₂ ℂ)).prod (diagonalSubgroup₂ (AutomorphicRepresentationsGL.FiniteAdeles₄ K))
def dH (x : HA K) : HA K := ((fun w => diagonalPartOrOne (x.1.1 w), fun w => diagonalPartOrOne (x.1.2 w)), diagonalPartOrOne x.2)
theorem mem_adelicUpperTriangular {x : HA K} : x ∈ AdelicUpperTriangular K ↔ (∀ w, x.1.1 w ∈ upperTriangularSubgroup₃ ℝ) ∧ (∀ w, x.1.2 w ∈ upperTriangularSubgroup₃ ℂ) ∧ x.2 ∈ upperTriangularSubgroup₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := by
  simp [AdelicUpperTriangular, Subgroup.mem_prod, Subgroup.mem_pi, and_assoc]
theorem mem_adelicDiagonal {x : HA K} : x ∈ AdelicDiagonal K ↔ (∀ w, x.1.1 w ∈ diagonalSubgroup₂ ℝ) ∧ (∀ w, x.1.2 w ∈ diagonalSubgroup₂ ℂ) ∧ x.2 ∈ diagonalSubgroup₂ (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := by
  simp [AdelicDiagonal, Subgroup.mem_prod, Subgroup.mem_pi, and_assoc]
theorem adelicDiagonal_le_adelicUpperTriangular : AdelicDiagonal K ≤ AdelicUpperTriangular K := fun x h => by
  obtain ⟨a, b, c⟩ := mem_adelicDiagonal.1 h
  exact mem_adelicUpperTriangular.2 ⟨fun w => diagonalSubgroup_le_triangularSubgroup (a w), fun w => diagonalSubgroup_le_triangularSubgroup (b w), diagonalSubgroup_le_triangularSubgroup c⟩
theorem mul_comm_of_mem_DH {x y : HA K} (hx : x ∈ AdelicDiagonal K) (hy : y ∈ AdelicDiagonal K) : x * y = y * x := by
  obtain ⟨a, b, c⟩ := mem_adelicDiagonal.1 hx
  obtain ⟨a', b', c'⟩ := mem_adelicDiagonal.1 hy
  exact Prod.ext (Prod.ext (funext fun w => diagonalSubgroup_mul_comm (a w) (a' w)) (funext fun w => diagonalSubgroup_mul_comm (b w) (b' w))) (diagonalSubgroup_mul_comm c c')
theorem dH_conj_mul_eq {A y c : HA K} (hA : A ∈ AdelicDiagonal K) (hy : y ∈ AdelicUpperTriangular K) (hc : c ∈ AdelicDiagonal K) :
    dH (A⁻¹ * (y * c) * A) = dH y * c := by
  obtain ⟨a, b, e⟩ := mem_adelicDiagonal.1 hA
  obtain ⟨a', b', e'⟩ := mem_adelicUpperTriangular.1 hy
  obtain ⟨a'', b'', e''⟩ := mem_adelicDiagonal.1 hc
  exact Prod.ext (Prod.ext (funext fun w => diagonalPart_conj (a w) (a' w) (a'' w)) (funext fun w => diagonalPart_conj (b w) (b' w) (b'' w)))
    (diagonalPart_conj e e' e'')
theorem isClosed_BH : IsClosed (AdelicUpperTriangular K : Set (HA K)) := by
  have : (AdelicUpperTriangular K : Set (HA K)) = (⋂ w, (fun x : HA K => x.1.1 w) ⁻¹' (upperTriangularSubgroup₃ ℝ : Set _)) ∩
      (⋂ w, (fun x : HA K => x.1.2 w) ⁻¹' (upperTriangularSubgroup₃ ℂ : Set _)) ∩ ((fun x : HA K => x.2) ⁻¹' (upperTriangularSubgroup₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ K) : Set _)) := by
    ext x
    simp [mem_adelicUpperTriangular, and_assoc]
  rw [this]
  refine ((isClosed_iInter fun w => isClosed_triangularSubgroup.preimage (by fun_prop)).inter
    (isClosed_iInter fun w => isClosed_triangularSubgroup.preimage (by fun_prop))).inter (isClosed_triangularSubgroup.preimage continuous_snd)
theorem continuousOn_dH : ContinuousOn (dH (K := K)) (AdelicUpperTriangular K : Set (HA K)) := by
  refine ContinuousOn.prodMk (ContinuousOn.prodMk (continuousOn_pi.2 fun w => ?_) (continuousOn_pi.2 fun w => ?_)) ?_
  · exact continuousOn_diagonalPart.comp (by fun_prop : Continuous fun x : HA K => x.1.1 w).continuousOn fun x hx => (mem_adelicUpperTriangular.1 hx).1 w
  · exact continuousOn_diagonalPart.comp (by fun_prop : Continuous fun x : HA K => x.1.2 w).continuousOn fun x hx => (mem_adelicUpperTriangular.1 hx).2.1 w
  · exact continuousOn_diagonalPart.comp continuous_snd.continuousOn fun x hx => (mem_adelicUpperTriangular.1 hx).2.2
theorem rational_mem_adelicUpperTriangular {b : G2 K} (hb : b ∈ upperTriangularSubgroup₃ K) : rationalToAdelicGL₄ K _ b ∈ AdelicUpperTriangular K :=
  mem_adelicUpperTriangular.2 ⟨fun w => map_mem_b _ hb, fun w => map_mem_b _ hb, map_mem_b _ hb⟩
theorem rational_mem_adelicDiagonal {b : G2 K} (hb : b ∈ diagonalSubgroup₂ K) : rationalToAdelicGL₄ K _ b ∈ AdelicDiagonal K :=
  mem_adelicDiagonal.2 ⟨fun w => map_mem_d _ hb, fun w => map_mem_d _ hb, map_mem_d _ hb⟩
theorem dH_ratG_eq_ratG_diagonalPart {b : G2 K} (hb : b ∈ upperTriangularSubgroup₃ K) : dH (rationalToAdelicGL₄ K _ b) = rationalToAdelicGL₄ K _ (diagonalPartOrOne b) :=
  Prod.ext (Prod.ext (funext fun w => diagonalPart_map _ hb) (funext fun w => diagonalPart_map _ hb)) (diagonalPart_map _ hb)
theorem scal_mem {R : Type} [CommRing R] (u : Rˣ) : GeneralLinearGroup.scalar (Fin 2) u ∈ diagonalSubgroup₂ R := by
  refine ⟨?_, ?_⟩ <;> simp [GeneralLinearGroup.scalar]
theorem z_mem (c : ℝ) : scA (aI c) ∈ AdelicDiagonal K :=
  mem_adelicDiagonal.2 ⟨fun w => scal_mem _, fun w => scal_mem _, scal_mem _⟩
theorem aV_mem_DH : adelicInverseUniformiserDiagonal v ∈ AdelicDiagonal K := by
  refine mem_adelicDiagonal.2 ⟨fun w => (diagonalSubgroup₂ _).one_mem, fun w => (diagonalSubgroup₂ _).one_mem, ?_⟩
  have e : ∀ (i j : Fin 2), i ≠ j → (adelicInverseUniformiserDiagonal v : HA K).2.val i j = 0 := fun i j hij => AutomorphicRepresentationsGL.ext_ev fun w => by
    show (AutomorphicRepresentationsGL.Loc.cp w (adelicInverseUniformiserDiagonal v).2).val i j = 0
    by_cases h : w = v
    · subst h
      rw [adelicInverseUniformiserDiagonal, AutomorphicRepresentationsGL.Loc.cp_jF_snd]
      obtain ⟨p, p'⟩ := DF_mem w
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact p
      · exact p'
      · exact absurd rfl hij
    · rw [adelicInverseUniformiserDiagonal, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h]
      simp [Matrix.one_apply_ne hij]
  exact ⟨e 0 1 (by decide), e 1 0 (by decide)⟩
def RationalTriangularElements (c : ℝ) : Set (HA K) := {γ | ∃ (b : G2 K) (k : ℤ), b ∈ upperTriangularSubgroup₃ K ∧ γ = rationalToAdelicGL₄ K _ b * scA (aI c) ^ k}
theorem rat_U {u : G2 K} (hu : u ∈ usub K) : rationalToAdelicGL₄ K _ u ∈ AdelicUnipotentRadical₄ K := by
  obtain ⟨p, q, r⟩ := hu
  have key : ∀ {S : Type} [CommRing S] (f : K →+* S), SymplecticTransfer.Rad (fun a : Fin 2 => if a ≤ 0 then (1 : ℤ) else 0)
      (GeneralLinearGroup.map f u).val := fun f => (rad_iff _).2
    ⟨show f (u.val 0 0) = 1 by rw [p, map_one], show f (u.val 1 1) = 1 by rw [q, map_one],
      show f (u.val 1 0) = 0 by rw [r, map_zero]⟩
  exact Subgroup.subset_closure ⟨fun w => key _, fun w => key _, key _⟩
theorem hd (c : ℝ) (Q : Set (HA K)) (hQ : IsCompact Q) : ∃ Qd : Set (HA K), IsCompact Qd ∧ ∀ (n : ℕ), ∀ γ ∈ SimpleTraceFormula.Gam K 2 c, γ ∈ RationalTriangularElements c →
    (adelicInverseUniformiserDiagonal v ^ n)⁻¹ * γ * adelicInverseUniformiserDiagonal v ^ n ∈ Q → ∃ t ∈ SimpleTraceFormula.Gam K 2 c, t ∈ Qd ∧ adelicInverseUniformiserDiagonal v * t = t * adelicInverseUniformiserDiagonal v ∧ γ * t⁻¹ ∈ AdelicUnipotentRadical₄ K := by
  refine ⟨dH '' (Q ∩ AdelicUpperTriangular K), (hQ.inter_right isClosed_BH).image_of_continuousOn (continuousOn_dH.mono Set.inter_subset_right), ?_⟩
  rintro n _ - ⟨b, k, hb, rfl⟩ hq
  have hA : adelicInverseUniformiserDiagonal v ^ n ∈ AdelicDiagonal K := (AdelicDiagonal K).pow_mem (aV_mem_DH v) n
  have hz : scA (aI c) ^ k ∈ AdelicDiagonal K := (AdelicDiagonal K).zpow_mem (z_mem c) k
  have hrB := rational_mem_adelicUpperTriangular hb
  have hd' : diagonalPartOrOne b ∈ diagonalSubgroup₂ K := diagonalPart_mem b hb
  have hxB : (adelicInverseUniformiserDiagonal v ^ n)⁻¹ * (rationalToAdelicGL₄ K _ b * scA (aI c) ^ k) * adelicInverseUniformiserDiagonal v ^ n ∈ AdelicUpperTriangular K :=
    (AdelicUpperTriangular K).mul_mem ((AdelicUpperTriangular K).mul_mem ((AdelicUpperTriangular K).inv_mem (adelicDiagonal_le_adelicUpperTriangular hA)) ((AdelicUpperTriangular K).mul_mem hrB (adelicDiagonal_le_adelicUpperTriangular hz))) (adelicDiagonal_le_adelicUpperTriangular hA)
  have ht : rationalToAdelicGL₄ K _ (diagonalPartOrOne b) * scA (aI c) ^ k ∈ AdelicDiagonal K := (AdelicDiagonal K).mul_mem (rational_mem_adelicDiagonal hd') hz
  refine ⟨rationalToAdelicGL₄ K _ (diagonalPartOrOne b) * scA (aI c) ^ k, SimpleTraceFormula.Soft.mem_Gam.2 ⟨(diagonalPartOrOne b, k), rfl⟩, ⟨_, ⟨hq, hxB⟩, ?_⟩, mul_comm_of_mem_DH (aV_mem_DH v) ht, ?_⟩
  · rw [dH_conj_mul_eq hA hrB hz, dH_ratG_eq_ratG_diagonalPart hb]
  · have e : rationalToAdelicGL₄ K _ b * scA (aI c) ^ k * (rationalToAdelicGL₄ K _ (diagonalPartOrOne b) * scA (aI c) ^ k)⁻¹ = rationalToAdelicGL₄ K _ (b * (diagonalPartOrOne b)⁻¹) := by
      rw [map_mul, map_inv]; group
    rw [e]
    refine rat_U (mem_usub_of_diagonalPart_eq_one ((upperTriangularSubgroup₃ K).mul_mem hb ((upperTriangularSubgroup₃ K).inv_mem (diagonalSubgroup_le_triangularSubgroup hd'))) ?_)
    rw [diagonalPart_mul hb ((upperTriangularSubgroup₃ K).inv_mem (diagonalSubgroup_le_triangularSubgroup hd')), diagonalPart_eq_self_of_diagonal ((diagonalSubgroup₂ K).inv_mem hd'), mul_inv_cancel]
theorem hnorm {u : HA K} (hu : u ∈ AdelicUnipotentRadical₄ K) : (adelicInverseUniformiserDiagonal v)⁻¹ * u * adelicInverseUniformiserDiagonal v ∈ AdelicUnipotentRadical₄ K := by
  induction hu using Subgroup.closure_induction with
  | mem g hg =>
    have e1 : ((adelicInverseUniformiserDiagonal v)⁻¹ * g * adelicInverseUniformiserDiagonal v).1 = g.1 := by
      show (adelicInverseUniformiserDiagonal v).1⁻¹ * g.1 * (adelicInverseUniformiserDiagonal v).1 = _
      rw [aV_fst_eq_one]; simp
    refine Subgroup.subset_closure ⟨fun w => by rw [e1]; exact hg.1 w, fun w => by rw [e1]; exact hg.2.1 w, ?_⟩
    have hA := (mem_adelicDiagonal.1 (aV_mem_DH v)).2.2
    have h0 : g.2 ∈ usub (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := (rad_iff _).1 hg.2.2
    have hz : (adelicInverseUniformiserDiagonal v).2⁻¹ * (g.2 * 1) * (adelicInverseUniformiserDiagonal v).2 ∈ usub (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := by
      refine mem_usub_of_diagonalPart_eq_one ?_ ?_
      · exact (upperTriangularSubgroup₃ _).mul_mem ((upperTriangularSubgroup₃ _).mul_mem ((upperTriangularSubgroup₃ _).inv_mem (diagonalSubgroup_le_triangularSubgroup hA)) ((upperTriangularSubgroup₃ _).mul_mem (usub_le_triangularSubgroup h0) (upperTriangularSubgroup₃ _).one_mem)) (diagonalSubgroup_le_triangularSubgroup hA)
      · rw [diagonalPart_conj hA (usub_le_triangularSubgroup h0) (diagonalSubgroup₂ _).one_mem, diagonalPart_eq_one_of_mem_usub h0, one_mul]
    rw [mul_one] at hz
    exact (rad_iff _).2 hz
  | one => simp
  | mul x y _ _ hx hy =>
    have : (adelicInverseUniformiserDiagonal v)⁻¹ * (x * y) * adelicInverseUniformiserDiagonal v = ((adelicInverseUniformiserDiagonal v)⁻¹ * x * adelicInverseUniformiserDiagonal v) * ((adelicInverseUniformiserDiagonal v)⁻¹ * y * adelicInverseUniformiserDiagonal v) := by group
    rw [this]; exact (AdelicUnipotentRadical₄ K).mul_mem hx hy
  | inv x _ hx =>
    have : (adelicInverseUniformiserDiagonal v)⁻¹ * x⁻¹ * adelicInverseUniformiserDiagonal v = ((adelicInverseUniformiserDiagonal v)⁻¹ * x * adelicInverseUniformiserDiagonal v)⁻¹ := by group
    rw [this]; exact (AdelicUnipotentRadical₄ K).inv_mem hx
end TranslateSummability
end LocallySymmetricDeRham
end
end
section
open Matrix Topology NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
open TwistedTraceFormula.C (nuF degB deg columnMatrix₄)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TranslateSummability
variable {K : Type} [Field K] [NumberField K] (v : Pl K)
variable (K) in
def cL : Fin 1 → Fin 2 → K := ![Pi.single 0 1]
theorem linearIndependent_lineBasis : LinearIndependent K (cL K) := by
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h 0
  simp [cL] at this
variable (K) in
def mL (v : Pl K) : Matrix (Fin 2) (Fin 1) (Fv K v) := (columnMatrix₄ (cL K)).map (toV v)
theorem mL_apply_zero_col (i : Fin 2) : mL K v i 0 = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [mL, columnMatrix₄, cL]
theorem tk_mul_mL_eq_unif_smul : (UnitaryTraceFormula.tk v 2 1).val * mL K v = (SymplecticTransfer.unif v).val • mL K v := by
  rw [heckeElement_val_eq_uniformiser]
  refine Matrix.ext fun i j => ?_
  fin_cases j
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mL_apply_zero_col]
theorem tk_pow_mul_mL_eq_unif_pow_smul (n : ℕ) : ((UnitaryTraceFormula.tk v 2 1) ^ n).val * mL K v = ((SymplecticTransfer.unif v).val ^ n) • mL K v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, Matrix.mul_assoc, tk_mul_mL_eq_unif_smul, Matrix.mul_smul, ih, smul_smul, pow_succ, mul_comm]
theorem localNorm_inverseUniformiserDiagonal_pow_mul (g : G2 (Fv K v)) (n : ℕ) :
    nuF v (InverseUniformiserDiagonal v ^ n * g) (columnMatrix₄ (cL K)) = (SymplecticTransfer.qv v ^ n)⁻¹ * nuF v g (columnMatrix₄ (cL K)) := by
  have e : ∀ s : Fin 1 → Fin 2, ‖((((InverseUniformiserDiagonal v ^ n * g)⁻¹).val * (columnMatrix₄ (cL K)).map (toV v)).submatrix s id).det‖ =
      (SymplecticTransfer.qv v ^ n)⁻¹ * ‖(((g⁻¹).val * (columnMatrix₄ (cL K)).map (toV v)).submatrix s id).det‖ := fun s => by
    have e1 : (InverseUniformiserDiagonal v ^ n * g)⁻¹ = g⁻¹ * UnitaryTraceFormula.tk v 2 1 ^ n := by
      rw [_root_.mul_inv_rev, InverseUniformiserDiagonal, inv_pow, inv_inv]
    show ‖((((InverseUniformiserDiagonal v ^ n * g)⁻¹).val * mL K v).submatrix s id).det‖ = _ * ‖(((g⁻¹).val * mL K v).submatrix s id).det‖
    rw [e1, Units.val_mul, Matrix.mul_assoc, tk_pow_mul_mL_eq_unif_pow_smul, Matrix.mul_smul]
    have e2 : (((SymplecticTransfer.unif v).val ^ n • ((g⁻¹).val * mL K v)).submatrix s id) =
        ((SymplecticTransfer.unif v).val ^ n) • (((g⁻¹).val * mL K v).submatrix s id) := rfl
    rw [e2, Matrix.det_smul]
    simp only [Fintype.card_fin, pow_one, norm_mul, norm_pow, SymplecticTransfer.norm_unif, inv_pow]
  simp only [nuF]
  simp_rw [e]
  rw [Real.mul_iSup_of_nonneg (inv_nonneg.2 (pow_nonneg (SymplecticTransfer.residueCard_pos₃ v).le n))]
theorem localNorm_lineBasis_ne_zero (g : G2 (Fv K v)) : nuF v g (columnMatrix₄ (cL K)) ≠ 0 := by
  have hX : ∃ i, ((g⁻¹).val * mL K v) i 0 ≠ 0 := by
    by_contra h
    push_neg at h
    have h0 : (g⁻¹).val * mL K v = 0 := Matrix.ext fun i j => by
      fin_cases j; exact h i
    have : mL K v = 0 := by
      have h1 := congrArg (fun X => g.val * X) h0
      simpa [← Matrix.mul_assoc] using h1
    have h2 := congrFun (congrFun this 0) 0
    rw [mL_apply_zero_col] at h2
    simp at h2
  obtain ⟨i, hi⟩ := hX
  have hle := le_ciSup (f := fun s : Fin 1 → Fin 2 => ‖(((g⁻¹).val * (columnMatrix₄ (cL K)).map (toV v)).submatrix s id).det‖)
    (Set.finite_range _).bddAbove (fun _ => i)
  have hp : 0 < ‖(((g⁻¹).val * (columnMatrix₄ (cL K)).map (toV v)).submatrix (fun _ => i) id).det‖ := by
    rw [norm_pos_iff, Matrix.det_fin_one]
    exact hi
  exact (hp.trans_le hle).ne'
theorem aPow (n : ℕ) : (adelicInverseUniformiserDiagonal v : HA K) ^ n = finitePlaceEmbeddingGL v (InverseUniformiserDiagonal v ^ n) := by
  rw [adelicInverseUniformiserDiagonal, map_pow]
theorem fst_shift (x : HA K) (n : ℕ) : (adelicInverseUniformiserDiagonal v ^ n * x).1 = x.1 := by
  show (adelicInverseUniformiserDiagonal v ^ n).1 * x.1 = _
  rw [aPow]
  have : (finitePlaceEmbeddingGL v (InverseUniformiserDiagonal v ^ n)).1 = (1 : AutomorphicRepresentationsGL.GA K (Fin 2)).1 := rfl
  rw [this]; exact one_mul _
theorem fin_shift (x : HA K) (n : ℕ) :
    ∑ᶠ w : Pl K, Real.log (nuF w (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) (adelicInverseUniformiserDiagonal v ^ n * x).2) (columnMatrix₄ (cL K))) =
      ∑ᶠ w : Pl K, Real.log (nuF w (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) x.2) (columnMatrix₄ (cL K))) - n * Real.log (SymplecticTransfer.qv v) := by
  classical
  have hsupp : (Function.support fun w : Pl K => Real.log (nuF w (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) x.2) (columnMatrix₄ (cL K)))).Finite := by
    have := TwistedTraceFormula.C.SubmodularDegree.ev_one x.2 (cL K) linearIndependent_lineBasis
    rw [Filter.eventually_cofinite] at this
    refine this.subset fun w hw h => hw ?_
    simp [h]
  have hq := SymplecticTransfer.residueCard_pos₃ v
  have e : (fun w : Pl K => Real.log (nuF w (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) (adelicInverseUniformiserDiagonal v ^ n * x).2) (columnMatrix₄ (cL K)))) =
      fun w => Real.log (nuF w (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) x.2) (columnMatrix₄ (cL K))) + if w = v then -(n * Real.log (SymplecticTransfer.qv v)) else 0 := by
    funext w
    have e1 : GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) (adelicInverseUniformiserDiagonal v ^ n * x).2 = AutomorphicRepresentationsGL.Loc.cp w (adelicInverseUniformiserDiagonal v ^ n).2 * AutomorphicRepresentationsGL.Loc.cp w x.2 := map_mul _ _ _
    rw [e1, aPow]
    by_cases h : w = v
    · subst h
      rw [AutomorphicRepresentationsGL.Loc.cp_jF_snd, if_pos rfl, localNorm_inverseUniformiserDiagonal_pow_mul, Real.log_mul (inv_ne_zero (pow_ne_zero _ hq.ne')) (localNorm_lineBasis_ne_zero w _), Real.log_inv, Real.log_pow]
      show _ = Real.log (nuF w (AutomorphicRepresentationsGL.Loc.cp w x.2) _) + _
      ring
    · rw [AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h, one_mul, if_neg h, add_zero]
  rw [e, finsum_add_distrib hsupp ((Set.finite_singleton v).subset fun w hw => by
    by_contra h
    exact hw (if_neg h)), finsum_eq_single _ v fun w hw => if_neg hw, if_pos rfl]
  ring
theorem basisDegree_pow_mul_lineBasis (x : HA K) (n : ℕ) :
    degB (adelicInverseUniformiserDiagonal v ^ n * x) (columnMatrix₄ (cL K)) = degB x (columnMatrix₄ (cL K)) + n * Real.log (SymplecticTransfer.qv v) := by
  simp only [degB]
  rw [fin_shift, fst_shift]
  ring
theorem ideleNorm_det_inverseUniformiser_mul (x : HA K) : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (adelicInverseUniformiserDiagonal v * x)) = SymplecticTransfer.qv v * AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet x) := by
  rw [AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃, adelicInverseUniformiserDiagonal, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]
  congr 1
  have : GeneralLinearGroup.det (InverseUniformiserDiagonal v) = (GeneralLinearGroup.det (UnitaryTraceFormula.tk v 2 1))⁻¹ := map_inv _ _
  rw [this, Units.val_inv_eq_inv_val, norm_inv, GeneralLinearGroup.val_det_apply, heckeElement_val_eq_uniformiser, Matrix.det_fin_two_of]
  simp [SymplecticTransfer.norm_unif]
theorem ideleNorm_det_inverseUniformiser_pow_mul (x : HA K) (n : ℕ) : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (adelicInverseUniformiserDiagonal v ^ n * x)) = SymplecticTransfer.qv v ^ n * AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ideleNorm_det_inverseUniformiser_mul, ih]; ring
theorem ht_shift (d1 : TwistedTraceFormula.C.DegreeInvariance) (x : HA K) (n : ℕ) :
    2 * deg (adelicInverseUniformiserDiagonal v ^ n * x) (Submodule.span K {Pi.single 0 1}) - deg (adelicInverseUniformiserDiagonal v ^ n * x) ⊤ =
      2 * deg x (Submodule.span K {Pi.single 0 1}) - deg x ⊤ + n * Real.log (SymplecticTransfer.qv v) := by
  have hs : Submodule.span K (Set.range (cL K)) = Submodule.span K {Pi.single 0 1} := by
    simp [cL]
  have h1 := fun y : HA K => (d1 K 2 y).1 _ 1 (cL K) linearIndependent_lineBasis hs
  have h2 := fun y : HA K => (d1 K 2 y).2.2.2.2.2
  rw [← h1, ← h1, h2, h2, basisDegree_pow_mul_lineBasis, ideleNorm_det_inverseUniformiser_pow_mul, Real.log_mul (pow_ne_zero _ (SymplecticTransfer.residueCard_pos₃ v).ne') (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne', Real.log_pow]
  ring
end TranslateSummability
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL rationalToAdelicGL₄ scA aI)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TranslateSummability
section plain
variable {K : Type} [Field K] [NumberField K] (v : Pl K)
theorem conj_inv_V {x : HA K} (hx : x ∈ IntegralUnipotentSet v) : (adelicInverseUniformiserDiagonal v)⁻¹ * x * adelicInverseUniformiserDiagonal v ∈ IntegralUnipotentSet v := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' : ‖y‖ ≤ 1 := by simpa using hy
  refine ⟨(SymplecticTransfer.unif v).val * y, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, SymplecticTransfer.norm_unif]
    have hq := SymplecticTransfer.one_lt_residueCard₇ v
    have : (SymplecticTransfer.qv v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul this hy' (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have h := conj_adelicUnipotent v ((SymplecticTransfer.unif v).val * y)
    have h2 : (SymplecticTransfer.unif v).val⁻¹ * ((SymplecticTransfer.unif v).val * y) = y := by
      rw [← mul_assoc, inv_mul_cancel₀ (SymplecticTransfer.unif v).ne_zero, one_mul]
    rw [h2] at h
    rw [← h]; group
end plain
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem heckeRecurrenceElement_eq (u : GLTwoHarmonicDatum E) (v : Pl E) : ConstantTermHeckeRecurrence.aH u v = (adelicInverseUniformiserDiagonal v : HA E) := by
  refine Prod.ext ?_ ?_
  · show (UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E 1) 1).symm 1 = 1
    exact map_one _
  · show e0 E (1 + 1) ((e0 E (1 + 1)).symm (ArithmeticGroupCohomology.localToAdelicGL v (UnitaryTraceFormula.tk v 2 1)⁻¹)) = ArithmeticGroupCohomology.localToAdelicGL v (UnitaryTraceFormula.tk v 2 1)⁻¹
    exact ContinuousMulEquiv.apply_symm_apply _ _
theorem mem_localCentraliser_iff (u : GLTwoHarmonicDatum E) (v : Pl E) (x : HA E) :
    x ∈ ConstantTermHeckeRecurrence.CentralAtPlacePoints u v ↔ ∀ y, ArithmeticGroupCohomology.localToAdelicGL v y * x.2 = x.2 * ArithmeticGroupCohomology.localToAdelicGL v y := by
  constructor
  · intro h y
    have := h y
    apply (e0 E (1 + 1)).symm.injective
    rw [map_mul, map_mul]
    exact this
  · intro h y
    show (e0 E (1 + 1)).symm (ArithmeticGroupCohomology.localToAdelicGL v y) * (e0 E (1 + 1)).symm x.2 = (e0 E (1 + 1)).symm x.2 * (e0 E (1 + 1)).symm (ArithmeticGroupCohomology.localToAdelicGL v y)
    rw [← map_mul, ← map_mul, h]
theorem mem_localCentraliser_of_component_eq (u : GLTwoHarmonicDatum E) (v : Pl E) {x y : HA E} (hx : x ∈ ConstantTermHeckeRecurrence.CentralAtPlacePoints u v) (h1 : AutomorphicRepresentationsGL.Loc.cp v y.2 = AutomorphicRepresentationsGL.Loc.cp v x.2) :
    y ∈ ConstantTermHeckeRecurrence.CentralAtPlacePoints u v := by
  rw [mem_localCentraliser_iff] at hx ⊢
  intro z
  refine AutomorphicRepresentationsGL.Loc.gl_ext fun w => ?_
  rw [map_mul, map_mul]
  have c : ∀ z' : GLv (Fin 2) v, ArithmeticGroupCohomology.localToAdelicGL v z' = (finitePlaceEmbeddingGL v z').2 := fun _ => rfl
  by_cases h : w = v
  · subst h
    have := congrArg (AutomorphicRepresentationsGL.Loc.cp w) (hx z)
    rw [map_mul, map_mul] at this
    rw [h1]
    exact this
  · rw [c, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h, one_mul, mul_one]
theorem lev_K {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {v : Pl E} {k} (hk : k ∈ J v) :
    ConstantTermHeckeRecurrence.localElementGL2 v k ∈ (levelWithCentre J).K := by
  show projPGLTwo E (ConstantTermHeckeRecurrence.localElementGL2 v k) ∈ prodSubgroupPGL J
  have e : projPGLTwo E (ConstantTermHeckeRecurrence.localElementGL2 v k) = Matrix.ProjGenLinGroup.mk (ArithmeticGroupCohomology.localToAdelicGL v k) := by
    show Matrix.ProjGenLinGroup.mk (e0 E (1 + 1) ((e0 E (1 + 1)).symm (ArithmeticGroupCohomology.localToAdelicGL v k))) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
  rw [e]
  refine ⟨ArithmeticGroupCohomology.localToAdelicGL v k, Subgroup.mem_iInf.2 fun w => ?_, rfl⟩
  show AutomorphicRepresentationsGL.Loc.cp w (finitePlaceEmbeddingGL v k).2 ∈ J w
  by_cases h : w = v
  · subst h; rwa [AutomorphicRepresentationsGL.Loc.cp_jF_snd]
  · rw [AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h]; exact one_mem _
theorem phi_right (u : GLTwoHarmonicDatum E) {J v s f} (ctx : ConstantTermHeckeRecurrence.Ctx u J v s f) (g : HA E) {k} (hk : k ∈ J v) :
    f (u.d.g.e (g * finitePlaceEmbeddingGL v k)) = f (u.d.g.e g) := by
  have e1 : u.d.g.e (finitePlaceEmbeddingGL v k) = (1, ConstantTermHeckeRecurrence.localElementGL2 v k) := by
    refine Prod.ext ?_ rfl
    show UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E 1) 1 1 = 1
    exact map_one _
  have e2 : u.d.g.e (g * finitePlaceEmbeddingGL v k) = ((u.d.g.e g).1, (u.d.g.e g).2 * ConstantTermHeckeRecurrence.localElementGL2 v k) := by
    have : u.d.g.e (g * finitePlaceEmbeddingGL v k) = u.d.g.e g * u.d.g.e (finitePlaceEmbeddingGL v k) := map_mul _ _ _
    rw [this, e1]
    exact Prod.ext (mul_one _) rfl
  rw [e2]
  exact ctx.2.2.2.2.1 _ (lev_K hk) _
theorem constantTerm_mul_right₃ (u : GLTwoHarmonicDatum E) {J v s f} (ctx : ConstantTermHeckeRecurrence.Ctx u J v s f) {U : Subgroup u.d.g.H} (ν : Measure U) (F : Set U)
    (g : HA E) {k} (hk : k ∈ J v) :
    ConstantTermHeckeRecurrence.cT (fun x => f (u.d.g.e x)) ν F (g * finitePlaceEmbeddingGL v k) = ConstantTermHeckeRecurrence.cT (fun x => f (u.d.g.e x)) ν F g := by
  refine integral_congr_ae (.of_forall fun w => ?_)
  show f (u.d.g.e (w.1 * (g * finitePlaceEmbeddingGL v k))) = f (u.d.g.e (w.1 * g))
  have e : w.1 * (g * finitePlaceEmbeddingGL v k) = (w.1 * g) * finitePlaceEmbeddingGL v k := (mul_assoc _ _ _).symm
  rw [e]
  exact phi_right u ctx _ hk
end TranslateSummability
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL rationalToAdelicGL₄ scA aI)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TranslateSummability
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem nonempty_complexPlaces₃ : Nonempty (AutomorphicRepresentationsGL.CP E) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
theorem mem_triangular_of_mem_parabolic (u : GLTwoHarmonicDatum E) {C : Cusps u.S u.Γ (KfTwo E) 1} (hC : u.IsCuspGL2 C) (γ : HA E)
    (hγ : γ ∈ SimpleTraceFormula.Gam E 2 (Real.log 2)) (hP : (u.d.g.e γ).1 ∈ (C.par 0).P) : γ ∈ RationalTriangularElements (K := E) (Real.log 2) := by
  obtain ⟨⟨b, k⟩, rfl⟩ := SimpleTraceFormula.Soft.mem_Gam.1 hγ
  refine ⟨b, k, ?_, rfl⟩
  obtain ⟨i⟩ := nonempty_complexPlaces₃ (E := E)
  have h1 := (hC.par _).1 hP i
  have e : (u.d.g.e (rationalToAdelicGL₄ E _ b * scA (aI (Real.log 2)) ^ k)).1 i =
      GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) b * GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k := by
    show UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E 1) 1 ((rationalToAdelicGL₄ E _ b).1 * (scA (aI (Real.log 2)) ^ k).1) i = _
    rw [map_mul]
    show UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E 1) 1 (rationalToAdelicGL₄ E _ b).1 i * UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E 1) 1 (scA (aI (Real.log 2)) ^ k).1 i = _
    have a1 : UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E 1) 1 (rationalToAdelicGL₄ E _ b).1 i = GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) b := by
      have := UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_rational (A := A0 E 1) 1 b i
      refine this.trans ?_
      show 1 * GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) b * 1⁻¹ = _
      simp
    have a2 := UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_scalar_two_zpow (A := A0 E 1) 1 k i
    exact congrArg₂ (· * ·) a1 a2
  have h2 : GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) b * GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k ∈ upperTriangularSubgroup₃ ℂ := by
    rw [← e]; exact h1
  have hs : GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℂ) two_ne_zero) ^ k ∈ upperTriangularSubgroup₃ ℂ :=
    (upperTriangularSubgroup₃ ℂ).zpow_mem (diagonalSubgroup_le_triangularSubgroup (scal_mem _)) k
  have h3 := ((upperTriangularSubgroup₃ ℂ).mul_mem_cancel_right hs).1 h2
  have h4 : AutomorphicRepresentationsGL.coE i (b.val 1 0) = 0 := h3
  exact (map_eq_zero_iff _ (AutomorphicRepresentationsGL.coE i).injective).1 h4
end TranslateSummability
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL rationalToAdelicGL₄ scA aI)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TranslateSummability
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem ae_good (u : GLTwoHarmonicDatum E) {C : Cusps u.S u.Γ (KfTwo E) 1} (hC : u.IsCuspGL2 C) (d1 : TwistedTraceFormula.C.DegreeInvariance) {J v s f}
    (ctx : ConstantTermHeckeRecurrence.Ctx u J v s f) {U : Subgroup u.d.g.H} (hU : U ∈ u.d.g.𝒩) {ν : Measure U} {F : Set U}
    (hq : SymplecticTransfer.IsQ u.d.g.Γ U ν F) (O : Set u.d.g.H) (hO : IsCompact O) :
    ∀ᵐ h ∂u.d.g.μ, h ∈ O → Summable fun n : ℕ => (SymplecticTransfer.qv v ^ n)⁻¹ *
      ‖ConstantTermHeckeRecurrence.cT (fun x => f (u.d.g.e x)) ν F (ConstantTermHeckeRecurrence.aH u v ^ (n : ℤ) * h)‖ ^ 2 := by
  have hUc := u.d.g.closed U hU
  obtain ⟨c, ⟨b₀, hcb⟩, rfl⟩ := hU
  have hz : ∀ c b : Fin 2, c < b → c = 0 := by decide
  obtain rfl := hz c b₀ hcb
  obtain ⟨hφc, hφi, hφL, -⟩ := ctx.2.2.2.1
  obtain ⟨T1, hT, hV⟩ := cover (K := E) v
  obtain ⟨ch, hch⟩ := hC.ht
  have hmem : ∀ γ ∈ u.d.g.Γ, u.d.g.e γ ∈ u.Γ := fun γ hγ => ⟨γ, hγ, rfl⟩
  have he : ∀ x y : u.d.g.H, u.d.g.e (x * y) = u.d.g.e x * u.d.g.e y := fun x y => map_mul _ _ _
  have key := final_abs u.d.g.μ u.d.g.Γ u.d.g.D u.d.g.hD u.d.g.disc (fun x => f (u.d.g.e x)) hφc hφi hφL
    _ hUc ν F hq.2.2.1 hq.2.1.nullMeasurableSet hq.2.2.2 (adelicInverseUniformiserDiagonal v) (IntegralUnipotentSet v) T1 (SymplecticTransfer.qv v) (SymplecticTransfer.one_lt_residueCard₇ v) hT (isCompact_VV v) hV
    (fun x hx => conj_inv_V v hx) (fun x hx => hnorm v hx) {γ | (u.d.g.e γ).1 ∈ (C.par 0).P}
    (fun Q hQ => by
      obtain ⟨Qd, hQd, h⟩ := hd (K := E) v (Real.log 2) Q hQ
      exact ⟨Qd, hQd, fun n γ hγ hP hq' => h n γ hγ (mem_triangular_of_mem_parabolic u hC γ hγ hP) hq'⟩)
    (fun R hR hRU => hU v R hR hRU)
    (fun x => C.b 0 (u.d.g.e x))
    (fun γ hγ hP x => by
      show C.b 0 (u.d.g.e (γ * x)) = _
      rw [he]
      exact C.inv 0 _ (hmem γ hγ) hP _)
    (fun γ hγ x h1 h2 => by
      have h2' : 0 < C.b 0 (u.d.g.e (γ * x)) := h2
      rw [he] at h2'
      exact C.uniq 0 _ (hmem γ hγ) _ h1 h2')
    (fun O' hO' => by
      obtain ⟨Cl, hCl⟩ := C.lip _ (hO'.image u.d.g.e.continuous)
      refine ⟨|C.b 0 1| + Cl, fun n o ho => ?_⟩
      have h1 := hCl 0 1 _ ⟨o, ho, rfl⟩
      rw [one_mul] at h1
      have h2 : C.b 0 (u.d.g.e (adelicInverseUniformiserDiagonal v ^ n * o)) = C.b 0 (u.d.g.e o) + n * Real.log (SymplecticTransfer.qv v) := by
        have a1 := hch (adelicInverseUniformiserDiagonal v ^ n * o)
        have a3 := congrArg (· - ch) (ht_shift v d1 o n)
        have a2 := congrArg (· + (n : ℝ) * Real.log (SymplecticTransfer.qv v)) (hch o)
        exact a1.trans (a3.trans ((sub_add_eq_add_sub _ _ _).symm.trans a2.symm))
      show |C.b 0 (u.d.g.e (adelicInverseUniformiserDiagonal v ^ n * o)) - n * Real.log (SymplecticTransfer.qv v)| ≤ _
      rw [h2, add_sub_cancel_right]
      have h1' : |C.b 0 (u.d.g.e o) - C.b 0 1| ≤ Cl := h1
      calc |C.b 0 (u.d.g.e o)| = |(C.b 0 (u.d.g.e o) - C.b 0 1) + C.b 0 1| := by rw [sub_add_cancel]
        _ ≤ |C.b 0 (u.d.g.e o) - C.b 0 1| + |C.b 0 1| := abs_add_le _ _
        _ ≤ |C.b 0 1| + Cl := by linarith)
    O hO
  filter_upwards [key] with h hh hO'
  refine (hh hO').congr fun n => ?_
  rw [zpow_natCast, heckeRecurrenceElement_eq]
  rfl
end TranslateSummability
open TranslateSummability
theorem sumP_holds : ConstantTermSquareSummable := by
  intro hc2 d1 d2 E _ _ _ _ u J v s f ctx U hU ν F hq x hx
  obtain ⟨C, hC⟩ := hc2 d1 d2 E u
  have hJ : IsOpen (J v : Set (GLv (Fin 2) v)) := (ctx.1.1 v).1
  refine mem_closure_iff_nhds.2 fun W hW => ?_
  let kf : u.d.g.H → GLv (Fin 2) v := fun h => (AutomorphicRepresentationsGL.Loc.cp v (show HA E from x).2)⁻¹ * AutomorphicRepresentationsGL.Loc.cp v (show HA E from h).2
  have hkc : Continuous kf := continuous_const.mul ((AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v).comp continuous_snd)
  let Ψ : u.d.g.H → u.d.g.H := fun h => h * (finitePlaceEmbeddingGL v (kf h))⁻¹
  have hΨ : Continuous Ψ := continuous_id.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v).comp hkc).inv
  have hk1 : kf x = 1 := inv_mul_cancel _
  have hΨx : Ψ x = x := by
    show x * (finitePlaceEmbeddingGL v (kf x))⁻¹ = x
    rw [hk1, map_one, inv_one, mul_one]
  have hN : Ψ ⁻¹' W ∩ kf ⁻¹' (J v : Set _) ∈ 𝓝 x := inter_mem (hΨ.continuousAt.preimage_mem_nhds (by rwa [hΨx]))
    ((hJ.preimage hkc).mem_nhds (by show kf x ∈ J v; rw [hk1]; exact one_mem _))
  obtain ⟨O, hOn, hON, hOc⟩ := local_compact_nhds hN
  have hae := ae_good u hC d1 ctx hU hq O hOc
  have hpos : 0 < u.d.g.μ O := Measure.measure_pos_of_mem_nhds _ hOn
  obtain ⟨h, hhO, hS⟩ : ∃ h ∈ O, Summable fun n : ℕ => (SymplecticTransfer.qv v ^ n)⁻¹ *
      ‖ConstantTermHeckeRecurrence.cT (fun x => f (u.d.g.e x)) ν F (ConstantTermHeckeRecurrence.aH u v ^ (n : ℤ) * h)‖ ^ 2 := by
    by_contra hcon
    push_neg at hcon
    have h0 := ae_iff.1 hae
    refine hpos.ne' (measure_mono_null ?_ h0)
    intro h hh hnot
    exact hcon h hh (hnot hh)
  refine ⟨Ψ h, (hON hhO).1, ?_, ?_⟩
  · refine mem_localCentraliser_of_component_eq u v hx ?_
    show AutomorphicRepresentationsGL.Loc.cp v ((show HA E from h).2 * ((finitePlaceEmbeddingGL v (kf h)).2)⁻¹) = _
    rw [map_mul, map_inv, AutomorphicRepresentationsGL.Loc.cp_jF_snd]
    show _ * ((AutomorphicRepresentationsGL.Loc.cp v (show HA E from x).2)⁻¹ * AutomorphicRepresentationsGL.Loc.cp v (show HA E from h).2)⁻¹ = _
    group
  · refine hS.congr fun n => ?_
    have e : ConstantTermHeckeRecurrence.aH u v ^ (n : ℤ) * h = (ConstantTermHeckeRecurrence.aH u v ^ (n : ℤ) * Ψ h) * finitePlaceEmbeddingGL v (kf h) := by
      show _ = (_ * (h * (finitePlaceEmbeddingGL v (kf h))⁻¹)) * finitePlaceEmbeddingGL v (kf h)
      group
    rw [e, constantTerm_mul_right₃ u ctx ν F _ (hON hhO).2]
end LocallySymmetricDeRham
end
end
