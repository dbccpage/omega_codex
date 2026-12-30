import Gln.ForMathlib.LinearAlgebra.BaseChange.MatrixSpan
import Gln.ForMathlib.LinearAlgebra.Congruence.AlmostIsometry
import Gln.ForMathlib.LinearAlgebra.Congruence.Minkowski
import Gln.ForMathlib.LinearAlgebra.PositiveForm.WeaklyReduced
import Gln.ForMathlib.LinearAlgebra.MatrixPolynomial
import Gln.ForMathlib.LinearAlgebra.Rank.Factorisation
import Gln.ForMathlib.Compatibility02.LemmasPart02
later_mathlib

noncomputable section

open Submodule

namespace Matrix

variable {ι κ R K : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
theorem map_intCast_nsmul_eq_smul {R : Type*} [Ring R] (k : ℕ) (A : Matrix ι ι ℤ) :
    (k • A).map ((↑) : ℤ → R) = (k : R) • A.map (↑) := by
  ext
  simp [-nsmul_eq_mul]

theorem isUnit_map_intCast (K : Type) [Field K] [CharZero K] {G : Matrix ι ι ℤ} (det : G.det ≠ 0) :
    IsUnit (G.map (Int.cast : ℤ → K)) := by
  rwa [isUnit_iff_isUnit_det, ← Int.cast_det, isUnit_iff_ne_zero, Int.cast_ne_zero]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem _root_.Submodule.piBaseChange_self (U : Submodule ℚ (ι → ℚ)) :
    U.piBaseChange ℚ = U :=
  le_antisymm (piBaseChange_le.2 fun _ ↦ id) fun _ ↦ algebraMap_comp_mem_piBaseChange_iff.2

section Ring

variable [CommRing R] {G : Matrix ι ι R} {G' : Matrix κ κ R} {U : Submodule R (ι → R)}
  {U' : Submodule R (κ → R)} {a : ι → R}

variable (G U) in
def perp : Submodule R (ι → R) := G.toBilin'.orthogonal U

theorem mem_perp : a ∈ G.perp U ↔ ∀ x ∈ U, x ⬝ᵥ G *ᵥ a = 0 := by
  simp [perp, toBilin'_apply']

omit [DecidableEq κ] in
theorem mem_perp_range {B : Matrix ι κ R} : a ∈ G.perp B.mulVecLin.range ↔ (Bᵀ * G) *ᵥ a = 0 := by
  simp [mem_perp, ← dotProduct_eq_zero_iff, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec,
    dotProduct_comm (G *ᵥ a)]

theorem mulVec_mem_perp {A : Matrix κ ι R} {A' : Matrix ι κ R} (adjoint : G' * A = A'ᵀ * G)
    (maps : ∀ x ∈ U', A' *ᵥ x ∈ U) (ha : a ∈ G.perp U) : A *ᵥ a ∈ G'.perp U' :=
  mem_perp.2 fun x hx ↦ by
    rw [mulVec_mulVec, adjoint, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      mem_perp.1 ha _ (maps x hx)]

variable (G U) in
abbrev NondegenerateOn : Prop := Disjoint U (G.perp U)

end Ring

section Field

variable [Field K] {G : Matrix ι ι K} {G' : Matrix κ κ K} {U : Submodule K (ι → K)}
  {U' : Submodule K (κ → K)} {a x : ι → K} (L : Type)

variable (G U) in
theorem perp_piBaseChange [CommRing L] [Algebra K L] :
    (G.map (algebraMap K L)).perp (U.piBaseChange L) = (G.perp U).piBaseChange L := by
  obtain ⟨B, rfl⟩ := exists_range_mulVecLin_eq U
  have kernel : G.perp B.mulVecLin.range = (Bᵀ * G).mulVecLin.ker :=
    Submodule.ext fun _ ↦ mem_perp_range
  rw [kernel, piBaseChange_range, piBaseChange_ker, Matrix.map_mul]
  exact Submodule.ext fun _ ↦ mem_perp_range

variable [Field L] [Algebra K L]

theorem nondegenerateOn_piBaseChange_iff :
    (G.map (algebraMap K L)).NondegenerateOn (U.piBaseChange L) ↔ G.NondegenerateOn U := by
  simp only [NondegenerateOn, perp_piBaseChange, disjoint_iff_inf_le, ← piBaseChange_inf]
  rw [← piBaseChange_bot (K := K), piBaseChange_le_piBaseChange_iff]

alias ⟨_, NondegenerateOn.piBaseChange⟩ := nondegenerateOn_piBaseChange_iff

variable (G U) in
open Classical in
protected def orthogonalProj : Matrix ι ι K :=
  if h : IsCompl U (G.perp U) then (U.projection _ h).toMatrix' else 0

namespace NondegenerateOn

variable (hU : G.NondegenerateOn U)
include hU

theorem isCompl : IsCompl U (G.perp U) :=
  ⟨hU, codisjoint_iff.2 <| eq_top_of_disjoint _ _
    (le_self_add.trans (G.toBilin'.finrank_add_finrank_orthogonal' U).ge) hU⟩

theorem orthogonalProj_eq_iff : G.orthogonalProj U *ᵥ x = a ↔ a ∈ U ∧ x - a ∈ G.perp U := by
  have compl := hU.isCompl
  rw [Matrix.orthogonalProj, dif_pos compl, LinearMap.toMatrix'_mulVec]
  refine ⟨fun eq ↦ eq ▸ ⟨U.projection_apply_mem compl x, U.sub_projection_mem compl x⟩,
    fun ⟨mem, perp⟩ ↦ ?_⟩
  simpa [sub_eq_zero, U.projection_apply_of_mem_left compl mem] using
    U.projection_apply_of_mem_right compl perp

theorem orthogonalProj_mem (x : ι → K) :
    G.orthogonalProj U *ᵥ x ∈ U := (hU.orthogonalProj_eq_iff.1 rfl).1

theorem sub_orthogonalProj_mem (x : ι → K) :
    x - G.orthogonalProj U *ᵥ x ∈ G.perp U := (hU.orthogonalProj_eq_iff.1 rfl).2

theorem orthogonalProj_eq_self_iff : G.orthogonalProj U *ᵥ x = x ↔ x ∈ U := by
    simp [hU.orthogonalProj_eq_iff]

theorem orthogonalProj_eq_zero_iff : G.orthogonalProj U *ᵥ x = 0 ↔ x ∈ G.perp U := by
    simp [hU.orthogonalProj_eq_iff]

theorem range_orthogonalProj : (G.orthogonalProj U).mulVecLin.range = U :=
  le_antisymm (Set.forall_mem_range.2 hU.orthogonalProj_mem) fun x hx ↦
    ⟨x, hU.orthogonalProj_eq_self_iff.2 hx⟩

theorem isIdempotentElem_orthogonalProj : IsIdempotentElem (G.orthogonalProj U) :=
  ext_iff_mulVec.2 fun x ↦ by simpa using hU.orthogonalProj_eq_self_iff.2 (hU.orthogonalProj_mem x)

theorem dotProduct_orthogonalProj (ha : a ∈ U) (x : ι → K) :
    a ⬝ᵥ G *ᵥ G.orthogonalProj U *ᵥ x = a ⬝ᵥ G *ᵥ x := by
  rw [eq_comm, ← sub_eq_zero, ← dotProduct_sub, ← mulVec_sub,
    mem_perp.1 (hU.sub_orthogonalProj_mem x) a ha]

theorem transpose_orthogonalProj_mul (symm : Gᵀ = G ∨ Gᵀ = -G) :
    (G.orthogonalProj U)ᵀ * G = G * G.orthogonalProj U := by
  set π := G.orthogonalProj U
  have left : πᵀ * G * π = πᵀ * G := toBilin'.injective <| LinearMap.ext₂ fun x y ↦ by
    simpa [toBilin'_apply', dotProduct_mulVec x, vecMul_transpose, ← mulVec_mulVec] using
      hU.dotProduct_orthogonalProj (hU.orthogonalProj_mem x) y
  have right : πᵀ * Gᵀ * π = Gᵀ * π := by simpa [mul_assoc] using congrArg transpose left
  obtain symm | symm := symm <;> simpa [symm, left] using right

theorem mul_orthogonalProj_comm_of_mapsTo (hU' : G'.NondegenerateOn U') {A : Matrix κ ι K}
    (maps : ∀ x ∈ U, A *ᵥ x ∈ U')
    (maps' : ∀ x ∈ G.perp U, A *ᵥ x ∈ G'.perp U') :
    A * G.orthogonalProj U = G'.orthogonalProj U' * A :=
  ext_iff_mulVec.2 fun x ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec, eq_comm, hU'.orthogonalProj_eq_iff, ← mulVec_sub]
    exact ⟨maps _ (hU.orthogonalProj_mem x), maps' _ (hU.sub_orthogonalProj_mem x)⟩

theorem commute_orthogonalProj_of_skew {A : Matrix ι ι K} (skew : Aᵀ * G = -(G * A))
    (maps : ∀ x ∈ U, A *ᵥ x ∈ U) :
    Commute A (G.orthogonalProj U) :=
  hU.mul_orthogonalProj_comm_of_mapsTo hU maps fun _ ↦ mulVec_mem_perp (A' := -A)
    (by simp [skew]) (by simpa [neg_mulVec] using maps)

theorem mul_orthogonalProj_of_similitude (hU' : G'.NondegenerateOn U') {g : Matrix κ ι K} {c : K}
    (similitude : gᵀ * G' * g = c • G) (image : U.map g.mulVecLin = U') :
    g * G.orthogonalProj U = G'.orthogonalProj U' * g := by
  subst image
  refine hU.mul_orthogonalProj_comm_of_mapsTo hU' (fun _ ↦ mem_map_of_mem) fun x hx ↦ mem_perp.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [mulVecLin_apply, ← dotProduct_transpose_mul_mul_mulVec, similitude,
    smul_mulVec, dotProduct_smul,
    mem_perp.1 hx a ha, smul_zero]

theorem map_orthogonalProj :
    (G.orthogonalProj U).map (algebraMap K L) = (G.map (algebraMap K L)).orthogonalProj
    (U.piBaseChange L) := by
  refine ext_iff_mulVec.2 fun x ↦ .symm ?_
  rw [(hU.piBaseChange L).orthogonalProj_eq_iff, perp_piBaseChange]
  simp [mem_piBaseChange_iff_forall_comp_mem, comp_map_mulVec, map_comp_sub, hU.orthogonalProj_mem,
    hU.sub_orthogonalProj_mem]

variable {B : Matrix ι κ K} (injective : Function.Injective B.mulVec)
    (range_eq : B.mulVecLin.range = U)
include injective range_eq

theorem det_gram_ne_zero : (Bᵀ * G * B).det ≠ 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨c, ne, zero⟩
  subst range_eq
  have image : B *ᵥ c = 0 := hU.le_bot ⟨⟨c, rfl⟩, mem_perp_range.2 (by rwa [mulVec_mulVec])⟩
  exact ne (injective (by rw [image, mulVec_zero]))

theorem orthogonalProj_eq_mul_inv_gram_mul :
    G.orthogonalProj U = B * ((Bᵀ * G * B)⁻¹ * (Bᵀ * G)) := by
  refine ext_iff_mulVec.2 fun x ↦ hU.orthogonalProj_eq_iff.2 ⟨range_eq.le ⟨_, mulVec_mulVec ..⟩, ?_⟩
  rw [← range_eq, mem_perp_range, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ (hU.det_gram_ne_zero injective range_eq).isUnit, sub_self]

end NondegenerateOn

end Field

variable {U V : Submodule ℚ (ι → ℚ)} {σ : GrowthScale} {s : ℕ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem map_num_eq_smul [DivisionRing K] [CharZero K] (A : Matrix ι κ ℚ) :
    A.num.map (↑) = (A.den : K) • A.map ((↑) : ℚ → K) :=
  (map_num_eq_den_smul_map (Rat.castHom K) A).trans (Nat.cast_smul_eq_nsmul ..).symm

omit [DecidableEq ι] [DecidableEq κ] in
theorem den_le_and_abs_num_le {X : Matrix ι κ ℚ} {A : Matrix ι κ ℤ} {d : ℤ} (ne : d ≠ 0)
    (multiple : A.map (↑) = (d : ℚ) • X) : X.den ≤ d.natAbs ∧
      ∀ i j, (|X.num i j| : ℝ) ≤ |(A i j : ℝ)| := by
  have entry (i j) : (A i j : ℚ) = d * X i j := congrFun₂ multiple i j
  have den_le : X.den ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 ne) <| den_dvd_iff.2 fun i j ↦
    Rat.den_dvd_iff_exists_intCast_eq.2
      ⟨d.sign * A i j, by simp [entry, ← mul_assoc, ← Int.cast_mul]⟩
  refine ⟨den_le, fun i j ↦ ?_⟩
  calc (|X.num i j| : ℝ) = X.den * |(X i j : ℝ)| := by
        simpa using congr(|$(X.map_num_eq_smul (K := ℝ)) i j|)
    _ ≤ d.natAbs * |(X i j : ℝ)| := by gcongr
    _ = |(A i j : ℝ)| := by simpa using congr(|(($(entry i j) : ℚ) : ℝ)|).symm

theorem den_eq_of_unimodular_conj {A A' : Matrix ι ι ℚ} {g : GL ι ℤ}
    (eq : g.1.map (↑) * A = A' * g.1.map (↑)) :
    A'.den = A.den := by
  have dvd (A : Matrix ι ι ℚ) (g : GL ι ℤ) : (g.toRat.1 * A * g.toRat⁻¹.1).den ∣ A.den :=
    den_dvd_iff_exists_map_intCast_eq_smul.2
      ⟨g * A.num * g⁻¹, by simp [map_mul_intCast_rect, map_num_eq_smul, ← map_inv, -coe_units_inv]⟩
  obtain rfl : g.toRat.1 * A * g.toRat⁻¹.1 = A' := g.toRat.mul_inv_eq_iff_eq_mul.2 eq
  refine (dvd A g).antisymm ?_
  simpa only [map_inv, inv_inv, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using
    dvd (g.toRat.1 * A * g.toRat⁻¹.1) g⁻¹

namespace NondegenerateOn

theorem den_orthogonalProj_eq {G G' : Matrix ι ι ℚ} {U' : Submodule ℚ (ι → ℚ)} {g : GL ι ℤ}
    (hU : G.NondegenerateOn U) (hU' : G'.NondegenerateOn U')
    (isometry : (g.1.map (↑))ᵀ * G' * g.1.map (↑) = G)
    (image : U.map (g.1.map (↑)).mulVecLin = U') :
    (G'.orthogonalProj U').den = (G.orthogonalProj U).den :=
  den_eq_of_unimodular_conj
    (hU.mul_orthogonalProj_of_similitude hU' (isometry.trans (one_smul ..).symm) image)

theorem range_num_orthogonalProj {G : Matrix ι ι ℚ} (hU : G.NondegenerateOn U) :
    ((G.orthogonalProj U).num.map (↑)).mulVecLin.range = U := by
  rw [map_num_eq_smul, ← toLin'_apply', map_smul, LinearMap.range_smul _ _ (mod_cast den_ne_zero _)]
  exact hU.range_orthogonalProj

variable {G : Matrix ι ι ℤ} (hU : (G.map (↑)).NondegenerateOn U) (card : Fintype.card ι ≤ σ.dim s)
include hU card

theorem den_orthogonalProj_le_of_isSpannedBelow (spanned : U.IsSpannedBelow (σ s))
    (small : ∀ i j, (|G i j| : ℝ) ≤ σ s) :
    letI π := (G.map (↑)).orthogonalProj U
    π.den ≤ σ (s + 6) ∧ ∀ i j, (|π.num i j| : ℝ) ≤ σ (s + 10) := by
  obtain ⟨r, r_le, B, B_le, range_eq, injective⟩ := spanned.exists_matrix_range_mulVecLin_eq
  replace r_le := r_le.trans card
  obtain ⟨M, M_eq⟩ : ∃ M, M = Bᵀ * G * B := ⟨_, rfl⟩
  have gram : (B.map ((↑) : ℤ → ℚ))ᵀ * G.map ((↑) : ℤ → ℚ) * B.map ((↑) : ℤ → ℚ) = M.map (↑) := by
    simp [M_eq, map_mul_intCast_rect, transpose_map]
  have det_ne : M.det ≠ 0 := by
    simpa [gram, ← Int.cast_det] using hU.det_gram_ne_zero injective range_eq
  have multiple : (B * (M.adjugate * (Bᵀ * G))).map (↑) =
      (M.det : ℚ) • (G.map (↑)).orthogonalProj U := by
    have adjugate : (M.map ((↑) : ℤ → ℚ)).adjugate = M.adjugate.map (↑) :=
      ((Int.castRingHom ℚ).map_adjugate M).symm
    simp [hU.orthogonalProj_eq_mul_inv_gram_mul injective range_eq, gram, inv_def, adjugate,
      ← Int.cast_det, det_ne,
      map_mul_intCast_rect, transpose_map]
  obtain ⟨den_le, num_le⟩ := den_le_and_abs_num_le det_ne multiple
  have M_le (k l) : (|M k l| : ℝ) ≤ σ (s + 4) := M_eq ▸ by small
  have adjugate_le (k l) : (|M.adjugate k l| : ℝ) ≤ σ (s + 6) :=
    congr(|$((Int.castRingHom ℝ).map_adjugate M) k l|).trans_le
      (σ.abs_adjugate_le (by small) M_le k l)
  exact ⟨den_le.trans (σ.natAbs_det_le (by small) M_le), fun i j ↦ (num_le i j).trans (by small)⟩

end NondegenerateOn

variable {G : Matrix ι ι ℚ} {Q : Matrix ι ι ℝ}

structure SharesOrthogonalComplement (G : Matrix ι ι ℚ) (Q : Matrix ι ι ℝ)
    (U : Submodule ℚ (ι → ℚ)) : Prop where
  posDef : Q.PosDef
  perp_le : (G.map (↑)).perp U.realSpan ≤ Q.perp U.realSpan

theorem PosDef.nondegenerateOn (hQ : Q.PosDef) (W : Submodule ℝ (ι → ℝ)) : Q.NondegenerateOn W :=
  disjoint_def.2 fun x hx perp ↦ hQ.eq_zero_of_dotProduct_mulVec_self_eq_zero (mem_perp.1 perp x hx)

theorem PosDef.isSemisimple (hQ : Q.PosDef) {A B : Matrix ι ι ℝ} (adjoint : Q * A = Bᵀ * Q)
    (mem : B ∈ Algebra.adjoin ℝ {A}) : Module.End.IsSemisimple A.mulVecLin := by
  refine Module.End.isSemisimple_iff.2 fun W stable ↦ ⟨Q.perp W, ?_, (hQ.nondegenerateOn W).isCompl⟩
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at stable ⊢
  exact fun _ ↦ mulVec_mem_perp adjoint (mulVec_mem_of_mem_adjoin mem (by simpa using stable))

theorem PosDef.form_orthogonalProj_le (hQ : Q.PosDef) (W : Submodule ℝ (ι → ℝ)) (v : ι → ℝ) :
    Q.orthogonalProj W *ᵥ v ⬝ᵥ Q *ᵥ Q.orthogonalProj W *ᵥ v ≤ v ⬝ᵥ Q *ᵥ v := by
  have own :=
    (hQ.nondegenerateOn W).dotProduct_orthogonalProj ((hQ.nondegenerateOn W).orthogonalProj_mem v) v
  have rest := hQ.posSemidef.dotProduct_mulVec_nonneg (v - Q.orthogonalProj W *ᵥ v)
  rw [star_trivial, hQ.isHermitian.isSymm.sub_dotProduct_mulVec_sub,
    hQ.isHermitian.isSymm.dotProduct_mulVec_comm] at rest
  linarith

theorem PosDef.sharesOrthogonalComplement (hQ : Q.PosDef) {C : Matrix ι ι ℝ}
    (eq : Q = Cᵀ * G.map (↑))
    (stable : ∀ x ∈ U.realSpan, C *ᵥ x ∈ U.realSpan) : G.SharesOrthogonalComplement Q U :=
  ⟨hQ, fun _ perp ↦ by simpa using mulVec_mem_perp (A := 1) (by simpa) stable perp⟩

namespace SharesOrthogonalComplement

variable (hU : G.SharesOrthogonalComplement Q U)
include hU

theorem nondegenerateOn : G.NondegenerateOn U :=
  (nondegenerateOn_piBaseChange_iff ℝ).1 ((hU.posDef.nondegenerateOn _).mono_right hU.perp_le)

theorem map_orthogonalProj : (G.orthogonalProj U).map (↑) = Q.orthogonalProj U.realSpan := by
  have real := hU.nondegenerateOn.piBaseChange ℝ
  refine (hU.nondegenerateOn.map_orthogonalProj ℝ).trans (ext_iff_mulVec.2 fun x ↦ .symm ?_)
  exact (hU.posDef.nondegenerateOn _).orthogonalProj_eq_iff.2 ⟨real.orthogonalProj_mem x,
    hU.perp_le (real.sub_orthogonalProj_mem x)⟩

theorem map_num_orthogonalProj : (G.orthogonalProj U).num.map (↑) =
    ((G.orthogonalProj U).den : ℝ) • Q.orthogonalProj U.realSpan := by
  rw [map_num_eq_smul, hU.map_orthogonalProj]

theorem transpose_num_mul :
    ((G.orthogonalProj U).num.map (↑))ᵀ * Q = Q * (G.orthogonalProj U).num.map (↑) := by
  rw [hU.map_num_orthogonalProj, transpose_smul, smul_mul_assoc, mul_smul_comm,
    (hU.posDef.nondegenerateOn _).transpose_orthogonalProj_mul (.inl hU.posDef.isHermitian)]

theorem form_num_le (v : ι → ℝ) :
    (G.orthogonalProj U).num.map (↑) *ᵥ v ⬝ᵥ Q *ᵥ (G.orthogonalProj U).num.map (↑) *ᵥ v ≤
    (G.orthogonalProj U).den ^ 2 * (v ⬝ᵥ Q *ᵥ v) := by
  grw [← hU.posDef.form_orthogonalProj_le U.realSpan v]
  simp [hU.map_num_orthogonalProj, smul_mulVec, mulVec_smul, sq, mul_assoc]

theorem isSpannedBelow_of_den_orthogonalProj_le (card : Fintype.card ι ≤ σ.dim s)
    (reduced : Q.IsWeaklyReduced (σ s))
    (den : (G.orthogonalProj U).den ≤ σ s) : U.IsSpannedBelow (σ (s + 10)) := by
  set e := (G.orthogonalProj U).num
  have entry (j i) : (|e i j| : ℝ) ≤ σ (s + 10) := calc
    _ ≤ (σ (s + 5) * (G.orthogonalProj U).den ^ 2 : ℝ) :=
      reduced.abs_le_of_adjoint card hU.posDef reduced
      hU.transpose_num_mul (sq_nonneg _) hU.form_num_le i j
    _ ≤ _ := by small
  have columns : span ℚ (((↑) ∘ ·) '' Set.range e.col) = U := by
    rw [← Set.range_comp, ← hU.nondegenerateOn.range_num_orthogonalProj, range_mulVecLin]
    rfl
  exact columns ▸ isSpannedBelow_span (Set.forall_mem_range.2 entry)

theorem mulVec_mem_of_isometry {Q'} (hU' : G.SharesOrthogonalComplement Q' U) {g : GL ι ℤ} {L : ℕ}
    (isometry : Q'.gramCols g.1 = Q) (level : g.1.map ((↑) : ℤ → ZMod L) = 1)
    (dvd : 3 * (G.orthogonalProj U).den ^ 2 ∣ L) {x} (hx : x ∈ U.complexSpan) :
    g.1.map (↑) *ᵥ x ∈ U.complexSpan := by
  set π := G.orthogonalProj U
  let s : Matrix ι ι ℝ := 1 - 2 • π.map (↑)
  have square : s * s = 1 := by
    have idem : IsIdempotentElem (π.map ((↑) : ℚ → ℝ)) :=
      hU.nondegenerateOn.isIdempotentElem_orthogonalProj.map (Rat.castHom ℝ).mapMatrix
    noncomm_ring [s, idem.eq]
  have reflects {Q} (hU : G.SharesOrthogonalComplement Q U) : sᵀ * Q * s = Q := by
    have adjoint : sᵀ * Q = Q * s := by
      simp [s, π, sub_mul, mul_sub, hU.map_orthogonalProj, (hU.posDef.nondegenerateOn _)
        |>.transpose_orthogonalProj_mul (.inl hU.posDef.isHermitian), -nsmul_eq_mul]
    rw [adjoint, mul_assoc, square, mul_one]
  let cast := (Int.castRingHom ℝ).mapMatrix (m := ι)
  let r := π.den • 1 - 2 • π.num
  have r_eq : cast r = π.den • s := by
    have num : cast π.num = π.den • π.map (↑) := map_num_eq_den_smul_map (Rat.castHom ℝ) π
    simp [r, s, num, smul_sub, smul_comm 2, -RingHom.mapMatrix_apply, -nsmul_eq_mul]
  obtain ⟨A, g_eq⟩ : ∃ A, g.1 = 1 + (3 * π.den ^ 2) • A := exists_eq_one_add_smul fun i j ↦
    (Int.natCast_dvd_natCast.2 dvd).trans (dvd_sub_one_of_map_eq_one level i j)
  let T := 1 + 3 • (g⁻¹.1 * (r * A * r - π.den ^ 2 • A))
  have T_eq : cast (g.1 * T) = s * cast g.1 * s := by
    simp only [T, mul_add, mul_smul_comm, Units.mul_inv_cancel_left, mul_one]
    simp only [g_eq, map_add, map_sub, map_mul, map_nsmul, map_one, r_eq, mul_add, add_mul, mul_one,
      square, smul_mul_assoc, mul_smul_comm]
    module
  have congruent : T.map ((↑) : ℤ → ZMod 3) = 1 := by
    simp [T, Matrix.map_add, map_intCast_nsmul_eq_smul, -nsmul_eq_mul, -Nat.cast_ofNat]
  have preserves : Q.gramCols T = Q := calc
    _ = (cast (g.1 * T))ᵀ * Q' * cast (g.1 * T) := by rw [← isometry, ← gramCols_mul]; rfl
    _ = sᵀ * gramCols (sᵀ * Q' * s) g.1 * s := by simp [T_eq, gramCols, cast, mul_assoc]
    _ = Q := by rw [reflects hU', isometry, reflects hU]
  have T_one : T = 1 := hU.posDef.eq_one_of_isometry_of_map_eq_one le_rfl congruent preserves
  have commute : π.map (↑) * cast g.1 = cast g.1 * π.map (↑) := by
    have reflected : s * cast g.1 = cast g.1 * s := by
      simpa only [T_one, mul_one, mul_assoc, square] using congr($T_eq * s).symm
    simpa [s, mul_sub, sub_mul, -nsmul_eq_mul, -RingHom.mapMatrix_apply] using reflected
  have fixed {x : ι → ℂ} : x ∈ U.complexSpan ↔ π.map (↑) *ᵥ x = x := by
    rw [← (hU.nondegenerateOn.piBaseChange ℂ).orthogonalProj_eq_self_iff,
      ← hU.nondegenerateOn.map_orthogonalProj ℂ]
    rfl
  simpa [fixed, map_ofReal_mul, ← mulVec_mulVec, fixed.1 hx, cast, Function.comp_def]
    using! congr(($commute).map Complex.ofReal *ᵥ x)

end SharesOrthogonalComplement

end Matrix
