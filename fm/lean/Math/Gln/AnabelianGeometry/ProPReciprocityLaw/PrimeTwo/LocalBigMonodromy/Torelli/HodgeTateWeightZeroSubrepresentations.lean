import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.Torelli.PeriodsOfCharacters

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Torelli
open Filter Topology Submodule Function Descent AnabelianReciprocityLaw.DeRham Matrix

variable {d n K : Type} [Fintype d] [DecidableEq d] [Fintype n] [Field K]

theorem exists_isUnit_of_span {ι : Type} {f : ι → d → K} (h : span K (Set.range f) = ⊤) :
    ∃ J : d → ι, IsUnit (of (f ∘ J)) := by
  obtain ⟨κ, a, -, eq, independent⟩ := exists_linearIndependent' K f
  let e := (Pi.basisFun K d).indexEquiv (.mk independent (eq.trans h).ge)
  exact ⟨a ∘ e, linearIndependent_rows_iff_isUnit.1 (independent.comp e e.injective)⟩

omit [Fintype n] in
theorem exists_minor {B : Matrix d n K} (h : Injective B.vecMul) : ∃ J, (B.submatrix id J).det ≠ 0 :=
  (exists_isUnit_of_span (span_flip_eq_top_iff_linearIndependent.2 (vecMul_injective_iff.1 h))).imp fun _ h =>
    det_transpose (B.submatrix id _) ▸ ((isUnit_iff_isUnit_det _).1 h).ne_zero

omit [Fintype n] in
theorem exists_minor_through {B : Matrix d n K} (h : Injective B.vecMul) {i j} (ne : B i j ≠ 0) :
    ∃ J, (B.submatrix id J).det ≠ 0 ∧ j ∈ Set.range J := by
  obtain ⟨J, hJ⟩ := exists_minor h
  obtain ⟨k, hk⟩ := ne_iff.1 fun e : cramer (B.submatrix id J) (B · j) = 0 => by
    simpa [e, hJ, ne] using congrFun (mulVec_cramer (B.submatrix id J) (B · j)) i
  refine ⟨update J k j, ne_of_eq_of_ne (congrArg det ?_) hk, k, by simp⟩
  ext a b
  by_cases e : b = k <;> simp [e]

theorem exists_echelon (W : Submodule K (n → K)) : ∃ (d : ℕ) (B : Matrix (Fin d) n K) (J : Fin d → n),
    (∀ i, B i ∈ W) ∧ B.submatrix id J = 1 ∧ ∀ v ∈ W, (v ∘ J) ᵥ* B = v := by
  let b := Module.finBasis K W
  let B := of fun i => (b i).1
  have eq (u) : u ᵥ* B = b.equivFun.symm u := by ext; simp [B, vecMul, dotProduct]
  obtain ⟨J, hJ⟩ := exists_minor (B := B) fun u v h => b.equivFun.symm.injective (Subtype.ext (by rwa [← eq, ← eq]))
  refine ⟨_, (B.submatrix id J)⁻¹ * B, J, fun i => ?_, nonsing_inv_mul _ hJ.isUnit, fun v hv => ?_⟩
  · rw [mul_apply_eq_vecMul, eq]
    exact SetLike.coe_mem _
  obtain ⟨u, rfl⟩ : ∃ u, u ᵥ* B = v := ⟨b.equivFun ⟨v, hv⟩, by rw [eq, LinearEquiv.symm_apply_apply]⟩
  change u ᵥ* B.submatrix id J ᵥ* _ = _
  rw [vecMul_vecMul, mul_nonsing_inv_cancel_left _ _ hJ.isUnit]

variable [DecidableEq n]

omit [DecidableEq d] in
theorem injective_vecMul_mul {B : Matrix d n K} {Q : Matrix n n K} (hB : Injective B.vecMul) (hQ : IsUnit Q) :
    Injective (B * Q).vecMul := fun u v h => hB (vecMul_injective_iff_isUnit.2 hQ (by simpa using h))

open Polynomial in
theorem eventually_eq_one_of_det [CharZero K] [TopologicalSpace K] [T2Space K] {τ : Matrix n n K} (hτ : τ * τ = 1) :
    ∀ᶠ A : Matrix n n K in 𝓝 1, ∀ t : K, A = 1 + t • (1 - τ) → A.det = 1 → A = 1 := by
  by_cases zero : 1 - τ = 0
  · simp +contextual [zero]
  obtain ⟨f, hf⟩ : ∃ f : K[X], ∀ t, f.IsRoot t ↔ (1 + t • (1 - τ)).det = 1 := by
    refine ⟨(of fun i j => C ((1 : Matrix n n K) i j) + X * C ((1 - τ) i j)).det - 1, fun t => ?_⟩
    rw [IsRoot, eval_sub, eval_one, sub_eq_zero, ← coe_evalRingHom, RingHom.map_det]
    congr! 2
    ext
    simp
  have ne : f ≠ 0 := fun e => zero <| by
    refine ((isUnit_iff_isUnit_det _).2 ((hf (-2⁻¹)).1 (by simp [e]) ▸ isUnit_one)).mul_right_eq_zero.1 ?_
    simp only [add_mul, smul_mul_assoc, sub_mul, mul_sub, one_mul, mul_one, hτ]
    module
  filter_upwards [(((finite_setOfPred_isRoot ne).image fun t => 1 + t • (1 - τ)).sdiff (t := {1})).isClosed.compl_mem_nhds
    fun h => h.2 rfl] with A hA t e det
  exact by_contra fun ne => hA ⟨⟨t, (hf t).2 (e ▸ det), e.symm⟩, ne⟩

variable {p : ℕ} [Fact p.Prime] (ρ : LocalGroup p → Matrix n n ℚ_[p])

def complexify : Matrix n n ℚ_[p] →+* Matrix n n ℂ_[p] := (algebraMap _ _).mapMatrix

theorem complexify_injective : Injective (complexify (p := p) (n := n)) := Matrix.map_injective (RingHom.injective _)

theorem continuous_complexify : Continuous (complexify (p := p) (n := n)) := continuous_id.matrix_map (continuous_algebraMap _ _)

theorem map_act_complexify (g : LocalGroup p) (S : Matrix n n ℚ_[p]) : (complexify S).map (act g) = complexify S :=
  Matrix.ext fun _ _ => act_algebraMap g _

def IsHodgeTateWeightVector (w : ℕ) (v : n → ℂ_[p]) : Prop := ∀ᶠ g in 𝓝 1, v ᵥ* complexify (ρ g) = cyclotomicValue g ^ w • act g ∘ v

def hodgeTateWeightZeroPart₂ : Submodule ℂ_[p] (n → ℂ_[p]) := span ℂ_[p] {v | IsHodgeTateWeightVector ρ 0 v}

structure IsHodgeTateGerm : Prop extends IsGerm ρ where
  span_eq : span ℂ_[p] {v | ∃ w, IsHodgeTateWeightVector ρ w v} = ⊤

namespace IsHodgeTateGerm
variable {ρ} (hρ : IsHodgeTateGerm ρ) (tate : AxSenTate p)
include hρ tate

theorem exists_coordinates : ∃ (Q : Matrix n n ℂ_[p]) (w : n → ℕ), IsUnit Q ∧
    (∀ᶠ g in 𝓝 1, ∀ u v j, u ᵥ* complexify (ρ g) = act g ∘ v → act g ((v ᵥ* Q) j) = cyclotomicValue g ^ w j * (u ᵥ* Q) j) ∧
    (∀ᶠ g in 𝓝 1, complexify (ρ g) * Q.map (act g) = Q * diagonal (cyclotomicValue g ^ w ·)) ∧
    ∀ v, v ∈ hodgeTateWeightZeroPart₂ ρ ↔ ∀ j, (v ᵥ* Q) j ≠ 0 → w j = 0 := by
  obtain ⟨⟨B, Q, BQ, QB⟩, hB⟩ : ∃ B : (Matrix n n ℂ_[p])ˣ, ∀ i, ∃ w, IsHodgeTateWeightVector ρ w (B.1 i) :=
    have ⟨J, unit⟩ := exists_isUnit_of_span ((congrArg _ Subtype.range_coe).trans hρ.span_eq)
    ⟨unit.unit, fun i => (J i).2⟩
  choose w hw using hB
  have matrix : ∀ᶠ g in 𝓝 1, complexify (ρ g) * Q.map (act g) = Q * diagonal (cyclotomicValue g ^ w ·) := by
    filter_upwards [eventually_all.2 hw] with g h
    have : B * complexify (ρ g) = diagonal (cyclotomicValue g ^ w ·) * B.map (act g) :=
      Matrix.ext fun i j => (congrFun (h i) j).trans (by simp)
    rw [← one_mul (complexify _), ← QB, mul_assoc Q, this, mul_assoc, mul_assoc, ← Matrix.map_mul, BQ]
    simp
  have vector : ∀ᶠ g in 𝓝 1, ∀ u v j, u ᵥ* complexify (ρ g) = act g ∘ v →
      act g ((v ᵥ* Q) j) = cyclotomicValue g ^ w j * (u ᵥ* Q) j := matrix.mono fun g h u v j e => by
    rw [RingHom.map_vecMul, ← e, vecMul_vecMul, h, ← vecMul_vecMul, vecMul_diagonal, mul_comm]
  refine ⟨Q, w, ⟨⟨Q, B, QB, BQ⟩, rfl⟩, vector, matrix, fun v => ⟨fun h j => not_imp_comm.1 fun ne => ?_, fun h => ?_⟩⟩
  · refine (span_le (p := LinearMap.ker (LinearMap.proj j ∘ₗ Q.vecMulLinear))).2 (fun v hv => by_contra fun x0 => ne ?_) h
    refine ((hasWeight_of_dual (c := 1) (x := (v ᵥ* Q) j) x0 ?_).eq_zero_iff tate).2 ⟨1, by simp⟩
    filter_upwards [vector, hv] with g vector hv
    simpa using vector v v j (by simpa using hv)
  · rw [← vecMul_one v, ← QB, ← vecMul_vecMul, vecMul_eq_sum]
    refine sum_mem fun j _ => ?_
    by_cases e : (v ᵥ* Q) j = 0
    · simp [e]
    · exact smul_mem _ _ (subset_span (h j e ▸ hw j))

theorem exists_weight {B : Matrix d n ℂ_[p]} (hB : Injective B.vecMul) {A : LocalGroup p → Matrix d d ℂ_[p]}
    (h : ∀ᶠ g in 𝓝 1, B.map (act g) = B ∧ A g * B = B * complexify (ρ g)) :
    ∃ m, HasWeight (fun g => (A g).det) m ∧ (m = 0 ↔ ∀ i, B i ∈ hodgeTateWeightZeroPart₂ ρ) := by
  obtain ⟨Q, w, unit, -, hQ, mem⟩ := hρ.exists_coordinates tate
  have weight {J} (hJ : ((B * Q).submatrix id J).det ≠ 0) : HasWeight (fun g => (A g).det) (∑ i, w (J i)) := by
    refine hasWeight_of_dual hJ ?_
    filter_upwards [h, hQ] with g h hQ
    have : A g * (B * Q).map (act g) = B * Q * diagonal (cyclotomicValue g ^ w ·) := by
      rw [Matrix.map_mul, h.1, ← Matrix.mul_assoc, h.2, Matrix.mul_assoc, hQ, Matrix.mul_assoc]
    rw [RingHom.map_det, ← det_mul, ← Finset.prod_pow_eq_pow_sum, ← det_mul_row]
    exact congrArg det (Matrix.ext fun i j => (congrFun₂ this i (J j)).trans (by simp [mul_comm]))
  simp only [mem]
  by_cases zero : ∀ i j, (B i ᵥ* Q) j ≠ 0 → w j = 0
  · obtain ⟨J, hJ⟩ := exists_minor (injective_vecMul_mul hB unit)
    exact ⟨_, weight hJ, iff_of_true (Finset.sum_eq_zero fun j _ => by_contra fun ne =>
      hJ (det_eq_zero_of_column_eq_zero j fun i => not_imp_comm.1 (zero i _) ne)) zero⟩
  · obtain ⟨i, j, ne, pos⟩ : ∃ i j, (B i ᵥ* Q) j ≠ 0 ∧ w j ≠ 0 := by simpa using zero
    obtain ⟨J, hJ, k, rfl⟩ := exists_minor_through (injective_vecMul_mul hB unit) (i := i) (j := j) ne
    exact ⟨_, weight hJ, iff_of_false (fun h => pos (Finset.sum_eq_zero_iff.1 h k (by simp))) zero⟩

theorem hasPeriod_det_iff {B : Matrix d n ℂ_[p]} (hB : Injective B.vecMul) {A : LocalGroup p → Matrix d d ℂ_[p]}
    (h : ∀ᶠ g in 𝓝 1, B.map (act g) = B ∧ A g * B = B * complexify (ρ g)) :
    HasPeriod (fun g => (A g).det) ↔ ∀ i, B i ∈ hodgeTateWeightZeroPart₂ ρ :=
  (hρ.exists_weight tate hB h).elim fun _ h => (h.1.eq_zero_iff tate).symm.trans h.2

theorem isHodgeTateCharacter_det : IsHodgeTateCharacter fun g => (ρ g).det :=
  ⟨hρ.map detMonoidHom continuous_id.matrix_det,
    (hρ.exists_weight tate (B := 1) (A := fun g => complexify (ρ g)) (fun _ _ => by simp) (by simp)).imp
      fun _ h => by simpa only [RingHom.map_det, complexify] using h.1⟩

theorem vecMul_mem {σ : LocalGroup p} {S : Matrix n n ℚ_[p]} (unit : IsUnit S)
    (hS : ∀ᶠ g in 𝓝 1, ρ (σ * g * σ⁻¹) * S = S * ρ g)
    (hσ : ∀ c, IsGerm c → (∀ g, ρ g = 1 → c g = 1) → HasPeriod c → HasPeriod fun g => c (σ * g * σ⁻¹)) {v : n → ℂ_[p]}
    (hv : ∀ᶠ g in 𝓝 1, v ᵥ* complexify (ρ g) ∈ hodgeTateWeightZeroPart₂ ρ) : v ᵥ* complexify S ∈ hodgeTateWeightZeroPart₂ ρ := by
  obtain ⟨Q, w, -, hQ, -, zero⟩ := hρ.exists_coordinates tate
  obtain ⟨U, mul, hv, hQ⟩ := (hρ.mul.and ((eventually_subgroup hv).and (eventually_subgroup hQ))).exists
  obtain ⟨d, B, J, mem, one, expand⟩ := exists_echelon (⨅ g ∈ U, (hodgeTateWeightZeroPart₂ ρ).comap (complexify (ρ g)).vecMulLinear)
  simp only [Submodule.mem_iInf, Submodule.mem_comap, vecMulLinear_apply] at mem expand
  have injective : Injective B.vecMul := LeftInverse.injective (g := (· ∘ J)) fun u =>
    show u ᵥ* B.submatrix id J = u by rw [one, vecMul_one]
  let A (g) := (B * complexify (ρ g)).submatrix id J
  have hA : ∀ᶠ g in 𝓝 1, B.map (act g) = B ∧ A g * B = B * complexify (ρ g) := by
    filter_upwards [U.mem_nhds_one] with g (hg : g ∈ U)
    refine ⟨?_, funext fun i => expand (B i ᵥ* _) fun h hh => ?_⟩
    · suffices (B.submatrix id J).map (act g) * B = B.map (act g) by simpa [one] using this.symm
      refine funext fun i => expand (act g ∘ B i) fun h hh => (zero _).2 fun j ne =>
        (zero _).1 (mem i _ (mul_mem hh hg)) j ((map_ne_zero (act g)).1 ?_)
      refine (hQ g hg _ _ j (funext fun k => ?_)).trans_ne (mul_ne_zero (pow_ne_zero _ (cyclotomicValue_ne_zero g)) ne)
      rw [Function.comp_apply, RingHom.map_vecMul, map_act_complexify, mul h hh g hg, map_mul, vecMul_vecMul]
    · simpa only [mul g hg h hh, map_mul, vecMul_vecMul] using mem i _ (mul_mem hg hh)
  have germ : IsGerm A := by
    refine ⟨(((continuous_const.matrix_mul continuous_complexify).matrix_submatrix id J).tendsto' 1 1
      (by simpa using one)).comp hρ.tendsto, ?_⟩
    filter_upwards [hρ.mul, eventually_subgroup hA] with V mul hA g hg h hh
    change (B * complexify (ρ (g * h))).submatrix id J = _
    rw [mul g hg h hh, map_mul, ← Matrix.mul_assoc, ← (hA g hg).2, Matrix.mul_assoc]
    rfl
  have period := hσ (fun g => (A g).det) (germ.map detMonoidHom continuous_id.matrix_det) (fun g e => by simp [A, e, one])
    ((hρ.hasPeriod_det_iff tate injective hA).2 fun i => by simpa [hρ.map_one] using mem i 1 U.one_mem)
  rw [← expand v hv, vecMul_vecMul, vecMul_eq_sum]
  refine sum_mem fun i _ => smul_mem _ _ ((hρ.hasPeriod_det_iff tate
    (injective_vecMul_mul injective (unit.map complexify)) ?_).1 period i)
  filter_upwards [hA, (tendsto_conj σ).eventually hA, hS] with g h h' e
  rw [Matrix.map_mul, h.1, map_act_complexify, ← Matrix.mul_assoc, h'.2]
  simp only [Matrix.mul_assoc, ← map_mul, e, and_self]

end IsHodgeTateGerm
end MainClauses.AnabelianReciprocity.ProP.Two.Torelli
