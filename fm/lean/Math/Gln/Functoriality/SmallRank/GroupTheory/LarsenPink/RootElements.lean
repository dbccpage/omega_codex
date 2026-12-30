import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.HomogeneousFunctions
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.SesquilinearForm
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TriangularNilpotentMatrices
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.LangTheorem
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.DimensionInequality
section

open scoped MatrixGroups
open Matrix LarsenPink

namespace LarsenPinkRootElements.Form
variable {m : ℕ} {k : Type} [Field k] {F : Subfield k} {Γ : Subgroup (GL (Fin m) k)} {ω : Mat m k}

def Om (Γ : Subgroup (GL (Fin m) k)) (ω : Mat m k) (F : Subfield k) : Set (Mat m k) :=
  {y | ∃ a ∈ F, ∃ g ∈ Γ, y = a • (g.val * ω * g⁻¹.val)}
def IsNilpotentRankLeOne (y : Mat m k) : Prop := ∃ v φ : Fin m → k, φ ⬝ᵥ v = 0 ∧ y = vecMulVec v φ

theorem trace_vecMulVec_mul₂ (v φ : Fin m → k) (y : Mat m k) : (vecMulVec v φ * y).trace = φ ⬝ᵥ y *ᵥ v := by
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]
theorem vecMulVec_mul_mul_vecMulVec (v φ : Fin m → k) (y : Mat m k) :
    vecMulVec v φ * y * vecMulVec v φ = (vecMulVec v φ * y).trace • vecMulVec v φ := by
  rw [trace_vecMulVec_mul₂, vecMulVec_mul, vecMulVec_mul_vecMulVec, dotProduct_mulVec, vecMulVec_smul]
theorem IsNilpotentRankLeOne.sq {y : Mat m k} (h : IsNilpotentRankLeOne y) : y * y = 0 := by
  obtain ⟨v, φ, h, rfl⟩ := h
  rw [vecMulVec_mul_vecMulVec, h]; simp
theorem IsNilpotentRankLeOne.tri {y : Mat m k} (h : IsNilpotentRankLeOne y) (z : Mat m k) : y * z * y = (y * z).trace • y := by
  obtain ⟨v, φ, h, rfl⟩ := h
  exact vecMulVec_mul_mul_vecMulVec v φ z
theorem IsNilpotentRankLeOne.smul {y : Mat m k} (h : IsNilpotentRankLeOne y) (a : k) : IsNilpotentRankLeOne (a • y) := by
  obtain ⟨v, φ, h, rfl⟩ := h
  exact ⟨v, a • φ, by simp [h], by rw [vecMulVec_smul]⟩
theorem conj_vecMulVec (v φ : Fin m → k) (g : GL (Fin m) k) :
    g.val * vecMulVec v φ * g⁻¹.val = vecMulVec (g.val *ᵥ v) (φ ᵥ* g⁻¹.val) := by
  rw [mul_vecMulVec, vecMulVec_mul]
theorem IsNilpotentRankLeOne.conj {y : Mat m k} (h : IsNilpotentRankLeOne y) (g : GL (Fin m) k) : IsNilpotentRankLeOne (g.val * y * g⁻¹.val) := by
  obtain ⟨v, φ, h, rfl⟩ := h
  refine ⟨_, _, ?_, conj_vecMulVec v φ g⟩
  rw [← dotProduct_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec, h]
theorem ne_zero_of_vecMulVec_ne_zero {v φ : Fin m → k} (h : vecMulVec v φ ≠ 0) : v ≠ 0 ∧ φ ≠ 0 := by
  constructor <;> rintro rfl <;> simp at h
theorem IsNilpotentRankLeOne.inv {y : Mat m k} (h : IsNilpotentRankLeOne y) {g : GL (Fin m) k} (e : g.val = 1 + y) : g⁻¹.val = 1 - y := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [e, add_mul, mul_sub, mul_sub, h.sq]; simp

theorem Om.rk (h : RootSubgroupEqSubfield Γ ω F) {y : Mat m k} (hy : y ∈ Om Γ ω F) : IsNilpotentRankLeOne y := by
  obtain ⟨a, -, g, -, rfl⟩ := hy
  exact ((show IsNilpotentRankLeOne ω from h.1.2).conj g).smul a
theorem Om.self : ω ∈ Om Γ ω F := ⟨1, F.one_mem, 1, Γ.one_mem, by simp⟩
theorem Om.smul {y : Mat m k} (hy : y ∈ Om Γ ω F) {a : k} (ha : a ∈ F) : a • y ∈ Om Γ ω F := by
  obtain ⟨b, hb, g, hg, rfl⟩ := hy
  exact ⟨a * b, F.mul_mem ha hb, g, hg, by rw [smul_smul]⟩
theorem Om.conj {y : Mat m k} (hy : y ∈ Om Γ ω F) {g : GL (Fin m) k} (hg : g ∈ Γ) :
    g.val * y * g⁻¹.val ∈ Om Γ ω F := by
  obtain ⟨b, hb, g', hg', rfl⟩ := hy
  exact ⟨b, hb, g * g', Γ.mul_mem hg hg', by
    simp only [_root_.mul_inv_rev, Units.val_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]⟩
theorem Om.unit (h : RootSubgroupEqSubfield Γ ω F) {y : Mat m k} (hy : y ∈ Om Γ ω F) : ∃ g ∈ Γ, g.val = 1 + y := by
  obtain ⟨a, ha, g, hg, rfl⟩ := hy
  obtain ⟨u, hu, e⟩ := (h.2.2 a).2 ha
  refine ⟨g * u * g⁻¹, Γ.mul_mem (Γ.mul_mem hg hu) (Γ.inv_mem hg), ?_⟩
  rw [Units.val_mul, Units.val_mul, e, mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm,
    smul_mul_assoc]
theorem cur_eq_one_add_mul_one_sub {y : Mat m k} (h : IsNilpotentRankLeOne y) (z : Mat m k) (a : k) :
    cur y z a = (1 + a • y) * z * (1 - a • y) := by
  have := h.tri z
  simp only [cur, add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, this]
  module
theorem Om.cur (h : RootSubgroupEqSubfield Γ ω F) {y z : Mat m k} (hy : y ∈ Om Γ ω F) (hz : z ∈ Om Γ ω F) {a : k}
    (ha : a ∈ F) : cur y z a ∈ Om Γ ω F := by
  obtain ⟨g, hg, e⟩ := Om.unit h (Om.smul hy ha)
  have := Om.conj hz hg
  rwa [((Om.rk h hy).smul a).inv e, e, ← cur_eq_one_add_mul_one_sub (Om.rk h hy)] at this

theorem Om.nb [Infinite k] (G : IsGenericSubgroup Γ) (h : RootSubgroupEqSubfield Γ ω F) {v1 φ1 v2 φ2 : Fin m → k} (a1 : v1 ≠ 0)
    (a2 : φ1 ≠ 0) (a3 : v2 ≠ 0) (a4 : φ2 ≠ 0) :
    ∃ w ∈ Om Γ ω F, φ1 ⬝ᵥ w *ᵥ v1 ≠ 0 ∧ φ2 ⬝ᵥ w *ᵥ v2 ≠ 0 := by
  obtain ⟨h0, v, φ, -, rfl⟩ := h.1
  obtain ⟨hv, hφ⟩ := ne_zero_of_vecMulVec_ne_zero h0
  obtain ⟨g, hg, b1, b2, b3, b4⟩ := exists_generic_four_dotProduct_ne_zero G a2 a4 hφ hφ hv hv a1 a3
  refine ⟨_, Om.conj Om.self hg, ?_⟩
  simp only [conj_vecMulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    ← dotProduct_mulVec]
  exact ⟨mul_ne_zero b3 b1, mul_ne_zero b4 b2⟩

theorem omS [Infinite k] (G : IsGenericSubgroup Γ) (h : RootSubgroupEqSubfield Γ ω F) (hF : 5 ≤ Nat.card F)
    (ht : ∀ g ∈ Γ, (ω * (g.val * ω * g⁻¹.val)).trace ∈ F) : RootElementSet F (Om Γ ω F) where
  card := hF
  tr := by
    rintro _ ⟨a, ha, g, hg, rfl⟩ _ ⟨b, hb, g', hg', rfl⟩
    have := ht _ (Γ.mul_mem (Γ.inv_mem hg) hg')
    rw [smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul]
    refine F.mul_mem ha (F.mul_mem hb ?_)
    convert this using 1
    rw [mul_assoc, mul_assoc, trace_mul_comm]
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  cur := fun y hy z hz a ha => Om.cur h hy hz ha
  nb := fun y hy z hz y0 z0 => by
    obtain ⟨v, φ, -, rfl⟩ := Om.rk h hy
    obtain ⟨v', φ', -, rfl⟩ := Om.rk h hz
    simp only [trace_vecMulVec_mul₂]
    exact Om.nb G h (ne_zero_of_vecMulVec_ne_zero y0).1 (ne_zero_of_vecMulVec_ne_zero y0).2 (ne_zero_of_vecMulVec_ne_zero z0).1 (ne_zero_of_vecMulVec_ne_zero z0).2

theorem scalar_of_commute_conjugates (G : IsGenericSubgroup Γ) (h : IsRankOneSquareZero ω) {c : Mat m k}
    (hc : ∀ g ∈ Γ, c * (g.val * ω * g⁻¹.val) = g.val * ω * g⁻¹.val * c) :
    c ∈ Set.range (Matrix.scalar (Fin m)) := by
  obtain ⟨h0, v, φ, -, rfl⟩ := h
  obtain ⟨hv, hφ⟩ := ne_zero_of_vecMulVec_ne_zero h0
  have L := fun φ v => IsHomogeneousMatrixForm.bil (A := fun y : Mat m k => y) IsHomogeneousMatrixForm.entry φ v
  have key : ∀ i j (w : Fin m → k), (c *ᵥ w) i * w j - (c *ᵥ w) j * w i = 0 := fun i j w => by
    obtain ⟨y, rfl⟩ := ex_mulVec hv w
    have hm := i.pos
    have := eq_zero_of_homogeneous_vanishing_on_generic G (((L (c i) v).mul (L (Pi.single j 1) v)).sub
      ((L (c j) v).mul (L (Pi.single i 1) v))) (by nlinarith) (fun g hg => ?_) y
    · simp only [single_one_dotProduct] at this; exact this
    have e := hc g hg
    rw [conj_vecMulVec, mul_vecMulVec, vecMulVec_mul] at e
    have : φ ᵥ* g⁻¹.val ≠ 0 := fun h => hφ (by
      have := congrArg (· ᵥ* g.val) h
      simpa only [vecMul_vecMul, Units.inv_mul, vecMul_one, zero_vecMul] using this)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 this
    have e1 := congrFun (congrFun e i) l
    have e2 := congrFun (congrFun e j) l
    simp only [vecMulVec_apply] at e1 e2
    refine mul_right_cancel₀ hl ?_
    simp only [single_one_dotProduct]
    change (c i ⬝ᵥ _) * _ = _ at e1
    change (c j ⬝ᵥ _) * _ = _ at e2
    linear_combination (g.val *ᵥ v) j * e1 - (g.val *ᵥ v) i * e2
  have off : ∀ i j, i ≠ j → c i j = 0 := fun i j hij => by
    simpa [hij] using key i j (Pi.single j 1)
  obtain ⟨i, -⟩ := Function.ne_iff.1 hv
  refine ⟨c i i, ?_⟩
  ext a b
  rcases eq_or_ne a b with rfl | hab
  · rcases eq_or_ne a i with rfl | hai
    · simp
    have := key a i (Pi.single a 1 + Pi.single i 1)
    simp [mulVec_add, hai, hai.symm, off _ _ hai, off _ _ hai.symm, sub_eq_zero] at this
    simp [this]
  · simp [hab, off _ _ hab]

theorem finish {l f : ℕ} [Fact l.Prime] [CharP k l] [IsAlgClosed k] (G : IsGenericSubgroup Γ) (h : RootSubgroupEqSubfield Γ ω F)
    {F' : GL (Fin m) k →* GL (Fin m) k} (hK : Kind (l ^ f) F') (hf : 0 < f) (X : GL (Fin m) k)
    (H : ∀ g : GL (Fin m) k, g.val - 1 ∈ Om Γ ω F → F' (X * g * X⁻¹) = X * g * X⁻¹) :
    Γ.map (MulAut.conj X).toMonoidHom ≤ fix F' ⊔ Subgroup.center _ ∧
      ∀ g ∈ Γ, (∃ a : k, g.val = 1 + a • ω) → X * g * X⁻¹ ∈ fix F' := by
  constructor
  · rintro _ ⟨γ, hγ, rfl⟩
    change X * γ * X⁻¹ ∈ _
    have hc : γ⁻¹ * X⁻¹ * F' (X * γ * X⁻¹) * X ∈ Subgroup.center _ := by
      refine GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 (scalar_of_commute_conjugates G h.1 fun g hg => ?_)
      have hy := Om.conj (Om.self (Γ := Γ) (ω := ω) (F := F)) hg
      obtain ⟨u, hu, e⟩ := Om.unit h hy
      have e1 := H u (by rwa [e, add_sub_cancel_left])
      have e2 := H (γ * u * γ⁻¹) (by
        convert Om.conj hy hγ using 1
        rw [Units.val_mul, Units.val_mul, e, mul_add, add_mul, mul_one, Units.mul_inv,
          add_sub_cancel_left])
      rw [show X * (γ * u * γ⁻¹) * X⁻¹ = (X * γ * X⁻¹) * (X * u * X⁻¹) * (X * γ * X⁻¹)⁻¹ by group,
        map_mul F', map_mul F', e1, map_inv F'] at e2
      generalize F' (X * γ * X⁻¹) = Y at e2 ⊢
      have e3 : γ⁻¹ * X⁻¹ * Y * X * u = u * (γ⁻¹ * X⁻¹ * Y * X) := by
        calc _ = γ⁻¹ * X⁻¹ * (Y * (X * u * X⁻¹) * Y⁻¹) * Y * X := by group
          _ = _ := by rw [e2]; group
      have e4 := congrArg Units.val e3
      rw [Units.val_mul _ u, Units.val_mul u, e, mul_add, add_mul, mul_one, one_mul] at e4
      exact add_left_cancel e4
    have hc' := Subgroup.mem_center_iff.1 hc X
    have e : ProjGenLinGroup.mk (F' (X * γ * X⁻¹)) = ProjGenLinGroup.mk (X * γ * X⁻¹) := by
      refine (ProjGenLinGroup.mk_eq_mk_iff'.2 ⟨_, hc, ?_⟩).symm
      calc _ = X * γ * (X⁻¹ * (γ⁻¹ * X⁻¹ * F' (X * γ * X⁻¹) * X)) := by group
        _ = _ := by rw [Subgroup.mem_center_iff.1 hc X⁻¹]; group
    obtain ⟨u, hu, e⟩ := D.lang_Z hK hf e
    obtain ⟨z, hz, e⟩ := ProjGenLinGroup.mk_eq_mk_iff'.1 e
    exact e ▸ Subgroup.mul_mem_sup hu hz
  · rintro g hg ⟨a, e⟩
    exact H g (by rw [e, add_sub_cancel_left]; exact Om.smul Om.self ((h.2.2 a).1 ⟨g, hg, e⟩))

end LarsenPinkRootElements.Form
end
section

open scoped MatrixGroups
open Matrix LarsenPink Module

namespace LarsenPinkRootElements.Form
variable {m : ℕ} {k : Type} [Field k] {ω ω' : Mat m k}

theorem conj_conj_expansion (h : IsNilpotentRankLeOne ω) (h' : IsNilpotentRankLeOne ω') {c : k} (hc : (ω * ω').trace = c) (a b : k) :
    cur ω (cur ω' ω a) b = (1 + a * b * c) ^ 2 • ω + (-(a ^ 2 * c)) • ω' +
      (a * (1 + a * b * c)) • (ω' * ω - ω * ω') := by
  have t1 := h.tri ω'
  have hc' : (ω' * ω).trace = c := by rw [trace_mul_comm, hc]
  have tω : ω.trace = 0 := by
    obtain ⟨v, φ, e, rfl⟩ := h
    rw [trace_vecMulVec, dotProduct_comm, e]
  rw [hc] at t1
  have e1 : ω * cur ω' ω a = (a * c) • ω - (a ^ 2 * c) • (ω * ω') := by
    simp only [cur, mul_add, mul_sub, mul_smul_comm, ← mul_assoc, h.sq, t1, hc', zero_mul]
    module
  have e2 : cur ω' ω a * ω = -(a * c) • ω - (a ^ 2 * c) • (ω' * ω) := by
    simp only [cur, add_mul, sub_mul, smul_mul_assoc, mul_assoc ω', h.sq, t1, hc', mul_zero]
    module
  rw [cur, e1, e2, cur, hc', trace_sub, trace_smul, trace_smul, tω, hc]
  simp only [smul_eq_mul]
  module

theorem trace_relations_nilpotent_rank_one (h : IsNilpotentRankLeOne ω) (h' : IsNilpotentRankLeOne ω') {c : k} (hc : (ω * ω').trace = c) (n x z w : k) :
    let y := n • (1 : Mat m k) + x • ω + z • ω' + w • (ω' * ω - ω * ω')
    (ω * y).trace = z * c ∧ (ω' * y).trace = x * c ∧ (ω * ω' * y).trace = n * c - w * c ^ 2 := by
  have tr0 : ∀ {ω : Mat m k}, IsNilpotentRankLeOne ω → ω.trace = 0 := by
    rintro _ ⟨v, φ, e, rfl⟩
    rw [trace_vecMulVec, dotProduct_comm, e]
  have t1 := h.tri ω'
  have t2 := h'.tri ω
  have hc' : (ω' * ω).trace = c := by rw [trace_mul_comm, hc]
  have s2 : ω * ω' * ω' = 0 := by rw [mul_assoc, h'.sq, mul_zero]
  have s3 : ω' * ω * ω = 0 := by rw [mul_assoc, h.sq, mul_zero]
  rw [hc] at t1
  rw [hc'] at t2
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [mul_add, mul_sub, mul_smul_comm, smul_mul_assoc, ← mul_assoc, h.sq, h'.sq, t1, t2, s2,
    zero_mul, mul_one, trace_add, trace_sub, trace_smul, trace_zero, tr0 h, tr0 h', hc, hc',
    smul_eq_mul] <;> ring

theorem ex_lam (hm : 3 ≤ m) (h : IsNilpotentRankLeOne ω) (h' : IsNilpotentRankLeOne ω') :
    ∃ ψ u : Fin m → k, ψ ⬝ᵥ u = 1 ∧ ω *ᵥ u = 0 ∧ ω' *ᵥ u = 0 := by
  obtain ⟨v, φ, -, rfl⟩ := h
  obtain ⟨v', φ', -, rfl⟩ := h'
  have := LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin (Matrix.of ![φ, φ']))
    (by simp; omega)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 this
  have hu' : Matrix.of ![φ, φ'] *ᵥ u = 0 := hu
  have a : φ ⬝ᵥ u = 0 := congrFun hu' 0
  have b : φ' ⬝ᵥ u = 0 := congrFun hu' 1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 u0
  have hi' : u i ≠ 0 := hi
  exact ⟨Pi.single i (u i)⁻¹, u, by simp [hi'], by simp [vecMulVec_mulVec, a],
    by simp [vecMulVec_mulVec, b]⟩

theorem IsHomogeneousMatrixForm.tr (A : Mat m k) : IsHomogeneousMatrixForm 1 fun y : Mat m k => (A * y).trace :=
  (IsHomogeneousMatrixForm.sum Finset.univ fun i => IsHomogeneousMatrixForm.sum Finset.univ fun j => (IsHomogeneousMatrixForm.entry j i).smul (A i j)).congr rfl
    fun y => by simp [trace, mul_apply]

theorem numeric {q E n A : ℝ} (E2 : 2 ≤ E) (h1 : E ^ 6 ≤ q) (h2 : q ≤ E * n)
    (h3 : (n - 1) * n * (n - 1) ≤ A) (h4 : A * q ^ 2 ≤ E * q ^ 4) : False := by
  have E0 : 0 < E := by linarith
  have q0 : 0 < q := (pow_pos E0 6).trans_le h1
  have a1 : A ≤ E * q ^ 2 := le_of_mul_le_mul_right (by linarith) (pow_pos q0 2)
  have a2 : E ^ 5 ≤ n := le_of_mul_le_mul_left (by linarith) E0
  have a3 : q ^ 2 ≤ (E * n) ^ 2 := pow_le_pow_left₀ q0.le h2 2
  have b3 : 8 ≤ E ^ 3 := by simpa using (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) E2 3)
  have b5 : 4 * E ^ 3 ≤ n := by nlinarith [mul_self_le_mul_self (by norm_num) E2]
  have n0 : 0 < n := by linarith
  have a4 : (n - 1) * n * (n - 1) ≤ E ^ 3 * n * n := by nlinarith
  have a5 : (n - 1) * (n - 1) ≤ E ^ 3 * n := le_of_mul_le_mul_right (by linarith) n0
  nlinarith

end LarsenPinkRootElements.Form

namespace LarsenPinkRootElements
open Form

theorem r1 : R1 := by
  intro m hm
  refine ⟨6, fun k _ _ Γ q E ω F B hE h hq g hg => ?_⟩
  have hω' := Om.conj (Om.self (Γ := Γ) (ω := ω) (F := F)) hg
  generalize g.val * ω * g⁻¹.val = ω' at hω' ⊢
  have r := Om.rk h Om.self
  have r' := Om.rk h hω'
  generalize hc : (ω * ω').trace = c
  by_contra hcF
  have c0 : c ≠ 0 := by rintro rfl; exact hcF F.zero_mem
  obtain ⟨ψ, u, hψ, hu, hu'⟩ := ex_lam hm r r'
  have lam : ∀ n x z w : k, ψ ⬝ᵥ (n • (1 : Mat m k) + x • ω + z • ω' + w • (ω' * ω - ω * ω')) *ᵥ u = n :=
    fun n x z w => by
      simp [add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, hu, hu', hψ]
  have W := (IsHomogeneousMatrixForm.tr (ω * ω')).sub ((IsHomogeneousMatrixForm.bil (A := fun y : Mat m k => y) IsHomogeneousMatrixForm.entry ψ u).smul c)
  obtain ⟨R, hR, eR⟩ := (((IsHomogeneousMatrixForm.tr ω).mul (IsHomogeneousMatrixForm.tr ω')).smul c).add (W.mul W)
  have val : ∀ n x z w : k, ev (n • (1 : Mat m k) + x • ω + z • ω' + w • (ω' * ω - ω * ω')) R =
      c ^ 3 * (x * z + c * w ^ 2) := fun n x z w => by
    obtain ⟨a1, a2, a3⟩ := trace_relations_nilpotent_rank_one r r' hc n x z w
    rw [eR]; beta_reduce; rw [a1, a2, a3, lam]; ring
  let C := Submodule.span k (Set.range ![1, ω, ω', ω' * ω - ω * ω'])
  have mem : ∀ n x z w : k, n • (1 : Mat m k) + x • ω + z • ω' + w • (ω' * ω - ω * ω') ∈ C :=
    fun n x z w => C.add_mem (C.add_mem (C.add_mem (C.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (C.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))) (C.smul_mem _ (Submodule.subset_span ⟨2, rfl⟩)))
      (C.smul_mem _ (Submodule.subset_span ⟨3, rfl⟩))
  have fr : finrank k C ≤ 4 := finrank_range_le_card (R := k) ![1, ω, ω', ω' * ω - ω * ω']
  have H := (B.hyp C R (1 + 1) (by nlinarith) hR ⟨_, mem 0 1 1 0, by rw [val]; simp [c0]⟩).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B.q1 fr) (by linarith [B.E2]))
  have := h.2.1
  have ex : ∀ p : Fˣ × F × Fˣ, ∃ γ : {g : GL (Fin m) k | g ∈ Γ ∧ g.val ∈ {c | c ∈ C ∧ ev c R = 0}},
      γ.1.val = (1 : k) • (1 : Mat m k) + (p.2.2.val * (1 + p.1.val * p.2.1 * c) ^ 2) • ω +
        (-(p.2.2.val * (p.1.val : k) ^ 2 * c)) • ω' +
        (p.2.2.val * p.1.val * (1 + p.1.val * p.2.1 * c)) • (ω' * ω - ω * ω') := by
    rintro ⟨a, b, d⟩
    obtain ⟨γ, hγ, e⟩ := Om.unit h
      (Om.smul (Om.cur h Om.self (Om.cur h hω' Om.self a.val.2) b.2) d.val.2)
    rw [conj_conj_expansion r r' hc] at e
    have e' : γ.val = (1 : k) • (1 : Mat m k) + (d.val * (1 + a.val * b * c) ^ 2) • ω +
        (-(d.val * (a.val : k) ^ 2 * c)) • ω' +
        (d.val * a.val * (1 + a.val * b * c)) • (ω' * ω - ω * ω') := by rw [e]; module
    exact ⟨⟨γ, hγ, e' ▸ mem _ _ _ _, by rw [e', val]; ring⟩, e'⟩
  choose Φ hΦ using ex
  have inj : Function.Injective Φ := by
    rintro ⟨a, b, d⟩ ⟨a', b', d'⟩ e
    have e0 := hΦ (a, b, d)
    rw [e, hΦ] at e0
    have e1 := congrArg (fun y => (ω * y).trace) e0
    have e2 := congrArg (fun y => (ω * ω' * y).trace) e0
    simp only [(trace_relations_nilpotent_rank_one r r' hc _ _ _ _).1, (trace_relations_nilpotent_rank_one r r' hc _ _ _ _).2.2] at e1 e2
    have a0 : (a.val : k) ≠ 0 := by simp
    have a0' : (a'.val : k) ≠ 0 := by simp
    have d0 : (d.val : k) ≠ 0 := by simp
    have f1 : (a'.val : k) - a.val = a.val * a'.val * (b' - b) * c :=
      mul_left_cancel₀ (mul_ne_zero (mul_ne_zero d0 a0) (pow_ne_zero 2 c0)) (by
        linear_combination (a'.val : k) * e2 - (1 + a'.val * b' * c) * e1)
    have hb : b = b' := by
      by_contra hb
      have : (b' : k) - b ≠ 0 := sub_ne_zero.2 fun e => hb (Subtype.ext e.symm)
      refine hcF ?_
      rw [show c = ((a'.val : k) - a.val) / (a.val * a'.val * (b' - b)) by rw [f1]; field_simp]
      exact F.div_mem (F.sub_mem a'.val.2 a.val.2)
        (F.mul_mem (F.mul_mem a.val.2 a'.val.2) (F.sub_mem b'.2 b.2))
    subst hb
    have ha : a' = a := Units.ext (Subtype.ext (by linear_combination f1))
    subst ha
    have hd : d = d' := Units.ext (Subtype.ext
      (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 a0) (pow_ne_zero 2 c0)) (by linear_combination e1)))
    rw [hd]
  have := B.fin
  have : Finite {g : GL (Fin m) k | g ∈ Γ ∧ g.val ∈ {c | c ∈ C ∧ ev c R = 0}} :=
    (Set.toFinite (Γ : Set (GL (Fin m) k))).subset fun g hg => hg.1
  have le := Nat.card_le_card_of_injective Φ inj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_units, Nat.card_coe_set_eq] at le
  refine numeric B.E2 hE hq ?_ H
  have n1 : 1 ≤ Nat.card F := Nat.card_pos
  have := (Nat.cast_le (α := ℝ)).2 le
  push_cast [Nat.cast_sub n1] at this
  rw [mul_assoc]; exact this

end LarsenPinkRootElements
end
section

open scoped MatrixGroups
open Matrix Module LarsenPink LarsenPinkRootElements.Form

namespace LarsenPinkRootElements.LarsenPinkAssembly
variable {m : ℕ} {k : Type} [Field k]

theorem fix_card {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (F : Subfield k)
    [Finite F] {q : ℕ} (hF : ∀ a : k, a ^ q = a → a ∈ F) (θ : V →+ V)
    (hθ : ∀ (a : k) x, θ (a • x) = a ^ q • θ x) (W : Submodule k V) :
    {x | x ∈ W ∧ θ x = x}.Finite ∧ {x | x ∈ W ∧ θ x = x}.ncard ≤ Nat.card F ^ finrank k W := by
  let T := {x | x ∈ W ∧ θ x = x}
  obtain ⟨κ, a, -, hs, hl⟩ := exists_linearIndependent' k (fun x : T => (⟨x.1, x.2.1⟩ : W))
  have : Finite κ := hl.finite
  have := Fintype.ofFinite κ
  have hc := hl.fintype_card_le_finrank
  have hl' := hl.map' W.subtype W.ker_subtype
  have sub : T ⊆ Set.range fun c : κ → F => ∑ i, (c i : k) • (a i).1 := fun x hx => by
    have : (⟨x, hx.1⟩ : W) ∈ Submodule.span k
        (Set.range ((fun x : T => (⟨x.1, x.2.1⟩ : W)) ∘ a)) := by
      rw [hs]; exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 this
    have e : ∑ i, c i • (a i).1 = x := by simpa using congrArg Subtype.val hc
    have e' : ∑ i, c i ^ q • (a i).1 = x := by
      rw [← hx.2, ← e, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hθ, (a i).2.2]
    have := Fintype.linearIndependent_iff.1 hl' (fun i => c i ^ q - c i) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 (e'.trans e.symm))
    exact ⟨fun i => ⟨c i, hF _ (sub_eq_zero.1 (this i))⟩, e⟩
  refine ⟨(Set.finite_range _).subset sub, (Set.ncard_le_ncard sub (Set.finite_range _)).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card (α := κ)]
  exact Nat.pow_le_pow_right Nat.card_pos hc

theorem fib_real {α β : Type} {s : Set α} {t : Set β} (hs : s.Finite) (ht : t.Finite) (f : α → β)
    (h1 : ∀ a ∈ s, f a ∈ t) {N : ℝ} (N0 : 0 ≤ N)
    (h2 : ∀ a ∈ s, ({b | b ∈ s ∧ f b = f a}.ncard : ℝ) ≤ N) : (s.ncard : ℝ) ≤ t.ncard * N := by
  classical
  lift s to Finset α using hs
  lift t to Finset β using ht
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise (f := f) h1,
    Nat.cast_sum, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
  rcases (s.filter fun a => f a = b).eq_empty_or_nonempty with e | ⟨a, ha⟩
  · simpa [e] using N0
  · obtain ⟨ha', rfl⟩ := Finset.mem_filter.1 ha
    have := h2 a ha'
    rwa [← Set.ncard_coe_finset, Finset.coe_filter]

theorem ex_dot {v : Fin m → k} (hv : v ≠ 0) : ∃ α : Fin m → k, α ⬝ᵥ v = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have : v i ≠ 0 := hi
  exact ⟨Pi.single i (v i)⁻¹, by simp [this]⟩

theorem dimC {w φ : Fin m → k} (hw : w ≠ 0) (hφ : φ ≠ 0) (v ψ : Fin m → k) :
    ∃ C : Submodule k (Mat m k), finrank k C + 2 * m ≤ m ^ 2 + 3 ∧
      ∀ (g : Mat m k) (a b : k), g *ᵥ w = a • v → φ ᵥ* g = b • ψ → g ∈ C := by
  let L : Mat m k →ₗ[k] (Fin m → k) × (Fin m → k) :=
    { toFun := fun g => (g *ᵥ w, φ ᵥ* g)
      map_add' := fun a b => by simp [add_mulVec, vecMul_add]
      map_smul' := fun a b => by simp [smul_mulVec, vecMul_smul] }
  let D : (Fin m → k) × (Fin m → k) →ₗ[k] k :=
    { toFun := fun p => φ ⬝ᵥ p.1 - p.2 ⬝ᵥ w
      map_add' := fun a b => by simp; ring
      map_smul' := fun a b => by simp; ring }
  let S : Submodule k ((Fin m → k) × (Fin m → k)) := Submodule.span k (Set.range ![(v, 0), (0, ψ)])
  obtain ⟨α, hα⟩ := ex_dot hw
  obtain ⟨β, hβ⟩ := ex_dot hφ
  rw [dotProduct_comm] at hβ
  have h1 : LinearMap.ker D ≤ LinearMap.range L := fun p hp => by
    have : φ ⬝ᵥ p.1 = p.2 ⬝ᵥ w := sub_eq_zero.1 hp
    refine ⟨vecMulVec p.1 α + vecMulVec β p.2 - (p.2 ⬝ᵥ w) • vecMulVec β α, ?_⟩
    ext i <;> simp [L, add_mulVec, sub_mulVec, vecMul_add, vecMul_sub, smul_mulVec, vecMul_smul,
      vecMulVec_mulVec, vecMul_vecMulVec, hα, hβ, this]
  have h2 := Submodule.finrank_mono h1
  have h3 := D.finrank_range_add_finrank_ker
  have h4 := (LinearMap.range D).finrank_le
  have h5 := L.finrank_range_add_finrank_ker
  have h6 := (L.domRestrict (S.comap L)).finrank_range_add_finrank_ker
  have h7 : finrank k (LinearMap.range (L.domRestrict (S.comap L))) ≤ finrank k S :=
    Submodule.finrank_mono (by rintro _ ⟨x, rfl⟩; exact x.2)
  have h8 : finrank k S ≤ 2 := finrank_range_le_card (R := k) ![(v, 0), (0, ψ)]
  have h9 : finrank k (LinearMap.ker (L.domRestrict (S.comap L))) ≤ finrank k (LinearMap.ker L) := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  refine ⟨S.comap L, ?_, fun g a b ha hb => ?_⟩
  · simp [Module.finrank_matrix] at h3 h4 h5
    rw [sq]; omega
  · refine (Submodule.mem_span_range_iff_exists_fun k).2 ⟨![a, b], ?_⟩
    simp [L, ha, hb]

theorem exists_submodule_codim_two_annihilator {v v0 φ φ0 : Fin m → k} (h1 : φ ⬝ᵥ v = 0) (h2 : φ0 ⬝ᵥ v0 = 0) (h3 : φ ⬝ᵥ v0 = 1)
    (h4 : φ0 ⬝ᵥ v = 1) : ∃ K : Submodule k (Fin m → k), finrank k K + 2 = m ∧
      ∀ a, a ⬝ᵥ v = 0 → a ⬝ᵥ v0 = 0 → a ∈ K := by
  let L : (Fin m → k) →ₗ[k] k × k :=
    { toFun := fun a => (a ⬝ᵥ v, a ⬝ᵥ v0)
      map_add' := fun a b => by simp
      map_smul' := fun a b => by simp }
  have h : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 fun p =>
    ⟨p.1 • φ0 + p.2 • φ, by simp [L, h1, h2, h3, h4]⟩
  have h5 := L.finrank_range_add_finrank_ker
  rw [h] at h5
  refine ⟨LinearMap.ker L, ?_, fun a ha hb => by simp [L, ha, hb]⟩
  simp at h5; omega

theorem exists_submodule_vecMulVec_add_finrank_le {v v0 φ φ0 : Fin m → k} (h1 : φ ⬝ᵥ v = 0) (h2 : φ0 ⬝ᵥ v0 = 0) (h3 : φ ⬝ᵥ v0 = 1)
    (h4 : φ0 ⬝ᵥ v = 1) : ∃ W : Submodule k (Mat m k), finrank k W + 4 ≤ 2 * m ∧
      ∀ a b, a ⬝ᵥ v = 0 → a ⬝ᵥ v0 = 0 → φ ⬝ᵥ b = 0 → φ0 ⬝ᵥ b = 0 →
        vecMulVec v a + vecMulVec b φ ∈ W := by
  obtain ⟨K, k1, k2⟩ := exists_submodule_codim_two_annihilator h1 h2 h3 h4
  obtain ⟨K', k3, k4⟩ := exists_submodule_codim_two_annihilator (v := φ) (v0 := φ0) (φ := v) (φ0 := v0) (by rwa [dotProduct_comm])
    (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
  let L : K × K' →ₗ[k] Mat m k :=
    { toFun := fun p => vecMulVec v p.1.1 + vecMulVec p.2.1 φ
      map_add' := fun a b => by ext i j; simp [vecMulVec_apply]; ring
      map_smul' := fun a b => by ext i j; simp [vecMulVec_apply]; ring }
  have := L.finrank_range_le
  rw [Module.finrank_prod] at this
  exact ⟨LinearMap.range L, by omega, fun a b a1 a2 b1 b2 =>
    ⟨(⟨a, k2 a a1 a2⟩, ⟨b, k4 b (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])⟩), rfl⟩⟩

end LarsenPinkRootElements.LarsenPinkAssembly
end
section

open scoped MatrixGroups
open Matrix Module LarsenPink LarsenPinkRootElements.Form

namespace LarsenPinkRootElements.LarsenPinkAssembly
variable {m : ℕ} {k : Type} [Field k]

def J (x y : Mat m k) : Mat m k := x * y + y * x

structure Th (q : ℕ) (θ : Mat m k →+ Mat m k) (P : Set (Mat m k)) : Prop where
  smul : ∀ (a : k) x, θ (a • x) = a ^ q • θ x
  one : θ 1 = 1
  map_jordanProduct : ∀ x y, θ (J x y) = J (θ x) (θ y)
  fixesJordanProduct : ∀ x ∈ P, ∀ y ∈ P, θ (J x y) = J x y
  tr2 : ∀ x ∈ P, ∀ y ∈ P, (x * y).trace ^ q = (x * y).trace
  tr3 : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, (x * y * z).trace ^ q = (x * y * z).trace ∨
    (x * y * z).trace ^ q = -(z * y * x).trace

theorem ex_th {l f : ℕ} [Fact l.Prime] [CharP k l] {F' : GL (Fin m) k →* GL (Fin m) k}
    (h : Kind (l ^ f) F') : ∃ θ P, Th (m := m) (k := k) (l ^ f) θ P ∧
      ∀ g ∈ fix F', ∀ y, IsNilpotentRankLeOne y → g.val = 1 + y → y ∈ P := by
  let σ : Mat m k →+* Mat m k := (iterateFrobenius k l f).mapMatrix
  have sm : ∀ (a : k) x, σ (a • x) = a ^ l ^ f • σ x := fun a x => by
    ext i j; simp [σ, iterateFrobenius_def, mul_pow]
  have tr : ∀ x, x.trace ^ l ^ f = (σ x).trace := fun x =>
    AddMonoidHom.map_trace (iterateFrobenius k l f) x
  rcases h with h | h
  · refine ⟨σ.toAddMonoidHom, {y | σ y = y}, ⟨sm, map_one σ, fun x y => by simp [J],
      fun x hx y hy => ?_, fun x hx y hy => ?_, fun x hx y hy z hz => .inl ?_⟩,
      fun g hg y _ e => ?_⟩
    · change σ _ = _
      rw [J, map_add, map_mul, map_mul, hx, hy]
    · rw [tr, map_mul, hx, hy]
    · rw [tr, map_mul, map_mul, hx, hy, hz]
    · have : σ g.val = g.val := (h g).symm.trans (congrArg Units.val hg)
      rwa [e, map_add, map_one, add_right_inj] at this
  · have neg : ∀ x, (σ x)ᵀ = -x → σ x = -xᵀ := fun x hx => by
      rw [← transpose_neg, ← hx, transpose_transpose]
    refine ⟨(transposeAddEquiv _ _ k).toAddMonoidHom.comp σ.toAddMonoidHom, {y | (σ y)ᵀ = -y},
      ⟨fun a x => ?_, ?_, fun x y => ?_,
      fun x hx y hy => ?_, fun x hx y hy => ?_, fun x hx y hy z hz => .inr ?_⟩,
      fun g hg y hy e => ?_⟩
    · change (σ _)ᵀ = _ • (σ _)ᵀ
      rw [sm, transpose_smul]
    · change (σ _)ᵀ = _
      rw [map_one, transpose_one]
    · change (σ _)ᵀ = J (σ _)ᵀ (σ _)ᵀ
      rw [J, J, map_add, map_mul, map_mul, transpose_add, transpose_mul, transpose_mul, add_comm]
    · change (σ _)ᵀ = _
      rw [J, map_add, map_mul, map_mul, transpose_add, transpose_mul, transpose_mul, hx, hy,
        neg_mul_neg, neg_mul_neg, add_comm]
    · rw [tr, map_mul, neg x hx, neg y hy, neg_mul_neg, ← transpose_mul, trace_transpose,
        trace_mul_comm]
    · rw [tr, map_mul, map_mul, neg x hx, neg y hy, neg z hz, neg_mul_neg, mul_neg, trace_neg,
        ← transpose_mul, ← transpose_mul, trace_transpose, mul_assoc]
    · have : (σ g⁻¹.val)ᵀ = g.val := (h g).symm.trans (congrArg Units.val hg)
      rw [hy.inv e, e, map_sub, map_one, transpose_sub, transpose_one, sub_eq_add_neg,
        add_right_inj] at this
      exact neg_eq_iff_eq_neg.1 this

def IsNormalisedRankOne (v φ : Fin m → k) (y : Mat m k) : Prop :=
  ∃ v' φ' : Fin m → k, φ' ⬝ᵥ v' = 0 ∧ φ ⬝ᵥ v' = 1 ∧ φ' ⬝ᵥ v = 1 ∧ y = vecMulVec v' φ'

theorem normalised_of_trace_eq_one {v φ : Fin m → k} {y : Mat m k} (h : IsNilpotentRankLeOne y) (t : (vecMulVec v φ * y).trace = 1) :
    IsNormalisedRankOne v φ y := by
  obtain ⟨w, ψ, e, rfl⟩ := h
  rw [trace_vecMulVec_mul₂, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul] at t
  refine ⟨(ψ ⬝ᵥ v) • w, (φ ⬝ᵥ w) • ψ, by simp [e], by simpa using t,
    by simpa [mul_comm] using t, ?_⟩
  rw [smul_vecMulVec, vecMulVec_smul, smul_smul, t, one_smul]

def rr (η y0 y : Mat m k) : Mat m k := J (1 - J η y0) (J η y)

theorem Th.rr {q : ℕ} {θ : Mat m k →+ Mat m k} {P : Set (Mat m k)} (h : Th q θ P) {η y0 y : Mat m k}
    (a : η ∈ P) (b : y0 ∈ P) (c : y ∈ P) : θ (rr η y0 y) = rr η y0 y := by
  rw [LarsenPinkAssembly.rr, h.map_jordanProduct, map_sub, h.one, h.fixesJordanProduct _ a _ b, h.fixesJordanProduct _ a _ c]

theorem jordanProduct_vecMulVec {v φ v0 φ0 : Fin m → k} (h3 : φ ⬝ᵥ v0 = 1) (h4 : φ0 ⬝ᵥ v = 1) :
    J (vecMulVec v φ) (vecMulVec v0 φ0) = vecMulVec v φ0 + vecMulVec v0 φ := by
  rw [J, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, h3, h4, one_smul, one_smul]

theorem rr_vecMulVec {v φ v0 φ0 v1 φ1 : Fin m → k} (h1 : φ ⬝ᵥ v = 0) (h3 : φ ⬝ᵥ v0 = 1)
    (h4 : φ0 ⬝ᵥ v = 1) (h5 : φ ⬝ᵥ v1 = 1) (h6 : φ1 ⬝ᵥ v = 1) :
    rr (vecMulVec v φ) (vecMulVec v0 φ0) (vecMulVec v1 φ1) =
      vecMulVec v (φ1 - φ0 - (φ1 ⬝ᵥ v0) • φ) + vecMulVec (v1 - v0 - (φ0 ⬝ᵥ v1) • v) φ := by
  rw [rr, jordanProduct_vecMulVec h3 h4, jordanProduct_vecMulVec h5 h6, J]
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, vecMulVec_mul_vecMulVec, h1, h3,
    h4, h5, h6]
  ext i j
  simp [vecMulVec_apply]
  ring

theorem key {v φ : Fin m → k} (h1 : φ ⬝ᵥ v = 0) {y0 y1 y2 : Mat m k} (n0 : IsNormalisedRankOne v φ y0)
    (n1 : IsNormalisedRankOne v φ y1) (n2 : IsNormalisedRankOne v φ y2) (e : rr (vecMulVec v φ) y0 y1 = rr (vecMulVec v φ) y0 y2) :
    y1 = y2 ∨ ∃ s : k, s ≠ 0 ∧ (vecMulVec v φ * y2 * y1).trace = -s ∧
      (y1 * y2 * vecMulVec v φ).trace = s ∧ cur y1 y2 (-s⁻¹) = (-s ^ 2) • vecMulVec v φ := by
  obtain ⟨v0, φ0, a1, a2, a3, rfl⟩ := n0
  obtain ⟨v1, φ1, b1, b2, b3, rfl⟩ := n1
  obtain ⟨v2, φ2, c1, c2, c3, rfl⟩ := n2
  rw [rr_vecMulVec h1 a2 a3 b2 b3, rr_vecMulVec h1 a2 a3 c2 c3] at e
  have e1 := congrArg (· *ᵥ v0) e
  have e2 := congrArg (φ0 ᵥ* ·) e
  simp [add_mulVec, vecMulVec_mulVec, a1, a2] at e1
  simp [vecMul_add, vecMul_vecMulVec, a1, a3] at e2
  obtain ⟨s, rfl⟩ : ∃ s : k, v2 = v1 + s • v :=
    ⟨φ0 ⬝ᵥ v2 - φ0 ⬝ᵥ v1, by rw [sub_smul]; linear_combination (exp := 1) -e1⟩
  obtain ⟨t, rfl⟩ : ∃ t : k, φ2 = φ1 + t • φ :=
    ⟨φ2 ⬝ᵥ v0 - φ1 ⬝ᵥ v0, by rw [sub_smul]; linear_combination (exp := 1) -e2⟩
  obtain rfl : t = -s := by
    simp [b1, b2, b3, h1] at c1; linear_combination c1
  by_cases s0 : s = 0
  · left; simp [s0]
  refine .inr ⟨s, s0, ?_, ?_, ?_⟩
  · simp [vecMulVec_mul_vecMulVec, trace_vecMulVec, b1, b2, b3, h1, dotProduct_comm v]
  · simp [vecMulVec_mul_vecMulVec, trace_vecMulVec, b1, b2, b3, h1, dotProduct_comm v1]
  · simp only [cur, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_comm v1]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, b1, b2, b3, h1]
    ext i j
    simp [vecMulVec_apply]
    field_simp
    ring

end LarsenPinkRootElements.LarsenPinkAssembly
end
section

open scoped MatrixGroups
open Matrix Module LarsenPink LarsenPinkRootElements.Form

namespace LarsenPinkRootElements.LarsenPinkAssembly
variable {m : ℕ} {k : Type} [Field k] {Γ : Subgroup (GL (Fin m) k)} {q E : ℝ} {ω : Mat m k}
  {F : Subfield k}

theorem le_cnt (h : Big Γ q E) {s : Set (GL (Fin m) k)} {S : Set (Mat m k)}
    (hs : ∀ g ∈ s, g ∈ Γ ∧ g.val ∈ S) : (s.ncard : ℝ) ≤ cnt Γ S := by
  have := h.fin
  exact Nat.cast_le.2 (Set.ncard_le_ncard hs
    ((Set.toFinite (Γ : Set (GL (Fin m) k))).subset fun g hg => hg.1))

theorem card_subfield_le (h : Big Γ q E) (T : RootSubgroupEqSubfield Γ ω F) : (Nat.card F : ℝ) ≤ E * q := by
  have q0 : 0 < q := zero_lt_one.trans_le h.q1
  have E0 : 0 ≤ E := zero_le_two.trans h.E2
  choose u hu e using fun a : F => (T.2.2 a).2 a.2
  have inj : Function.Injective u := fun a b hab => by
    have := (e a).symm.trans (hab ▸ e b)
    exact Subtype.ext (smul_left_injective k T.1.1 (add_left_cancel this))
  have h1 := le_cnt h (s := Set.range u) (S := Submodule.span k (Set.range ![1, ω])) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨hu a, (Submodule.mem_span_range_iff_exists_fun k).2 ⟨![1, a], by simp [e]⟩⟩)
  rw [Set.ncard_range_of_injective inj] at h1
  have h2 := h.sub (Submodule.span k (Set.range ![1, ω]))
  have h3 : finrank k (Submodule.span k (Set.range ![1, ω])) ≤ 2 :=
    finrank_range_le_card (R := k) ![1, ω]
  have h4 := pow_le_pow_right₀ h.q1 h3
  refine le_of_mul_le_mul_right ?_ q0
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h1 q0.le
    _ ≤ _ := h2
    _ ≤ E * q ^ 2 := by gcongr
    _ = _ := by ring

theorem bad [Infinite k] (h : Big Γ q E) (hm : 0 < m) (lt : E < q) (T : IsRankOneSquareZero ω) {η : Mat m k}
    (hη : IsRankOneSquareZero η) : ({g | g ∈ Γ ∧ (η * (g.val * ω * g⁻¹.val)).trace = 0}.ncard : ℝ) * q ^ 2 ≤
      E * q ^ m ^ 2 := by
  obtain ⟨h0, w, ψ, -, rfl⟩ := T
  obtain ⟨h1, v, φ, -, rfl⟩ := hη
  obtain ⟨hw, hψ⟩ := ne_zero_of_vecMulVec_ne_zero h0
  obtain ⟨hv, hφ⟩ := ne_zero_of_vecMulVec_ne_zero h1
  obtain ⟨R, r1, r2⟩ := (IsHomogeneousMatrixForm.bil (A := fun y : Mat m k => y) IsHomogeneousMatrixForm.entry φ w).mul
    (IsHomogeneousMatrixForm.bil (A := fun y : Mat m k => y.adjugate) IsHomogeneousMatrixForm.adj ψ v)
  beta_reduce at r2
  obtain ⟨g, hg, a1, -, a2, -⟩ := exists_generic_four_dotProduct_ne_zero (h.isGenericSubgroup_of_big hm lt) hφ hφ hψ hψ hw hw hv hv
  have := h.hyp ⊤ R _ (by rw [show 1 + (m - 1) = m by omega]; nlinarith) r1
    ⟨g.val, trivial, by rw [r2, adj_eq, h.det1 g hg, one_smul]; exact mul_ne_zero a1 a2⟩
  rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one, ← sq] at this
  refine le_trans (mul_le_mul_of_nonneg_right (le_cnt h ?_) (sq_nonneg _)) this
  refine fun g hg => ⟨hg.1, trivial, ?_⟩
  have := hg.2
  rw [conj_vecMulVec, trace_vecMulVec_mul₂, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    ← dotProduct_mulVec, mul_comm] at this
  rwa [r2, adj_eq, h.det1 g hg.1, one_smul]

theorem fibre (h : Big Γ q E) (T : IsRankOneSquareZero ω) {v φ : Fin m → k} {y : Mat m k} (n : IsNormalisedRankOne v φ y) {d : ℕ}
    (hd : m ^ 2 + 2 = d + 2 * m) {s : Set (GL (Fin m) k)}
    (hs : ∀ g ∈ s, g ∈ Γ ∧ ∃ t : k, t ≠ 0 ∧ t⁻¹ • (g.val * ω * g⁻¹.val) = y) :
    (s.ncard : ℝ) ≤ E * q ^ d := by
  have q0 : 0 < q := zero_lt_one.trans_le h.q1
  have E0 : 0 ≤ E := zero_le_two.trans h.E2
  obtain ⟨h0, w, ψ, -, rfl⟩ := T
  obtain ⟨hw, hψ⟩ := ne_zero_of_vecMulVec_ne_zero h0
  obtain ⟨v', φ', -, n2, n3, rfl⟩ := n
  obtain ⟨C, c1, c2⟩ := dimC hw (φ := φ') (by rintro rfl; simp at n3) v' ψ
  obtain ⟨β, hβ⟩ := ex_dot hψ
  rw [dotProduct_comm] at hβ
  have h1 := le_cnt h (s := s) (S := C) fun g hg => by
    obtain ⟨g1, t, t0, e⟩ := hs g hg
    have e' : vecMulVec (g.val *ᵥ w) ψ = t • vecMulVec v' (φ' ᵥ* g.val) := by
      rw [← vecMulVec_mul, ← e, ← mul_vecMulVec, smul_mul_assoc, smul_inv_smul₀ t0,
        Units.inv_mul_cancel_right]
    have e1 := congrArg (· *ᵥ β) e'
    have e2 := congrArg (φ ᵥ* ·) e'
    simp only [vecMulVec_mulVec, hβ, op_smul_eq_smul, one_smul, smul_mulVec, smul_smul] at e1
    simp only [vecMul_vecMulVec, vecMul_smul, n2, one_smul] at e2
    exact ⟨g1, c2 _ _ (t⁻¹ * (φ ⬝ᵥ g.val *ᵥ w)) e1 (by rw [mul_smul, e2, inv_smul_smul₀ t0])⟩
  have h4 := pow_le_pow_right₀ h.q1 (show finrank k C ≤ d + 1 by omega)
  refine le_of_mul_le_mul_right ?_ q0
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h1 q0.le
    _ ≤ _ := h.sub C
    _ ≤ E * q ^ (d + 1) := by gcongr
    _ = _ := by ring

theorem good (h : Big Γ q E) (T : RootSubgroupEqSubfield Γ ω F) {n : ℕ} (hF : ∀ a, a ∈ F ↔ a ^ n = a)
    {θ : Mat m k →+ Mat m k} {P : Set (Mat m k)} (th : Th n θ P) (OP : Om Γ ω F ⊆ P) {η : Mat m k}
    (hη : IsRankOneSquareZero η) (ηP : η ∈ P) (nη : η ∉ Om Γ ω F) {d e : ℕ} (hd : m ^ 2 + 2 = d + 2 * m)
    (he : 2 * m = e + 4) : ({g | g ∈ Γ ∧ (η * (g.val * ω * g⁻¹.val)).trace ≠ 0}.ncard : ℝ) ≤
      (E * q) ^ e * (E * q ^ d) := by
  have q0 : 0 < q := zero_lt_one.trans_le h.q1
  have E1 : 1 ≤ E := one_le_two.trans h.E2
  have := T.2.1
  have := h.fin
  set s := {g | g ∈ Γ ∧ (η * (g.val * ω * g⁻¹.val)).trace ≠ 0} with hs
  rcases s.eq_empty_or_nonempty with e0 | ⟨g0, hg0⟩
  · rw [e0, Set.ncard_empty, Nat.cast_zero]; positivity
  obtain ⟨-, v, φ, h1, rfl⟩ := hη
  let Y : GL (Fin m) k → Mat m k := fun g =>
    (vecMulVec v φ * (g.val * ω * g⁻¹.val)).trace⁻¹ • (g.val * ω * g⁻¹.val)
  have YO : ∀ g ∈ s, Y g ∈ Om Γ ω F := fun g hg => Om.smul (Om.conj Om.self hg.1)
    (F.inv_mem ((hF _).2 (th.tr2 _ ηP _ (OP (Om.conj Om.self hg.1)))))
  have YN : ∀ g ∈ s, IsNormalisedRankOne v φ (Y g) := fun g hg => normalised_of_trace_eq_one (Om.rk T (YO g hg)) (by
    rw [mul_smul_comm, trace_smul, smul_eq_mul, inv_mul_cancel₀ hg.2])
  have inj : ∀ a ∈ s, ∀ b ∈ s, rr (vecMulVec v φ) (Y g0) (Y b) = rr (vecMulVec v φ) (Y g0) (Y a) →
      Y b = Y a := fun a ha b hb e => by
    refine (key h1 (YN _ hg0) (YN b hb) (YN a ha) e).resolve_right fun ⟨c, c0, c1, c2, c3⟩ => nη ?_
    have cF : -c ∈ F := (hF _).2 (by
      have := th.tr3 _ ηP _ (OP (YO a ha)) _ (OP (YO b hb))
      rwa [c1, c2, or_self] at this)
    have cF' : c ∈ F := by simpa using cF
    have := Om.smul (Om.cur T (YO b hb) (YO a ha) (F.neg_mem (F.inv_mem cF')))
      (F.inv_mem (F.neg_mem (F.pow_mem cF' 2)))
    rwa [c3, inv_smul_smul₀ (by simpa using c0)] at this
  obtain ⟨v0, φ0, a1, a2, a3, e0⟩ := YN g0 hg0
  obtain ⟨W, w1, w2⟩ := exists_submodule_vecMulVec_add_finrank_le h1 a1 a2 a3
  obtain ⟨f1, f2⟩ := fix_card F (fun a => (hF a).2) θ th.smul W
  refine (fib_real ((Set.toFinite (Γ : Set (GL (Fin m) k))).subset fun g hg => hg.1) f1
    (fun g => rr (vecMulVec v φ) (Y g0) (Y g)) (fun g hg => ⟨?_, th.rr ηP (OP (YO _ hg0))
      (OP (YO g hg))⟩) (N := E * q ^ d) (by positivity) fun a ha => fibre h T.1 (YN a ha) hd
        fun b hb => ⟨hb.1.1, _, hb.1.2, inj a ha b hb.1 hb.2⟩).trans ?_
  · obtain ⟨v1, φ1, b1, b2, b3, e1⟩ := YN g hg
    rw [e0, e1, rr_vecMulVec h1 a2 a3 b2 b3]
    exact w2 _ _ (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
  · refine mul_le_mul_of_nonneg_right ((Nat.cast_le.2 f2).trans ?_) (by positivity)
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) (card_subfield_le h T) _).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le E1 h.q1) (by omega))

end LarsenPinkRootElements.LarsenPinkAssembly

namespace LarsenPinkRootElements
open LarsenPinkAssembly
theorem containsAllTransvections_holds : ContainsAllTransvections := by
  intro m hm
  refine ⟨2 * m, fun l f k _ _ _ Γ q E ω F F' hl h hc T _ hf hK le hω g hg tv => ?_⟩
  have : Fact l.Prime := ⟨hl⟩
  have := T.2.1
  have := h.fin
  obtain ⟨f', -, e, hF⟩ := fld (l := l) F
  rw [e, ← hf] at hF
  obtain ⟨θ, P, th, hP⟩ := ex_th hK
  have OP : Om Γ ω F ⊆ P := fun y hy => by
    have rk := Om.rk T hy
    obtain ⟨a, ha, γ, hγ, rfl⟩ := hy
    obtain ⟨u, hu, e⟩ := (T.2.2 a).2 ha
    have n := (le.trans (sup_le Subgroup.le_normalizer (Subgroup.center_le_normalizer _))) hγ
    refine hP (γ * u * γ⁻¹) ((Subgroup.mem_normalizer_iff.1 n u).1 (hω u hu ⟨a, e⟩)) _ rk ?_
    rw [Units.val_mul, Units.val_mul, e, mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm,
      smul_mul_assoc]
  by_contra ng
  have E2 := h.E2
  have q0 : 0 < q := zero_lt_one.trans_le h.q1
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  have h1 : 1 ≤ E ^ (2 * r + 2) := one_le_pow₀ (by linarith)
  have hc' : E ^ (2 * r + 2) * E ^ 4 ≤ q := by rw [← pow_add]; exact hc
  have h4 : 8 * E ≤ E ^ 4 := by
    have : 2 ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ zero_le_two E2 3
    nlinarith
  have h5 : E ^ (2 * r + 2) * (8 * E) ≤ q := le_trans (by gcongr) hc'
  have b := bad h (by omega) (by nlinarith) T.1 tv
  have c := good h T hF th OP tv (hP g hg _ tv.2 (by simp))
    (fun hh => by
      obtain ⟨u, hu, e⟩ := Om.unit T hh
      exact ng (by rwa [show g = u from Units.ext (by simp [e])]))
    (d := r ^ 2 + 4 * r + 5) (e := 2 * r + 2) (by ring) (by ring)
  have u := Set.ncard_union_le {x | x ∈ Γ ∧ ((g.val - 1) * (x.val * ω * x⁻¹.val)).trace = 0}
    {x | x ∈ Γ ∧ ((g.val - 1) * (x.val * ω * x⁻¹.val)).trace ≠ 0}
  rw [show _ ∪ _ = (Γ : Set (GL (Fin (r + 3)) k)) by ext x; simp; tauto] at u
  have u' := (Nat.cast_le (α := ℝ)).2 u
  rw [Nat.cast_add, show (((Γ : Set (GL (Fin (r + 3)) k)).ncard : ℕ) : ℝ) = Nat.card Γ from rfl,
    ← h.card, show (r + 3) ^ 2 - 1 = r ^ 2 + 6 * r + 7 + 1 from Nat.sub_eq_of_eq_add (by ring)] at u'
  rw [show (r + 3) ^ 2 = r ^ 2 + 6 * r + 7 + 2 by ring, pow_add, ← mul_assoc] at b
  have b' := le_of_mul_le_mul_right b (by positivity)
  have c' := c.trans_eq (show _ = E ^ (2 * r + 2) * E * q ^ (r ^ 2 + 6 * r + 7) by ring)
  have : q * q ^ (r ^ 2 + 6 * r + 7) ≤ (E + E ^ (2 * r + 2) * E) * q ^ (r ^ 2 + 6 * r + 7) := by
    rw [add_mul, ← pow_succ']; linarith
  have := le_of_mul_le_mul_right this (by positivity)
  nlinarith
end LarsenPinkRootElements
end
section

open scoped MatrixGroups
open Matrix LarsenPink

namespace LarsenPinkRootElements.Form
variable {m : ℕ} {k : Type} [Field k] {F : Subfield k} {Γ : Subgroup (GL (Fin m) k)} {ω : Mat m k}
  {Ω : Set (Mat m k)} {s : k →+* k}

theorem tmul (hω : IsNilpotentRankLeOne ω) (x y : Mat m k) :
    (ω * (x * ω * y)).trace = (ω * x).trace * (ω * y).trace := by
  rw [← mul_assoc, ← mul_assoc, hω.tri, smul_mul_assoc, trace_smul, smul_eq_mul]

theorem trace_mul_trace_of_nilpotent_rank_one (hω : IsNilpotentRankLeOne ω) {x : Mat m k} (hx : IsNilpotentRankLeOne x) (a b : Mat m k) :
    (x * ω).trace * (ω * (a * x * b)).trace = (ω * (a * x)).trace * (ω * (x * b)).trace := by
  rw [← tmul hω, show a * x * ω * (x * b) = a * (x * ω * x) * b by simp only [mul_assoc], hx.tri]
  simp

theorem trace_dichotomy (h : RootElementSet F Ω) (rk : ∀ y ∈ Ω, IsNilpotentRankLeOne y) (hω : ω ∈ Ω) (hs : ∀ a, a ∈ F ↔ s a = a)
    {y z : Mat m k} (hy : y ∈ Ω) (hz : z ∈ Ω) :
    s (ω * (y * z)).trace = (ω * (y * z)).trace ∨ s (ω * (y * z)).trace = -(ω * (z * y)).trace := by
  have d : (ω * (y * z)).trace - (ω * (z * y)).trace ∈ F := by
    have := F.add_mem (F.sub_mem (h.tr ω hω _ (h.cur y hy z hz 1 F.one_mem)) (h.tr ω hω z hz))
      (F.mul_mem (h.tr y hy z hz) (h.tr ω hω y hy))
    convert this using 1
    simp [cur, mul_add, mul_sub]; ring
  have p : (ω * (y * z)).trace * (ω * (z * y)).trace ∈ F := by
    rw [← trace_mul_trace_of_nilpotent_rank_one (rk ω hω) (rk z hz), (rk y hy).tri, mul_smul_comm, trace_smul]
    exact F.mul_mem (h.tr z hz ω hω) (F.mul_mem (h.tr y hy z hz) (h.tr ω hω y hy))
  rw [hs, map_sub] at d
  rw [hs, map_mul] at p
  rw [← sub_eq_zero, ← add_eq_zero_iff_eq_neg, ← mul_eq_zero]
  linear_combination p + s (ω * (y * z)).trace * d

theorem trace_triple_dichotomy (h : RootElementSet F Ω) (rk : ∀ y ∈ Ω, IsNilpotentRankLeOne y) (hω : ω ∈ Ω) (hs : ∀ a, a ∈ F ↔ s a = a) :
    (∀ y ∈ Ω, ∀ z ∈ Ω, s (ω * (y * z)).trace = (ω * (y * z)).trace) ∨
    ∀ y ∈ Ω, ∀ z ∈ Ω, s (ω * (y * z)).trace = -(ω * (z * y)).trace := by
  refine h.subset_or_subset_of_rootElementSet (A := {y | ∀ z ∈ Ω, s (ω * (y * z)).trace = (ω * (y * z)).trace})
    (B := {y | ∀ z ∈ Ω, s (ω * (y * z)).trace = -(ω * (z * y)).trace})
    ⟨fun x hx y hy z hz => ?_, fun a ha x hx z hz => ?_⟩
    ⟨fun x hx y hy z hz => ?_, fun a ha x hx z hz => ?_⟩ fun y hy =>
    h.subset_or_subset_of_rootElementSet (A := {z | s (ω * (y * z)).trace = (ω * (y * z)).trace})
      (B := {z | s (ω * (y * z)).trace = -(ω * (z * y)).trace})
      ⟨fun x hx z hz => ?_, fun a ha x hx => ?_⟩ ⟨fun x hx z hz => ?_, fun a ha x hx => ?_⟩
      fun z hz => trace_dichotomy h rk hω hs hy hz
  · simp [add_mul, mul_add, hx z hz, hy z hz]
  · simp [hx z hz, (hs a).1 ha]
  · simp [add_mul, mul_add, hx z hz, hy z hz, add_comm]
  · simp [hx z hz, (hs a).1 ha]
  all_goals simp only [Set.mem_setOf_eq] at *
  · simp [mul_add, hx, hz]
  · simp [hx, (hs a).1 ha]
  · simp [add_mul, mul_add, hx, hz, add_comm]
  · simp [hx, (hs a).1 ha]

theorem caseL (h : RootElementSet F Ω) (rk : ∀ y ∈ Ω, IsNilpotentRankLeOne y) (hω : ω ∈ Ω) (h0 : ω ≠ 0) (hs : ∀ a, a ∈ F ↔ s a = a)
    (H : ∀ y ∈ Ω, ∀ z ∈ Ω, s (ω * (y * z)).trace = (ω * (y * z)).trace) :
    ∀ x ∈ Ω, ∀ a ∈ Ω, ∀ b ∈ Ω, s (ω * (a * x * b)).trace = (ω * (a * x * b)).trace := by
  refine h.subset_of_trace_ne_zero_mem (S := {x | ∀ a ∈ Ω, ∀ b ∈ Ω, s (ω * (a * x * b)).trace = (ω * (a * x * b)).trace})
    ⟨fun x hx y hy a ha b hb => ?_, fun c hc x hx a ha b hb => ?_⟩ hω h0 fun x hx t a ha b hb => ?_
  · simp [add_mul, mul_add, hx a ha b hb, hy a ha b hb]
  · simp [hx a ha b hb, (hs c).1 hc]
  · have e := trace_mul_trace_of_nilpotent_rank_one (rk ω hω) (rk x hx) a b
    have e' := congrArg s e
    rw [map_mul, map_mul, H a ha x hx, H x hx b hb, (hs _).1 (h.tr x hx ω hω), ← e] at e'
    exact mul_left_cancel₀ t e'

theorem trace_conj_reverse_unitary_case (h : RootElementSet F Ω) (rk : ∀ y ∈ Ω, IsNilpotentRankLeOne y) (hω : ω ∈ Ω) (h0 : ω ≠ 0) (hs : ∀ a, a ∈ F ↔ s a = a)
    (H : ∀ y ∈ Ω, ∀ z ∈ Ω, s (ω * (y * z)).trace = -(ω * (z * y)).trace) :
    ∀ x ∈ Ω, ∀ a ∈ Ω, ∀ b ∈ Ω, s (ω * (a * x * b)).trace = (ω * (b * x * a)).trace := by
  refine h.subset_of_trace_ne_zero_mem (S := {x | ∀ a ∈ Ω, ∀ b ∈ Ω, s (ω * (a * x * b)).trace = (ω * (b * x * a)).trace})
    ⟨fun x hx y hy a ha b hb => ?_, fun c hc x hx a ha b hb => ?_⟩ hω h0 fun x hx t a ha b hb => ?_
  · simp [add_mul, mul_add, hx a ha b hb, hy a ha b hb]
  · simp [hx a ha b hb, (hs c).1 hc]
  · have e' := congrArg s (trace_mul_trace_of_nilpotent_rank_one (rk ω hω) (rk x hx) a b)
    rw [map_mul, map_mul, H a ha x hx, H x hx b hb, (hs _).1 (h.tr x hx ω hω), neg_mul_neg,
      mul_comm (ω * (x * a)).trace, ← trace_mul_trace_of_nilpotent_rank_one (rk ω hω) (rk x hx) b a] at e'
    exact mul_left_cancel₀ t e'

def rowMatrix (φ : Fin m → k) (a : Fin m → Mat m k) : Mat m k := Matrix.of fun i => φ ᵥ* a i
def colMatrix (v : Fin m → k) (b : Fin m → Mat m k) : Mat m k := (Matrix.of fun j => b j *ᵥ v)ᵀ
theorem rc (v φ : Fin m → k) (a b : Fin m → Mat m k) (x : Mat m k) (i j : Fin m) :
    (rowMatrix φ a * x * colMatrix v b) i j = (vecMulVec v φ * (a i * x * b j)).trace := by
  rw [mul_mul_apply, trace_vecMulVec_mul₂, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec φ]; rfl
theorem rc1 (v φ : Fin m → k) (a b : Fin m → Mat m k) (i j : Fin m) :
    (rowMatrix φ a * colMatrix v b) i j = (vecMulVec v φ * (a i * b j)).trace := by
  simpa using rc v φ a b 1 i j

end LarsenPinkRootElements.Form

namespace LarsenPinkRootElements
open Form

theorem form : Form := by
  intro m l k _ _ _ Γ ω F hm hl ho G h hF ht
  have := Fact.mk hl
  have := h.2.1
  obtain ⟨f, hf, hq, hs⟩ := fld (l := l) F
  set s := iterateFrobenius k l f with hs0
  replace hs : ∀ a, a ∈ F ↔ s a = a := hs
  have O := omS G h (by omega) ht
  have rk := fun y hy => Om.rk h (y := y) hy
  obtain ⟨h0, v, φ, hvφ, rfl⟩ := h.1
  obtain ⟨hv, hφ⟩ := ne_zero_of_vecMulVec_ne_zero h0
  obtain ⟨Q, hQ, uQ⟩ := ex_basis {ψ | ∃ y ∈ Om Γ (vecMulVec v φ) F, φ ᵥ* y = ψ} fun w hw => by
    obtain ⟨y, hy, e, -⟩ := Om.nb G h hw hφ hw hφ
    exact ⟨_, ⟨y, hy, rfl⟩, by rwa [dotProduct_comm, ← dotProduct_mulVec]⟩
  obtain ⟨P, hP, uP⟩ := ex_basis {w | ∃ y ∈ Om Γ (vecMulVec v φ) F, y *ᵥ v = w} fun w hw => by
    obtain ⟨y, hy, e, -⟩ := Om.nb G h hv hw hv hw
    exact ⟨_, ⟨y, hy, rfl⟩, e⟩
  choose a ha ea using hQ
  choose b hb eb using hP
  replace uQ : IsUnit (rowMatrix φ a) := by convert uQ; exact funext ea
  replace uP : IsUnit (colMatrix v b) := by
    rw [colMatrix, isUnit_transpose]; convert uP; exact funext eb
  obtain ⟨P', eP⟩ := uP
  rcases trace_triple_dichotomy O rk Om.self hs with H | H
  · have H' := caseL O rk Om.self h0 hs H
    have hK : Kind (l ^ f) (GeneralLinearGroup.map (n := Fin m) s) := Or.inl fun g => rfl
    refine ⟨f, _, P'⁻¹, hq, hK, finish G h hK hf _ fun g hg => Units.ext ?_⟩
    have e1 : (rowMatrix φ a * colMatrix v b).map s = rowMatrix φ a * colMatrix v b := by
      ext i j; rw [map_apply, rc1, H _ (ha i) _ (hb j)]
    have e2 : (rowMatrix φ a * (g.val - 1) * colMatrix v b).map s = rowMatrix φ a * (g.val - 1) * colMatrix v b := by
      ext i j; rw [map_apply, rc, H' _ hg _ (ha i) _ (hb j)]
    have e3 : rowMatrix φ a * colMatrix v b * (P'⁻¹ * g * P'⁻¹⁻¹).val =
        rowMatrix φ a * colMatrix v b + rowMatrix φ a * (g.val - 1) * colMatrix v b := by
      rw [inv_inv, Units.val_mul, Units.val_mul, ← eP, mul_assoc, ← mul_assoc P'.val,
        Units.mul_inv_cancel_left]
      noncomm_ring
    refine (uQ.mul (eP ▸ P'.isUnit)).mul_left_cancel ?_
    have e4 := congrArg (·.map s) e3
    simp only [Matrix.map_mul (f := s) (L := rowMatrix φ a * colMatrix v b), Matrix.map_add _ (map_add s),
      e1, e2] at e4
    rw [e3, ← e4]; rfl
  · have H' := trace_conj_reverse_unitary_case O rk Om.self h0 hs H
    have hK : Kind (l ^ f) (inverseTranspose₅.comp (GeneralLinearGroup.map (n := Fin m) s)) := Or.inr fun g => rfl
    have u1 : IsUnit (rowMatrix φ b) := by
      have e : rowMatrix φ b * colMatrix v a = -((rowMatrix φ a * colMatrix v b).map s)ᵀ := by
        ext i j; rw [neg_apply, transpose_apply, map_apply, rc1, rc1, H _ (ha j) _ (hb i), neg_neg]
      have : IsUnit (rowMatrix φ b * colMatrix v a) := by
        rw [e, IsUnit.neg_iff, isUnit_transpose]
        exact (uQ.mul (eP ▸ P'.isUnit)).map s.mapMatrix
      rw [isUnit_iff_isUnit_det, det_mul] at this
      exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left this)
    obtain ⟨Hm, eH⟩ := u1.mul (eP ▸ P'.isUnit : IsUnit (colMatrix v b))
    obtain ⟨Y, hY⟩ := lang m l f k _ hl hf ho hK Hm⁻¹
    refine ⟨f, _, Y⁻¹ * P'⁻¹, hq, hK, finish G h hK hf _ fun g hg => ?_⟩
    have e1 : (Hm.val.map s)ᵀ = -Hm.val := by
      ext i j; rw [eH, neg_apply, transpose_apply, map_apply, rc1, rc1, H _ (hb j) _ (hb i)]
    have e2 : ((rowMatrix φ b * (g.val - 1) * colMatrix v b).map s)ᵀ = rowMatrix φ b * (g.val - 1) * colMatrix v b := by
      ext i j; rw [transpose_apply, map_apply, rc, rc, H' _ hg _ (hb j) _ (hb i)]
    have e3 : ∀ g : GL (Fin m) k, Hm.val * (P'⁻¹ * g * P').val =
        Hm.val + rowMatrix φ b * (g.val - 1) * colMatrix v b := fun g => by
      rw [eH, Units.val_mul, Units.val_mul, ← eP, mul_assoc, ← mul_assoc P'.val,
        Units.mul_inv_cancel_left]
      noncomm_ring
    have gi := (rk _ hg).inv (g := g) (by simp)
    have e5 : (inverseTranspose₅.comp (GeneralLinearGroup.map s)) (P'⁻¹ * g * P') * Hm = Hm * (P'⁻¹ * g * P') := by
      refine Units.ext ?_
      have e4 := congrArg (fun y : Mat m k => (y.map s)ᵀ) (e3 g⁻¹)
      rw [gi, sub_sub_cancel_left, mul_neg, neg_mul, ← sub_eq_add_neg] at e4
      simp only [Matrix.map_mul (f := s) (L := Hm.val), Matrix.map_sub _ (map_sub s),
        transpose_mul, transpose_sub, e1, e2] at e4
      rw [Units.val_mul, Units.val_mul Hm, e3 g]
      rw [show P'⁻¹ * g⁻¹ * P' = (P'⁻¹ * g * P')⁻¹ by group, mul_neg, neg_eq_iff_eq_neg] at e4
      exact e4.trans (by abel)
    generalize inverseTranspose₅.comp (GeneralLinearGroup.map (n := Fin m) s) = F' at *
    rw [show Y⁻¹ * P'⁻¹ * g * (Y⁻¹ * P'⁻¹)⁻¹ = Y⁻¹ * (P'⁻¹ * g * P') * Y by group, map_mul F',
      map_mul F', map_inv F', eq_mul_inv_of_mul_eq e5, inv_eq_iff_eq_inv.1 hY]
    group

end LarsenPinkRootElements
end
section

open scoped MatrixGroups commutatorElement
open Matrix LarsenPink LarsenPinkRootElements.Form

namespace LarsenPinkRootElements.Simp
variable {m : ℕ} {k : Type} [Field k]

theorem sl2 {F : Type} [Field F] (hF : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1) (M : Subgroup SL(2, F))
    [M.Normal] (h : ∃ g ∈ M, g ∉ Subgroup.center _) : M = ⊤ := by
  have := ProjectiveSpecialLinearGroup.rank_two_simple' hF
  obtain ⟨a, a0, a2⟩ := hF
  obtain ⟨g, hg, hz⟩ := h
  have n : (M.map (QuotientGroup.mk' (Subgroup.center SL(2, F)))).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (G := PSL(2, F)) _ n with e | e
  · exact absurd ((QuotientGroup.eq_one_iff g).1 (Subgroup.mem_bot.1 (e ▸ ⟨g, hg, rfl⟩))) hz
  · have key : ∀ x : SL(2, F), ∃ u ∈ M, ∃ z ∈ Subgroup.center SL(2, F), x = u * z := fun x => by
      obtain ⟨u, hu, e⟩ : QuotientGroup.mk' _ x ∈ M.map (QuotientGroup.mk' (Subgroup.center _)) :=
        e ▸ trivial
      exact ⟨u, hu, u⁻¹ * x, QuotientGroup.eq.1 e, by simp⟩
    rw [eq_top_iff, ← SL2.commutator_eq_top a0 a2, commutator_def, Subgroup.commutator_le]
    intro x _ y _
    obtain ⟨u, hu, z, hz, rfl⟩ := key x
    have : ⁅u * z, y⁆ = u * (y * u⁻¹ * y⁻¹) := by
      rw [commutatorElement_def, mul_assoc u z y, ← Subgroup.mem_center_iff.1 hz y]; group
    rw [this]
    exact mul_mem hu (Subgroup.Normal.conj_mem inferInstance _ (inv_mem hu) _)

noncomputable def emb (F : Subfield k) (P : Matrix (Fin m) (Fin 2) k) (Q : Matrix (Fin 2) (Fin m) k)
    (h : Q * P = 1) : SL(2, F) →* GL (Fin m) k :=
  MonoidHom.toHomUnits
    { toFun := fun A => 1 + P * (A.val.map F.subtype - 1) * Q
      map_one' := by simp
      map_mul' := fun A B => by
        have : ∀ X Y : Matrix (Fin 2) (Fin 2) k, P * X * Q * (P * Y * Q) = P * (X * Y) * Q :=
          fun X Y => by
            rw [Matrix.mul_assoc (P * X), Matrix.mul_assoc P Y, ← Matrix.mul_assoc Q, h,
              Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc P]
        rw [show (A * B).val = A.val * B.val from rfl, Matrix.map_mul, add_mul, mul_add, mul_add, this, one_mul,
          one_mul, mul_one, add_assoc, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add,
          ← Matrix.mul_add]
        congr 3
        noncomm_ring }

theorem emb_val (F : Subfield k) (P : Matrix (Fin m) (Fin 2) k) (Q : Matrix (Fin 2) (Fin m) k)
    (h : Q * P = 1) (A : SL(2, F)) :
    (emb F P Q h A).val = 1 + P * (A.val.map F.subtype - 1) * Q := rfl

theorem emb_det (F : Subfield k) (P : Matrix (Fin m) (Fin 2) k) (Q : Matrix (Fin 2) (Fin m) k)
    (h : Q * P = 1) (A : SL(2, F)) :
    (emb F P Q h A).val.det = 1 := by
  rw [emb_val, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one,
    add_sub_cancel]
  exact (F.subtype.map_det A.val).symm.trans (by simp)

theorem embedding_transvection_val (F : Subfield k) (P : Matrix (Fin m) (Fin 2) k) (Q : Matrix (Fin 2) (Fin m) k)
    (h : Q * P = 1) {i j : Fin 2}
    (ij : i ≠ j) (c : F) : (emb F P Q h (SpecialLinearGroup.transvection ij c)).val =
      1 + (c : k) • vecMulVec (fun a => P a i) (Q j) := by
  rw [emb_val, SpecialLinearGroup.transvection_coe]
  congr 1
  ext a b
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_two, Matrix.single, one_apply] at ij ⊢ <;> ring

theorem tr2 (v φ w ψ : Fin m → k) :
    (vecMulVec v φ * vecMulVec w ψ).trace = (φ ⬝ᵥ w) * (ψ ⬝ᵥ v) := by
  rw [trace_vecMulVec_mul₂, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, mul_comm]

theorem core {T N : Subgroup (GL (Fin m) k)} {F : Subfield k} (hF : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1)
    (hN : ∀ g ∈ N, ∀ y ∈ T, y.val.det = 1 → y * g * y⁻¹ ∈ N) {x y : Mat m k} (hx : IsRankOneSquareZero x)
    (hy : IsRankOneSquareZero y) (t0 : (x * y).trace ≠ 0) (tF : (x * y).trace ∈ F)
    (xT : ∀ a ∈ F, ∀ g : GL (Fin m) k, g.val = 1 + a • x → g ∈ T)
    (yT : ∀ a ∈ F, ∀ g : GL (Fin m) k, g.val = 1 + a • y → g ∈ T) {a b : k} (ha : a ∈ F) (hb : b ∈ F)
    (a0 : a ≠ 0) {g : GL (Fin m) k} (hg : g ∈ N) (e : g.val = (1 + b • y) * (1 + a • x))
    {u : GL (Fin m) k} (hu : u.val = 1 + x ∨ u.val = 1 + y) : u ∈ N := by
  obtain ⟨-, v, φ, h1, rfl⟩ := hx
  obtain ⟨-, w, ψ, h2, rfl⟩ := hy
  rw [tr2] at t0 tF
  have s0 := left_ne_zero_of_mul t0
  have r0 := right_ne_zero_of_mul t0
  let P : Matrix (Fin m) (Fin 2) k := (Matrix.of ![v, (φ ⬝ᵥ w)⁻¹ • w])ᵀ
  let Q : Matrix (Fin 2) (Fin m) k := Matrix.of ![(ψ ⬝ᵥ v)⁻¹ • ψ, φ]
  have h : Q * P = 1 := by
    ext i j
    change ![(ψ ⬝ᵥ v)⁻¹ • ψ, φ] i ⬝ᵥ ![v, (φ ⬝ᵥ w)⁻¹ • w] j = _
    fin_cases i <;> fin_cases j <;> simp [h1, h2, s0, r0]
  have e0 : ∀ c : F, (emb F P Q h (SpecialLinearGroup.transvection zero_ne_one c)).val =
      1 + (c : k) • vecMulVec v φ := fun c => embedding_transvection_val F P Q h _ c
  have e1 : ∀ c : F, (emb F P Q h (SpecialLinearGroup.transvection one_ne_zero c)).val =
      1 + ((c : k) * ((φ ⬝ᵥ w) * (ψ ⬝ᵥ v))⁻¹) • vecMulVec w ψ := fun c => by
    rw [embedding_transvection_val]; congr 1; ext i j; simp [P, Q, vecMulVec_apply]; ring
  have le : ∀ A, emb F P Q h A ∈ T := SL2.transvection_induction _ (fun i j ij c => by
    fin_cases i <;> fin_cases j
    · simp at ij
    · exact xT _ c.2 _ (e0 c)
    · exact yT _ (F.mul_mem c.2 (F.inv_mem tF)) _ (e1 c)
    · simp at ij) fun A B h1 h2 => by rw [map_mul]; exact mul_mem h1 h2
  have : (N.comap (emb F P Q h)).Normal := ⟨fun A hA B => by
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]; exact hN _ hA _ (le B) (emb_det F P Q h B)⟩
  have top := sl2 hF (N.comap (emb F P Q h)) ⟨SpecialLinearGroup.transvection one_ne_zero
    ⟨_, F.mul_mem hb tF⟩ * SpecialLinearGroup.transvection zero_ne_one ⟨a, ha⟩, by
      rw [Subgroup.mem_comap]
      convert hg
      refine Units.ext ?_
      rw [map_mul, Units.val_mul, e0, e1, e, mul_inv_cancel_right₀ t0], fun hc => by
      obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => (M 0 1 : k)) hr
      simp [SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Matrix.single] at this
      exact a0 this.symm⟩
  have all : ∀ A, emb F P Q h A ∈ N := fun A => Subgroup.mem_comap.1 (top ▸ trivial)
  rcases hu with hu | hu
  · convert all (SpecialLinearGroup.transvection zero_ne_one 1)
    exact Units.ext (by rw [e0, hu]; simp)
  · convert all (SpecialLinearGroup.transvection one_ne_zero ⟨_, tF⟩)
    exact Units.ext (by rw [e1, hu, mul_inv_cancel₀ t0, one_smul])

end LarsenPinkRootElements.Simp
end
section

open scoped MatrixGroups commutatorElement
open Matrix LarsenPink LarsenPinkRootElements.Form

namespace LarsenPinkRootElements.Simp
variable {m : ℕ} {k : Type} [Field k] {T N : Subgroup (GL (Fin m) k)} {F : Subfield k}

theorem tvU {y : Mat m k} (h : IsNilpotentRankLeOne y) : ∃ g : GL (Fin m) k, g.val = 1 + y :=
  ⟨⟨1 + y, 1 - y, by rw [add_mul, mul_sub, mul_sub, h.sq]; simp,
    by rw [sub_mul, mul_add, mul_add, h.sq]; simp⟩, rfl⟩

theorem det_one_add_eq_one {y : Mat m k} (h : IsNilpotentRankLeOne y) : (1 + y).det = 1 := by
  obtain ⟨v, φ, h, rfl⟩ := h
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, h, add_zero]

theorem g0 {A : Mat m k} (h : A ∉ Set.range (Matrix.scalar (Fin m))) :
    ∃ y, IsRankOneSquareZero y ∧ (y * A).trace ≠ 0 := by
  by_contra hh
  push Not at hh
  have key : ∀ v φ : Fin m → k, φ ⬝ᵥ v = 0 → φ ⬝ᵥ A *ᵥ v = 0 := fun v φ e => by
    rw [← trace_vecMulVec_mul₂]
    by_cases z : vecMulVec v φ = 0
    · simp [z]
    · exact hh _ ⟨z, v, φ, e, rfl⟩
  have off : ∀ i j, i ≠ j → A i j = 0 := fun i j ij => by
    simpa using key (Pi.single j 1) (Pi.single i 1) (by simp [ij])
  have dg : ∀ i j, A i i = A j j := fun i j => by
    rcases eq_or_ne i j with rfl | ij
    · rfl
    have := key (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 - Pi.single j 1)
      (by simp [ij, ij.symm])
    simpa [mulVec_add, off _ _ ij, off _ _ ij.symm, add_neg_eq_zero] using this
  rcases isEmpty_or_nonempty (Fin m) with e | ⟨⟨i⟩⟩
  · exact h ⟨0, Subsingleton.elim _ _⟩
  refine h ⟨A i i, ?_⟩
  ext a b
  rcases eq_or_ne a b with rfl | ab
  · simp [dg i a]
  · simp [ab, off _ _ ab]

theorem nb [Infinite k] (G : IsGenericSubgroup T) {ω x y : Mat m k} (h : IsRankOneSquareZero ω) (hx : IsRankOneSquareZero x) (hy : IsRankOneSquareZero y) :
    ∃ g ∈ T, (x * cj g ω).trace ≠ 0 ∧ (y * cj g ω).trace ≠ 0 := by
  obtain ⟨h0, v, φ, -, rfl⟩ := h
  obtain ⟨x0, v1, φ1, -, rfl⟩ := hx
  obtain ⟨y0, v2, φ2, -, rfl⟩ := hy
  obtain ⟨g, hg, b1, b2, b3, b4⟩ := exists_generic_four_dotProduct_ne_zero G (ne_zero_of_vecMulVec_ne_zero x0).2 (ne_zero_of_vecMulVec_ne_zero y0).2 (ne_zero_of_vecMulVec_ne_zero h0).2 (ne_zero_of_vecMulVec_ne_zero h0).2
    (ne_zero_of_vecMulVec_ne_zero h0).1 (ne_zero_of_vecMulVec_ne_zero h0).1 (ne_zero_of_vecMulVec_ne_zero x0).1 (ne_zero_of_vecMulVec_ne_zero y0).1
  refine ⟨g, hg, ?_⟩
  simp only [conjMatrix_apply₂, conj_vecMulVec, tr2, ← dotProduct_mulVec]
  exact ⟨mul_ne_zero b1 b3, mul_ne_zero b2 b4⟩

theorem g1 [Infinite k] (G : IsGenericSubgroup T) {ω A : Mat m k} (h : IsRankOneSquareZero ω)
    (hA : A ∉ Set.range (Matrix.scalar (Fin m))) : ∃ g : GL (Fin m) k, (cj g ω * A).trace ≠ 0 := by
  obtain ⟨y, hy, t⟩ := g0 hA
  obtain ⟨g, -, t', -⟩ := nb G h hy hy
  by_contra hh
  push Not at hh
  have all : ∀ a : k, (cur y (cj g ω) a * A).trace = 0 := fun a => by
    obtain ⟨u, hu⟩ := tvU (IsNilpotentRankLeOne.smul hy.2 a)
    have := hh (u * g)
    rw [cur_eq_one_add_mul_one_sub hy.2, ← hu, ← (IsNilpotentRankLeOne.smul hy.2 a).inv hu, ← this]
    simp only [conjMatrix_apply₂, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact mul_ne_zero t' t (trace_eq_zero_of_T3_cur (F := ⊤) y _ A ⟨0, trivial, 1, trivial, c, trivial, zero_ne_one,
    Ne.symm hc.1, Ne.symm hc.2, all _, all _, all _⟩).2

theorem g2 [Infinite k] (G : IsGenericSubgroup T) {ω A B : Mat m k} (h : IsRankOneSquareZero ω)
    (hA : A ∉ Set.range (Matrix.scalar (Fin m))) (hB : B ∉ Set.range (Matrix.scalar (Fin m))) :
    ∃ g ∈ T, (cj g ω * A).trace ≠ 0 ∧ (cj g ω * B).trace ≠ 0 := by
  obtain ⟨a, ha⟩ := g1 G h hA
  obtain ⟨b, hb⟩ := g1 G h hB
  obtain ⟨h0, v, φ, -, rfl⟩ := h
  have hm : 0 < m := by obtain ⟨i, -⟩ := Function.ne_iff.1 (ne_zero_of_vecMulVec_ne_zero h0).1; exact i.pos
  have H : ∀ A : Mat m k, IsHomogeneousMatrixForm m fun y : Mat m k => φ ⬝ᵥ (y.adjugate * A * y) *ᵥ v := fun A =>
    IsHomogeneousMatrixForm.bil (fun i j => (IsHomogeneousMatrixForm.sum Finset.univ fun b => (IsHomogeneousMatrixForm.sum Finset.univ fun a =>
      (IsHomogeneousMatrixForm.adj i a).smul (A a b)).mul (IsHomogeneousMatrixForm.entry b j)).congr (by omega) fun y => by
        simp [Matrix.mul_apply, mul_comm]) φ v
  have e : ∀ (A : Mat m k) (g : GL (Fin m) k), φ ⬝ᵥ (g.val.adjugate * A * g.val) *ᵥ v =
      g.val.det * (cj g (vecMulVec v φ) * A).trace := fun A g => by
    rw [adj_eq, conjMatrix_apply₂, conj_vecMulVec, trace_vecMulVec_mul₂, ← dotProduct_mulVec]
    simp only [smul_mul_assoc, smul_mulVec, dotProduct_smul, smul_eq_mul, mulVec_mulVec, mul_assoc]
  obtain ⟨y, hy⟩ := (H A).mul_ne (H B) ⟨a, by rw [e]; exact mul_ne_zero a.det_ne_zero ha⟩
    ⟨b, by rw [e]; exact mul_ne_zero b.det_ne_zero hb⟩
  by_contra hh
  refine hy (eq_zero_of_homogeneous_vanishing_on_generic G ((H A).mul (H B)) (by nlinarith) (fun g hg => ?_) y)
  by_contra h'
  simp only [e, mul_eq_zero, not_or] at h'
  exact hh ⟨g, hg, h'.1.2, h'.2.2⟩

def W (T : Subgroup (GL (Fin m) k)) (x : Mat m k) : Prop :=
  IsRankOneSquareZero x ∧ ∀ g : GL (Fin m) k, g.val = 1 + x → g ∈ T

theorem W.conj {x : Mat m k} (h : W T x) {g : GL (Fin m) k} (hg : g ∈ T) : W T (cj g x) := by
  refine ⟨h.1.conj g, fun u hu => ?_⟩
  obtain ⟨w, hw⟩ := tvU h.1.2
  have : u = g * w * g⁻¹ := Units.ext (by rw [← conjMatrix_unit, hw, map_add, map_one, hu])
  exact this ▸ mul_mem (mul_mem hg (h.2 w hw)) (inv_mem hg)

theorem W.of {g : GL (Fin m) k} (hg : g ∈ T) (h : IsTransvection g) : W T (g.val - 1) :=
  ⟨h, fun u hu => by rwa [show u = g from Units.ext (by rw [hu, add_sub_cancel])]⟩

theorem main [Infinite k] (G : IsGenericSubgroup T) (hF : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1)
    (sm : ∀ x, W T x → ∀ a ∈ F, ∀ g : GL (Fin m) k, g.val = 1 + a • x → g ∈ T)
    (tr : ∀ x y, W T x → W T y → (x * y).trace ∈ F)
    (hN : ∀ g ∈ N, ∀ y ∈ T, y.val.det = 1 → y * g * y⁻¹ ∈ N) {n : GL (Fin m) k} (nT : n ∈ T)
    (nc : n ∉ Subgroup.center _) (hn : ∀ y ∈ T, y.val.det = 1 → ⁅n, y⁆ ∈ N)
    {g : GL (Fin m) k} (hg : g ∈ T) (tv : IsTransvection g) : g ∈ N := by
  have w := W.of hg tv
  obtain ⟨d, hd, t1, t2⟩ := g2 G w.1 (A := n.val) (B := n⁻¹.val)
    (fun h => nc (GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 h))
    (fun h => nc (inv_mem_iff.1 (GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 h)))
  have wx := w.conj hd
  generalize cj d (g.val - 1) = x at t1 t2 wx
  have wy := wx.conj nT
  have t : (x * cj n x).trace ≠ 0 := by
    rw [conjMatrix_apply₂, ← mul_assoc, ← mul_assoc, IsNilpotentRankLeOne.tri wx.1.2, smul_mul_assoc, trace_smul]
    exact mul_ne_zero t1 t2
  obtain ⟨u, hu⟩ := tvU wx.1.2
  have uN : u ∈ N := core hF hN wx.1 wy.1 t (tr _ _ wx wy) (sm _ wx) (sm _ wy) (F.neg_mem F.one_mem)
    F.one_mem (by simp) (hn u (wx.2 u hu) (hu ▸ det_one_add_eq_one wx.1.2)) (by
      rw [commutatorElement_def, Units.val_mul, ← conjMatrix_unit, IsNilpotentRankLeOne.inv wx.1.2 hu, hu, map_add, map_one]
      simp [sub_eq_add_neg]) (Or.inl hu)
  obtain ⟨d, hd, s1, s2⟩ := nb G w.1 wx.1 w.1
  have wz := w.conj hd
  generalize cj d (g.val - 1) = z at s1 s2 wz
  obtain ⟨v, hv⟩ := tvU wz.1.2
  have vN : v ∈ N := core hF hN wx.1 wz.1 s1 (tr _ _ wx wz) (sm _ wx) (sm _ wz) F.one_mem F.zero_mem
    one_ne_zero uN (by simp [hu]) (Or.inr hv)
  exact core hF hN wz.1 w.1 (by rwa [trace_mul_comm]) (tr _ _ wz w) (sm _ wz) (sm _ w) F.one_mem
    F.zero_mem one_ne_zero vN (by simp [hv]) (Or.inr (by simp))

end LarsenPinkRootElements.Simp
end
section

open scoped MatrixGroups commutatorElement
open Matrix LarsenPink LarsenPinkRootElements.Form

namespace LarsenPinkRootElements
open Simp

theorem normalSL : NormalSL := by
  intro m K _ _ N hm hd hN ⟨n, nN, nc⟩ y hy
  classical
  have G : IsGenericSubgroup (⊤ : Subgroup (GL (Fin m) K)) := fun R _ _ _ h =>
    MvPolynomial.eq_of_eval_eq_on_gl fun g => by
      simpa [ev, MvPolynomial.aeval_eq_eval] using h g trivial
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have tv : ∀ g, IsTransvection g → g ∈ N := fun g h => main (F := ⊤) G
    ⟨⟨c, trivial⟩, fun e => hc.1 (congrArg Subtype.val e), fun e =>
      (mul_self_eq_one_iff.1 (by rw [← sq]; exact congrArg Subtype.val e)).elim hc.2.1 hc.2.2⟩
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun g hg y _ => hN g hg y) trivial nc
    (fun y _ e => by
      rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc y]
      exact mul_mem nN (hN _ (inv_mem nN) y e)) trivial h
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
  have t : ∀ (i j : Fin m) (hij : i ≠ j) (a : K),
      SpecialLinearGroup.transvection hij a ∈ N.comap Matrix.SpecialLinearGroup.toGL := by
    intro i j hij a
    rcases eq_or_ne a 0 with rfl | a0
    · rw [SpecialLinearGroup.transvection_coeff_zero]; exact one_mem _
    have e : (Matrix.SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij a)).val - 1 =
        single i j a := add_sub_cancel_left _ _
    refine tv _ ⟨fun h => a0 ?_, Pi.single i a, Pi.single j 1, by simp [hij, hij.symm], ?_⟩
    · simpa using congrFun (congrFun (e.symm.trans h) i) j
    · rw [e]
      ext x y; simp [vecMulVec_apply, single_apply, Pi.single_apply, eq_comm, ite_and]
      split_ifs <;> rfl
  have := SpecialLinearGroup.diagonal_transvection_induction'
    (· ∈ N.comap Matrix.SpecialLinearGroup.toGL) ⟨y.val, hy⟩
    (fun i j hij c hc => by
      rw [TransvectionGeneration₂.diag_eq]
      exact mul_mem (mul_mem (mul_mem (t ..) (t ..)) (t ..)) (mul_mem (mul_mem (t ..) (t ..)) (t ..)))
    t fun _ _ => mul_mem
  rwa [show y = Matrix.SpecialLinearGroup.toGL ⟨y.val, hy⟩ from Units.ext rfl]

end LarsenPinkRootElements
end
section

open scoped MatrixGroups commutatorElement
open Matrix LarsenPink LarsenPink.D LarsenPinkRootElements.Form

namespace LarsenPinkRootElements.Simp
variable {m l f : ℕ} {k : Type} [Field k] [Fact l.Prime] [CharP k l]
  {F' : GL (Fin m) k →* GL (Fin m) k}

theorem sig (h : Kind (l ^ f) F') : ∃ σ : Mat m k → Mat m k,
    (∀ x (u : GL (Fin m) k), IsNilpotentRankLeOne x → u.val = 1 + x → (u ∈ fix F' ↔ σ x = x)) ∧
    (∀ (a : k) x, σ (a • x) = iterateFrobenius k l f a • σ x) ∧
    ∀ x y, (σ x * σ y).trace = iterateFrobenius k l f (x * y).trace := by
  let φ := iterateFrobenius k l f
  have e : ∀ y : Mat m k, y.map (· ^ l ^ f) = φ.mapMatrix y := fun _ => rfl
  have s : ∀ (a : k) (y : Mat m k), φ.mapMatrix (a • y) = φ a • φ.mapMatrix y := fun a y => by
    ext; simp
  have t : ∀ y : Mat m k, (φ.mapMatrix y).trace = φ y.trace := fun y => by
    simp [Matrix.trace]
  rcases h with h | h
  · refine ⟨φ.mapMatrix, fun x u _ hu => ?_, s, fun x y => by rw [← map_mul, t]⟩
    rw [mem_fix, Units.ext_iff, h, e, hu, map_add, map_one, add_right_inj]
  · refine ⟨fun y => -(φ.mapMatrix y)ᵀ, fun x u r hu => ?_, fun a x => by simp only [s]; simp [φ],
      fun x y => ?_⟩
    · rw [mem_fix, Units.ext_iff, h, e, r.inv hu, hu, map_sub, map_one, transpose_sub, transpose_one,
        sub_eq_add_neg, add_right_inj]
    · rw [neg_mul_neg, ← transpose_mul, trace_transpose, ← map_mul, t, trace_mul_comm]

theorem fin (h : Kind (l ^ f) F') (hq : 23 ≤ l ^ f) : Finite (fix F') := by
  have e : ∀ g ∈ fix F', ∀ i j, (g.val i j ^ l ^ f) ^ l ^ f = g.val i j := fun g hg i j => by
    rcases h with h | h
    · have := congrFun (congrFun (h g) i) j
      rw [mem_fix.1 hg] at this
      have : g.val i j ^ l ^ f = g.val i j := this.symm
      rw [this, this]
    · exact ((uni_iff h g).1 hg).2 i j
  have : Finite {a : k | (Polynomial.X ^ (l ^ f * l ^ f) - Polynomial.X : Polynomial k).IsRoot a} :=
    Polynomial.finite_setOf_isRoot (FiniteField.X_pow_card_sub_X_ne_zero k (by nlinarith))
  refine Finite.of_injective (β := Fin m → Fin m →
    {a : k | (Polynomial.X ^ (l ^ f * l ^ f) - Polynomial.X : Polynomial k).IsRoot a})
    (fun g i j => ⟨g.1.val i j, by simp [pow_mul, e g.1 g.2]⟩) fun a b h => ?_
  ext i j
  exact congrArg Subtype.val (congrFun (congrFun h i) j)

theorem main' [IsAlgClosed k] (h : Kind (l ^ f) F') (hq : 23 ≤ l ^ f) (G : IsGenericSubgroup (fix F'))
    {N : Subgroup (GL (Fin m) k)} (hN : ∀ g ∈ N, ∀ y ∈ SpecialFixedSubgroup F', y * g * y⁻¹ ∈ N) {n : GL (Fin m) k}
    (nT : n ∈ SpecialFixedSubgroup F') (nc : n ∉ Subgroup.center _) (hn : ∀ y ∈ SpecialFixedSubgroup F', ⁅n, y⁆ ∈ N) :
    Subgroup.closure {g | g ∈ fix F' ∧ IsTransvection g} ≤ N := by
  obtain ⟨σ, s1, s2, s3⟩ := sig h
  have w : ∀ x, W (fix F') x → σ x = x := fun x hx => by
    obtain ⟨u, hu⟩ := tvU hx.1.2
    exact (s1 x u hx.1.2 hu).1 (hx.2 u hu)
  obtain ⟨ζ, hζ⟩ := prim (k := k) (not_dvd_pred (l := l) (f := f) (by rintro rfl; simp at hq))
  refine (Subgroup.closure_le _).2 fun g hg => main
    (F := (iterateFrobenius k l f).eqLocusField (RingHom.id k)) G
    ⟨⟨ζ, ?_⟩, fun e => hζ.ne_zero (by omega) (congrArg Subtype.val e), fun e =>
      hζ.pow_ne_one_of_pos_of_lt two_ne_zero (by omega) (congrArg Subtype.val e)⟩
    (fun x hx a ha u hu => (s1 _ u (IsNilpotentRankLeOne.smul hx.1.2 a) hu).2 (by rw [s2, w x hx]; exact congrArg (· • x) ha))
    (fun x y hx hy => ?_) (fun g hg y a b => hN g hg y ⟨a, Units.ext b⟩) nT.1 nc
    (fun y a b => hn y ⟨a, Units.ext b⟩) hg.1 hg.2
  · change _ = ζ
    rw [iterateFrobenius_def, show l ^ f = l ^ f - 1 + 1 by omega, pow_succ, hζ.pow_eq_one, one_mul]
  · have := s3 x y
    rw [w x hx, w y hy] at this
    exact this.symm

omit [Fact l.Prime] [CharP k l] in
theorem notMem_center_of_isTransvection {g : GL (Fin m) k} (h : IsTransvection g) : g ∉ Subgroup.center _ := fun hc => by
  obtain ⟨a, ha⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hc
  have e : g.val - 1 = (a - 1) • (1 : Mat m k) := by
    rw [← ha, scalar_apply, ← smul_one_eq_diagonal, sub_smul, one_smul]
  have := IsNilpotentRankLeOne.sq h.2
  rw [e, smul_mul_assoc, one_mul, smul_eq_zero, ← e] at this
  exact h.1 (this.elim (fun z => by rw [e, z, zero_smul]) id)

end LarsenPinkRootElements.Simp

namespace LarsenPinkRootElements
open Simp

theorem simp (hT : GeneratedByTransvections) : Simp := by
  intro m l f k _ _ _ F' hm hl hq h G ⟨u, uF, tv⟩
  have : Fact l.Prime := ⟨hl⟩
  have gen := hT m l f k F' hm hl hq h
  have inS : ∀ g ∈ fix F', IsTransvection g → g ∈ SpecialFixedSubgroup F' := fun g hg tv => ⟨hg, Units.ext (by
    have := det_one_add_eq_one tv.2
    rwa [add_sub_cancel] at this)⟩
  have ce : ∀ g : SpecialFixedSubgroup F', g ∈ Subgroup.center (SpecialFixedSubgroup F') →
      (g : GL (Fin m) k) ∈ Subgroup.center _ := fun g hg => by
    refine GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 (scalar_of_commute_conjugates G tv fun d hd => ?_)
    have w := (W.of uF tv).conj hd
    obtain ⟨v, hv⟩ := tvU w.1.2
    have := congrArg (fun z : SpecialFixedSubgroup F' => z.val.val) (Subgroup.mem_center_iff.1 hg
      ⟨v, inS v (w.2 v hv) (by rw [IsTransvection, hv, add_sub_cancel_left]; exact w.1)⟩)
    change v.val * _ = _ * v.val at this
    rw [hv, add_mul, mul_add, one_mul, mul_one, add_right_inj] at this
    exact this.symm
  have := fin h hq
  refine ⟨Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : SpecialFixedSubgroup F' ≤ fix F')),
    le_antisymm (Subgroup.commutator_le_self _) (gen.trans (main' h hq G (fun g hg y hy => ?_)
      (inS u uF tv) (notMem_center_of_isTransvection tv) fun y hy => Subgroup.commutator_mem_commutator (inS u uF tv) hy)),
    ?_, ce⟩
  · have : y * g * y⁻¹ = ⁅y, g⁆ * g := by rw [commutatorElement_def]; group
    rw [this]
    exact mul_mem (Subgroup.commutator_mem_commutator hy (Subgroup.commutator_le_self _ hg)) hg
  have : Nontrivial (SpecialFixedSubgroup F' ⧸ Subgroup.center (SpecialFixedSubgroup F')) :=
    ⟨⟨QuotientGroup.mk ⟨u, inS u uF tv⟩, 1, fun e =>
      notMem_center_of_isTransvection tv (ce _ ((QuotientGroup.eq_one_iff _).1 e))⟩⟩
  refine ⟨fun H hH => ?_⟩
  refine or_iff_not_imp_left.2 fun ne => ?_
  obtain ⟨⟨x, hx⟩, x1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 ne
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
  let M := H.comap (QuotientGroup.mk' (Subgroup.center (SpecialFixedSubgroup F')))
  have nM : M.Normal := hH.comap _
  have cM : ∀ g ∈ M.map (SpecialFixedSubgroup F').subtype, ∀ y ∈ SpecialFixedSubgroup F', y * g * y⁻¹ ∈ M.map (SpecialFixedSubgroup F').subtype := by
    rintro _ ⟨g, hg, rfl⟩ y hy
    exact ⟨_, nM.conj_mem g hg ⟨y, hy⟩, rfl⟩
  have hn : n.val ∈ M.map (SpecialFixedSubgroup F').subtype := ⟨n, hx, rfl⟩
  have := gen.trans (main' h hq G cM n.2 (fun hc => x1 (Subtype.ext ((QuotientGroup.eq_one_iff _).2
    (Subgroup.mem_center_iff.2 fun a => Subtype.ext (Subgroup.mem_center_iff.1 hc a))))) fun y hy => by
      rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc y]
      exact mul_mem hn (cM _ (inv_mem hn) y hy))
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨z', hz, e⟩ := this z.2
  rwa [← show z' = z from Subtype.ext e]

end LarsenPinkRootElements
end
