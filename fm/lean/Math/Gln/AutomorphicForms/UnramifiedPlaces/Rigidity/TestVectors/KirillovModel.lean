import Mathlib

open Matrix Topology Filter MeasureTheory
open scoped Classical

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.WhittakerRestrictionsSpan

theorem stone {X : Type} [TopologicalSpace X] (V : Submodule ℂ (X → ℂ)) (hV : ∀ F ∈ V, IsLocallyConstant F) {W : X → ℂ} (hW : IsLocallyConstant W)
    {C : Set X} (hC : IsCompact C)
    (h : ∀ c ∈ C, ∃ F ∈ V, ∀ x ∈ C, (∀ a : X → ℂ, IsLocallyConstant a → (∀ F ∈ V, a * F ∈ V) → a x = a c) → F x = W x) :
    ∃ F ∈ V, ∀ x ∈ C, F x = W x := by
  have key : ∃ a : X → ℂ, (∀ F ∈ V, a * F ∈ V) ∧ (∀ x ∈ C, a x = 1) ∧ ∃ F ∈ V, ∀ x ∈ C, F x = a x * W x := by
    refine hC.induction_on (p := fun s => ∃ a : X → ℂ, (∀ F ∈ V, a * F ∈ V) ∧ (∀ x ∈ s, a x = 1) ∧ ∃ F ∈ V, ∀ x ∈ C, F x = a x * W x)
      ⟨0, by simp, by simp, 0, V.zero_mem, by simp⟩ ?_ ?_ ?_
    · rintro s t hs ⟨a, h1, h2, h3⟩
      exact ⟨a, h1, fun x hx => h2 x (hs hx), h3⟩
    · rintro s t ⟨a, h1, h2, F, hF, h3⟩ ⟨a', h1', h2', F', hF', h3'⟩
      refine ⟨a + a' - a * a', fun G hG => ?_, ?_, F + F' - a * F', V.sub_mem (V.add_mem hF hF') (h1 _ hF'), fun x hx => ?_⟩
      · rw [sub_mul, add_mul, mul_assoc]
        exact V.sub_mem (V.add_mem (h1 _ hG) (h1' _ hG)) (h1 _ (h1' _ hG))
      · rintro x (hx | hx)
        · simp [h2 x hx]
        · simp [h2' x hx]
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, h3 x hx, h3' x hx]; ring
    · intro c hc
      obtain ⟨F, hF, e⟩ := h c hc
      have hZ : IsCompact (C ∩ {x | F x - W x ≠ 0}) :=
        hC.inter_right (((hV F hF).sub hW).isClopen_fiber 0).compl.isClosed
      have : ∃ a : X → ℂ, IsLocallyConstant a ∧ (∀ F ∈ V, a * F ∈ V) ∧ a c = 1 ∧ ∀ x ∈ C ∩ {x | F x - W x ≠ 0}, a x = 0 := by
        refine hZ.induction_on (p := fun s => ∃ a : X → ℂ, IsLocallyConstant a ∧ (∀ F ∈ V, a * F ∈ V) ∧ a c = 1 ∧ ∀ x ∈ s, a x = 0)
          ⟨1, .const 1, by simp, rfl, by simp⟩ ?_ ?_ ?_
        · rintro s t hs ⟨a, h0, h1, h2, h3⟩
          exact ⟨a, h0, h1, h2, fun x hx => h3 x (hs hx)⟩
        · rintro s t ⟨a, h0, h1, h2, h3⟩ ⟨a', h0', h1', h2', h3'⟩
          refine ⟨a * a', h0.mul h0', fun G hG => by rw [mul_assoc]; exact h1 _ (h1' _ hG), by simp [h2, h2'], ?_⟩
          rintro x (hx | hx)
          · simp [h3 x hx]
          · simp [h3' x hx]
        · rintro x ⟨hx, ne⟩
          have : ¬∀ a : X → ℂ, IsLocallyConstant a → (∀ F ∈ V, a * F ∈ V) → a x = a c := fun k => ne (by rw [e x hx k, sub_self])
          push Not at this
          obtain ⟨a, h0, h1, h2⟩ := this
          have d : a c - a x ≠ 0 := sub_ne_zero.2 h2.symm
          refine ⟨{z | a z = a x}, mem_nhdsWithin_of_mem_nhds ((h0.isOpen_fiber _).mem_nhds rfl),
            fun z => (a c - a x)⁻¹ * (a z - a x), h0.comp fun t => (a c - a x)⁻¹ * (t - a x), fun G hG => ?_, inv_mul_cancel₀ d, fun z hz => ?_⟩
          · have := V.smul_mem (a c - a x)⁻¹ (V.sub_mem (h1 _ hG) (V.smul_mem (a x) hG))
            convert this using 1
            funext z; simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
          · simp only [show a z = a x from hz, sub_self, mul_zero]
      obtain ⟨a, h0, h1, h2, h3⟩ := this
      refine ⟨{z | a z = 1}, mem_nhdsWithin_of_mem_nhds ((h0.isOpen_fiber _).mem_nhds h2), a, h1, fun _ hz => hz, a * F, h1 _ hF, fun x hx => ?_⟩
      by_cases z : F x - W x = 0
      · rw [Pi.mul_apply, sub_eq_zero.1 z]
      · simp [h3 x ⟨hx, z⟩]
  obtain ⟨a, -, h2, F, hF, h3⟩ := key
  exact ⟨F, hF, fun x hx => by rw [h3 x hx, h2 x hx, one_mul]⟩

section
variable {K : Type} [Field K] {n r : ℕ}

def IsUpperUnitriangular₁₀ (y : GL (Fin n) K) : Prop := ∀ a b : Fin n, b ≤ a → y.val a b = if a = b then 1 else 0
def sp (y : GL (Fin n) K) : K := ∑ a : Fin n, ∑ b : Fin n, if 0 ≤ a.val ∧ a.val + 1 = b.val then y.val a b else 0
def IsWhittakerFunction (ψ : K → ℂ) (W : GL (Fin n) K → ℂ) : Prop := ∀ y g, IsUpperUnitriangular₁₀ y → W (y * g) = ψ (sp y) * W g

theorem IsUpperUnitriangular₁₀.low {y : GL (Fin n) K} (h : IsUpperUnitriangular₁₀ y) {a b : Fin n} (l : b < a) : y.val a b = 0 := by rw [h a b l.le, ite_eq_right l.ne']
theorem IsUpperUnitriangular₁₀.diag_eq_one₂ {y : GL (Fin n) K} (h : IsUpperUnitriangular₁₀ y) (a : Fin n) : y.val a a = 1 := by rw [h a a le_rfl, ite_eq_left rfl]
theorem unipotent_one₆ : IsUpperUnitriangular₁₀ (1 : GL (Fin n) K) := fun a b _ => by simp [one_apply]
theorem superdiagonalSum_one₉ : sp (1 : GL (Fin n) K) = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rw [Units.val_one, one_apply_ne]; rintro rfl; omega
  · rfl
theorem tri_mul {y : GL (Fin n) K} (h : IsUpperUnitriangular₁₀ y) {z : Matrix (Fin n) (Fin n) K} (hz : ∀ a b, b < a → z a b = 0) {a b : Fin n} (l : b ≤ a) : (y.val * z) a b = z a b := by
  rw [mul_apply, Finset.sum_eq_single a (fun c _ e => ?_) (by simp), h.diag_eq_one₂, one_mul]
  rcases lt_or_gt_of_ne e with k | k
  · rw [h.low k, zero_mul]
  · rw [hz c b (l.trans_lt k), mul_zero]
theorem IsUpperUnitriangular₁₀.mul {y z : GL (Fin n) K} (h : IsUpperUnitriangular₁₀ y) (hz : IsUpperUnitriangular₁₀ z) : IsUpperUnitriangular₁₀ (y * z) := fun a b l => by
  rw [Units.val_mul, tri_mul h (fun _ _ => hz.low) l, hz a b l]
theorem IsUpperUnitriangular₁₀.inv {y : GL (Fin n) K} (h : IsUpperUnitriangular₁₀ y) : IsUpperUnitriangular₁₀ y⁻¹ := fun a b l => by
  have t : (y⁻¹).val.BlockTriangular id := by
    have := y.invertible
    rw [Matrix.coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular fun _ _ k => h.low k
  rw [← tri_mul h (fun _ _ k => t k) l, Units.mul_inv, one_apply]
theorem superdiagonalSum_mul₂ {y z : GL (Fin n) K} (h : IsUpperUnitriangular₁₀ y) (hz : IsUpperUnitriangular₁₀ z) : sp (y * z) = sp y + sp z := by
  simp only [sp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with e
  · have ab : a ≠ b := by rintro rfl; omega
    rw [Units.val_mul, mul_apply, Finset.sum_eq_add_of_mem a b (by simp) (by simp) ab fun c _ k => ?_, h.diag_eq_one₂, hz.diag_eq_one₂, one_mul, mul_one, add_comm]
    rcases lt_or_gt_of_ne k.1 with l | l
    · rw [h.low l, zero_mul]
    · rw [hz.low (a := c) (b := b) (by have := k.2; simp only [Fin.lt_def, Ne, Fin.ext_iff] at *; omega), mul_zero]
  · simp

theorem ex_type (ψ : K → ℂ) (add : ∀ x y, ψ (x + y) = ψ x * ψ y) (J : Subgroup (GL (Fin n) K)) (χ : GL (Fin n) K → ℂ)
    (mul : ∀ x ∈ J, ∀ y ∈ J, χ (x * y) = χ x * χ y) (uni : ∀ y ∈ J, IsUpperUnitriangular₁₀ y → χ y = ψ (sp y)) :
    ∃ W : GL (Fin n) K → ℂ, IsWhittakerFunction ψ W ∧ (∀ x ∈ J, ∀ g, W (g * x) = W g * χ x) ∧ (∀ x ∈ J, W x = χ x) ∧ ∀ g, W g ≠ 0 → ∃ y, IsUpperUnitriangular₁₀ y ∧ y⁻¹ * g ∈ J := by
  let W (g : GL (Fin n) K) : ℂ := if h : ∃ y, IsUpperUnitriangular₁₀ y ∧ y⁻¹ * g ∈ J then ψ (sp h.choose) * χ (h.choose⁻¹ * g) else 0
  have val (y x) (hy : IsUpperUnitriangular₁₀ y) (hx : x ∈ J) : W (y * x) = ψ (sp y) * χ x := by
    have h : ∃ z, IsUpperUnitriangular₁₀ z ∧ z⁻¹ * (y * x) ∈ J := ⟨y, hy, by simpa using hx⟩
    simp only [W, dite_eq_left h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    generalize h.choose = z at h1 h2
    have h3 : z⁻¹ * y ∈ J := by simpa [mul_assoc] using J.mul_mem h2 (J.inv_mem hx)
    rw [← mul_assoc, mul _ h3 _ hx, uni _ h3 (h1.inv.mul hy), ← mul_assoc, ← add, ← superdiagonalSum_mul₂ h1 (h1.inv.mul hy), mul_inv_cancel_left]
  have zero (g) (h : ¬∃ y, IsUpperUnitriangular₁₀ y ∧ y⁻¹ * g ∈ J) : W g = 0 := dite_eq_right h
  refine ⟨W, fun y g hy => ?_, fun x hx g => ?_, fun x hx => ?_, fun g h => by_contra fun k => h (zero g k)⟩
  · by_cases h : ∃ y, IsUpperUnitriangular₁₀ y ∧ y⁻¹ * g ∈ J
    · obtain ⟨z, h1, h2⟩ := h
      rw [← mul_inv_cancel_left z g, ← mul_assoc y, val _ _ (hy.mul h1) h2, val _ _ h1 h2, superdiagonalSum_mul₂ hy h1, add, mul_assoc]
    · rw [zero g h, zero, mul_zero]
      rintro ⟨z, h1, h2⟩
      exact h ⟨y⁻¹ * z, hy.inv.mul h1, by simpa [mul_assoc] using h2⟩
  · by_cases h : ∃ y, IsUpperUnitriangular₁₀ y ∧ y⁻¹ * g ∈ J
    · obtain ⟨z, h1, h2⟩ := h
      rw [← mul_inv_cancel_left z g, mul_assoc z, val _ _ h1 (J.mul_mem h2 hx), val _ _ h1 h2, mul _ h2 _ hx, mul_assoc]
    · rw [zero g h, zero, zero_mul]
      rintro ⟨z, h1, h2⟩
      exact h ⟨z, h1, by simpa [mul_assoc] using J.mul_mem h2 (J.inv_mem hx)⟩
  · have := val 1 x unipotent_one₆ hx
    rw [one_mul, ← uni 1 J.one_mem unipotent_one₆, ← mul 1 J.one_mem x hx, one_mul] at this
    exact this

structure Up (u : GL (Fin r) K →* GL (Fin (r + 1)) K) : Prop where
  cc : ∀ h (a b : Fin r), (u h).val a.castSucc b.castSucc = h.val a b
  cl : ∀ h (a : Fin r), (u h).val a.castSucc (Fin.last r) = 0
  lc : ∀ h (b : Fin r), (u h).val (Fin.last r) b.castSucc = 0
  ll : ∀ h, (u h).val (Fin.last r) (Fin.last r) = 1

def cm (z : Fin r → K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K := 1 + vecMulVec (Fin.snoc z 0) (Pi.single (Fin.last r) 1)
theorem cm_c (z : Fin r → K) (a) (b : Fin r) : cm z a b.castSucc = if a = b.castSucc then 1 else 0 := by
  simp [cm, vecMulVec_apply, one_apply, (Fin.castSucc_lt_last b).ne]
theorem cm_cl (z : Fin r → K) (a : Fin r) : cm z a.castSucc (Fin.last r) = z a := by
  simp [cm, vecMulVec_apply, one_apply, (Fin.castSucc_lt_last a).ne]
theorem columnMatrix_last_last (z : Fin r → K) : cm z (Fin.last r) (Fin.last r) = 1 := by
  simp [cm, vecMulVec_apply]
theorem last_eq_castSucc_eq_false (b : Fin r) : (Fin.last r = b.castSucc) = False := eq_false (Fin.castSucc_lt_last b).ne'
theorem castSucc_eq_last_eq_false (b : Fin r) : (b.castSucc = Fin.last r) = False := eq_false (Fin.castSucc_lt_last b).ne
theorem cm_mul (z z' : Fin r → K) (h : z + z' = 0) : cm z * cm z' = 1 := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [mul_apply, Fin.sum_univ_castSucc, cm_c, cm_cl, columnMatrix_last_last, last_eq_castSucc_eq_false, one_apply, eq_neg_of_add_eq_zero_right h]
def cg (z : Fin r → K) : GL (Fin (r + 1)) K := ⟨cm z, cm (-z), cm_mul _ _ (by simp), cm_mul _ _ (by simp)⟩
theorem cg_val (z : Fin r → K) : (cg z).val = cm z := rfl
theorem Un_cg_holds (z : Fin r → K) : IsUpperUnitriangular₁₀ (cg z) := fun a b l => by
  induction b using Fin.lastCases with
  | last => rw [Fin.last_le_iff.1 l, cg_val, columnMatrix_last_last, ite_eq_left rfl]
  | cast b => exact cm_c z a b
theorem sp_eq_sum_superdiagonal (y : GL (Fin (r + 1)) K) : sp y = ∑ a : Fin r, y.val a.castSucc a.succ := by
  rw [sp, Fin.sum_univ_castSucc, Finset.sum_eq_zero (s := Finset.univ) (f := fun b : Fin (r + 1) => if 0 ≤ (Fin.last r).val ∧ (Fin.last r).val + 1 = b.val then y.val (Fin.last r) b else 0)
    fun b _ => ite_eq_right (by have := b.2; simp only [Fin.val_last]; omega), add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a.succ (fun b _ e => ite_eq_right fun k => e (Fin.ext (by simpa using k.2.symm))) (by simp), ite_eq_left (by simp)]
theorem sp_cg_eq_last (z : Fin (r + 1) → K) : sp (cg z) = z (Fin.last r) := by
  rw [sp_eq_sum_superdiagonal, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun a _ => ?_, zero_add, Fin.succ_last, cg_val, cm_cl]
  rw [Fin.succ_castSucc, cg_val, cm_c, ite_eq_right (by simp [Fin.ext_iff])]

variable {u : GL (Fin r) K →* GL (Fin (r + 1)) K}
theorem Up.un (U : Up u) {y} (h : IsUpperUnitriangular₁₀ y) : IsUpperUnitriangular₁₀ (u y) := fun a b l => by
  induction a using Fin.lastCases <;> induction b using Fin.lastCases
  · simp [U.ll]
  · simp [U.lc, last_eq_castSucc_eq_false]
  · simp [U.cl]
  · rw [U.cc, h _ _ (by simpa using l)]; simp
theorem Up.sp (U : Up u) (y) : sp (u y) = sp y := by
  rw [sp_eq_sum_superdiagonal]
  cases r with
  | zero => simp [WhittakerRestrictionsSpan.sp]
  | succ r =>
    rw [sp_eq_sum_superdiagonal, Fin.sum_univ_castSucc, Fin.succ_last, U.cl, add_zero]
    exact Finset.sum_congr rfl fun a _ => by rw [Fin.succ_castSucc, U.cc]
theorem Up.conj (U : Up u) (h) (z : Fin r → K) : u h * cg z = cg (h.val *ᵥ z) * u h := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [mul_apply, Fin.sum_univ_castSucc, cg_val, cm_c, cm_cl, columnMatrix_last_last, last_eq_castSucc_eq_false, U.cc, U.cl, U.lc, U.ll, mulVec, dotProduct]

def IsMirabolic₃ (p : GL (Fin (r + 1)) K) : Prop := p.val (Fin.last r) = Pi.single (Fin.last r) 1
theorem isMirabolic_mul_inv_of_last_row_eq {g c : GL (Fin (r + 1)) K} (h : g.val (Fin.last r) = c.val (Fin.last r)) : IsMirabolic₃ (g * c⁻¹) := by
  funext b
  have := congrFun (congrFun c.mul_inv (Fin.last r)) b
  rw [Units.val_mul, mul_apply, h, ← mul_apply, this, one_apply, Pi.single_apply]
  simp only [eq_comm]
theorem IsMirabolic₃.inv {p : GL (Fin (r + 1)) K} (h : IsMirabolic₃ p) : IsMirabolic₃ p⁻¹ := by
  have := isMirabolic_mul_inv_of_last_row_eq (g := 1) (c := p) (by rw [h]; funext b; simp [one_apply, Pi.single_apply, eq_comm])
  rwa [one_mul] at this
theorem blk_mul {p q : GL (Fin (r + 1)) K} (h : IsMirabolic₃ q) (e : p * q = 1) : p.val.submatrix Fin.castSucc Fin.castSucc * q.val.submatrix Fin.castSucc Fin.castSucc = 1 := by
  ext a b
  have : (p * q).val a.castSucc b.castSucc = (1 : GL (Fin (r + 1)) K).val a.castSucc b.castSucc := by rw [e]
  rw [Units.val_mul, mul_apply, Fin.sum_univ_castSucc, h] at this
  simpa [mul_apply, one_apply, Pi.single_apply, castSucc_eq_last_eq_false] using this
def blk (p : {p : GL (Fin (r + 1)) K // IsMirabolic₃ p}) : GL (Fin r) K :=
  ⟨p.1.val.submatrix Fin.castSucc Fin.castSucc, (p.1⁻¹).val.submatrix Fin.castSucc Fin.castSucc, blk_mul p.2.inv (by simp), blk_mul p.2 (by simp)⟩
theorem Up.dec (U : Up u) (p : {p : GL (Fin (r + 1)) K // IsMirabolic₃ p}) : p.1 = cg (fun a => p.1.val a.castSucc (Fin.last r)) * u (blk p) := by
  have h : p.1.val (Fin.last r) = _ := p.2
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [mul_apply, Fin.sum_univ_castSucc, cg_val, cm_c, cm_cl, columnMatrix_last_last, last_eq_castSucc_eq_false, U.cc, U.cl, U.lc, U.ll, h, blk]

variable [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
omit [IsTopologicalRing K] [T2Space K] in
theorem Up.cont (U : Up u) : Continuous u := by
  have c : Continuous fun h => (u h).val := by
    refine continuous_matrix fun a b => ?_
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp only [U.cc, U.cl, U.lc, U.ll]
    exacts [continuous_const, continuous_const, continuous_const, Units.continuous_val.matrix_elem _ _]
  refine Units.continuous_iff.2 ⟨c, ?_⟩
  simp only [← map_inv]
  exact c.comp (Units.continuous_iff.2 ⟨Units.continuous_coe_inv, by simpa using Units.continuous_val⟩)
omit [IsTopologicalRing K] [T2Space K] in
theorem cont_blk : Continuous (blk : _ → GL (Fin r) K) :=
  Units.continuous_iff.2 ⟨(Units.continuous_val.comp continuous_subtype_val).matrix_submatrix _ _,
    (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_submatrix _ _⟩
omit [IsTopologicalRing K] in
theorem isClosed_mirabolic : IsClosed {p : GL (Fin (r + 1)) K | IsMirabolic₃ p} :=
  isClosed_eq (continuous_pi fun b => Units.continuous_val.matrix_elem _ b) continuous_const

def kirillovSpan (u : GL (Fin r) K →* GL (Fin (r + 1)) K) (W : GL (Fin (r + 1)) K → ℂ) : Submodule ℂ (GL (Fin r) K → ℂ) :=
  Submodule.span ℂ (Set.range fun g h => W (u h * g))

omit [T2Space K] in
theorem whittaker_locallyConstant_of_mem_kirillov {ψ : K → ℂ} (U : Up u) {W} (h : IsWhittakerFunction ψ W) (l : IsLocallyConstant W) : ∀ F ∈ kirillovSpan u W, IsWhittakerFunction ψ F ∧ IsLocallyConstant F := fun F hF => by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨g, rfl⟩ := hF
    exact ⟨fun y x hy => by simp only [map_mul, mul_assoc]; rw [h _ _ (U.un hy), U.sp], l.comp_continuous (U.cont.mul continuous_const)⟩
  | zero => exact ⟨fun _ _ _ => by simp, .const 0⟩
  | add F F' _ _ a b => exact ⟨fun y x hy => by simp only [Pi.add_apply, a.1 y x hy, b.1 y x hy, mul_add], a.2.add b.2⟩
  | smul c F _ a => exact ⟨fun y x hy => by simp only [Pi.smul_apply, a.1 y x hy, smul_eq_mul]; ring, a.2.comp (c * ·)⟩

theorem dense {ψ : K → ℂ} (lc : IsLocallyConstant ψ) (sep : ∀ x y : K, (∀ t, ψ (x * t) = ψ (y * t)) → x = y)
    (u : ∀ r, GL (Fin r) K →* GL (Fin (r + 1)) K) (U : ∀ r, Up (u r)) : ∀ (r : ℕ) (W : GL (Fin (r + 1)) K → ℂ), IsWhittakerFunction ψ W → IsLocallyConstant W → W ≠ 0 →
    ∀ W' : GL (Fin r) K → ℂ, IsWhittakerFunction ψ W' → IsLocallyConstant W' → ∀ C, IsCompact C → ∃ F ∈ kirillovSpan (u r) W, ∀ x ∈ C, F x = W' x := by
  intro r
  induction r with
  | zero =>
    intro W _ _ h0 W' _ _ C _
    obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
    refine ⟨(W' 1 / W g) • fun h => W (u 0 h * g), Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩), fun x _ => ?_⟩
    rw [Subsingleton.elim x 1, Pi.smul_apply, map_one, one_mul, smul_eq_mul, div_mul_cancel₀ _ hg]
  | succ r ih =>
    intro W hW lW h0 W' hW' lW' C hC
    obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
    have kw := whittaker_locallyConstant_of_mem_kirillov (U (r + 1)) hW lW
    refine stone _ (fun F hF => (kw F hF).2) lW' hC fun c _ => ?_
    have k0 := kw _ (Submodule.subset_span ⟨g, rfl⟩)
    have k1 := whittaker_locallyConstant_of_mem_kirillov (U r) hW' lW' _ (Submodule.subset_span ⟨c, rfl⟩)
    obtain ⟨F₀, hF₀, e⟩ := ih _ k0.1 k0.2 (Function.ne_iff.2 ⟨1, by simpa using hg⟩) _ k1.1 k1.2 _
      ((isClosed_mirabolic.isClosedEmbedding_subtypeVal.isCompact_preimage (hC.image (continuous_mul_const c⁻¹))).image cont_blk)
    have le : kirillovSpan (u r) (fun h => W (u (r + 1) h * g)) ≤ (kirillovSpan (u (r + 1)) W).map (LinearMap.funLeft ℂ ℂ fun h => u r h * c) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, rfl⟩
      refine ⟨_, Submodule.subset_span ⟨u (r + 1) (c⁻¹ * y) * g, rfl⟩, funext fun h => ?_⟩
      simp [LinearMap.funLeft_apply, mul_assoc]
    obtain ⟨F, hF, rfl⟩ := le hF₀
    refine ⟨F, hF, fun x hx k => ?_⟩
    have row : x.val (Fin.last r) = c.val (Fin.last r) := funext fun b => sep _ _ fun t => by
      refine k (fun h => ψ (h.val (Fin.last r) b * t)) (lc.comp_continuous ((Units.continuous_val.matrix_elem _ _).mul continuous_const)) fun G hG => ?_
      induction hG using Submodule.span_induction with
      | mem G hG =>
        obtain ⟨y, rfl⟩ := hG
        refine Submodule.subset_span ⟨cg (Pi.single b t) * y, funext fun h => ?_⟩
        simp only [Pi.mul_apply]
        rw [← mul_assoc, (U _).conj, mul_assoc, hW _ _ (Un_cg_holds _), sp_cg_eq_last, mulVec, dotProduct_single]
      | zero => simp
      | add G G' _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
      | smul s G _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a
    have d := (U r).dec ⟨_, isMirabolic_mul_inv_of_last_row_eq row⟩
    have e1 := e (blk ⟨_, isMirabolic_mul_inv_of_last_row_eq row⟩) ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [mul_inv_eq_iff_eq_mul.1 d, mul_assoc, (kw F hF).1 _ _ (Un_cg_holds _), hW' _ _ (Un_cg_holds _)]
    exact congrArg _ e1

theorem dual {ψ : K → ℂ} (lc : IsLocallyConstant ψ) (sep : ∀ x y : K, (∀ t, ψ (x * t) = ψ (y * t)) → x = y)
    (u : ∀ r, GL (Fin r) K →* GL (Fin (r + 1)) K) (U : ∀ r, Up (u r)) {W : GL (Fin (r + 1)) K → ℂ} (hW : IsWhittakerFunction ψ W) (lW : IsLocallyConstant W) (h0 : W ≠ 0)
    {W' : GL (Fin r) K → ℂ} (hW' : IsWhittakerFunction ψ W') (lW' : IsLocallyConstant W') {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {κ : X → ℂ} (hκ : Continuous κ) (cκ : HasCompactSupport κ) {j : X → GL (Fin r) K} (hj : Continuous j)
    (h : ∫ x, κ x * W' (j x) ∂μ ≠ 0) : ∃ g, ∫ x, κ x * W (u r (j x) * g) ∂μ ≠ 0 := by
  by_contra k
  push Not at k
  obtain ⟨F, hF, e⟩ := dense lc sep u U r W hW lW h0 W' hW' lW' _ (cκ.isCompact.image hj)
  have int (F) (hF : F ∈ kirillovSpan (u r) W) : Integrable (fun x => κ x * F (j x)) μ :=
    (hκ.mul ((whittaker_locallyConstant_of_mem_kirillov (U r) hW lW F hF).2.continuous.comp hj)).integrable_of_hasCompactSupport cκ.mul_right
  have z : ∫ x, κ x * F (j x) ∂μ = 0 := by
    clear e
    induction hF using Submodule.span_induction with
    | mem G hG => obtain ⟨y, rfl⟩ := hG; exact k y
    | zero => simp
    | add G G' a b ha hb => simp only [Pi.add_apply, mul_add]; rw [integral_add (int _ a) (int _ b), ha, hb, add_zero]
    | smul s G _ a => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ s]; rw [integral_const_mul, a, mul_zero]
  refine h (z ▸ integral_congr_ae (.of_forall fun x => ?_))
  by_cases c : κ x = 0
  · simp [c]
  · simp only [e _ ⟨x, subset_tsupport _ c, rfl⟩]
end

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.WhittakerRestrictionsSpan
