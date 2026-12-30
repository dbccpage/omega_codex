import Mathlib
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.C.PluckerMaximum
variable {K : Type} [Field K] {N k : ℕ}

theorem det_mul_eq_sum_prod_mul_det_submatrix {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] (X : Matrix m n K) (B : Matrix n m K) :
    (X * B).det = ∑ s : m → n, (∏ j, B (s j) j) * (X.submatrix id s).det := by
  classical
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
    submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

def pl (A : Matrix (Fin N) (Fin k) K) (s : Fin k → Fin N) : K := (A.submatrix s id).det

def cols (A : Matrix (Fin N) (Fin k) K) : Fin k → Fin N → K := fun j a => A a j

theorem exists_plucker_ne_zero (A : Matrix (Fin N) (Fin k) K) (h : LinearIndependent K (cols A)) :
    ∃ s, pl A s ≠ 0 := by
  classical
  have hker : LinearMap.ker (Matrix.toLin' A) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have e : ∑ j, v j • cols A j = 0 := by
      ext a
      have := congrFun hv a
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cols, mul_comm] using this
    exact funext fun j => (Fintype.linearIndependent_iff.mp h) v e j
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  have hLA : LinearMap.toMatrix' g * A = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hg, Matrix.toLin'_one]
  have h1 : (Aᵀ * (LinearMap.toMatrix' g)ᵀ).det = 1 := by
    rw [← transpose_mul, det_transpose, hLA, det_one]
  by_contra hne
  push Not at hne
  rw [det_mul_eq_sum_prod_mul_det_submatrix] at h1
  refine one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun s _ => ?_))
  have : (Aᵀ.submatrix id s).det = pl A s := by
    rw [pl, ← det_transpose]; rfl
  rw [this, hne s, mul_zero]

theorem mul_inv_apply (A : Matrix (Fin N) (Fin k) K) (s : Fin k → Fin N) (hs : pl A s ≠ 0)
    (a : Fin N) (j : Fin k) :
    (A * (A.submatrix s id)⁻¹) a j = (pl A s)⁻¹ * pl A (Function.update s j a) := by
  classical
  set P := A.submatrix s id
  have e1 : (A * P⁻¹) a j = (P.det)⁻¹ * ∑ i, A a i * P.adjugate i j := by
    rw [mul_apply, Matrix.inv_def, Ring.inverse_eq_inv', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]; ring
  have e2 : ∑ i, A a i * P.adjugate i j = (P.updateRow j (A a)).det := by
    have h := congrFun (cramer_eq_adjugate_mulVec Pᵀ (A a)) j
    rw [cramer_apply, ← adjugate_transpose, updateCol_transpose, det_transpose] at h
    rw [h, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transpose_apply, mul_comm]
  have e3 : P.updateRow j (A a) = A.submatrix (Function.update s j a) id := by
    ext i l
    by_cases h : i = j
    · subst h; simp [P, updateRow_apply]
    · simp [P, updateRow_apply, h]
  rw [e1, e2, e3]; rfl

theorem cols_mem (A A' : Matrix (Fin N) (Fin k) K) (c : K) (hc : c ≠ 0) (h : pl A = c • pl A')
    (s : Fin k → Fin N) (hs : pl A' s ≠ 0) (j : Fin k) :
    cols A j ∈ Submodule.span K (Set.range (cols A')) := by
  classical
  have hsA : pl A s ≠ 0 := by rw [h]; exact mul_ne_zero hc hs
  set P := A.submatrix s id
  set P' := A'.submatrix s id
  have hq : A * P⁻¹ = A' * P'⁻¹ := by
    ext a i
    rw [mul_inv_apply A s hsA, mul_inv_apply A' s hs, h]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  have hP : IsUnit P.det := isUnit_iff_ne_zero.mpr hsA
  have hA : A = A' * (P'⁻¹ * P) := by
    rw [← Matrix.mul_assoc, ← hq, Matrix.mul_assoc, nonsing_inv_mul _ hP, Matrix.mul_one]
  have e : cols A j = ∑ i, (P'⁻¹ * P) i j • cols A' i := by
    ext a
    conv_lhs => rw [cols, hA]
    simp [mul_apply, cols, Finset.sum_apply, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem span_eq (A A' : Matrix (Fin N) (Fin k) K) (c : K) (hc : c ≠ 0) (h : pl A = c • pl A')
    (h' : ∃ s, pl A' s ≠ 0) :
    Submodule.span K (Set.range (cols A)) = Submodule.span K (Set.range (cols A')) := by
  obtain ⟨s, hs⟩ := h'
  have h2 : pl A' = c⁻¹ • pl A := by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hsA : pl A s ≠ 0 := by rw [h]; exact mul_ne_zero hc hs
  apply le_antisymm
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (cols_mem A A' c hc h s hs))
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (cols_mem A' A c⁻¹ (inv_ne_zero hc) h2 s hsA))
end PluckerMaximum
end C
end TwistedTraceFormula
end
end
section
open Matrix Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.C.PluckerMaximum
variable {𝕜 : Type} [RCLike 𝕜] {N k : ℕ}

def auxiliaryConstruction₅ (A : Matrix (Fin N) (Fin k) 𝕜) : ℝ :=
  (∑ s : Fin k → Fin N, ‖(A.submatrix s id).det‖ ^ 2) / k.factorial

theorem gram_eq (A : Matrix (Fin N) (Fin k) 𝕜) : (Aᴴ * A).det = ((auxiliaryConstruction₅ A : ℝ) : 𝕜) := by
  have h1 : (Aᴴ * A).det = ∑ t : Fin k → Fin N, (∏ j, A (t j) j) * star (A.submatrix t id).det := by
    rw [det_mul_eq_sum_prod_mul_det_submatrix]; refine sum_congr rfl fun t _ => ?_
    rw [← det_conjTranspose, conjTranspose_submatrix]
  have h2 : ∀ σ : Equiv.Perm (Fin k), (Aᴴ * A).det = ∑ t : Fin k → Fin N,
      star (A.submatrix t id).det * (((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ j, A (t (σ j)) j) := by
    intro σ
    let e : (Fin k → Fin N) ≃ (Fin k → Fin N) := ⟨fun t => t ∘ σ, fun t => t ∘ σ.symm,
      fun t => by simp [Function.comp_assoc], fun t => by simp [Function.comp_assoc]⟩
    rw [h1, ← Equiv.sum_comp e]
    refine sum_congr rfl fun t _ => ?_
    show (∏ j, A (t (σ j)) j) * star (A.submatrix (t ∘ σ) id).det = _
    rw [show A.submatrix (t ∘ σ) id = (A.submatrix t id).submatrix σ id from rfl, det_permute]
    simp only [star_mul', star_intCast]
    ring
  have h3 : (k.factorial : 𝕜) * (Aᴴ * A).det =
      ∑ t : Fin k → Fin N, star (A.submatrix t id).det * (A.submatrix t id).det := by
    calc (k.factorial : 𝕜) * (Aᴴ * A).det = ∑ σ : Equiv.Perm (Fin k), (Aᴴ * A).det := by
          simp [Finset.sum_const, Fintype.card_perm]
      _ = ∑ σ : Equiv.Perm (Fin k), ∑ t : Fin k → Fin N,
          star (A.submatrix t id).det * (((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ j, A (t (σ j)) j) :=
          sum_congr rfl fun σ _ => h2 σ
      _ = _ := by
          rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
          rw [← mul_sum, det_apply' (A.submatrix t id)]; rfl
  have hk : (k.factorial : 𝕜) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [auxiliaryConstruction₅]; push_cast
  rw [eq_div_iff hk, mul_comm, h3]
  refine sum_congr rfl fun t _ => ?_
  rw [RCLike.star_def, RCLike.conj_mul]

theorem norm_minor_sq_div_factorial_le_gramDet (A : Matrix (Fin N) (Fin k) 𝕜) (s : Fin k → Fin N) :
    ‖(A.submatrix s id).det‖ ^ 2 / k.factorial ≤ auxiliaryConstruction₅ A := by
  unfold auxiliaryConstruction₅
  gcongr
  exact single_le_sum (f := fun s : Fin k → Fin N => ‖(A.submatrix s id).det‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ s)
end PluckerMaximum
end C
end TwistedTraceFormula
end
end
section
open Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
structure DegF (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  deg : Submodule K V → ℝ
  bot : deg ⊥ = 0
  submod : ∀ W W', deg W + deg W' ≤ deg (W ⊓ W') + deg (W ⊔ W')
  fin : ∀ (k : ℕ) (c : ℝ), {W : Submodule K V | finrank K W = k ∧ c ≤ deg W}.Finite
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (D : DegF K V)
def DegF.dm (k : ℕ) : ℝ := sSup (D.deg '' {W | finrank K W = k})
def DegF.p (k : ℕ) : ℝ := sSup {y : ℝ | ∃ a b : ℕ, a ≤ k ∧ k ≤ b ∧ b ≤ finrank K V ∧
  y = if a = b then D.dm k else (((b : ℝ) - k) * D.dm a + ((k : ℝ) - a) * D.dm b) / ((b : ℝ) - a)}
def DegF.gap (k : ℕ) : ℝ := 2 * D.p k - D.p (k - 1) - D.p (k + 1)
def PolygonConcaveMajorant : Prop := ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (D : DegF K V),
  D.p 0 = 0 ∧ D.p (finrank K V) = D.deg ⊤ ∧ (∀ k ≤ finrank K V, ∃ W : Submodule K V, finrank K W = k ∧ D.deg W = D.dm k) ∧
  (∀ k ≤ finrank K V, D.dm k ≤ D.p k) ∧ ∀ k, 1 ≤ k → k < finrank K V → 0 ≤ D.gap k
def PolygonBreakUniqueness : Prop := ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (D : DegF K V),
  (∀ k j, j ≤ k → k + j ≤ finrank K V → 1 ≤ k → k < finrank K V →
    D.p (k - j) + D.p (k + j) ≤ 2 * D.p k - j * D.gap k) ∧
  (∀ k, 1 ≤ k → k < finrank K V → 0 < D.gap k → D.dm k = D.p k) ∧
  (∀ k (W W' : Submodule K V), 1 ≤ k → k < finrank K V → finrank K W = k → finrank K W' = k →
    D.p k - D.gap k < D.deg W → D.p k - D.gap k < D.deg W' → W = W') ∧
  ∀ k l (W W' : Submodule K V), 1 ≤ k → k < l → l < finrank K V → 0 < D.gap k → 0 < D.gap l →
    finrank K W = k → finrank K W' = l → D.deg W = D.p k → D.deg W' = D.p l → W ≤ W'
def Dual (D D' : DegF K V) (perp : Submodule K V → Submodule K V) : Prop :=
  (∀ W, perp (perp W) = W) ∧ (∀ W W', W ≤ W' → perp W' ≤ perp W) ∧
  (∀ W, finrank K (perp W) + finrank K W = finrank K V) ∧ ∀ W, D'.deg (perp W) = D.deg W - D.deg ⊤
def Near (D D' : DegF K V) (c : ℝ) (δ : V ≃ₗ[K] V) : Prop :=
  ∀ W : Submodule K V, D.deg W - c * finrank K W ≤ D'.deg (W.map δ.toLinearMap) ∧ D'.deg W - c * finrank K W ≤ D.deg (W.map δ.symm.toLinearMap)
def PolygonDualityStability : Prop := ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (D D' : DegF K V),
  (∀ perp : Submodule K V → Submodule K V, Dual D D' perp → (∀ k ≤ finrank K V, D'.p k = D.p (finrank K V - k) - D.deg ⊤) ∧
    ∀ k (W : Submodule K V), 1 ≤ k → k < finrank K V → 0 < D.gap (finrank K V - k) → finrank K W = finrank K V - k →
      D.deg W = D.p (finrank K V - k) → D'.deg (perp W) = D'.p k) ∧
  ∀ (c : ℝ) (δ : V ≃ₗ[K] V), 0 ≤ c → Near D D' c δ → (∀ k ≤ finrank K V, |D'.p k - D.p k| ≤ c * k) ∧
    (∀ k, 1 ≤ k → k < finrank K V → D.gap k - 4 * c * k ≤ D'.gap k) ∧
    ∀ k (W W' : Submodule K V), 1 ≤ k → k < finrank K V → 6 * c * k < D.gap k → finrank K W = k → finrank K W' = k →
      D.deg W = D.p k → D'.deg W' = D'.p k → W.map δ.toLinearMap = W'
end C
end TwistedTraceFormula
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.MaximalDegreePolygon

def ch (f : ℕ → ℝ) (k a b : ℕ) : ℝ :=
  if a = b then f k else (((b : ℝ) - k) * f a + ((k : ℝ) - a) * f b) / ((b : ℝ) - a)

def hs (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : Set ℝ := {y : ℝ | ∃ a b : ℕ, a ≤ k ∧ k ≤ b ∧ b ≤ n ∧ y = ch f k a b}

def hull (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ := sSup (hs n f k)

theorem hs_finite (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : (hs n f k).Finite := by
  apply (((Set.finite_Iic n).prod (Set.finite_Iic n)).image (fun q : ℕ × ℕ => ch f k q.1 q.2)).subset
  rintro y ⟨a, b, ha, hb, hbn, rfl⟩
  exact ⟨(a, b), ⟨Set.mem_Iic.2 (by omega), Set.mem_Iic.2 hbn⟩, rfl⟩

theorem le_hull {n : ℕ} {f : ℕ → ℝ} {k a b : ℕ} (ha : a ≤ k) (hb : k ≤ b) (hbn : b ≤ n) :
    ch f k a b ≤ hull n f k :=
  le_csSup (hs_finite n f k).bddAbove ⟨a, b, ha, hb, hbn, rfl⟩

theorem chord_self₂ (f : ℕ → ℝ) (k : ℕ) : ch f k k k = f k := by simp [ch]

theorem self_le_hull {n : ℕ} (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) : f k ≤ hull n f k := by
  have := le_hull (f := f) (le_refl k) (le_refl k) hk
  rwa [chord_self₂] at this

theorem hull_le {n : ℕ} {f : ℕ → ℝ} {k : ℕ} {y : ℝ} (hk : k ≤ n)
    (h : ∀ a b, a ≤ k → k ≤ b → b ≤ n → ch f k a b ≤ y) : hull n f k ≤ y :=
  csSup_le ⟨_, k, k, le_refl k, le_refl k, hk, rfl⟩ (by rintro z ⟨a, b, ha, hb, hbn, rfl⟩; exact h a b ha hb hbn)

theorem exists_chord {n : ℕ} (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    ∃ a b, a ≤ k ∧ k ≤ b ∧ b ≤ n ∧ hull n f k = ch f k a b := by
  have := Set.Nonempty.csSup_mem (s := hs n f k) ⟨_, k, k, le_refl k, le_refl k, hk, rfl⟩ (hs_finite n f k)
  exact this

theorem ch_le_affine_of_le {f : ℕ → ℝ} {k a b : ℕ} {α β : ℝ} (ha : a ≤ k) (hb : k ≤ b)
    (hfa : f a ≤ α + β * a) (hfb : f b ≤ α + β * b) (hfk : f k ≤ α + β * k) : ch f k a b ≤ α + β * k := by
  unfold ch
  split_ifs with hab
  · exact hfk
  · have hlt : (a : ℝ) < b := by exact_mod_cast (lt_of_le_of_ne (ha.trans hb) hab)
    have h1 : (0 : ℝ) ≤ (b : ℝ) - k := by have : (k : ℝ) ≤ b := by exact_mod_cast hb
                                          linarith
    have h2 : (0 : ℝ) ≤ (k : ℝ) - a := by have : (a : ℝ) ≤ k := by exact_mod_cast ha
                                          linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hfa h1, mul_le_mul_of_nonneg_left hfb h2]

theorem hull_le_affine {n : ℕ} {f : ℕ → ℝ} {α β : ℝ} (h : ∀ i ≤ n, f i ≤ α + β * i) {k : ℕ} (hk : k ≤ n) :
    hull n f k ≤ α + β * k :=
  hull_le hk fun a b ha hb hbn => ch_le_affine_of_le ha hb (h a (by omega)) (h b hbn) (h k hk)

end TwistedTraceFormula.C.MaximalDegreePolygon
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.MaximalDegreePolygon

theorem support {n : ℕ} (f : ℕ → ℝ) {k : ℕ} (h0 : 0 < k) (hk : k < n) :
    ∃ α β : ℝ, (∀ i ≤ n, f i ≤ α + β * i) ∧ hull n f k = α + β * k := by
  set v := hull n f k with hv
  obtain ⟨b0, hb0, hmax⟩ := Finset.exists_max_image (Finset.Ioc k n)
    (fun b : ℕ => (f b - v) / ((b : ℝ) - k)) ⟨n, by simp; omega⟩
  simp only [Finset.mem_Ioc] at hb0
  set s := (f b0 - v) / ((b0 : ℝ) - k) with hsdef
  have hpos : (0 : ℝ) < (b0 : ℝ) - k := by linarith [(by exact_mod_cast hb0.1 : (k : ℝ) < b0)]
  have hs : s * ((b0 : ℝ) - k) = f b0 - v := by rw [hsdef]; field_simp
  refine ⟨v - s * k, s, fun i hi => ?_, by ring⟩
  rcases lt_trichotomy i k with hik | rfl | hik
  · have hc := le_hull (n := n) (f := f) (k := k) (a := i) (b := b0) hik.le hb0.1.le hb0.2
    rw [← hv] at hc
    unfold ch at hc
    rw [if_neg (by omega)] at hc
    have hib : (i : ℝ) < b0 := by exact_mod_cast (show i < b0 by omega)
    rw [div_le_iff₀ (by linarith)] at hc
    have key : ((b0 : ℝ) - k) * f i ≤ ((b0 : ℝ) - k) * (v - s * k + s * i) := by
      have e : ((b0 : ℝ) - k) * (v - s * k + s * i) = ((b0 : ℝ) - k) * v + (s * ((b0 : ℝ) - k)) * ((i : ℝ) - k) := by ring
      rw [e, hs]; nlinarith
    exact le_of_mul_le_mul_left key hpos
  · have := self_le_hull (n := n) f hi; rw [← hv] at this; linarith
  · have hm := hmax i (by simp; omega)
    have hp : (0 : ℝ) < (i : ℝ) - k := by linarith [(by exact_mod_cast hik : (k : ℝ) < i)]
    rw [div_le_iff₀ hp] at hm
    nlinarith

theorem hull_concave {n : ℕ} (f : ℕ → ℝ) {k : ℕ} (h0 : 0 < k) (hk : k < n) :
    hull n f (k - 1) + hull n f (k + 1) ≤ 2 * hull n f k := by
  obtain ⟨α, β, h, he⟩ := support f h0 hk
  have h1 := hull_le_affine h (show k - 1 ≤ n by omega)
  have h2 := hull_le_affine h (show k + 1 ≤ n by omega)
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at h1 h2
  rw [he]; linarith

theorem chord_left (f : ℕ → ℝ) (k b : ℕ) : ch f k k b = f k := by
  unfold ch; split_ifs with h
  · rfl
  · have : (b : ℝ) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Ne.symm h))
    field_simp; ring

theorem ch_right_self (f : ℕ → ℝ) (k a : ℕ) : ch f k a k = f k := by
  unfold ch; split_ifs with h
  · rfl
  · have : (k : ℝ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Ne.symm h))
    field_simp; ring

theorem hull_eq_of_gap {n : ℕ} (f : ℕ → ℝ) {k : ℕ} (h0 : 0 < k) (hk : k < n)
    (hg : hull n f (k - 1) + hull n f (k + 1) < 2 * hull n f k) : hull n f k = f k := by
  obtain ⟨a, b, ha, hb, hbn, he⟩ := exists_chord f hk.le
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [he, chord_left]
  rcases eq_or_lt_of_le hb with rfl | hb'
  · rw [he, ch_right_self]
  exfalso
  have c1 := le_hull (n := n) (f := f) (k := k - 1) (show a ≤ k - 1 by omega) (show k - 1 ≤ b by omega) hbn
  have c2 := le_hull (n := n) (f := f) (k := k + 1) (show a ≤ k + 1 by omega) (show k + 1 ≤ b by omega) hbn
  have e : ch f (k - 1) a b + ch f (k + 1) a b = 2 * ch f k a b := by
    unfold ch
    simp only [if_neg (show a ≠ b by omega)]
    have : (b : ℝ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (show b ≠ a by omega))
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
    field_simp; ring
  rw [he] at hg; linarith

end TwistedTraceFormula.C.MaximalDegreePolygon
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.MaximalDegreePolygon

section
variable {n : ℕ} {g : ℕ → ℝ} (hc : ∀ k, 0 < k → k < n → g (k - 1) + g (k + 1) ≤ 2 * g k)
include hc

theorem concave_diff_antitone {i j : ℕ} (hij : i ≤ j) (hj : j + 1 ≤ n) : g (j + 1) - g j ≤ g (i + 1) - g i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j hij ih =>
    have := hc (j + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at this
    have := ih (by omega)
    linarith

theorem up {k t : ℕ} (h : k + t ≤ n) : g (k + t) - g k ≤ t * (g (k + 1) - g k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := ih (by omega)
    have h2 := concave_diff_antitone hc (show k ≤ k + t by omega) (show k + t + 1 ≤ n by omega)
    rw [← add_assoc]; push_cast; linarith

theorem down {m t : ℕ} (hm : m + 1 ≤ n) (ht : t ≤ m + 1) : t * (g (m + 1) - g m) ≤ g (m + 1) - g (m + 1 - t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := ih (by omega)
    have h2 := concave_diff_antitone hc (show m - t ≤ m by omega) hm
    have e : m - t + 1 = m + 1 - t := by omega
    have e2 : m + 1 - (t + 1) = m - t := by omega
    rw [e] at h2; rw [e2]; push_cast; linarith

theorem slope {k j : ℕ} (h1 : 1 ≤ k) (hkn : k < n) (hj : j ≤ k) (hkj : k + j ≤ n) :
    g (k - j) + g (k + j) ≤ 2 * g k - j * (2 * g k - g (k - 1) - g (k + 1)) := by
  have a := up hc hkj
  have b := down hc (m := k - 1) (t := j) (by omega) (by omega)
  rw [show k - 1 + 1 = k by omega] at b
  nlinarith

theorem nest {k l t : ℕ} (h1 : 1 ≤ k) (hkl : k < l) (hln : l < n) (ht : t ≤ k) (hlt : l + t ≤ n) :
    g (k - t) + g (l + t) ≤ g k + g l - t * (2 * g k - g (k - 1) - g (k + 1)) := by
  have a := up hc hlt
  have b := down hc (m := k - 1) (t := t) (by omega) (by omega)
  rw [show k - 1 + 1 = k by omega] at b
  have c := concave_diff_antitone hc (show k ≤ l by omega) (show l + 1 ≤ n by omega)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith [mul_le_mul_of_nonneg_left c ht0]
end

theorem hull_concave' (n : ℕ) (f : ℕ → ℝ) : ∀ k, 0 < k → k < n → hull n f (k - 1) + hull n f (k + 1) ≤ 2 * hull n f k :=
  fun _ h0 hk => hull_concave f h0 hk

theorem hull_rev {n : ℕ} {f g : ℕ → ℝ} {T : ℝ} (h : ∀ i ≤ n, g i = f (n - i) - T) {k : ℕ} (hk : k ≤ n) :
    hull n g k ≤ hull n f (n - k) - T := by
  refine hull_le hk fun a b ha hb hbn => ?_
  have hc := le_hull (n := n) (f := f) (k := n - k) (a := n - b) (b := n - a) (by omega) (by omega) (by omega)
  have e : ch g k a b = ch f (n - k) (n - b) (n - a) - T := by
    unfold ch
    by_cases hab : a = b
    · subst hab; simp only [if_true]; rw [h k hk]
    · rw [if_neg hab, if_neg (by omega), h a (by omega), h b hbn]
      have : (b : ℝ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Ne.symm hab))
      have : ((n - a : ℕ) : ℝ) - ((n - b : ℕ) : ℝ) ≠ 0 := by
        push_cast [Nat.cast_sub (show a ≤ n by omega), Nat.cast_sub hbn]; intro h'; apply this; linarith
      push_cast [Nat.cast_sub (show a ≤ n by omega), Nat.cast_sub hbn, Nat.cast_sub hk] at this ⊢
      field_simp; ring
  linarith

theorem hull_shift {n : ℕ} {f g : ℕ → ℝ} {c : ℝ} (h : ∀ i ≤ n, f i - c * i ≤ g i) {k : ℕ} (hk : k ≤ n) :
    hull n f k - c * k ≤ hull n g k := by
  suffices hull n f k ≤ hull n g k + c * k by linarith
  refine hull_le hk fun a b ha hb hbn => ?_
  have hc := le_hull (n := n) (f := g) ha hb hbn
  suffices ch f k a b ≤ ch g k a b + c * k by linarith
  unfold ch
  by_cases hab : a = b
  · simp only [if_pos hab]; linarith [h k hk]
  · rw [if_neg hab, if_neg hab]
    have hlt : (a : ℝ) < b := by exact_mod_cast (lt_of_le_of_ne (ha.trans hb) hab)
    have h1 : (0 : ℝ) ≤ (b : ℝ) - k := by linarith [(by exact_mod_cast hb : (k : ℝ) ≤ b)]
    have h2 : (0 : ℝ) ≤ (k : ℝ) - a := by linarith [(by exact_mod_cast ha : (a : ℝ) ≤ k)]
    have key : (((b : ℝ) - k) * g a + ((k : ℝ) - a) * g b) / ((b : ℝ) - a) + c * k =
        (((b : ℝ) - k) * (g a + c * a) + ((k : ℝ) - a) * (g b + c * b)) / ((b : ℝ) - a) := by
      have hne : (b : ℝ) - a ≠ 0 := ne_of_gt (by linarith)
      field_simp; ring
    rw [key]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have := h a (by omega); have := h b hbn
    nlinarith [mul_le_mul_of_nonneg_left (h a (by omega)) h1, mul_le_mul_of_nonneg_left (h b hbn) h2]

end TwistedTraceFormula.C.MaximalDegreePolygon
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.IntervalPolygonConcatenation
open TwistedTraceFormula.C.MaximalDegreePolygon

def IsConcaveUpTo (n : ℕ) (g : ℕ → ℝ) : Prop := ∀ k, 0 < k → k < n → g (k - 1) + g (k + 1) ≤ 2 * g k

theorem below {n : ℕ} {g : ℕ → ℝ} (hc : IsConcaveUpTo n g) {k i : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) (hi : i ≤ k) :
    ((k : ℝ) - i) * (g k - g (k - 1)) ≤ g k - g i := by
  have b := down hc (m := k - 1) (t := k - i) (by omega) (by omega)
  rw [show k - 1 + 1 = k by omega, show k - (k - i) = i by omega] at b
  rwa [Nat.cast_sub hi] at b

theorem support {n : ℕ} {g : ℕ → ℝ} (hc : IsConcaveUpTo n g) {k : ℕ} (hk : k ≤ n) :
    ∃ β : ℝ, ∀ i ≤ n, g i ≤ g k + β * ((i : ℝ) - k) := by
  rcases Nat.lt_or_ge k n with hkn | hkn
  · refine ⟨g (k + 1) - g k, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i k with hik | hki
    · have b := below hc (k := k) (i := i) (by omega) hk hik.le
      have d := concave_diff_antitone hc (show k - 1 ≤ k by omega) (show k + 1 ≤ n by omega)
      rw [show k - 1 + 1 = k by omega] at d
      have hp : (0 : ℝ) ≤ (k : ℝ) - i := by
        have : (i : ℝ) ≤ k := by exact_mod_cast hik.le
        linarith
      nlinarith [mul_le_mul_of_nonneg_left d hp]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hki
      have u := up hc hi
      push_cast
      nlinarith
  · obtain rfl : k = n := by omega
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact ⟨0, fun i hi => by obtain rfl : i = 0 := by omega
                               simp⟩
    · refine ⟨g k - g (k - 1), fun i hi => ?_⟩
      have b := below hc (k := k) (i := i) h0 hk hi
      nlinarith

theorem hull_le_cc {n : ℕ} {f g : ℕ → ℝ} (hc : IsConcaveUpTo n g) (h : ∀ i ≤ n, f i ≤ g i) {k : ℕ} (hk : k ≤ n) :
    hull n f k ≤ g k := by
  obtain ⟨β, hβ⟩ := support hc hk
  have := hull_le_affine (α := g k - β * k) (β := β) (f := f)
    (fun i hi => by linarith [h i hi, hβ i hi]) hk
  linarith

theorem IsConcaveUpTo.mono {n r : ℕ} {g : ℕ → ℝ} (hc : IsConcaveUpTo n g) (hr : r ≤ n) : IsConcaveUpTo r g :=
  fun k h0 hk => hc k h0 (by omega)

theorem IsConcaveUpTo.shift {n r : ℕ} {g : ℕ → ℝ} (hc : IsConcaveUpTo n g) (c : ℝ) {m : ℕ} (hr : r + m ≤ n) :
    IsConcaveUpTo m (fun j => g (r + j) - c) := by
  intro k h0 hk
  have := hc (r + k) (by omega) (by omega)
  simp only [show r + k - 1 = r + (k - 1) by omega, show r + k + 1 = r + (k + 1) by omega] at this
  linarith

theorem incr {n : ℕ} {g : ℕ → ℝ} (hc : IsConcaveUpTo n g) {i j b : ℕ} (hij : i ≤ j) (hb : j + b ≤ n) :
    g (j + b) - g j ≤ g (i + b) - g i := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 := ih (by omega)
    have h2 := concave_diff_antitone hc (show i + b ≤ j + b by omega) (show j + b + 1 ≤ n by omega)
    rw [← add_assoc, ← add_assoc]
    linarith

def cat (r : ℕ) (g h : ℕ → ℝ) (c : ℝ) (i : ℕ) : ℝ := if i ≤ r then g i else c + h (i - r)

theorem cat_left {r : ℕ} {g h : ℕ → ℝ} {c : ℝ} {i : ℕ} (hi : i ≤ r) : cat r g h c i = g i := by
  simp [cat, hi]

theorem cat_right {r : ℕ} {g h : ℕ → ℝ} {c : ℝ} (e : g r = c + h 0) {i : ℕ} (hi : r ≤ i) :
    cat r g h c i = c + h (i - r) := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · simp [cat, e]
  · simp [cat, show ¬ i ≤ r by omega]

theorem cc_cat {r m : ℕ} {g h : ℕ → ℝ} {c : ℝ} (hg : IsConcaveUpTo r g) (hh : IsConcaveUpTo m h) (e : g r = c + h 0)
    (hs : h 1 - h 0 ≤ g r - g (r - 1)) : IsConcaveUpTo (r + m) (cat r g h c) := by
  intro k h0 hk
  rcases lt_trichotomy k r with hlt | rfl | hgt
  · rw [cat_left (by omega), cat_left (by omega), cat_left (by omega)]
    exact hg k h0 hlt
  · rw [cat_left (by omega), cat_left (le_refl _), cat_right e (by omega)]
    rw [show k + 1 - k = 1 by omega]
    linarith
  · rw [cat_right e (by omega), cat_right e (by omega), cat_right e (by omega)]
    have := hh (k - r) (by omega) (by omega)
    rw [show k - r - 1 = k - 1 - r by omega, show k - r + 1 = k + 1 - r by omega] at this
    linarith

theorem cat_major {r m : ℕ} {g h : ℕ → ℝ} {c : ℝ} (hc : IsConcaveUpTo (r + m) (cat r g h c)) (e : g r = c + h 0)
    {a b : ℕ} (ha : a ≤ r) (hb : b ≤ m) : g a + h b - h 0 ≤ cat r g h c (a + b) := by
  have := incr hc ha (show r + b ≤ r + m by omega)
  rw [cat_right e (by omega), cat_left (le_refl _), cat_left ha, show r + b - r = b by omega] at this
  linarith

end TwistedTraceFormula.C.IntervalPolygonConcatenation
end
end
section
open Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.MaximalDegreePolygon
open TwistedTraceFormula.C
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (D : DegF K V)

theorem exists_rank {k : ℕ} (hk : k ≤ finrank K V) : ∃ W : Submodule K V, finrank K W = k := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hk
  exact ⟨Submodule.span K (Set.range f), by rw [finrank_span_eq_card hf]; simp⟩

theorem exists_max {k : ℕ} (hk : k ≤ finrank K V) :
    ∃ W : Submodule K V, finrank K W = k ∧ ∀ W' : Submodule K V, finrank K W' = k → D.deg W' ≤ D.deg W := by
  obtain ⟨W0, h0⟩ := exists_rank hk
  obtain ⟨W, hW, hmax⟩ := Set.exists_max_image _ D.deg (D.fin k (D.deg W0)) ⟨W0, h0, le_refl _⟩
  refine ⟨W, hW.1, fun W' hW' => ?_⟩
  by_cases h : D.deg W0 ≤ D.deg W'
  · exact hmax W' ⟨hW', h⟩
  · linarith [hW.2]

theorem exists_deg_eq_maxDegree {k : ℕ} (hk : k ≤ finrank K V) :
    ∃ W : Submodule K V, finrank K W = k ∧ D.deg W = D.dm k ∧ ∀ W' : Submodule K V, finrank K W' = k → D.deg W' ≤ D.dm k := by
  obtain ⟨W, hW, hmax⟩ := exists_max D hk
  have hg : IsGreatest (D.deg '' {W | finrank K W = k}) (D.deg W) :=
    ⟨⟨W, hW, rfl⟩, by rintro _ ⟨W', hW', rfl⟩; exact hmax W' hW'⟩
  have e : D.dm k = D.deg W := hg.csSup_eq
  exact ⟨W, hW, e.symm, fun W' hW' => e ▸ hmax W' hW'⟩

theorem deg_le_maxDegree (W : Submodule K V) : D.deg W ≤ D.dm (finrank K W) := by
  obtain ⟨_, _, _, h⟩ := exists_deg_eq_maxDegree D (Submodule.finrank_le W)
  exact h W rfl

theorem p_eq (k : ℕ) : D.p k = hull (finrank K V) D.dm k := rfl

theorem deg_le_p (W : Submodule K V) : D.deg W ≤ D.p (finrank K W) :=
  (deg_le_maxDegree D W).trans (by rw [p_eq]; exact self_le_hull _ (Submodule.finrank_le W))

theorem polygon_concave : ∀ k, 0 < k → k < finrank K V → D.p (k - 1) + D.p (k + 1) ≤ 2 * D.p k :=
  fun k h0 hk => by simp only [p_eq]; exact hull_concave _ h0 hk

theorem gap_nonneg {k : ℕ} (h1 : 1 ≤ k) (hk : k < finrank K V) : 0 ≤ D.gap k := by
  have := polygon_concave D k (by omega) hk; unfold DegF.gap; linarith

theorem polygon_add_le_sub_gap {k j : ℕ} (h1 : 1 ≤ k) (hkn : k < finrank K V) (hj : j ≤ k) (hkj : k + j ≤ finrank K V) :
    D.p (k - j) + D.p (k + j) ≤ 2 * D.p k - j * D.gap k :=
  slope (polygon_concave D) h1 hkn hj hkj

theorem uniq {k : ℕ} (h1 : 1 ≤ k) (hkn : k < finrank K V) {W W0 : Submodule K V}
    (hW : finrank K W = k) (hW0 : finrank K W0 = k) (h0 : D.deg W0 = D.p k) (hlt : D.p k - D.gap k < D.deg W) :
    W = W0 := by
  by_contra hne
  have hd := Submodule.finrank_sup_add_finrank_inf_eq W W0
  have hi : finrank K ↥(W ⊓ W0) ≤ k := hW ▸ Submodule.finrank_mono inf_le_left
  have hik : finrank K ↥(W ⊓ W0) ≠ k := by
    intro h
    have a : W ⊓ W0 = W := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h, hW])
    have b : W ⊓ W0 = W0 := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h, hW0])
    exact hne (a.symm.trans b)
  set t := k - finrank K ↥(W ⊓ W0) with ht
  have hsn := Submodule.finrank_le (W ⊔ W0)
  have hI : finrank K ↥(W ⊓ W0) = k - t := by omega
  have hS : finrank K ↥(W ⊔ W0) = k + t := by omega
  have a := deg_le_p D (W ⊓ W0); rw [hI] at a
  have b := deg_le_p D (W ⊔ W0); rw [hS] at b
  have c := polygon_add_le_sub_gap D h1 hkn (j := t) (by omega) (by omega)
  have s := D.submod W W0
  have g := gap_nonneg D h1 hkn
  have t1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  nlinarith

theorem nested {k l : ℕ} (h1 : 1 ≤ k) (hkl : k < l) (hln : l < finrank K V) (hg : 0 < D.gap k)
    {W W' : Submodule K V} (hW : finrank K W = k) (hW' : finrank K W' = l)
    (e : D.deg W = D.p k) (e' : D.deg W' = D.p l) : W ≤ W' := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq W W'
  have hi : finrank K ↥(W ⊓ W') ≤ k := hW ▸ Submodule.finrank_mono inf_le_left
  set t := k - finrank K ↥(W ⊓ W') with ht
  have hsn := Submodule.finrank_le (W ⊔ W')
  have hI : finrank K ↥(W ⊓ W') = k - t := by omega
  have hS : finrank K ↥(W ⊔ W') = l + t := by omega
  have a := deg_le_p D (W ⊓ W'); rw [hI] at a
  have b := deg_le_p D (W ⊔ W'); rw [hS] at b
  have c := nest (polygon_concave D) h1 hkl hln (t := t) (by omega) (by omega)
  have s := D.submod W W'
  have t0 : t = 0 := by
    by_contra h
    have t1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    unfold DegF.gap at hg
    nlinarith
  have : W ⊓ W' = W := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hW]; omega)
  exact inf_eq_left.mp this

end TwistedTraceFormula.C.MaximalDegreePolygon
end
end
section
open Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.MaximalDegreePolygon
open TwistedTraceFormula.C
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem hull_zero (n : ℕ) (f : ℕ → ℝ) : hull n f 0 = f 0 :=
  le_antisymm (hull_le (Nat.zero_le n) fun a b ha hb hbn => by
      rw [show a = 0 by omega, chord_left])
    (self_le_hull f (Nat.zero_le n))

theorem hull_top (n : ℕ) (f : ℕ → ℝ) : hull n f n = f n :=
  le_antisymm (hull_le (le_refl n) fun a b ha hb hbn => by
      rw [show b = n by omega, ch_right_self])
    (self_le_hull f (le_refl n))

theorem maxDegree_zero (D : DegF K V) : D.dm 0 = 0 := by
  obtain ⟨W, hW, e, -⟩ := exists_deg_eq_maxDegree D (Nat.zero_le _)
  rw [← e, Submodule.finrank_eq_zero.mp hW, D.bot]

theorem maxDegree_finrank (D : DegF K V) : D.dm (finrank K V) = D.deg ⊤ := by
  obtain ⟨W, hW, e, -⟩ := exists_deg_eq_maxDegree D (le_refl _)
  rw [← e, Submodule.eq_top_of_finrank_eq hW]

theorem dm_eq_of_dual {D D' : DegF K V} {perp : Submodule K V → Submodule K V} (h : Dual D D' perp)
    {k : ℕ} (hk : k ≤ finrank K V) : D'.dm k = D.dm (finrank K V - k) - D.deg ⊤ := by
  obtain ⟨h1, -, h3, h4⟩ := h
  apply le_antisymm
  · obtain ⟨W, hW, e, -⟩ := exists_deg_eq_maxDegree D' hk
    have r := h3 W
    have := deg_le_maxDegree D (perp W)
    rw [show finrank K ↥(perp W) = finrank K V - k by omega] at this
    have := h4 (perp W); rw [h1] at this
    linarith
  · obtain ⟨W, hW, e, -⟩ := exists_deg_eq_maxDegree D (show finrank K V - k ≤ finrank K V by omega)
    have r := h3 W
    have := deg_le_maxDegree D' (perp W)
    rw [show finrank K ↥(perp W) = k by omega] at this
    have := h4 W
    linarith

theorem p_dual {D D' : DegF K V} {perp : Submodule K V → Submodule K V} (h : Dual D D' perp)
    {k : ℕ} (hk : k ≤ finrank K V) : D'.p k = D.p (finrank K V - k) - D.deg ⊤ := by
  simp only [p_eq]
  apply le_antisymm
  · exact hull_rev (fun i hi => dm_eq_of_dual h hi) hk
  · have := hull_rev (n := finrank K V) (f := D'.dm) (g := D.dm) (T := - D.deg ⊤)
      (fun i hi => by rw [dm_eq_of_dual h (show finrank K V - i ≤ finrank K V by omega),
        show finrank K V - (finrank K V - i) = i by omega]; ring)
      (show finrank K V - k ≤ finrank K V by omega)
    rw [show finrank K V - (finrank K V - k) = k by omega] at this
    linarith

theorem maxDegree_sub_mul_le_of_map {D D' : DegF K V} {c : ℝ} {δ : V ≃ₗ[K] V}
    (h : ∀ W : Submodule K V, D.deg W - c * finrank K W ≤ D'.deg (W.map δ.toLinearMap))
    {k : ℕ} (hk : k ≤ finrank K V) : D.dm k - c * k ≤ D'.dm k := by
  obtain ⟨W, hW, e, -⟩ := exists_deg_eq_maxDegree D hk
  have a := h W
  have b := deg_le_maxDegree D' (W.map δ.toLinearMap)
  rw [LinearEquiv.finrank_map_eq, hW] at b
  rw [hW] at a
  linarith

theorem p_near {D D' : DegF K V} {c : ℝ} {δ : V ≃ₗ[K] V}
    (h : ∀ W : Submodule K V, D.deg W - c * finrank K W ≤ D'.deg (W.map δ.toLinearMap))
    {k : ℕ} (hk : k ≤ finrank K V) : D.p k - c * k ≤ D'.p k := by
  simp only [p_eq]
  exact hull_shift (fun i hi => maxDegree_sub_mul_le_of_map h hi) hk

end TwistedTraceFormula.C.MaximalDegreePolygon
end
end
section
open Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C
open MaximalDegreePolygon

theorem hn1 : PolygonConcaveMajorant := by
  intro K V _ _ _ _ D
  refine ⟨?_, ?_, fun k hk => ?_, fun k hk => ?_, fun k h1 hk => gap_nonneg D h1 hk⟩
  · rw [p_eq, hull_zero, maxDegree_zero]
  · rw [p_eq, hull_top, maxDegree_finrank]
  · obtain ⟨W, hW, e, -⟩ := exists_deg_eq_maxDegree D hk; exact ⟨W, hW, e⟩
  · rw [p_eq]; exact self_le_hull _ hk

theorem hn2 : PolygonBreakUniqueness := by
  intro K V _ _ _ _ D
  refine ⟨fun k j hj hkj h1 hk => polygon_add_le_sub_gap D h1 hk hj hkj, fun k h1 hk hg => ?_, ?_, ?_⟩
  · have e := hull_eq_of_gap (n := finrank K V) D.dm (k := k) (by omega) hk
      (by unfold DegF.gap at hg; simp only [p_eq] at hg; linarith)
    rw [p_eq, e]
  · intro k W W' h1 hk hW hW' a b
    have hW0 := deg_le_p D W; rw [hW] at hW0
    have hg : 0 < D.gap k := by linarith
    obtain ⟨W0, h0, e0, -⟩ := exists_deg_eq_maxDegree D hk.le
    have e := hull_eq_of_gap (n := finrank K V) D.dm (k := k) (by omega) hk
      (by unfold DegF.gap at hg; simp only [p_eq] at hg; linarith)
    have e1 : D.deg W0 = D.p k := by rw [e0, p_eq, e]
    rw [uniq D h1 hk hW h0 e1 a, uniq D h1 hk hW' h0 e1 b]
  · intro k l W W' h1 hkl hln hg _ hW hW' e e'
    exact nested D h1 hkl hln hg hW hW' e e'

theorem hn3 : PolygonDualityStability := by
  intro K V _ _ _ _ D D'
  refine ⟨fun perp h => ⟨fun k hk => p_dual h hk, fun k W h1 hk _ hW e => ?_⟩, fun c δ hc h => ?_⟩
  · rw [h.2.2.2 W, e, p_dual h hk.le]
  have n1 : ∀ k ≤ finrank K V, D.p k - c * k ≤ D'.p k := fun k hk => p_near (fun W => (h W).1) hk
  have n2 : ∀ k ≤ finrank K V, D'.p k - c * k ≤ D.p k := fun k hk => p_near (fun W => (h W).2) hk
  have gp : ∀ k, 1 ≤ k → k < finrank K V → D.gap k - 4 * c * k ≤ D'.gap k := by
    intro k h1 hk
    have a := n1 k hk.le
    have b := n2 (k - 1) (by omega)
    have b' := n2 (k + 1) hk
    push_cast [Nat.cast_sub h1] at b b'
    unfold DegF.gap; nlinarith
  refine ⟨fun k hk => abs_sub_le_iff.2 ⟨by linarith [n2 k hk], by linarith [n1 k hk]⟩, gp, ?_⟩
  intro k W W' h1 hk hg hW hW' e e'
  have hr : finrank K ↥(W.map δ.toLinearMap) = k := by rw [LinearEquiv.finrank_map_eq, hW]
  have a := (h W).1; rw [hW] at a
  have g' := gp k h1 hk
  have b := n2 k hk.le
  have ck : 0 ≤ c * k := mul_nonneg hc (Nat.cast_nonneg k)
  exact uniq D' h1 hk hr hW' e' (by nlinarith)

end TwistedTraceFormula.C
end
end
