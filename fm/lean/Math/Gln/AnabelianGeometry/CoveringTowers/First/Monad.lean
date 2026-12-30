import Gln.AnabelianGeometry.CoveringTowers.Algebra.Koszul
import Gln.AnabelianGeometry.CoveringTowers.Algebra.RegularLocal

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.First.Horrocks

open Matrix IsLocalRing

variable {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι] (y z : ι → R)

def chainMaps : Subalgebra R (R × Matrix ι ι R × R) where
  carrier := {f | y ᵥ* f.2.1 = f.1 • y ∧ f.2.1 *ᵥ z = f.2.2 • z}
  mul_mem' hf hg := by
    simp [← vecMul_vecMul, ← mulVec_mulVec, hf.1, hf.2, hg.1, hg.2, smul_vecMul, mulVec_smul, smul_smul,
      mul_comm]
  add_mem' hf hg := by simp [vecMul_add, add_mulVec, hf.1, hf.2, hg.1, hg.2, add_smul]
  algebraMap_mem' r := by simp [Algebra.algebraMap_eq_smul_one, vecMul_smul, smul_mulVec]

@[simps]
def hopfTrace : chainMaps y z →ₗ[R] R where
  toFun f := f.1.2.1.trace - f.1.1 - f.1.2.2
  map_add' f g := by simp; ring
  map_smul' r f := by simp; ring

def koszul (i : ι) : Matrix ι ι R := y i • 1 - vecMulVec (Pi.single i 1) y

theorem vecMul_koszul (w : ι → R) (i : ι) : w ᵥ* koszul y i = y i • w - w i • y := by
  simp [koszul, vecMul_sub, vecMul_smul, vecMul_vecMulVec]

def coeffs (i k : ι) (A : Matrix ι ι R) : Matrix ι ι R := (koszul z k)ᵀ * A * koszul y i

theorem coeffs_apply (i k : ι) (A : Matrix ι ι R) (l j : ι) : coeffs y z i k A l j =
    z k * (y i * A l j - y j * A l i) - z l * (y i * A k j - y j * A k i) := by
  simp [coeffs, koszul, sub_mul, mul_sub, vecMulVec_mul, mul_vecMulVec, vecMulVec_apply]
  ring

def ofMatrix (i k : ι) (X : Matrix ι ι R) : chainMaps y z :=
  ⟨(0, koszul y i * X * (koszul z k)ᵀ, 0), by simp [← vecMul_vecMul, vecMul_koszul],
    by simp [← mulVec_mulVec, mulVec_transpose, vecMul_koszul]⟩

def map (φ : R →+* R') : chainMaps y z →+* chainMaps (φ ∘ y) (φ ∘ z) :=
  (φ.prodMap (φ.mapMatrix.prodMap φ)).restrict _ _ fun f hf =>
    ⟨funext fun i => by simpa [φ.map_vecMul] using congr(φ ($(hf.1) i)),
      funext fun i => by simpa [φ.map_mulVec] using congr(φ ($(hf.2) i))⟩

variable {y z}

theorem coe_map (φ : R →+* R') (f : chainMaps y z) :
    (map y z φ f).1 = (φ f.1.1, f.1.2.1.map φ, φ f.1.2.2) := rfl

theorem map_smul_eq (φ : R →+* R') (r : R) (f : chainMaps y z) :
    map y z φ (r • f) = φ r • map y z φ f := by
  ext <;> simp [coe_map]

theorem hopfTrace_map (φ : R →+* R') (f : chainMaps y z) :
    hopfTrace _ _ (map y z φ f) = φ (hopfTrace y z f) := by
  simp [coe_map, trace]

theorem map_mem_span (φ : R →+* R') {S : Set (chainMaps y z)} {f : chainMaps y z}
    (hf : f ∈ Submodule.span R S) : map y z φ f ∈ Submodule.span R' (map y z φ '' S) := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact Submodule.subset_span ⟨f, hf, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul a f _ hf => rw [map_smul_eq]; exact Submodule.smul_mem _ _ hf

theorem map_ofMatrix (φ : R →+* R') (i k : ι) (X : Matrix ι ι R) :
    map y z φ (ofMatrix y z i k X) = ofMatrix _ _ i k (X.map φ) := by
  have (y : ι → R) (i : ι) : (koszul y i).map φ = koszul (φ ∘ y) i := by
    ext
    simp [koszul, vecMulVec_apply, one_apply, Pi.single_apply, apply_ite φ]
  exact Subtype.ext (by simp [coe_map, ofMatrix, transpose_map, this])

theorem hopfTrace_mul_comm (f g : chainMaps y z) : hopfTrace y z (f * g) = hopfTrace y z (g * f) := by
  simp [trace_mul_comm f.1.2.1, mul_comm]

theorem hopfTrace_mul_ofMatrix (f : chainMaps y z) (i k : ι) (X : Matrix ι ι R) :
    hopfTrace y z (f * ofMatrix y z i k X) = (coeffs y z i k f.1.2.1 * X).trace := by
  simp [ofMatrix, coeffs, ← mul_assoc, trace_mul_comm _ (koszul z k)ᵀ]

theorem hopfTrace_mul_ofMatrix_single (f : chainMaps y z) (i k j l : ι) :
    hopfTrace y z (f * ofMatrix y z i k (single j l 1)) = coeffs y z i k f.1.2.1 l j := by
  rw [hopfTrace_mul_ofMatrix, trace_mul_single]
  simp

theorem hopfTrace_mul_ofMatrix_one (h : y ⬝ᵥ z = 0) (f : chainMaps y z) (i k : ι) :
    hopfTrace y z (f * ofMatrix y z i k 1) = y i * z k * hopfTrace y z f := by
  have h₁ : ∑ j, y j * f.1.2.1 j i = f.1.1 * y i := congrFun f.2.1 i
  have h₂ : ∑ j, f.1.2.1 k j * z j = f.1.2.2 * z k := congrFun f.2.2 k
  have : (coeffs y z i k f.1.2.1).trace = y i * z k * f.1.2.1.trace - z k * ∑ j, y j * f.1.2.1 j i -
      y i * ∑ j, f.1.2.1 k j * z j + f.1.2.1 k i * y ⬝ᵥ z := by
    simp only [trace, diag, coeffs_apply, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hopfTrace_mul_ofMatrix, mul_one, this, h₁, h₂, h, hopfTrace_apply]
  ring

theorem hopfTrace_mul_ofMatrix_coeffs (h : y ⬝ᵥ z = 0) (f g : chainMaps y z) (i k : ι) :
    hopfTrace y z (g * ofMatrix y z i k (coeffs y z i k f.1.2.1)) =
      (y i * z k) ^ 2 * hopfTrace y z (f * g) := by
  have : ofMatrix y z i k (coeffs y z i k f.1.2.1) = ofMatrix y z i k 1 * f * ofMatrix y z i k 1 := by
    ext : 3 <;> simp [ofMatrix, coeffs, mul_assoc]
  rw [this, ← mul_assoc, hopfTrace_mul_ofMatrix_one h, ← mul_assoc, hopfTrace_mul_comm, ← mul_assoc,
    hopfTrace_mul_ofMatrix_one h]
  ring

theorem exists_hopfTrace_mul_eq (hι : 4 ≤ Fintype.card ι) {i k : ι} (hik : i ≠ k) :
    ∃ f g, hopfTrace y z f = 0 ∧ hopfTrace y z (f * g) = (y i * z k) ^ 2 := by
  obtain ⟨j, hj, l, hl, hjl⟩ := (Finset.one_lt_card (s := ({i, k} : Finset ι)ᶜ)).1
    (by rw [Finset.card_compl, Finset.card_pair hik]; omega)
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj hl
  refine ⟨ofMatrix y z i k (single j l 1), ofMatrix y z i k (single l j 1), ?_, ?_⟩
  · rw [← one_mul (ofMatrix ..), hopfTrace_mul_ofMatrix_single]
    simp [coeffs_apply, hl, hjl.symm, hik.symm, Ne.symm hj.2]
  · have : coeffs y z i k (ofMatrix y z i k (single j l 1)).1.2.1 =
        coeffs y z i k 1 * single j l 1 * coeffs y z i k 1 := by simp [coeffs, ofMatrix, mul_assoc]
    rw [hopfTrace_mul_ofMatrix_single, this, mul_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ l)
      fun m _ hm => by simp [hm]]
    simp [coeffs_apply, hl, hj, hik.symm, Ne.symm hj.2, Ne.symm hl.2]
    ring

variable [IsLocalRing R] [IsNoetherianRing R] (hy : IsRegularSystem y) (hz : IsRegularSystem z)

include hy

theorem residue_apply {A : Matrix ι ι R} {a : R} (h : y ᵥ* A = a • y) (i j : ι) :
    residue R (A i j) = if i = j then residue R a else 0 := by
  have : y ᵥ* (A - a • 1) = 0 := by simp [vecMul_sub, vecMul_smul, h]
  have := Koszul.mem_span_of_sum_eq_zero hy.isRegularFamily (congrFun this j) i
  rw [hy.span_eq, ← residue_eq_zero_iff] at this
  simpa only [Matrix.sub_apply, map_sub, sub_eq_zero, smul_one_eq_diagonal, diagonal_apply,
    apply_ite (residue R), map_zero] using this

include hz

theorem residue_hopfTrace_mul [Nonempty ι] (f g : chainMaps y z) :
    residue R (hopfTrace y z (f * g)) = residue R (hopfTrace y z f) * residue R g.1.1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := residue_apply hz ((vecMul_transpose _ _).trans g.2.2) i i
  simp only [transpose_apply, residue_apply hy g.2.1, ite_true] at h
  simp [trace, mul_apply, residue_apply hy g.2.1, h, sub_mul, Finset.sum_mul]

variable [IsDomain R] (hι : 4 ≤ Fintype.card ι) {s : R} (hs : s ≠ 0)

include hι hs

theorem exists_coeffs_eq_smul {A : Matrix ι ι R} (h : ∀ i k l j, s ∣ coeffs y z i k A l j) :
    ∃ B, ∀ i k, coeffs y z i k A = s • coeffs y z i k B := by
  obtain ⟨o⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have dy := hy.isRegularFamily.hasDepthGE hι
  have dz := hz.isRegularFamily.hasDepthGE hι
  choose b hb using h
  simp only [coeffs_apply] at hb
  have (i j : ι) : ∃ w : ι → R, ∀ k l, b i k l j = z k * w l - z l * w k :=
    Koszul.cochain_two (dz.of_le (by omega)) fun k l m => mul_left_cancel₀ hs <| by
      simp only [smul_eq_mul]
      linear_combination z l * hb i k m j - z k * hb i l m j - z m * hb i k l j
  choose w hw using this
  simp only [hw] at hb
  have (i j m : ι) : ∃ c : R, ∀ l, y i * w j m l - y j * w i m l + y m * w i j l = z l * c :=
    Koszul.cochain_one (dz.of_le (by omega)) fun k l => mul_left_cancel₀ hs <| by
      simp only [smul_eq_mul]
      linear_combination y j * hb i k l m - y i * hb j k l m - y m * hb i k l j
  choose c hc using this
  obtain ⟨e, he⟩ : ∃ e : ι → ι → R, ∀ i j m, c i j m = y i * e j m - y j * e i m + y m * e i j :=
    Koszul.cochain_three dy fun i j m n => mul_left_cancel₀ (hz.prime o).ne_zero <| by
      simp only [smul_eq_mul]
      linear_combination y j * hc i m n o - y i * hc j m n o - y m * hc i j n o + y n * hc i j m o
  have (l : ι) : ∃ B : ι → R, ∀ i j, w i j l - z l * e i j = y i * B j - y j * B i :=
    Koszul.cochain_two (dy.of_le (by omega)) fun i j m => by
      simp only [smul_eq_mul]
      linear_combination hc i j m l + z l * he i j m
  choose B hB using this
  refine ⟨.of B, fun i k => Matrix.ext fun l j => ?_⟩
  simp only [Matrix.smul_apply, coeffs_apply, of_apply, smul_eq_mul]
  linear_combination hb i k l j + s * (z k * hB l i j - z l * hB k i j)

theorem exists_vecMul_eq_smul (h : y ⬝ᵥ z = 0) {A B : Matrix ι ι R} {a : R} (hA : y ᵥ* A = a • y)
    (hB : ∀ i k, coeffs y z i k A = s • coeffs y z i k B) : ∃ b : R, y ᵥ* B = b • y := by
  have hk (k : ι) : y ᵥ* (koszul z k)ᵀ = z k • y := by
    simp [koszul, vecMul_sub, vecMul_smul, vecMul_vecMulVec, h]
  obtain ⟨b, hb⟩ := Koszul.cochain_one (hy.isRegularFamily.hasDepthGE (by omega)) (a := y ᵥ* B)
    fun i j => mul_left_cancel₀ (mul_ne_zero hs (hz.prime i).ne_zero) <| by
      have := congr((y ᵥ* $(hB i i)) j)
      simp only [coeffs, vecMul_smul, ← vecMul_vecMul, hk, smul_vecMul, hA, vecMul_koszul,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
      linear_combination -this
  exact ⟨b, funext fun i => (hb i).trans (mul_comm _ _)⟩

theorem exists_hopfTrace_mul_eq_mul (h : y ⬝ᵥ z = 0) (f : chainMaps y z)
    (hf : ∀ g, s ∣ hopfTrace y z (f * g)) :
    ∃ f', ∀ g, hopfTrace y z (f * g) = s * hopfTrace y z (f' * g) := by
  obtain ⟨o⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨B, hB⟩ := exists_coeffs_eq_smul hy hz hι hs fun i k l j =>
    hopfTrace_mul_ofMatrix_single f i k j l ▸ hf _
  obtain ⟨a, ha⟩ := exists_vecMul_eq_smul hy hz hι hs h f.2.1 hB
  obtain ⟨b, hb⟩ := exists_vecMul_eq_smul hz hy hι hs (dotProduct_comm y z ▸ h) (B := Bᵀ)
    ((vecMul_transpose _ _).trans f.2.2) fun k i => by
      simpa [coeffs, mul_assoc] using congr($(hB i k)ᵀ)
  refine ⟨⟨(a, B, b), ha, vecMul_transpose B z ▸ hb⟩, fun g =>
    mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (hy.prime o).ne_zero (hz.prime o).ne_zero)) ?_⟩
  rw [mul_left_comm, ← hopfTrace_mul_ofMatrix_coeffs h, ← hopfTrace_mul_ofMatrix_coeffs h,
    hopfTrace_mul_ofMatrix, hopfTrace_mul_ofMatrix, hB]
  simp

end MainClauses.AnabelianReciprocity.Tower.First.Horrocks
