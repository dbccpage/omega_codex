import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.LimitAndHecke
set_option autoImplicit false
open Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InverseLimitModelComplex

section tool
variable {R : Type} [CommRing R] {r1 r2 r3 : ℕ → ℕ}

def IsMatrixComplexIso (d1 : ∀ i, Matrix (Fin (r1 (i + 1))) (Fin (r1 i)) R) (d2 : ∀ i, Matrix (Fin (r2 (i + 1))) (Fin (r2 i)) R)
    (g : ∀ i, Matrix (Fin (r1 i)) (Fin (r2 i)) R) (g' : ∀ i, Matrix (Fin (r2 i)) (Fin (r1 i)) R) : Prop :=
  (∀ i, g' i * g i = 1) ∧ (∀ i, g i * g' i = 1) ∧ ∀ i, d1 i * g i = g (i + 1) * d2 i

variable {d1 : ∀ i, Matrix (Fin (r1 (i + 1))) (Fin (r1 i)) R} {d2 : ∀ i, Matrix (Fin (r2 (i + 1))) (Fin (r2 i)) R}
  {d3 : ∀ i, Matrix (Fin (r3 (i + 1))) (Fin (r3 i)) R}
  {g : ∀ i, Matrix (Fin (r1 i)) (Fin (r2 i)) R} {g' : ∀ i, Matrix (Fin (r2 i)) (Fin (r1 i)) R}

theorem IsMatrixComplexIso.back (h : IsMatrixComplexIso d1 d2 g g') (i : ℕ) : d2 i * g' i = g' (i + 1) * d1 i := by
  obtain ⟨h1, h2, hc⟩ := h
  calc d2 i * g' i = g' (i + 1) * (g (i + 1) * d2 i) * g' i := by
        rw [← Matrix.mul_assoc (g' (i + 1)), h1, Matrix.one_mul]
    _ = g' (i + 1) * d1 i * (g i * g' i) := by rw [← hc i]; simp only [Matrix.mul_assoc]
    _ = g' (i + 1) * d1 i := by rw [h2, Matrix.mul_one]

theorem IsMatrixComplexIso.symm (h : IsMatrixComplexIso d1 d2 g g') : IsMatrixComplexIso d2 d1 g' g := ⟨h.2.1, h.1, fun i => h.back i⟩

theorem IsMatrixComplexIso.comp {e : ∀ i, Matrix (Fin (r2 i)) (Fin (r3 i)) R} {e' : ∀ i, Matrix (Fin (r3 i)) (Fin (r2 i)) R}
    (h : IsMatrixComplexIso d1 d2 g g') (k : IsMatrixComplexIso d2 d3 e e') :
    IsMatrixComplexIso d1 d3 (fun i => g i * e i) (fun i => e' i * g' i) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g' i), h.1 i, Matrix.one_mul, k.1 i]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (e i), k.2.1 i, Matrix.one_mul, h.2.1 i]
  · rw [← Matrix.mul_assoc, h.2.2 i, Matrix.mul_assoc, k.2.2 i, Matrix.mul_assoc]

theorem IsMatrixComplexIso.map {R' : Type} [CommRing R'] (f : R →+* R') (h : IsMatrixComplexIso d1 d2 g g') :
    IsMatrixComplexIso (fun i => (d1 i).map f) (fun i => (d2 i).map f) (fun i => (g i).map f) (fun i => (g' i).map f) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [← Matrix.map_mul, h.1 i, Matrix.map_one _ (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, h.2.1 i, Matrix.map_one _ (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, h.2.2 i]

theorem IsMatrixComplexIso.conj_d (h : IsMatrixComplexIso d1 d2 g g') (i : ℕ) : g' (i + 1) * d1 i * g i = d2 i := by
  rw [Matrix.mul_assoc, h.2.2 i, ← Matrix.mul_assoc, h.1, Matrix.one_mul]

theorem IsMatrixComplexIso.dd (h : IsMatrixComplexIso d1 d2 g g') (hd : ∀ i, d1 (i + 1) * d1 i = 0) (i : ℕ) : d2 (i + 1) * d2 i = 0 := by
  rw [← h.conj_d, ← h.conj_d]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (g (i + 1)), h.2.1, Matrix.one_mul, ← Matrix.mul_assoc (d1 (i + 1)), hd]
  simp

theorem IsMatrixComplexIso.chain (h : IsMatrixComplexIso d1 d2 g g') {t : ∀ i, Matrix (Fin (r1 i)) (Fin (r1 i)) R} (ht : IsChain d1 t) :
    IsChain d2 (fun i => g' i * t i * g i) := by
  intro i
  calc d2 i * (g' i * t i * g i) = g' (i + 1) * (d1 i * t i) * g i := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.back i]; simp only [Matrix.mul_assoc]
    _ = g' (i + 1) * t (i + 1) * (d1 i * g i) := by rw [ht i]; simp only [Matrix.mul_assoc]
    _ = g' (i + 1) * t (i + 1) * g (i + 1) * d2 i := by rw [h.2.2 i]; simp only [Matrix.mul_assoc]

theorem chainHomotopic_mul_mul (h : IsMatrixComplexIso d1 d2 g g') {a b : ∀ i, Matrix (Fin (r1 i)) (Fin (r1 i)) R} (H : ChainHomotopic d1 a b) :
    ChainHomotopic d2 (fun i => g' i * a i * g i) (fun i => g' i * b i * g i) := by
  obtain ⟨k, k0, ks⟩ := H
  refine ⟨fun i => g' i * k i * g (i + 1), ?_, fun i => ?_⟩
  · show g' 0 * a 0 * g 0 - g' 0 * b 0 * g 0 = g' 0 * k 0 * g (0 + 1) * d2 0
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, k0]; simp only [Matrix.mul_assoc, h.2.2 0]
  · show g' (i + 1) * a (i + 1) * g (i + 1) - g' (i + 1) * b (i + 1) * g (i + 1) =
      d2 i * (g' i * k i * g (i + 1)) + g' (i + 1) * k (i + 1) * g (i + 1 + 1) * d2 (i + 1)
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ks i, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · simp only [← Matrix.mul_assoc, h.back i]
    · simp only [Matrix.mul_assoc, h.2.2 (i + 1)]
end tool

section tool2
variable {R : Type} [CommRing R] {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}

theorem chainHomotopic_of_eq₂ {a b : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ∀ i, a i = b i) : ChainHomotopic d a b :=
  ⟨fun _ => 0, by rw [h 0, sub_self, Matrix.zero_mul], fun i => by rw [h (i + 1), sub_self]; simp⟩

theorem chainHomotopic_symm₅ {a b : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ChainHomotopic d a b) : ChainHomotopic d b a := by
  obtain ⟨H, h0, hs⟩ := h
  refine ⟨fun i => -H i, ?_, fun i => ?_⟩
  · rw [Matrix.neg_mul, ← h0, neg_sub]
  · rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, ← hs i, neg_sub]

theorem chainHomotopic_trans₅ {a b e : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h1 : ChainHomotopic d a b) (h2 : ChainHomotopic d b e) :
    ChainHomotopic d a e := by
  obtain ⟨H, h0, hs⟩ := h1
  obtain ⟨K, k0, ks⟩ := h2
  refine ⟨fun i => H i + K i, ?_, fun i => ?_⟩
  · rw [Matrix.add_mul, ← h0, ← k0]; abel
  · rw [Matrix.mul_add, Matrix.add_mul,
      show a (i + 1) - e (i + 1) = (a (i + 1) - b (i + 1)) + (b (i + 1) - e (i + 1)) by abel, hs i, ks i]
    abel

theorem chainHomotopic_map₅ {R' : Type} [CommRing R'] (f : R →+* R') {a b : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R}
    (h : ChainHomotopic d a b) : ChainHomotopic (fun i => (d i).map f) (fun i => (a i).map f) (fun i => (b i).map f) := by
  obtain ⟨H, h0, hs⟩ := h
  refine ⟨fun i => (H i).map f, ?_, fun i => ?_⟩
  · show (a 0).map f - (b 0).map f = (H 0).map f * (d 0).map f
    rw [← Matrix.map_mul, ← h0, Matrix.map_sub _ (map_sub f)]
  · show (a (i + 1)).map f - (b (i + 1)).map f = (d i).map f * (H i).map f + (H (i + 1)).map f * (d (i + 1)).map f
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add (⇑f) (map_add f), ← hs i, Matrix.map_sub _ (map_sub f)]

theorem chain_map {R' : Type} [CommRing R'] (f : R →+* R') {a : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R}
    (h : IsChain d a) : IsChain (fun i => (d i).map f) (fun i => (a i).map f) := fun i => by
  show (d i).map f * (a i).map f = (a (i + 1)).map f * (d i).map f
  rw [← Matrix.map_mul, ← Matrix.map_mul, h i]

theorem chainHomotopic_mul₃ {a a' b b' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hb : IsChain d b) (ha' : IsChain d a')
    (h1 : ChainHomotopic d a a') (h2 : ChainHomotopic d b b') : ChainHomotopic d (fun i => a i * b i) (fun i => a' i * b' i) := by
  obtain ⟨H, h0, hs⟩ := h1
  obtain ⟨K, k0, ks⟩ := h2
  refine ⟨fun i => H i * b (i + 1) + a' i * K i, ?_, fun i => ?_⟩
  · show a 0 * b 0 - a' 0 * b' 0 = (H 0 * b (0 + 1) + a' 0 * K 0) * d 0
    rw [show a 0 * b 0 - a' 0 * b' 0 = (a 0 - a' 0) * b 0 + a' 0 * (b 0 - b' 0) by
      rw [Matrix.sub_mul, Matrix.mul_sub]; abel, h0, k0, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← hb 0, Matrix.mul_assoc]
  · show a (i + 1) * b (i + 1) - a' (i + 1) * b' (i + 1) =
      d i * (H i * b (i + 1) + a' i * K i) + (H (i + 1) * b (i + 1 + 1) + a' (i + 1) * K (i + 1)) * d (i + 1)
    rw [show a (i + 1) * b (i + 1) - a' (i + 1) * b' (i + 1) =
      (a (i + 1) - a' (i + 1)) * b (i + 1) + a' (i + 1) * (b (i + 1) - b' (i + 1)) by
      rw [Matrix.sub_mul, Matrix.mul_sub]; abel, hs i, ks i]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, ← hb (i + 1)]
    simp only [← Matrix.mul_assoc, ha' i]
    abel

def homotopyBoundary (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (h : ∀ i, Matrix (Fin (rk i)) (Fin (rk (i + 1))) R) :
    ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R
  | 0 => h 0 * d 0
  | i + 1 => d i * h i + h (i + 1) * d (i + 1)

theorem chainHomotopic_sub_hcor (a : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) (h : ∀ i, Matrix (Fin (rk i)) (Fin (rk (i + 1))) R) :
    ChainHomotopic d a (fun i => a i - homotopyBoundary d h i) :=
  ⟨h, by show a 0 - (a 0 - h 0 * d 0) = _; rw [sub_sub_cancel], fun i => by
    show a (i + 1) - (a (i + 1) - (d i * h i + h (i + 1) * d (i + 1))) = _; rw [sub_sub_cancel]⟩

theorem exists_hcor_of_chainHomotopic {a b : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (H : ChainHomotopic d a b) :
    ∃ h, ∀ i, b i = a i - homotopyBoundary d h i := by
  obtain ⟨h, h0, hs⟩ := H
  refine ⟨h, fun i => ?_⟩
  cases i with
  | zero => show b 0 = a 0 - h 0 * d 0; rw [← h0, sub_sub_cancel]
  | succ i => show b (i + 1) = a (i + 1) - (d i * h i + h (i + 1) * d (i + 1)); rw [← hs i, sub_sub_cancel]

theorem map_hcor {R' : Type} [CommRing R'] (f : R →+* R') (h : ∀ i, Matrix (Fin (rk i)) (Fin (rk (i + 1))) R) (i : ℕ) :
    (homotopyBoundary d h i).map f = homotopyBoundary (fun i => (d i).map f) (fun i => (h i).map f) i := by
  cases i with
  | zero => show (h 0 * d 0).map f = (h 0).map f * (d 0).map f; rw [Matrix.map_mul]
  | succ i =>
    show (d i * h i + h (i + 1) * d (i + 1)).map f = (d i).map f * (h i).map f + (h (i + 1)).map f * (d (i + 1)).map f
    rw [Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.map_mul]

theorem isChain_of_chainHomotopic₂ (hd : ∀ i, d (i + 1) * d i = 0) {a b : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R}
    (ha : IsChain d a) (H : ChainHomotopic d a b) : IsChain d b := by
  obtain ⟨h, hb⟩ := exists_hcor_of_chainHomotopic H
  intro i
  rw [hb i, hb (i + 1), Matrix.mul_sub, Matrix.sub_mul, ha i]
  congr 1
  cases i with
  | zero =>
    show d 0 * (h 0 * d 0) = (d 0 * h 0 + h (0 + 1) * d (0 + 1)) * d 0
    rw [Matrix.add_mul, Matrix.mul_assoc (h (0 + 1)), hd 0, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  | succ i =>
    show d (i + 1) * (d i * h i + h (i + 1) * d (i + 1)) = (d (i + 1) * h (i + 1) + h (i + 1 + 1) * d (i + 1 + 1)) * d (i + 1)
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hd i, Matrix.zero_mul, zero_add, Matrix.mul_assoc (h (i + 1 + 1)),
      hd (i + 1), Matrix.mul_zero, add_zero, Matrix.mul_assoc]
end tool2

section lift
variable {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (hf : Function.Surjective f)

def liftM {m k : Type} (M : Matrix m k R') : Matrix m k R := M.map (Function.surjInv hf)

theorem liftM_map {m k : Type} (M : Matrix m k R') : (liftM f hf M).map f = M := by
  ext a b; simp [liftM, Function.surjInv_eq hf]

theorem sq_zero_mat (hz : ∀ x y, f x = 0 → f y = 0 → x * y = 0) {m : Type} [Fintype m] (E : Matrix m m R)
    (hE : E.map f = 0) : E * E = 0 := by
  have hE' : ∀ a b, f (E a b) = 0 := fun a b => by
    have := congrFun (congrFun hE a) b; simpa using this
  ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun j _ => hz _ _ (hE' a j) (hE' j b)

include hf in
theorem lift_inv (hz : ∀ x y, f x = 0 → f y = 0 → x * y = 0) {m k : Type} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] (A : Matrix m k R') (A' : Matrix k m R') (h1 : A' * A = 1) (h2 : A * A' = 1) :
    ∃ (G : Matrix m k R) (G' : Matrix k m R), G' * G = 1 ∧ G * G' = 1 ∧ G.map f = A ∧ G'.map f = A' := by
  let G := liftM f hf A
  let G0 := liftM f hf A'
  let E : Matrix k k R := G0 * G - 1
  let E' : Matrix m m R := G * G0 - 1
  have hG : G.map f = A := liftM_map f hf A
  have hG0 : G0.map f = A' := liftM_map f hf A'
  have hE : E.map f = 0 := by
    show (G0 * G - 1).map f = 0
    rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, hG, hG0, h1, Matrix.map_one _ (map_zero f) (map_one f), sub_self]
  have hE' : E'.map f = 0 := by
    show (G * G0 - 1).map f = 0
    rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, hG, hG0, h2, Matrix.map_one _ (map_zero f) (map_one f), sub_self]
  have hEE := sq_zero_mat f hz E hE
  have hEE' := sq_zero_mat f hz E' hE'
  have e1 : G0 * G = 1 + E := by simp only [E]; abel
  have e2 : G * G0 = 1 + E' := by simp only [E']; abel
  refine ⟨G, (1 - E) * G0, ?_, ?_, hG, ?_⟩
  · rw [Matrix.mul_assoc, e1, show (1 - E) * (1 + E) = 1 - E * E by noncomm_ring, hEE, sub_zero]
  · have : G * ((1 - E) * G0) = G * G0 - (G * G0) * (G * G0) + G * G0 := by
      simp only [E, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [this, e2, show (1 + E') - (1 + E') * (1 + E') + (1 + E') = 1 - E' * E' by noncomm_ring, hEE', sub_zero]
  · rw [Matrix.map_mul, Matrix.map_sub _ (map_sub f), hE, Matrix.map_one _ (map_zero f) (map_one f), sub_zero,
      Matrix.one_mul, hG0]
end lift
end ArtinGaloisProofs.InverseLimitModelComplex
