import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HomotopyTransferScalarAction
open ArtinGalois.Fam

section cx
variable {rk : ℕ → ℕ} {R : Type} [CommRing R] {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}

theorem h_symm {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ChainHomotopic d t t') : ChainHomotopic d t' t := by
  obtain ⟨h, h0, hs⟩ := h
  refine ⟨fun i => -h i, ?_, fun i => ?_⟩
  · rw [← neg_sub, h0]; simp [Matrix.neg_mul]
  · rw [← neg_sub, hs i]; simp [Matrix.neg_mul, Matrix.mul_neg]; abel

theorem h_trans {t t' t'' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h1 : ChainHomotopic d t t') (h2 : ChainHomotopic d t' t'') :
    ChainHomotopic d t t'' := by
  obtain ⟨h, h0, hs⟩ := h1
  obtain ⟨k, k0, ks⟩ := h2
  refine ⟨fun i => h i + k i, ?_, fun i => ?_⟩
  · rw [← sub_add_sub_cancel (t 0) (t' 0), h0, k0, Matrix.add_mul]
  · rw [← sub_add_sub_cancel (t (i + 1)) (t' (i + 1)), hs i, ks i, Matrix.mul_add, Matrix.add_mul]; abel

theorem h_mul_left {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R)
    (hu : IsChain d u) (h1 : ChainHomotopic d t t') : ChainHomotopic d (fun i => u i * t i) (fun i => u i * t' i) := by
  obtain ⟨h, h0, hs⟩ := h1
  refine ⟨fun i => u i * h i, ?_, fun i => ?_⟩
  · simp only; rw [← Matrix.mul_sub, h0, Matrix.mul_assoc]
  · simp only; rw [← Matrix.mul_sub, hs i, Matrix.mul_add, ← Matrix.mul_assoc, ← hu i, Matrix.mul_assoc, Matrix.mul_assoc]

theorem h_mul_right {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R)
    (hu : IsChain d u) (h1 : ChainHomotopic d t t') : ChainHomotopic d (fun i => t i * u i) (fun i => t' i * u i) := by
  obtain ⟨h, h0, hs⟩ := h1
  refine ⟨fun i => h i * u (i + 1), ?_, fun i => ?_⟩
  · simp only; rw [← Matrix.sub_mul, h0, Matrix.mul_assoc, Matrix.mul_assoc, hu 0]
  · simp only; rw [← Matrix.sub_mul, hs i, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hu (i+1)]

theorem c_mul {u v : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hu : IsChain d u) (hv : IsChain d v) :
    IsChain d (fun i => u i * v i) := fun i => by
  simp only; rw [← Matrix.mul_assoc, hu i, Matrix.mul_assoc, hv i, Matrix.mul_assoc]

variable {rD : ℕ → ℕ} {dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R}
  {f : ∀ i, Matrix (Fin (rk i)) (Fin (rD i)) R} {g : ∀ i, Matrix (Fin (rD i)) (Fin (rk i)) R}

theorem c_fg (hf : ∀ i, d i * f i = f (i + 1) * dD i) (hg : ∀ i, dD i * g i = g (i + 1) * d i) :
    IsChain d (fun i => f i * g i) := fun i => by
  simp only; rw [← Matrix.mul_assoc, hf i, Matrix.mul_assoc, hg i, Matrix.mul_assoc]

theorem c_phi (hf : ∀ i, d i * f i = f (i + 1) * dD i) (hg : ∀ i, dD i * g i = g (i + 1) * d i)
    {t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ht : IsChain d t) :
    IsChain dD (fun i => g i * t i * f i) := fun i => by
  simp only
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg i, Matrix.mul_assoc (g (i+1)) (d i) (t i), ht i,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hf i]
  simp only [Matrix.mul_assoc]

theorem h_phi (hf : ∀ i, d i * f i = f (i + 1) * dD i) (hg : ∀ i, dD i * g i = g (i + 1) * d i)
    {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h1 : ChainHomotopic d t t') :
    ChainHomotopic dD (fun i => g i * t i * f i) (fun i => g i * t' i * f i) := by
  obtain ⟨h, h0, hs⟩ := h1
  refine ⟨fun i => g i * h i * f (i + 1), ?_, fun i => ?_⟩
  · simp only; rw [← Matrix.sub_mul, ← Matrix.mul_sub, h0]; simp only [Matrix.mul_assoc, hf]
  · simp only
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hs i, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← hg i]
    simp only [Matrix.mul_assoc, hf]

theorem phi_mul (hf : ∀ i, d i * f i = f (i + 1) * dD i) (hg : ∀ i, dD i * g i = g (i + 1) * d i)
    {E : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hfg : ChainHomotopic d (fun i => f i * g i) E)
    (hgf : ChainHomotopic dD (fun i => g i * f i) 1) {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R}
    (ht : IsChain d t) (ht' : IsChain d t') (hc : ChainHomotopic d (fun i => E i * t i) (fun i => t i * E i)) :
    ChainHomotopic dD (fun i => g i * t i * f i * (g i * t' i * f i)) (fun i => g i * (t i * t' i) * f i) := by
  have a1 : ChainHomotopic d (fun i => t i * (f i * g i)) (fun i => f i * g i * t i) :=
    h_trans (h_mul_left t ht hfg) (h_trans (h_symm hc) (h_mul_right t ht (h_symm hfg)))
  have a2 := h_phi hf hg (h_mul_right t' ht' a1)
  have a3 := h_mul_right _ (c_phi hf hg (c_mul ht ht')) hgf
  simp only [Pi.one_apply, Matrix.one_mul, Matrix.mul_assoc] at a2 a3 ⊢
  exact h_trans a2 a3

theorem phi_E (hf : ∀ i, d i * f i = f (i + 1) * dD i) (hg : ∀ i, dD i * g i = g (i + 1) * d i)
    {E : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hfg : ChainHomotopic d (fun i => f i * g i) E)
    (hgf : ChainHomotopic dD (fun i => g i * f i) 1) : ChainHomotopic dD (fun i => g i * E i * f i) 1 := by
  have a1 := h_phi hf hg (h_symm hfg)
  have hc : IsChain dD (fun i => g i * f i) := fun i => by
    simp only; rw [← Matrix.mul_assoc, hg i, Matrix.mul_assoc, hf i, Matrix.mul_assoc]
  have a2 := h_mul_right _ hc hgf
  simp only [Pi.one_apply, Matrix.one_mul, Matrix.mul_assoc] at a1 a2 ⊢
  exact h_trans a1 (h_trans a2 hgf)

end cx

section pat
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {R : Type} [CommRing R] {σ : bS D c →+* R}

def eN {S : Type} [Zero S] {p q : ℕ} (a b : ℕ) (M : Matrix (Fin q) (Fin p) S) : Matrix (Fin b) (Fin a) S :=
  fun i j => if h : i.val < q ∧ j.val < p then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem eN_eq_self {S : Type} [Zero S] {p q : ℕ} (M : Matrix (Fin q) (Fin p) S) : eN p q M = M := by
  ext i j; simp [eN]

def evS (n : ℕ) : bS D c →+* LevelWeightDiamondAlgebra D c n := Pi.evalRingHom (fun n => LevelWeightDiamondAlgebra D c n) n

theorem congr_on {X : Set ℕ} (hX : σ (levelIndicator X) = 1) {u v : bS D c}
    (h : ∀ n ∈ X, evS n u = evS n v) : σ u = σ v := by
  have e : u * levelIndicator X = v * levelIndicator X := by
    funext n
    change u n * (if n ∈ X then 1 else 0) = v n * (if n ∈ X then 1 else 0)
    split_ifs with hn
    · have := h n hn; change u n = v n at this; rw [this]
    · rw [mul_zero, mul_zero]
  simpa [hX] using congrArg σ e

theorem mat_on {X : Set ℕ} (hX : σ (levelIndicator X) = 1) {a b : ℕ} {U V : Matrix (Fin b) (Fin a) (bS D c)}
    (h : ∀ n ∈ X, U.map (evS n) = V.map (evS n)) :
    U.map σ = V.map σ := by
  ext i j
  exact congr_on hX fun n hn => congrFun (congrFun (h n hn) i) j

def pS {k k' : ℕ → ℕ} (a b : ℕ) (M : ∀ n, Matrix (Fin (k' n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n)) :
    Matrix (Fin b) (Fin a) (bS D c) := fun i j => show ∀ n, LevelWeightDiamondAlgebra D c n from fun n => eN a b (M n) i j

theorem matS_eq_map_pS {k k' : ℕ → ℕ} (a b : ℕ) (M : ∀ n, Matrix (Fin (k' n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ a b M = (pS a b M).map σ := rfl

theorem pS_map {k k' : ℕ → ℕ} (a b : ℕ) (M : ∀ n, Matrix (Fin (k' n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n)) (n : ℕ) :
    (pS a b M).map (evS n) = eN a b (M n) := rfl

theorem matS_mul {X : Set ℕ} (hX : σ (levelIndicator X) = 1) {k1 k2 k3 : ℕ → ℕ} {a b e : ℕ}
    (h : ∀ n ∈ X, k1 n = a ∧ k2 n = b ∧ k3 n = e)
    (M : ∀ n, Matrix (Fin (k3 n)) (Fin (k2 n)) (LevelWeightDiamondAlgebra D c n)) (N : ∀ n, Matrix (Fin (k2 n)) (Fin (k1 n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ b e M * matrixFamilyInAlgebra σ a b N = matrixFamilyInAlgebra σ a e (fun n => M n * N n) := by
  rw [matS_eq_map_pS, matS_eq_map_pS, matS_eq_map_pS, ← Matrix.map_mul]
  refine mat_on hX fun n hn => ?_
  obtain ⟨rfl, rfl, rfl⟩ := h n hn
  rw [Matrix.map_mul, pS_map, pS_map, pS_map, eN_eq_self, eN_eq_self, eN_eq_self]

theorem matS_add {k k' : ℕ → ℕ} (a b : ℕ) (M N : ∀ n, Matrix (Fin (k' n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ a b (fun n => M n + N n) = matrixFamilyInAlgebra σ a b M + matrixFamilyInAlgebra σ a b N := by
  rw [matS_eq_map_pS, matS_eq_map_pS, matS_eq_map_pS, ← Matrix.map_add _ (map_add σ)]
  congr 1
  ext i j
  funext n
  change eN a b (M n + N n) i j = eN a b (M n) i j + eN a b (N n) i j
  simp only [eN]; split_ifs <;> simp

theorem matS_sub {k k' : ℕ → ℕ} (a b : ℕ) (M N : ∀ n, Matrix (Fin (k' n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ a b (fun n => M n - N n) = matrixFamilyInAlgebra σ a b M - matrixFamilyInAlgebra σ a b N := by
  rw [eq_sub_iff_add_eq, ← matS_add]
  simp only [sub_add_cancel]

theorem matS_one {X : Set ℕ} (hX : σ (levelIndicator X) = 1) {k : ℕ → ℕ} {a : ℕ} (h : ∀ n ∈ X, k n = a) :
    matrixFamilyInAlgebra σ a a (fun n => (1 : Matrix (Fin (k n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n))) = 1 := by
  rw [matS_eq_map_pS, ← Matrix.map_one σ (map_zero σ) (map_one σ)]
  refine mat_on hX fun n hn => ?_
  obtain rfl := h n hn
  rw [pS_map, eN_eq_self, Matrix.map_one _ (map_zero _) (map_one _)]

theorem matS_smul {k k' : ℕ → ℕ} (a b : ℕ) (x : bS D c) (M : ∀ n, Matrix (Fin (k' n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyInAlgebra σ a b (fun n => x n • M n) = σ x • matrixFamilyInAlgebra σ a b M := by
  ext i j
  simp only [matrixFamilyInAlgebra, Matrix.smul_apply, smul_eq_mul]
  refine (congrArg σ ?_).trans (map_mul σ x _)
  funext n
  change _ = x n * (if h : i.val < k' n ∧ j.val < k n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)
  split_ifs <;> simp

variable (C : Cx D c H) (σ) (r : ℕ → ℕ)

def oR (T : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) (i : ℕ) :
    Matrix (Fin (r i)) (Fin (r i)) R := matrixFamilyInAlgebra σ (r i) (r i) (fun n => T n i)

variable {C σ r}

theorem oR_mul (hP : C.HasRankPattern σ r) (T U : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) (i : ℕ) :
    oR σ C r (fun n j => T n j * U n j) i = oR σ C r T i * oR σ C r U i :=
  (matS_mul hP (fun _ hn => ⟨hn i, hn i, hn i⟩) _ _).symm

theorem isChain_oR (hP : C.HasRankPattern σ r) {T : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)}
    (hT : ∀ n, IsChain (C.d n) (T n)) : IsChain (C.baseChangedDifferential σ r) (oR σ C r T) := fun i => by
  rw [Cx.baseChangedDifferential, oR, oR, matS_mul hP (fun _ hn => ⟨hn i, hn i, hn (i+1)⟩),
    matS_mul hP (fun _ hn => ⟨hn i, hn (i+1), hn (i+1)⟩)]
  exact congrArg (matrixFamilyInAlgebra σ (r i) (r (i + 1))) (funext fun n => hT n i)

theorem chainHomotopic_oR (hP : C.HasRankPattern σ r) {T U : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)}
    (hT : ∀ n, ChainHomotopic (C.d n) (T n) (U n)) : ChainHomotopic (C.baseChangedDifferential σ r) (oR σ C r T) (oR σ C r U) := by
  choose h h0 hs using hT
  refine ⟨fun i => matrixFamilyInAlgebra σ (r (i + 1)) (r i) (fun n => h n i), ?_, fun i => ?_⟩
  · rw [oR, oR, ← matS_sub, Cx.baseChangedDifferential, matS_mul hP (fun _ hn => ⟨hn 0, hn 1, hn 0⟩)]
    exact congrArg (matrixFamilyInAlgebra σ (r 0) (r 0)) (funext fun n => h0 n)
  · rw [oR, oR, ← matS_sub, Cx.baseChangedDifferential, Cx.baseChangedDifferential, matS_mul hP (fun _ hn => ⟨hn (i+1), hn i, hn (i+1)⟩),
      matS_mul hP (fun _ hn => ⟨hn (i+1), hn (i+2), hn (i+1)⟩), ← matS_add]
    exact congrArg (matrixFamilyInAlgebra σ (r (i+1)) (r (i+1))) (funext fun n => hs n i)

theorem tR_c (hP : C.HasRankPattern σ r) (t : bT D c) : IsChain (C.baseChangedDifferential σ r) (C.tR σ r t) :=
  isChain_oR hP fun n => C.opT_isChain n (t.at n)

theorem isChain_hR (hP : C.HasRankPattern σ r) (h : H) : IsChain (C.baseChangedDifferential σ r) (C.hR σ r h) :=
  isChain_oR hP fun n => C.opHc n h

theorem tR_mul (hP : C.HasRankPattern σ r) (s t : bT D c) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.tR σ r (s * t)) (fun i => C.tR σ r s i * C.tR σ r t i) := by
  have := chainHomotopic_oR hP fun n => C.opT_mul n (s.at n) (t.at n)
  rwa [show oR σ C r (fun n j => C.opT n (s.at n) j * C.opT n (t.at n) j) = fun i => C.tR σ r s i * C.tR σ r t i from
    funext fun i => oR_mul hP _ _ i] at this

theorem tR_add (hP : C.HasRankPattern σ r) (s t : bT D c) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.tR σ r (s + t)) (fun i => C.tR σ r s i + C.tR σ r t i) := by
  have := chainHomotopic_oR hP fun n => C.opT_add n (s.at n) (t.at n)
  rwa [show oR σ C r (fun n j => C.opT n (s.at n) j + C.opT n (t.at n) j) = fun i => C.tR σ r s i + C.tR σ r t i from
    funext fun i => matS_add _ _ _ _] at this

theorem tR_one (hP : C.HasRankPattern σ r) : ChainHomotopic (C.baseChangedDifferential σ r) (C.tR σ r 1) 1 := by
  have := chainHomotopic_oR hP fun n => C.opT1 n
  rwa [show oR σ C r (fun n => (1 : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))) = 1 from
    funext fun i => matS_one hP fun _ hn => hn i] at this

theorem tR_scal (hP : C.HasRankPattern σ r) (x : bS D c) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.tR σ r (levelwiseAlgebraMap D c x)) (fun i => σ x • (1 : Matrix (Fin (r i)) (Fin (r i)) R)) := by
  have := chainHomotopic_oR hP fun n => C.opT_algebraMap n (x n)
  rwa [show oR σ C r (fun n j => x n • (1 : Matrix (Fin (C.rk n j)) (Fin (C.rk n j)) (LevelWeightDiamondAlgebra D c n))) =
      fun i => σ x • (1 : Matrix (Fin (r i)) (Fin (r i)) R) from
    funext fun i => by rw [oR, matS_smul, matS_one hP fun _ hn => hn i]] at this

theorem hR_mul_tR_comm_homotopic (hP : C.HasRankPattern σ r) (h : H) (t : bT D c) :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.hR σ r h i * C.tR σ r t i) (fun i => C.tR σ r t i * C.hR σ r h i) := by
  have := chainHomotopic_oR hP fun n => C.operatorsCommuteHomotopic n h (t.at n)
  rwa [show oR σ C r (fun n j => C.opH n h j * C.opT n (t.at n) j) = fun i => C.hR σ r h i * C.tR σ r t i from
      funext fun i => oR_mul hP _ _ i,
    show oR σ C r (fun n j => C.opT n (t.at n) j * C.opH n h j) = fun i => C.tR σ r t i * C.hR σ r h i from
      funext fun i => oR_mul hP _ _ i] at this

theorem tR_tR (hP : C.HasRankPattern σ r) (s t : bT D c) :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.tR σ r s i * C.tR σ r t i) (fun i => C.tR σ r t i * C.tR σ r s i) := by
  have := tR_mul hP s t
  rw [mul_comm] at this
  exact h_trans (h_symm this) (tR_mul hP t s)

theorem dR_succ_mul_dR_eq_zero (hP : C.HasRankPattern σ r) (i : ℕ) : C.baseChangedDifferential σ r (i + 1) * C.baseChangedDifferential σ r i = 0 := by
  rw [Cx.baseChangedDifferential, Cx.baseChangedDifferential, matS_mul hP (fun _ hn => ⟨hn i, hn (i+1), hn (i+2)⟩)]
  simp only [C.dd]
  ext a b
  simp only [matrixFamilyInAlgebra, Matrix.zero_apply, dite_eq_ite, ite_self]
  exact map_zero σ

end pat
end ArtinGaloisProofs.HomotopyTransferScalarAction
