import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f7_74
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)

variable {B : Base} {D : Datum B} {c : Coef B} {L : Type} [Field L] (y : bT D c →+* L)

def HasAttainedRank (rk : ℕ → ℕ) : Prop := y (ind {n | rk n = rankAtPoint y rk}) = 1

theorem ind_at (X : Set ℕ) (n : ℕ) : prT D c n (ind X) = if n ∈ X then 1 else 0 := rfl

theorem hasAttainedRank_of_ind_eq_one {rk : ℕ → ℕ} {r : ℕ} (h : y (ind {n | rk n = r}) = 1) : HasAttainedRank y rk ∧ rankAtPoint y rk = r := by
  have hex : ∃ r, y (ind {n | rk n = r}) = 1 := ⟨r, h⟩
  have hR : HasAttainedRank y rk := by
    unfold HasAttainedRank rankAtPoint
    rw [dif_pos hex]
    exact Nat.find_spec hex
  refine ⟨hR, ?_⟩
  by_contra hne
  have h2 : y (ind {n | rk n = rankAtPoint y rk} * ind {n | rk n = r}) = 1 := by rw [map_mul, hR, h, one_mul]
  have h3 : (ind {n | rk n = rankAtPoint y rk} * ind {n | rk n = r} : bT D c) = 0 := by
    funext n
    show prT D c n (ind {n | rk n = rankAtPoint y rk}) * prT D c n (ind {n | rk n = r}) = 0
    simp only [ind_at, Set.mem_setOf_eq]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    all_goals simp
  rw [h3, map_zero] at h2
  exact zero_ne_one h2

theorem ev_congr {X : Set ℕ} (hX : y (ind X) = 1) {u v : bT D c} (h : ∀ n ∈ X, prT D c n u = prT D c n v) : y u = y v := by
  have e : u * ind X = v * ind X := by
    funext n
    show u n * prT D c n (ind X) = v n * prT D c n (ind X)
    rw [ind_at]
    split_ifs with hn
    · exact congrArg (· * 1) (h n hn)
    · simp
  calc y u = y (u * ind X) := by rw [map_mul, hX, mul_one]
    _ = y (v * ind X) := by rw [e]
    _ = y v := by rw [map_mul, hX, mul_one]

def pad {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (a b : ℕ) : bT D c :=
  show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n =>
    if h : a < rk' n ∧ b < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0

theorem matY_apply {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))
    (a : Fin (rankAtPoint y rk')) (b : Fin (rankAtPoint y rk)) : matrixFamilyAtPoint y M a b = y (pad M a b) := rfl

theorem pad_at {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (a b n : ℕ) : prT D c n (pad M a b) =
    if h : a < rk' n ∧ b < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0 := rfl

theorem ext_at {u v : bT D c} (h : ∀ n, prT D c n u = prT D c n v) : u = v := funext h

theorem matY_mul {rk rk' rk'' : ℕ → ℕ} (hR : HasAttainedRank y rk')
    (M : ∀ n, Matrix (Fin (rk'' n)) (Fin (rk' n)) (LevelWeightDiamondAlgebra D c n))
    (N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint y (fun n => M n * N n) = matrixFamilyAtPoint y M * matrixFamilyAtPoint y N := by
  ext a b
  simp only [Matrix.mul_apply, matY_apply, ← map_mul, ← map_sum]
  refine ev_congr y hR fun n hn => ?_
  change _ = rankAtPoint y rk' at hn
  simp only [map_sum, map_mul, pad_at]
  show (if h : a.val < rk'' n ∧ b.val < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (∑ k, M n ⟨a, h.1⟩ k * N n k ⟨b, h.2⟩) else 0)
    = ∑ k : Fin (rankAtPoint y rk'),
    (if h : a.val < rk'' n ∧ k.val < rk' n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨k, h.2⟩) else 0) *
    (if h : k.val < rk' n ∧ b.val < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (N n ⟨k, h.1⟩ ⟨b, h.2⟩) else 0)
  by_cases h : a.val < rk'' n ∧ b.val < rk n
  · rw [dif_pos h, map_sum]
    refine Fintype.sum_equiv (finCongr hn) _ _ fun k => ?_
    have h1 : a.val < rk'' n ∧ ((finCongr hn) k).val < rk' n := ⟨h.1, k.2⟩
    have h2 : ((finCongr hn) k).val < rk' n ∧ b.val < rk n := ⟨k.2, h.2⟩
    rw [dif_pos h1, dif_pos h2, ← map_mul]
    rfl
  · rw [dif_neg h]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    rcases not_and_or.1 h with h' | h'
    · rw [dif_neg (show ¬ (a.val < rk'' n ∧ k.val < rk' n) from fun hh => h' hh.1), zero_mul]
    · rw [dif_neg (show ¬ (k.val < rk' n ∧ b.val < rk n) from fun hh => h' hh.2), mul_zero]

theorem matY_add {rk rk' : ℕ → ℕ} (M N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint y (fun n => M n + N n) = matrixFamilyAtPoint y M + matrixFamilyAtPoint y N := by
  ext a b
  simp only [Matrix.add_apply, matY_apply, ← map_add]
  refine congrArg y (ext_at fun n => ?_)
  simp only [map_add, pad_at, Matrix.add_apply]
  split_ifs with h
  · rfl
  · rw [add_zero]

theorem matY_sub {rk rk' : ℕ → ℕ} (M N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint y (fun n => M n - N n) = matrixFamilyAtPoint y M - matrixFamilyAtPoint y N := by
  rw [eq_sub_iff_add_eq, ← matY_add]
  simp

theorem matY_smul {rk rk' : ℕ → ℕ} (s : bS D c) (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint y (fun n => (show ∀ n, LevelWeightDiamondAlgebra D c n from s) n • M n) = y (levelwiseAlgebraMap D c s) • matrixFamilyAtPoint y M := by
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, matY_apply, ← map_mul]
  refine congrArg y (ext_at fun n => ?_)
  simp only [map_mul, pad_at, Matrix.smul_apply, smul_eq_mul]
  show _ = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n) * _
  split_ifs with h
  · rfl
  · rw [mul_zero]

variable {H : Type} (C : Cx D c H)

def Eqv (i : ℕ) (u v : Fin (rankAtPoint y fun n => C.rk n i) → L) : Prop := u - v ∈ C.Bc y i

variable {y C} {i : ℕ}

theorem Eqv.refl (u : Fin (rankAtPoint y fun n => C.rk n i) → L) : Eqv y C i u u := by simp [Eqv]

theorem Eqv.symm {u v : Fin (rankAtPoint y fun n => C.rk n i) → L} (h : Eqv y C i u v) : Eqv y C i v u := by
  simpa [Eqv] using (C.Bc y i).neg_mem h

theorem Eqv.trans {u v w : Fin (rankAtPoint y fun n => C.rk n i) → L} (h : Eqv y C i u v) (h' : Eqv y C i v w) :
    Eqv y C i u w := by simpa [Eqv] using (C.Bc y i).add_mem h h'

theorem Eqv.add {u v u' v' : Fin (rankAtPoint y fun n => C.rk n i) → L} (h : Eqv y C i u v) (h' : Eqv y C i u' v') :
    Eqv y C i (u + u') (v + v') := by
  unfold Eqv
  rw [add_sub_add_comm]
  exact (C.Bc y i).add_mem h h'

theorem Eqv.smul {u v : Fin (rankAtPoint y fun n => C.rk n i) → L} (a : L) (h : Eqv y C i u v) :
    Eqv y C i (a • u) (a • v) := by
  unfold Eqv
  rw [← smul_sub]
  exact (C.Bc y i).smul_mem _ h

variable (y C) in
def RanksAttained : Prop := ∀ i, HasAttainedRank y fun n => C.rk n i

def IsChainMapFamily (T : ∀ n, ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) : Prop := ∀ n, IsChain (C.d n) (T n)

variable (hR : RanksAttained y C) {T T' : ∀ n, ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)}
include hR

theorem chain_comm (hT : IsChainMapFamily T) (i : ℕ) :
    matrixFamilyAtPoint y (fun n => C.d n i) * matrixFamilyAtPoint y (fun n => T n i) = matrixFamilyAtPoint y (fun n => T n (i + 1)) * matrixFamilyAtPoint y (fun n => C.d n i) := by
  rw [← matY_mul y (hR i), ← matY_mul y (hR (i + 1))]
  exact congrArg _ (funext fun n => hT n i)

theorem chainMap_mulVec_mem_cocycles (hT : IsChainMapFamily T) {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) :
    matrixFamilyAtPoint y (fun n => T n i) *ᵥ x ∈ C.CyclesAtPoint y i := by
  have hx' : matrixFamilyAtPoint y (fun n => C.d n i) *ᵥ x = 0 := hx
  show matrixFamilyAtPoint y (fun n => C.d n i) *ᵥ _ = 0
  rw [mulVec_mulVec, chain_comm hR hT, ← mulVec_mulVec, hx', mulVec_zero]

theorem chainMap_mulVec_mem_coboundaries (hT : IsChainMapFamily T) {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.Bc y i) :
    matrixFamilyAtPoint y (fun n => T n i) *ᵥ x ∈ C.Bc y i := by
  cases i with
  | zero =>
    obtain rfl : x = 0 := hx
    rw [mulVec_zero]
    exact Submodule.zero_mem _
  | succ j =>
    obtain ⟨z, rfl⟩ := hx
    refine ⟨matrixFamilyAtPoint y (fun n => T n j) *ᵥ z, ?_⟩
    simp only [Matrix.mulVecLin_apply, mulVec_mulVec, chain_comm hR hT]

theorem chain_Eqv (hT : IsChainMapFamily T) {u v : Fin (rankAtPoint y fun n => C.rk n i) → L} (h : Eqv y C i u v) :
    Eqv y C i (matrixFamilyAtPoint y (fun n => T n i) *ᵥ u) (matrixFamilyAtPoint y (fun n => T n i) *ᵥ v) := by
  unfold Eqv
  rw [← mulVec_sub]
  exact chainMap_mulVec_mem_coboundaries hR hT h

theorem mem_Zc_of_mem_Bc {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.Bc y i) : x ∈ C.CyclesAtPoint y i := by
  cases i with
  | zero =>
    obtain rfl : x = 0 := hx
    exact Submodule.zero_mem _
  | succ j =>
    obtain ⟨z, rfl⟩ := hx
    show matrixFamilyAtPoint y (fun n => C.d n (j + 1)) *ᵥ (matrixFamilyAtPoint y (fun n => C.d n j) *ᵥ z) = 0
    rw [mulVec_mulVec, ← matY_mul y (hR (j + 1))]
    simp only [C.dd]
    ext a
    simp [Matrix.mulVec, dotProduct, matrixFamilyAtPoint]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show (fun n => (0 : AbstractLevelHeckeAlgebra D c n)) = (0 : bT D c) from rfl, map_zero, zero_mul]

theorem eqv_matY_mulVec_of_chainHomotopic (h : ∀ n, ChainHomotopic (C.d n) (T n) (T' n)) {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) :
    Eqv y C i (matrixFamilyAtPoint y (fun n => T n i) *ᵥ x) (matrixFamilyAtPoint y (fun n => T' n i) *ᵥ x) := by
  have hx' : matrixFamilyAtPoint y (fun n => C.d n i) *ᵥ x = 0 := hx
  choose hh h0 h1 using h
  unfold Eqv
  rw [← sub_mulVec, ← matY_sub]
  cases i with
  | zero =>
    rw [show (fun n => T n 0 - T' n 0) = fun n => hh n 0 * C.d n 0 from funext h0, matY_mul y (hR 1),
      ← mulVec_mulVec, hx', mulVec_zero]
    exact Submodule.zero_mem _
  | succ j =>
    rw [show (fun n => T n (j + 1) - T' n (j + 1)) = fun n => C.d n j * hh n j + hh n (j + 1) * C.d n (j + 1) from
      funext fun n => h1 n j, matY_add, matY_mul y (hR j), matY_mul y (hR (j + 2)), add_mulVec,
      ← mulVec_mulVec x (matrixFamilyAtPoint y fun n => hh n (j + 1)), hx', mulVec_zero, add_zero, ← mulVec_mulVec]
    exact ⟨_, rfl⟩

theorem opT_comm_on_cohomology (s t : bT D c) {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) :
    Eqv y C i (matrixFamilyAtPoint y (fun n => C.opT n (s.at n) i) *ᵥ (matrixFamilyAtPoint y (fun n => C.opT n (t.at n) i) *ᵥ x))
      (matrixFamilyAtPoint y (fun n => C.opT n (t.at n) i) *ᵥ (matrixFamilyAtPoint y (fun n => C.opT n (s.at n) i) *ᵥ x)) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← matY_mul y (hR i), ← matY_mul y (hR i)]
  have e1 := eqv_matY_mulVec_of_chainHomotopic hR (T := fun n => C.opT n (s.at n * t.at n)) (fun n => C.opT_mul n (s.at n) (t.at n)) hx
  have e2 := eqv_matY_mulVec_of_chainHomotopic hR (T := fun n => C.opT n (t.at n * s.at n)) (fun n => C.opT_mul n (t.at n) (s.at n)) hx
  simp only [mul_comm (s.at _) (t.at _)] at e1
  exact e1.symm.trans e2

theorem hY_opT_comm_on_cohomology (h : H) (t : bT D c) {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) :
    Eqv y C i (C.hY y h i *ᵥ (matrixFamilyAtPoint y (fun n => C.opT n (t.at n) i) *ᵥ x))
      (matrixFamilyAtPoint y (fun n => C.opT n (t.at n) i) *ᵥ (C.hY y h i *ᵥ x)) := by
  rw [mulVec_mulVec, mulVec_mulVec, Cx.hY, ← matY_mul y (hR i), ← matY_mul y (hR i)]
  exact eqv_matY_mulVec_of_chainHomotopic hR (fun n => C.operatorsCommuteHomotopic n h (t.at n)) hx

theorem hY_mul_self_eqv_pow_smul {h : H} {k : ℕ}
    (hh : ∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h i) (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n h i))
    {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) :
    Eqv y C i (C.hY y h i *ᵥ (C.hY y h i *ᵥ x)) ((B.p : L) ^ k • (C.hY y h i *ᵥ x)) := by
  rw [mulVec_mulVec, Cx.hY, ← matY_mul y (hR i)]
  refine (eqv_matY_mulVec_of_chainHomotopic hR hh hx).trans ?_
  have e := matY_smul y ((B.p : bS D c) ^ k) (rk := fun n => C.rk n i) (rk' := fun n => C.rk n i) fun n => C.opH n h i
  rw [show (fun n => (B.p : LevelWeightDiamondAlgebra D c n) ^ k • C.opH n h i) = fun n => (show ∀ n, LevelWeightDiamondAlgebra D c n from (B.p : bS D c) ^ k) n •
    C.opH n h i from rfl, e, map_pow, map_natCast, map_pow, map_natCast, smul_mulVec]
  exact Eqv.refl _

end ArtinGaloisProofs.f7_74
end
