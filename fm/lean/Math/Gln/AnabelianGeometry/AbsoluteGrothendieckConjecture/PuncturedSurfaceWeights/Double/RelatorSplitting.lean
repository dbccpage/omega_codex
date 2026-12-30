import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
noncomputable section

section Grp
variable {Q : Type} [Group Q]

def dbl_P (a : ℕ → Q) : ℕ → Q
  | 0 => 1
  | j + 1 => a j * dbl_P a j

def conjByPartialProd₂ (a : ℕ → Q) (j : ℕ) : Q := (dbl_P a j)⁻¹ * a j * dbl_P a j

def dbl_t (a b : ℕ → Q) (j : ℕ) : Q := (dbl_P a j)⁻¹ * (b j)⁻¹ * dbl_P a j

def dbl_ix' (a b : ℕ → Q) (j : ℕ) : Q := (dbl_t a b j)⁻¹ * conjByPartialProd₂ a j * dbl_t a b j

def dbl_C (a b : ℕ → Q) : ℕ → Q
  | 0 => 1
  | j + 1 => (a j * b j * (a j)⁻¹ * (b j)⁻¹) * dbl_C a b j

theorem prod_conjByPartialProd (a : ℕ → Q) : ∀ k, (List.ofFn fun j : Fin k => conjByPartialProd₂ a j).prod = dbl_P a k
  | 0 => by simp [dbl_P]
  | k + 1 => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    show (List.ofFn fun j : Fin k => conjByPartialProd₂ a j).prod * conjByPartialProd₂ a k = a k * dbl_P a k
    rw [prod_conjByPartialProd a k]
    simp only [conjByPartialProd₂]
    group

theorem dbl_prod_ix' (a b : ℕ → Q) :
    ∀ k, (List.ofFn fun j : Fin k => dbl_ix' a b j).prod = (dbl_C a b k)⁻¹ * dbl_P a k
  | 0 => by simp [dbl_P, dbl_C]
  | k + 1 => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    show (List.ofFn fun j : Fin k => dbl_ix' a b j).prod * dbl_ix' a b k =
      ((a k * b k * (a k)⁻¹ * (b k)⁻¹) * dbl_C a b k)⁻¹ * (a k * dbl_P a k)
    rw [dbl_prod_ix' a b k]
    simp only [dbl_ix', dbl_t, conjByPartialProd₂]
    group

theorem dbl_C_list (a b : ℕ → Q) :
    ∀ k, (List.ofFn fun j : Fin k => a j * b j * (a j)⁻¹ * (b j)⁻¹).reverse.prod = dbl_C a b k
  | 0 => by simp [dbl_C]
  | k + 1 => by
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons]
    show _ = (a k * b k * (a k)⁻¹ * (b k)⁻¹) * dbl_C a b k
    rw [← dbl_C_list a b k]
    rfl

theorem dbl_P_congr {a a' : ℕ → Q} : ∀ k, (∀ j < k, a j = a' j) → dbl_P a k = dbl_P a' k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [dbl_P]
    rw [h k (by omega), dbl_P_congr k (fun j hj => h j (by omega))]

theorem dbl_C_congr {a a' b b' : ℕ → Q} : ∀ k, (∀ j < k, a j = a' j) → (∀ j < k, b j = b' j) →
    dbl_C a b k = dbl_C a' b' k
  | 0, _, _ => rfl
  | k + 1, h, h' => by
    simp only [dbl_C]
    rw [h k (by omega), h' k (by omega),
      dbl_C_congr k (fun j hj => h j (by omega)) (fun j hj => h' j (by omega))]

theorem dbl_P_map {Q' : Type} [Group Q'] (f : Q →* Q') (a : ℕ → Q) :
    ∀ k, f (dbl_P a k) = dbl_P (fun j => f (a j)) k
  | 0 => map_one f
  | k + 1 => by
    simp only [dbl_P, map_mul]
    rw [dbl_P_map f a k]

theorem map_conjByPartialProd {Q' : Type} [Group Q'] (f : Q →* Q') (a : ℕ → Q) (k : ℕ) :
    f (conjByPartialProd₂ a k) = conjByPartialProd₂ (fun j => f (a j)) k := by
  simp only [conjByPartialProd₂, map_mul, map_inv, dbl_P_map]

theorem dbl_t_map {Q' : Type} [Group Q'] (f : Q →* Q') (a b : ℕ → Q) (k : ℕ) :
    f (dbl_t a b k) = dbl_t (fun j => f (a j)) (fun j => f (b j)) k := by
  simp only [dbl_t, map_mul, map_inv, dbl_P_map]

def dbl_Y (u : ℕ → Q) : ℕ → Q
  | 0 => 1
  | j + 1 => dbl_Y u j * u j

def conjGeneratorSeq (u : ℕ → Q) (j : ℕ) : Q := dbl_Y u j * u j * (dbl_Y u j)⁻¹

def conjInverseSeq (u τ : ℕ → Q) (j : ℕ) : Q := dbl_Y u j * (τ j)⁻¹ * (dbl_Y u j)⁻¹

theorem partialProd_conjGeneratorSeq (u : ℕ → Q) : ∀ k, dbl_P (conjGeneratorSeq u) k = dbl_Y u k
  | 0 => rfl
  | k + 1 => by
    simp only [dbl_P, dbl_Y]
    rw [partialProd_conjGeneratorSeq u k]
    simp [conjGeneratorSeq]

theorem conjByPartialProd_conjGeneratorSeq (u : ℕ → Q) (k : ℕ) : conjByPartialProd₂ (conjGeneratorSeq u) k = u k := by
  simp only [conjByPartialProd₂, partialProd_conjGeneratorSeq, conjGeneratorSeq]
  group

theorem recover_of_conjGeneratorSeq_conjInverseSeq (u τ : ℕ → Q) (k : ℕ) : dbl_t (conjGeneratorSeq u) (conjInverseSeq u τ) k = τ k := by
  simp only [dbl_t, partialProd_conjGeneratorSeq, conjInverseSeq]
  group

theorem dbl_prod_Y (u : ℕ → Q) (k : ℕ) : (List.ofFn fun j : Fin k => u j).prod = dbl_Y u k := by
  rw [← partialProd_conjGeneratorSeq, ← prod_conjByPartialProd]
  simp [conjByPartialProd_conjGeneratorSeq]

def dbl_ext (m : ℕ) (f : Fin m → Q) : ℕ → Q := fun j => if h : j < m then f ⟨j, h⟩ else 1

theorem dbl_ext_lt {m : ℕ} (f : Fin m → Q) (j : Fin m) : dbl_ext m f j = f j := by
  simp [dbl_ext]
end Grp

theorem dbl_ofFn_rev {α : Type} : ∀ {k : ℕ} (f : Fin k → α),
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse
  | 0, f => by simp
  | k + 1, f => by
    rw [List.ofFn_succ, List.ofFn_succ' f, List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append, ← dbl_ofFn_rev]
    simp [Fin.rev_succ]

section Pos
variable {g m : ℕ}

def leftBlockIndex (k : Fin g) : Fin (g + m + g) := Fin.castAdd g (Fin.castAdd m k)
def dbl_posM (j : Fin m) : Fin (g + m + g) := Fin.castAdd g (Fin.natAdd g j.rev)
def dbl_posR (k : Fin g) : Fin (g + m + g) := Fin.natAdd (g + m) k.rev

theorem dbl_ofFn_split {α : Type} (f : Fin (g + m + g) → α) :
    List.ofFn f = List.ofFn (fun k : Fin g => f (leftBlockIndex k)) ++
      (List.ofFn fun j : Fin m => f (dbl_posM j)).reverse ++
      (List.ofFn fun k : Fin g => f (dbl_posR k)).reverse := by
  rw [List.ofFn_add, List.ofFn_add, ← dbl_ofFn_rev, ← dbl_ofFn_rev]
  simp only [leftBlockIndex, dbl_posM, dbl_posR, Fin.rev_rev]
  rfl

def dbl_vals {Q : Type} (L : Fin g → Q) (M : Fin m → Q) (Rt : Fin g → Q) : Fin (g + m + g) → Q :=
  Fin.addCases (Fin.addCases L fun q => M q.rev) fun q => Rt q.rev

variable {Q : Type} (L : Fin g → Q) (M : Fin m → Q) (Rt : Fin g → Q)
theorem dbl_vals_L (k : Fin g) : dbl_vals L M Rt (leftBlockIndex k) = L k := by
  simp [dbl_vals, leftBlockIndex]
theorem dbl_vals_M (j : Fin m) : dbl_vals L M Rt (dbl_posM j) = M j := by
  simp [dbl_vals, dbl_posM]
theorem dbl_vals_R (k : Fin g) : dbl_vals L M Rt (dbl_posR k) = Rt k := by
  simp [dbl_vals, dbl_posR]

theorem dbl_fun_ext {v w : Fin (g + m + g) → Q} (hL : ∀ k, v (leftBlockIndex k) = w (leftBlockIndex k))
    (hM : ∀ j, v (dbl_posM j) = w (dbl_posM j)) (hR : ∀ k, v (dbl_posR k) = w (dbl_posR k)) :
    v = w := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left k => exact hL k
    | right q => simpa [dbl_posM] using hM q.rev
  | right q => simpa [dbl_posR] using hR q.rev

theorem dbl_split [Group Q] (vA vB : Fin (g + m + g) → Q) :
    (List.ofFn fun i => vA i * vB i * (vA i)⁻¹ * (vB i)⁻¹).prod =
      (List.ofFn fun k : Fin g => vA (leftBlockIndex k) * vB (leftBlockIndex k) * (vA (leftBlockIndex k))⁻¹ *
        (vB (leftBlockIndex k))⁻¹).prod *
      dbl_C (dbl_ext m fun j => vA (dbl_posM j)) (dbl_ext m fun j => vB (dbl_posM j)) m *
      ((List.ofFn fun k : Fin g => vB (dbl_posR k) * vA (dbl_posR k) * (vB (dbl_posR k))⁻¹ *
        (vA (dbl_posR k))⁻¹).prod)⁻¹ := by
  rw [dbl_ofFn_split, List.prod_append, List.prod_append, ← dbl_C_list]
  congr 2
  · congr 2
    refine congrArg List.ofFn (funext fun j => ?_)
    simp [dbl_ext_lt]
  · rw [List.prod_inv_reverse, List.map_ofFn]
    congr 2
    refine congrArg List.ofFn (funext fun k => ?_)
    simp only [Function.comp_apply]
    group
end Pos

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
