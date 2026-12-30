import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateTensors.CyclotomicSummand
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

variable {n n' n'' a b : ℕ} {S J : Type} [CommRing S] [Fintype J] [DecidableEq J]

def tensorProductFinAdd (w : Ten S (Fin a) n) (w' : Ten S (Fin b) n) : Ten S (Fin (a + b)) n :=
  fun i => w (fun s => i (Fin.castAdd b s)) * w' fun s => i (Fin.natAdd a s)

theorem action_tensorProductFinAdd (w : Ten S (Fin a) n) (w' : Ten S (Fin b) n) (R : Mat S n) :
    ev (tensorProductFinAdd w w') R = tensorProductFinAdd (ev w R) (ev w' R) := by
  funext I
  simp only [ev, tensorProductFinAdd]
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

def grEv (w : Ten S J n) (M : Matrix (Fin n) (Fin n') S) : Ten S J n' :=
  fun I => ∑ i, w i * ∏ s, M (i s) (I s)

theorem grEv_mul (w : Ten S J n) (M : Matrix (Fin n) (Fin n') S) (M' : Matrix (Fin n') (Fin n'') S) :
    grEv (grEv w M) M' = grEv w (M * M') := by
  funext I
  simp only [grEv, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

def grPi (S : Type) [CommRing S] (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) S :=
  fun x y => if Fin.castAdd 1 x = y then 1 else 0

def grBlk (R : Mat S n) (c : S) : Mat S (n + 1) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks R 0 0 (c • (1 : Mat S 1)))

theorem grBlk_transpose (R : Mat S n) (c : S) : (grBlk R c)ᵀ = grBlk Rᵀ c := by
  simp [grBlk, fromBlocks_transpose]

theorem gr_ne (x : Fin n) (y : Fin 1) : Fin.castAdd 1 x ≠ Fin.natAdd n y := by
  intro h
  have := congrArg Fin.val h
  have := x.2
  simp only [Fin.val_castAdd, Fin.val_natAdd] at *
  omega

theorem grPi_mul (R : Mat S n) (c : S) : grPi S n * grBlk R c = R * grPi S n := by
  ext x y
  simp only [Matrix.mul_apply, grPi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, mul_ite, mul_one, mul_zero]
  refine Fin.addCases (fun y => ?_) (fun y => ?_) y
  · simp only [grBlk, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      fromBlocks_apply₁₁, (Fin.castAdd_injective n 1).eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  · simp only [grBlk, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂, gr_ne, if_false, Finset.sum_const_zero,
      Matrix.zero_apply]

theorem gr_ext_cast (w : Ten S J n) (i : J → Fin n) :
    grEv w (grPi S n) (fun s => Fin.castAdd 1 (i s)) = w i := by
  have := congrFun (ev_one w) i
  simp only [grEv, grPi, (Fin.castAdd_injective n 1).eq_iff]
  simpa only [ev, one_apply] using this

theorem gr_ext_cases (w : Ten S J n) (I : J → Fin (n + 1)) :
    (∃ i, grEv w (grPi S n) I = w i) ∨ grEv w (grPi S n) I = 0 := by
  by_cases h : ∀ s, ∃ x, Fin.castAdd 1 x = I s
  · choose i hi using h
    exact .inl ⟨i, by rw [← gr_ext_cast w i, funext hi]⟩
  · push Not at h
    obtain ⟨s, hs⟩ := h
    refine .inr (Finset.sum_eq_zero fun i _ => ?_)
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg (hs _)), mul_zero]

theorem gr_ext_ev (w : Ten S J n) (R : Mat S n) (c : S) :
    ev (grEv w (grPi S n)) (grBlk R c) = grEv (ev w R) (grPi S n) :=
  (grEv_mul w _ _).trans (by rw [grPi_mul]; exact (grEv_mul w _ _).symm)

theorem gr_ext_smul (w : Ten S J n) (c : S) (M : Matrix (Fin n) (Fin n') S) :
    grEv (c • w) M = c • grEv w M := by
  funext I
  simp only [grEv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem gr_ext_int (w : Ten ℤ J n) :
    (fun I => ((grEv w (grPi ℤ n) I : ℤ) : S)) = grEv (fun i => (w i : S)) (grPi S n) := by
  funext I
  simp only [grEv, grPi, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_ite, Int.cast_one,
    Int.cast_zero]

theorem intCast_tensorProductFinAdd (w : Ten ℤ (Fin a) n) (w' : Ten ℤ (Fin b) n) :
    (fun I => ((tensorProductFinAdd w w' I : ℤ) : S)) = tensorProductFinAdd (fun i => (w i : S)) fun i => (w' i : S) := by
  funext I
  simp only [tensorProductFinAdd, Int.cast_mul]

theorem tensorProductFinAdd_smul_smul (w : Ten S (Fin a) n) (w' : Ten S (Fin b) n) (c d : S) :
    tensorProductFinAdd (c • w) (d • w') = (c * d) • tensorProductFinAdd w w' := by
  funext I
  simp only [tensorProductFinAdd, Pi.smul_apply, smul_eq_mul]
  ring

theorem tensorProductFinAdd_append (w : Ten S (Fin a) n) (w' : Ten S (Fin b) n) (x y) :
    tensorProductFinAdd w w' (Fin.append x y) = w x * w' y := by
  simp only [tensorProductFinAdd, Fin.append_left, Fin.append_right]

def GrEig (g a s : ℕ) : Prop := ∃ Ψ : Ten ℤ (Fin a) (g + g + 1), (∃ i, Ψ i = 1) ∧ (∀ i, |Ψ i| ≤ 1) ∧
  ∀ (S : Type) [CommRing S] (R : Mat S (g + g)) (c : S), Rᵀ * StandardAlternatingMatrix₂ S g * R = c • StandardAlternatingMatrix₂ S g →
    ev (fun i => (Ψ i : S)) (grBlk R c) = c ^ s • fun i => (Ψ i : S)

theorem GrEig.add {s t : ℕ} (h : GrEig g a s) (h' : GrEig g b t) : GrEig g (a + b) (s + t) := by
  obtain ⟨Ψ, ⟨i, h1⟩, h2, h3⟩ := h
  obtain ⟨Φ, ⟨j, k1⟩, k2, k3⟩ := h'
  refine ⟨tensorProductFinAdd Ψ Φ, ⟨Fin.append i j, by rw [tensorProductFinAdd_append, h1, k1, mul_one]⟩, fun I => ?_,
    fun S _ R c hR => ?_⟩
  · rw [tensorProductFinAdd, abs_mul]
    exact mul_le_one₀ (h2 _) (abs_nonneg _) (k2 _)
  · rw [intCast_tensorProductFinAdd, action_tensorProductFinAdd, h3 S R c hR, k3 S R c hR, tensorProductFinAdd_smul_smul, pow_add]

theorem grEig_zero : GrEig g 0 0 :=
  ⟨fun _ => 1, ⟨Fin.elim0, rfl⟩, fun _ => by simp, fun S _ R c _ => by
    funext I
    simp [ev]⟩

theorem GrEig.mul {s : ℕ} (h : GrEig g a s) (k : ℕ) : GrEig g (a * k) (s * k) := by
  induction k with
  | zero => exact grEig_zero
  | succ k ih => exact ih.add h

theorem grEig_one : GrEig g 1 1 := by
  refine ⟨fun i => if i = fun _ => Fin.natAdd (g + g) 0 then 1 else 0, ⟨_, if_pos rfl⟩,
    fun i => by dsimp only; split_ifs <;> simp, fun S _ R c _ => ?_⟩
  funext I
  simp only [ev, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.prod_univ_one, pow_one, Pi.smul_apply,
    smul_eq_mul]
  have e : (I = fun _ => Fin.natAdd (g + g) 0) ↔ I 0 = Fin.natAdd (g + g) 0 := by
    rw [funext_iff, Fin.forall_fin_one]
  simp only [e]
  refine Fin.addCases (fun y => ?_) (fun y => ?_) (I 0)
  · simp only [grBlk, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₁, gr_ne, if_false, mul_zero, Matrix.zero_apply]
  · obtain rfl : y = 0 := Subsingleton.elim _ _
    simp only [grBlk, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₂₂, if_true, Matrix.smul_apply, one_apply_eq, smul_eq_mul]

theorem grEig_two (hg : 0 < g) : GrEig g 2 1 := by
  refine ⟨grEv (fun i : Fin 2 → Fin (g + g) => StandardAlternatingMatrix₂ ℤ g (i 0) (i 1)) (grPi ℤ _),
    ⟨_, (gr_ext_cast _ ![Fin.castAdd g ⟨0, hg⟩, Fin.natAdd g ⟨0, hg⟩]).trans ?_⟩, fun I => ?_,
    fun S _ R c hR => ?_⟩
  · simp only [StandardAlternatingMatrix₂, reindex_apply, submatrix_apply, cons_val_zero, cons_val_one,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂,
      one_apply_eq]
  · rcases gr_ext_cases (fun i : Fin 2 → Fin (g + g) => StandardAlternatingMatrix₂ ℤ g (i 0) (i 1)) I with ⟨i, h⟩ | h
    · rw [h]
      simp only [StandardAlternatingMatrix₂, reindex_apply, submatrix_apply]
      rcases finSumFinEquiv.symm (i 0) with x | x <;> rcases finSumFinEquiv.symm (i 1) with y | y <;>
        by_cases e : x = y <;> simp [one_apply, e]
    · rw [h]; simp
  · have e : (fun i : Fin 2 → Fin (g + g) => ((StandardAlternatingMatrix₂ ℤ g (i 0) (i 1) : ℤ) : S))
        = fun i => StandardAlternatingMatrix₂ S g (i 0) (i 1) := by
      rw [← symplecticForm_map (Int.castRingHom S)]; rfl
    rw [gr_ext_int, gr_ext_ev, e, ev_two, hR, pow_one, ← gr_ext_smul]
    rfl

theorem gr_transpose {A B : Mat S (g + g)} {c : S} (h : Aᵀ * StandardAlternatingMatrix₂ S g * A = c • StandardAlternatingMatrix₂ S g)
    (k : A * B = 1) : Aᵀᵀ * StandardAlternatingMatrix₂ S g * Aᵀ = c • StandardAlternatingMatrix₂ S g := by
  have h1 : Aᵀ * StandardAlternatingMatrix₂ S g = c • (StandardAlternatingMatrix₂ S g * B) := by
    rw [← smul_mul_assoc, ← h, mul_assoc _ A, k, mul_one]
  have h2 : A * StandardAlternatingMatrix₂ S g * (Aᵀ * StandardAlternatingMatrix₂ S g) * StandardAlternatingMatrix₂ S g = -(c • StandardAlternatingMatrix₂ S g) := by
    rw [h1, mul_smul_comm, mul_assoc A, ← mul_assoc (StandardAlternatingMatrix₂ S g), symplecticForm_mul_self, neg_one_mul, mul_neg, k]
    simp
  rw [mul_assoc, mul_assoc Aᵀ, symplecticForm_mul_self, mul_neg_one, mul_neg, neg_inj] at h2
  rwa [transpose_transpose]

variable {K : IntermediateField ℚ ℂ}

def GrShort (X : GalRep K n) (m j l l' : ℕ) : Prop :=
  ∀ (b : ℕ) (δ : ℝ), 0 < δ → ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ e : Ten ℤ (Fin m) n,
    (∀ γ, FixMod X (l ^ a * l' ^ b) γ j e) →
    (∀ i, |(e i : ℝ)| ≤ ((l ^ a * l' ^ b : ℕ) : ℝ) ^ (1 - δ)) →
    ∀ γ, FixMod X (l ^ a * l' ^ b * l') γ j e

theorem gr_short (core : CoreGen) [NumberField K] (hI : I ∈ K) (hg : 0 < g) (X : GalRep K (g + g))
    (hs : ∀ N, N ≠ 0 → ∀ γ, (X.r N γ)ᵀ * StandardAlternatingMatrix₂ (ZMod N) g * X.r N γ = X.χ N γ • StandardAlternatingMatrix₂ (ZMod N) g)
    {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime) (hT : TorsionData X l l') (m j : ℕ) :
    GrShort X m j l l' := by
  intro b δ hδ
  obtain ⟨X', e1, e2, e3⟩ := level_add X
  replace e2 : ∀ N γ, X'.r N γ = grBlk (X.r N γ) (X.χ N γ) := e2
  obtain ⟨Φ, ⟨i₀, k1⟩, k2, k3⟩ := ((grEig_two hg).mul j).add (grEig_one.mul m)
  have hΨ := ((grEig_two hg).mul m).add (grEig_one.mul (2 * j))
  rw [show 2 * m + 1 * (2 * j) = m + (2 * j + 1 * m) by ring,
    show 1 * m + 1 * (2 * j) = j + (1 * j + 1 * m) by ring] at hΨ
  obtain ⟨Ψ, ⟨i₁, h1⟩, -, h3⟩ := hΨ
  obtain ⟨a₀, h⟩ := core K hI _ X' l l' hl hl' (e3 _ _ hT) _ (j + (1 * j + 1 * m)) Ψ
    ⟨Pi.single i₁ 1, by rw [dotProduct_single, h1, mul_one]⟩ (fun N hN γ => by
      rw [e1, e2, grBlk_transpose]
      exact h3 _ _ _ (gr_transpose (hs N hN γ) (B := X.r N γ⁻¹) (by rw [← map_mul]; simp))) b δ hδ
  have key : ∀ N, N ≠ 0 → ∀ γ (e : Ten ℤ (Fin m) (g + g)),
      FixMod X' N γ (j + (1 * j + 1 * m)) (tensorProductFinAdd (grEv e (grPi ℤ _)) Φ) ↔ FixMod X N γ j e := by
    intro N hN γ e
    rw [FixMod, FixMod, e1, e2, intCast_tensorProductFinAdd, action_tensorProductFinAdd, k3 _ _ _ (hs N hN γ), gr_ext_int, gr_ext_ev]
    refine ⟨fun H => funext fun i => ?_, fun H => by rw [H, gr_ext_smul, tensorProductFinAdd_smul_smul, ← pow_add]⟩
    have := congrFun H (Fin.append (fun s => Fin.castAdd 1 (i s)) i₀)
    simp only [Pi.smul_apply, tensorProductFinAdd_append, gr_ext_cast, k1, Int.cast_one, smul_eq_mul, mul_one] at this
    have hu : IsUnit (X.χ N γ ^ (1 * j + 1 * m)) := ((Group.isUnit γ).map (X.χ N)).pow _
    refine hu.mul_right_cancel (this.trans ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have n0 : ∀ a, l ^ a * l' ^ b ≠ 0 := fun a =>
    mul_ne_zero (pow_ne_zero _ hl.ne_zero) (pow_ne_zero _ hl'.ne_zero)
  refine ⟨a₀, fun a ha e he hb γ => (key _ (mul_ne_zero (n0 a) hl'.ne_zero) γ e).1
    (h a ha _ (fun γ => (key _ (n0 a) γ e).2 (he γ)) (fun i => ?_) γ)⟩
  rw [tensorProductFinAdd, Int.cast_mul, abs_mul]
  have p1 : ∀ i, |(Φ i : ℝ)| ≤ 1 := fun i => by exact_mod_cast k2 i
  refine (mul_le_of_le_one_right (abs_nonneg _) (p1 _)).trans ?_
  rcases gr_ext_cases e (fun s => i (Fin.castAdd _ s)) with ⟨x, hx⟩ | hx
  · rw [hx]; exact hb x
  · rw [hx, Int.cast_zero, abs_zero]; positivity

end MumfordTateTateForms
