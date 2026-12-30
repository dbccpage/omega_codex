import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.Lie
open Gal Matrix
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {t : Fin n → R} {I : Ideal R} (f : R →+* R') {y y' : Ot t} (a b c : Ot t)
local notation "Ι" => Fin (n + 1) × Fin (n + 1) ⊕ Fin n

theorem det_one_add {ι : Type} [Fintype ι] [DecidableEq ι] (sq : I * I = ⊥) {M : Matrix ι ι R} (h : ∀ i l, M i l ∈ I) : (1 + M).det = 1 + M.trace := by
  have z {x y} (a : x ∈ I) (b : y ∈ I) : x * y = 0 := sq.le (Ideal.mul_mem_mul a b)
  let N : AddSubmonoid (Matrix ι ι R) := ⟨⟨{M | (∀ i l, M i l ∈ I) ∧ (1 + M).det = 1 + M.trace}, fun {A B} a b => ⟨fun i l => add_mem (a.1 i l) (b.1 i l), by
    have e : A * B = 0 := ext fun i l => Finset.sum_eq_zero fun _ _ => z (a.1 ..) (b.1 ..)
    have e' : A.trace * B.trace = 0 := z (sum_mem fun _ _ => a.1 ..) (sum_mem fun _ _ => b.1 ..)
    rw [show 1 + (A + B) = (1 + A) * (1 + B) by simp [mul_add, add_mul, e, add_assoc], det_mul, a.2, b.2, trace_add]; linear_combination e'⟩⟩, by simp⟩
  suffices M ∈ N from this.2
  rw [matrix_eq_sum_single M]
  refine sum_mem fun i _ => sum_mem fun l _ => ?_
  rw [show single i l (M i l) = M i l • single i l 1 by simp]
  exact ⟨fun _ _ => I.mul_mem_right _ (h i l), by rw [det_one_add_smul, pow_two, z (h i l) (h i l), trace_smul, smul_eq_mul]; ring⟩

variable (t) in
theorem generic : ∃ (D : Type) (_ : CommRing D) (f : D →+* R) (σ : R →+* D) (s : Fin n → D), f ∘ s = t ∧ (∀ r, f (σ r) = r) ∧ ∀ j x y, s j * x = s j * y → x = y :=
  by
  refine ⟨Polynomial R, inferInstance, Polynomial.evalRingHom 0, Polynomial.C, fun j => Polynomial.X + Polynomial.C (t j), by ext; simp, by simp, fun j x y e => ?_⟩
  rw [← sub_eq_zero, ← (Polynomial.monic_X_add_C (t j)).mul_right_eq_zero_iff, mul_sub, sub_eq_zero]; exact e

def ent (i l : Fin (n + 1)) : Ot t →ₗ[R] R := entryLinearMap R R i l ∘ₗ (Ot.of t).symm.toLinearMap
@[simp] theorem ent_of (i l) (m : Mat n R) : ent i l (Ot.of t m) = m i l := rfl
theorem ent_ext {a b : Ot t} (h : ∀ i l, ent i l a = ent i l b) : a = b := (Ot.of t).symm.injective (ext h)
theorem ent_mul (i l) : ent i l (a * b) = ∑ m, cst t i m l * ent i m a * ent m l b := rfl
theorem ent_one (i l) : ent i l (1 : Ot t) = if i = l then 1 else 0 := rfl

def omap : Ot t →+* Ot (f ∘ t) := .mk' ⟨⟨fun a => Ot.of _ (((Ot.of t).symm a).map f), by simp⟩, fun a b => by simp [Ot.symm_mul, map_orderMul]⟩
  fun a b => ent_ext fun i l => f.map_add (ent i l a) (ent i l b)
@[simp] theorem entry_omap (i l) : ent i l (omap f a) = f (ent i l a) := rfl
theorem exists_omap_eq_of_section {f : R →+* R'} {σ : R' →+* R} (e : ∀ r, f (σ r) = r) (a : Ot (f ∘ t)) : ∃ b, omap f b = a ∧ ∀ i l, ent i l b = σ (ent i l a) :=
  ⟨Ot.of t (.of fun i l => σ (ent i l a)), ent_ext fun _ _ => e _, fun _ _ => rfl⟩

def past (j : Fin n) (i : Fin (n + 1)) : R := if j.1 < i.1 then 1 else 0
def trj (j : Fin n) : Ot t →ₗ[R] R := ∑ i, (past j i : R) • ent i i
variable (t) in
def coef (j : Fin n) (i l : Fin (n + 1)) : R := (past j i - past j l) * cst (Function.update t j 1) i l i
def om : Ot t →ₗ[R] Ot t →ₗ[R] Fin n → R := ∑ i, ∑ l, (ent i l).smulRight ((ent l i).smulRight fun j => coef t j i l)
theorem centralCocycle_apply (j) : om a b j = ∑ i, ∑ l, ent i l a * (ent l i b * coef t j i l) := by simp [om]
theorem cst_loop (t : Fin n → R) (i l) : cst t i l i = wt t i l * wt t l i := by simp [wt_mul]

theorem t_coef (j i l) : t j * coef t j i l = past j i * cst t i l i - past j l * cst t l i l := by
  simp only [coef, past, cst_loop]
  split_ifs with a b b
  · ring
  · have := wt_update t ⟨not_lt.1 b, a⟩
    simp only [wt_of_le _ (show l ≤ i by omega)]; first | linear_combination this | linear_combination -this
  · have := wt_update t ⟨not_lt.1 a, b⟩
    simp only [wt_of_le _ (show i ≤ l by omega)]; first | linear_combination this | linear_combination -this
  · ring

theorem mul_centralCocycle_eq_trace_commutator (j) : t j * om a b j = trj j (a * b) - trj j (b * a) := by
  simp only [centralCocycle_apply, trj, LinearMap.sum_apply, LinearMap.smul_apply, ent_mul, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by linear_combination ent i l a * ent l i b * t_coef (t := t) j i l

theorem centralCocycle_omap (j) : om (omap f a) (omap f b) j = f (om a b j) := by simp [centralCocycle_apply, coef, past, map_cst, Function.comp_update]

theorem centralCocycle_mul_left : om (a * b) c = om a (b * c) + om b (c * a) := by
  obtain ⟨D, _, f, σ, s, rfl, e, r⟩ := generic t
  obtain ⟨⟨a, rfl, -⟩, ⟨b, rfl, -⟩, c, rfl, -⟩ := exists_omap_eq_of_section e a, exists_omap_eq_of_section e b, exists_omap_eq_of_section e c
  ext j
  simp only [Pi.add_apply, ← (omap f).map_mul, centralCocycle_omap, ← f.map_add]
  exact congrArg f (r j _ _ (by simp only [mul_add, mul_centralCocycle_eq_trace_commutator, mul_assoc]; ring))

theorem centralCocycle_pow_pow (i l : ℕ) : om (a ^ i) (a ^ l) = 0 := by
  obtain ⟨D, _, f, σ, s, rfl, e, r⟩ := generic t
  obtain ⟨a, rfl, -⟩ := exists_omap_eq_of_section e a
  ext j
  rw [← (omap f).map_pow, ← (omap f).map_pow, centralCocycle_omap, r j (om _ _ j) 0 (by rw [mul_centralCocycle_eq_trace_commutator, pow_mul_comm]; simp)]; exact f.map_zero

@[simp] theorem centralCocycle_one_right : om a 1 = 0 := by simpa using centralCocycle_pow_pow a 1 0
@[simp] theorem centralCocycle_one_left : om 1 a = 0 := by simpa using centralCocycle_pow_pow a 0 1

def el (u : Fin n → R) : El n R := ⟨(Ot.of t).symm a, u⟩
theorem lieElement_map (u) : (el a u).map f = el (omap f a) fun j => f (u j) := rfl
variable (I) in
def Small : Prop := ∀ i l, ent i l a ∈ I
theorem Small.mul (h : Small I y) (a) : Small I (y * a) := fun _ _ => by rw [ent_mul]; exact sum_mem fun _ _ => I.mul_mem_right _ (I.mul_mem_left _ (h _ _))
theorem Small.left (h : Small I y) (a) : Small I (a * y) := fun _ _ => by rw [ent_mul]; exact sum_mem fun _ _ => I.mul_mem_left _ (h _ _)

theorem Small.det (h : Small I y) (sq : I * I = ⊥) {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → Fin (n + 1)} (inj : e.Injective) :
    ((Ot.mat t (1 + y)).submatrix e e).det = 1 + ∑ i, ent (e i) (e i) y := by
  obtain ⟨y, rfl⟩ := (Ot.of t).surjective y
  rw [_root_.map_add, _root_.map_one, submatrix_add, Pi.add_apply, Pi.add_apply, submatrix_one _ inj, det_one_add sq]
  · simp [Matrix.trace, toMat_apply]
  · exact fun i l => I.mul_mem_left (wt t _ _) (h (e i) (e l))

theorem Small.a_eq (h : Small I y) (sq : I * I = ⊥) (u j) : (el (1 + y) u).a t j = 1 + trj j y - t j * u j := by
  refine congrArg (· - t j * u j) ((h.det sq (Subtype.val_injective (p := fun i : Fin (n + 1) => j.1 < i.1))).trans ?_)
  rw [← Finset.sum_subtype {i : Fin (n + 1) | j.1 < i.1} (by simp) fun i => ent i i y, Finset.sum_filter]
  simp only [trj, LinearMap.sum_apply, LinearMap.smul_apply, past, smul_eq_mul, boole_mul]

theorem ext_a (r : ∀ j x y, t j * x = t j * y → x = y) {g h : El n R} (e : Ot.of t g.y = Ot.of t h.y) (k : ∀ j, g.a t j = h.a t j) : g = h :=
  have e := (Ot.of t).injective e
  El.ext e (funext fun j => r j _ _ (by simpa [El.a, e] using k j))

theorem Small.add {a b : Ot t} (ha : Small I a) (hb : Small I b) (sq : I * I = ⊥) {u v : Fin n → R} (hu : ∀ j, u j ∈ I) (hv : ∀ j, v j ∈ I) :
    groupLaw₂ t (el (1 + a) u) (el (1 + b) v) = el (1 + (a + b)) fun j => u j + v j := by
  obtain ⟨D, _, f, σ, s, rfl, e, r⟩ := generic t
  obtain ⟨⟨a, rfl, ea⟩, b, rfl, eb⟩ := exists_omap_eq_of_section e a, exists_omap_eq_of_section e b
  replace sq : I.map σ * I.map σ = ⊥ := by rw [← Ideal.map_mul, sq, Ideal.map_bot]
  replace ha : Small (I.map σ) a := fun i l => by rw [ea]; exact Ideal.mem_map_of_mem _ (ha i l)
  replace hb : Small (I.map σ) b := fun i l => by rw [eb]; exact Ideal.mem_map_of_mem _ (hb i l)
  have z {x y} (a : x ∈ I.map σ) (b : y ∈ I.map σ) : x * y = 0 := sq.le (Ideal.mul_mem_mul a b)
  have ab : a * b = 0 := ent_ext fun i l => by rw [ent_mul, _root_.map_zero]; exact Finset.sum_eq_zero fun _ _ => z (Ideal.mul_mem_left _ _ (ha _ _)) (hb _ _)
  have m {a : Ot s} (h : Small (I.map σ) a) {x} (k : x ∈ I) (j) : trj j a - s j * σ x ∈ I.map σ := by
    rw [trj, LinearMap.sum_apply]
    exact sub_mem (sum_mem fun i _ => Ideal.mul_mem_left _ _ (h i i)) (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ k))
  have : groupLaw₂ s (el (1 + a) fun j => σ (u j)) (el (1 + b) fun j => σ (v j)) = el (1 + (a + b)) fun j => σ (u j) + σ (v j) :=
    ext_a r (by simp [el, mul_add, add_mul, ab, add_assoc]) fun j => by
      rw [a_groupMul, ha.a_eq sq, hb.a_eq sq, Small.a_eq (y := a + b) (fun i l => add_mem (ha i l) (hb i l)) sq, _root_.map_add]
      linear_combination z (m ha (hu j) j) (m hb (hv j) j)
  simpa [map_groupMul, lieElement_map, e] using congrArg (El.map f) this

theorem Small.conj {b : Ot t} (hb : Small I b) (sq : I * I = ⊥) (a : Ot t) (v u) :
    groupLaw₂ t (el a v) (el (1 + b * a) u) = groupLaw₂ t (el (1 + a * b) fun j => u j + om a b j) (el a v) := by
  obtain ⟨D, _, f, σ, s, rfl, e, r⟩ := generic t
  obtain ⟨⟨a, rfl, -⟩, b, rfl, eb⟩ := exists_omap_eq_of_section e a, exists_omap_eq_of_section e b
  replace sq : I.map σ * I.map σ = ⊥ := by rw [← Ideal.map_mul, sq, Ideal.map_bot]
  replace hb : Small (I.map σ) b := fun i l => by rw [eb]; exact Ideal.mem_map_of_mem _ (hb i l)
  have k (v u) : groupLaw₂ s (el a v) (el (1 + b * a) u) = groupLaw₂ s (el (1 + a * b) fun j => u j + om a b j) (el a v) :=
    ext_a r (by simp [el, mul_add, add_mul, mul_assoc]) fun j => by rw [a_groupMul, a_groupMul, (hb.mul a).a_eq sq, (hb.left a).a_eq sq, mul_add, mul_centralCocycle_eq_trace_commutator]; ring
  simpa [map_groupMul, lieElement_map, e, centralCocycle_omap] using congrArg (El.map f) (k (σ ∘ v) (σ ∘ u))

def lieCoordinateEquiv : (Ot t × (Fin n → R)) ≃ₗ[R] Ι → R where
  toFun x := Sum.elim (fun c => ent c.1 c.2 x.1) x.2
  invFun m := (Ot.of t (.of fun i l => m (.inl (i, l))), fun j => m (.inr j))
  map_add' _ _ := by ext (_ | _) <;> simp
  map_smul' _ _ := by ext (_ | _) <;> simp
  left_inv _ := rfl
  right_inv _ := by ext (_ | _) <;> rfl
@[simp] theorem crd_apply_inl (x : Ot t × _) (c) : lieCoordinateEquiv x (.inl c) = ent c.1 c.2 x.1 := rfl
@[simp] theorem crd_apply_inr (x : Ot t × _) (j) : lieCoordinateEquiv x (.inr j) = x.2 j := rfl
theorem comp_lieCoord (u) : f ∘ lieCoordinateEquiv (a, u) = lieCoordinateEquiv (omap f a, f ∘ u) := by ext (_ | _) <;> rfl

theorem exists_eq_crd_mul_of_isUnit (h : IsUnit y) (m : Ι → R) : ∃ b u, m = lieCoordinateEquiv (b * y, u) := by
  obtain ⟨⟨a, u⟩, rfl⟩ := (lieCoordinateEquiv (t := t)).surjective m
  exact ⟨a * Ring.inverse y, u, by rw [Ring.inverse_mul_cancel_right _ _ h]⟩

def br : Ot t →ₗ[R] Ot t →ₗ[R] Ι → R :=
  (((LinearMap.mul R (Ot t) - (LinearMap.mul R (Ot t)).flip).compr₂ (.inl R _ (Fin n → R))) + om.compr₂ (.inr R (Ot t) _)).compr₂ lieCoordinateEquiv.toLinearMap
theorem bracket_eq_lieCoord : br a b = lieCoordinateEquiv (a * b - b * a, om a b) := by simp [br]
theorem bracket_mul_left : br (a * b) c = br a (b * c) + br b (c * a) := by ext (_ | _) <;> simp [bracket_eq_lieCoord, centralCocycle_mul_left, mul_assoc]

def adj (y : Ot t) : Matrix Ι Ι R := 1 + (br y ∘ₗ .mulRight R (Ring.inverse y) ∘ₗ .fst R _ _ ∘ₗ lieCoordinateEquiv.symm.toLinearMap).toMatrix'
theorem adj_apply (u) : adj y *ᵥ lieCoordinateEquiv (a, u) = lieCoordinateEquiv (a, u) + br y (a * Ring.inverse y) := by simp [adj, add_mulVec]
theorem adj_mulVec_eq_add_bracket (h : IsUnit y) (u) : adj y *ᵥ lieCoordinateEquiv (b * y, u) = lieCoordinateEquiv (b * y, u) + br y b := by rw [adj_apply, Ring.mul_inverse_cancel_right _ _ h]
theorem adj_mulVec_crd (h : IsUnit y) (u) : adj y *ᵥ lieCoordinateEquiv (b * y, u) = lieCoordinateEquiv (y * b, u + om y b) := by rw [adj_mulVec_eq_add_bracket _ h]; ext (_ | _) <;> simp [bracket_eq_lieCoord]

theorem adj_one : adj (1 : Ot t) = 1 := mulVec_injective <| funext fun m => by
  obtain ⟨b, u, rfl⟩ := exists_eq_crd_mul_of_isUnit (t := t) isUnit_one m
  rw [adj_mulVec_crd _ isUnit_one]; simp

theorem adj_mul (h : IsUnit y) (h' : IsUnit y') : adj (y * y') = adj y * adj y' := mulVec_injective <| funext fun m => by
  obtain ⟨b, u, rfl⟩ := exists_eq_crd_mul_of_isUnit (h.mul h') m
  rw [adj_mulVec_crd _ (h.mul h'), ← mulVec_mulVec, ← mul_assoc b, adj_mulVec_crd _ h', ← mul_assoc y', adj_mulVec_crd _ h, centralCocycle_mul_left, mul_assoc, add_right_comm, add_assoc]

theorem adj_map (h : IsUnit y) : (adj y).map f = adj (omap f y) := by
  have k (m : Ι → R) : f ∘ (adj y *ᵥ m) = adj (omap f y) *ᵥ (f ∘ m) := by
    obtain ⟨b, u, rfl⟩ := exists_eq_crd_mul_of_isUnit h m
    rw [adj_mulVec_crd _ h, comp_lieCoord, comp_lieCoord, _root_.map_mul, _root_.map_mul, adj_mulVec_crd _ (h.map _)]
    ext (_ | _) <;> simp [centralCocycle_omap]
  ext i l
  simpa [-Fintype.sum_sum_type, mulVec, dotProduct, Pi.single_apply] using congrFun (k (Pi.single l 1)) i

variable (t) in
def unit (i l : Fin (n + 1)) : Ot t := Ot.of t (single i l 1)
theorem ent_unit (a c i l) : ent a c (unit t i l) = if i = a then if l = c then 1 else 0 else 0 := by simp [unit, single_apply, ite_and]
theorem unit_mul (i m m' l) : unit t i m * unit t m' l = if m' = m then cst t i m l • unit t i l else 0 := ent_ext fun a c => by
  rw [ent_mul, Fintype.sum_eq_single m fun x ne => by simp [ent_unit, ne.symm]]
  by_cases e : m' = m <;> by_cases x : i = a <;> by_cases y : l = c <;> simp [ent_unit, e, x, y]
theorem centralCocycle_unit_left (i l j) : om (unit t i l) b j = ent l i b * coef t j i l := by simp [centralCocycle_apply, ent_unit]

theorem bracket_unit_diag_unit_of_ne {i l : Fin (n + 1)} (ne : i ≠ l) : br (unit t i i) (unit t i l) = Pi.single (.inl (i, l)) 1 := by
  ext (⟨a, c⟩ | j)
  · simp [bracket_eq_lieCoord, unit_mul, ne, ent_unit, Pi.single_apply, ite_and, eq_comm (a := a), eq_comm (a := c)]
  · simp [bracket_eq_lieCoord, centralCocycle_unit_left, ent_unit, ne.symm]

theorem bracket_unit_castSucc_succ (j : Fin n) : br (unit t j.succ j.castSucc) (unit t j.castSucc j.succ) =
    Pi.single (.inr j) 1 + t j • (Pi.single (.inl (j.succ, j.succ)) 1 - Pi.single (.inl (j.castSucc, j.castSucc)) 1) := by
  have w (t : Fin n → R) : wt t j.succ j.castSucc = t j := by
    rw [wt, Fintype.prod_eq_single j fun x ne => if_neg (by simp; omega)]; simp
  have w' (t : Fin n → R) := wt_of_le t j.castSucc_le_succ
  ext (⟨a, c⟩ | i)
  · simp [bracket_eq_lieCoord, unit_mul, cst_loop, w, w', ent_unit, Pi.single_apply, ite_and, eq_comm (a := a), eq_comm (a := c), mul_sub]
  · by_cases e : i = j
    · simp [bracket_eq_lieCoord, centralCocycle_unit_left, ent_unit, coef, cst_loop, w, w', past, e]
    have : (past i j.succ : R) = past i j.castSucc := if_congr (by simp; omega) rfl rfl
    simp [bracket_eq_lieCoord, centralCocycle_unit_left, coef, this, e]

end ArtinAllFields.GaloisLifts.LiftingRing.Lie
