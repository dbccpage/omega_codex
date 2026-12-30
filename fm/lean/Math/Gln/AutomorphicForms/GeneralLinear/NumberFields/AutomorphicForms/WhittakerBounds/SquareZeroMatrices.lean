import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
section
variable {R : Type} [CommRing R] {M n : ℕ}
def el (Z : Matrix (Fin M) (Fin M) R) : GL (Fin M) R :=
  if h : Z * Z = 0 then ⟨1 + Z, 1 - Z, by simp [add_mul, mul_sub, h], by simp [mul_add, sub_mul, h]⟩ else 1
def HasEntriesSupportedIn (E : ℕ → ℕ → Prop) (Z : Matrix (Fin M) (Fin M) R) : Prop := ∀ a b : Fin M, ¬E a b → Z a b = 0
def maskedMatrix (E : ℕ → ℕ → Prop) (x : Fin M × Fin M → R) : Matrix (Fin M) (Fin M) R := of fun a b => if E a b then x (a, b) else 0
def bv (q : ℕ) : Fin M → R := fun a => if a.val = q then 1 else 0
def rw (q : ℕ) (x : Fin n → R) : Matrix (Fin M) (Fin M) R := vecMulVec (bv q) (inc R M n *ᵥ x)
def cl (p : ℕ) (z : Fin n → R) : Matrix (Fin M) (Fin M) R := vecMulVec (inc R M n *ᵥ z) (bv p)
variable {Z W : Matrix (Fin M) (Fin M) R} {E E' : ℕ → ℕ → Prop}
theorem onePlus_val (h : Z * Z = 0) : (el Z).val = 1 + Z := by rw [el, dif_pos h]
theorem onePlus_inv (h : Z * Z = 0) : (el Z).inv = 1 - Z := by rw [el, dif_pos h]
theorem onePlus_zero : el (0 : Matrix (Fin M) (Fin M) R) = 1 := Units.ext (by rw [onePlus_val (by simp)]; simp)
theorem HasEntriesSupportedIn.mono (h : HasEntriesSupportedIn E Z) (e : ∀ a b, E a b → E' a b) : HasEntriesSupportedIn E' Z := fun a b c => h a b fun d => c (e _ _ d)
theorem HasEntriesSupportedIn.add (h : HasEntriesSupportedIn E Z) (h' : HasEntriesSupportedIn E W) : HasEntriesSupportedIn E (Z + W) := fun a b c => by simp [h a b c, h' a b c]
theorem HasEntriesSupportedIn.mul {F : ℕ → ℕ → Prop} (h : HasEntriesSupportedIn E Z) (h' : HasEntriesSupportedIn E' W) (e : ∀ a b c, E a b → E' b c → F a c) : HasEntriesSupportedIn F (Z * W) := fun a c d => by
  rw [mul_apply]; refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h1 : E a b
  · rw [h' b c fun h2 => d (e _ _ _ h1 h2), mul_zero]
  · rw [h a b h1, zero_mul]
theorem HasEntriesSupportedIn.zero (h : HasEntriesSupportedIn E Z) (h' : HasEntriesSupportedIn E' W) (e : ∀ a b c, E a b → E' b c → False) : Z * W = 0 := by
  ext a b; exact h.mul h' e a b id
theorem HasEntriesSupportedIn.map {R' F : Type} [CommRing R'] [FunLike F R R'] [ZeroHomClass F R R'] (f : F) (h : HasEntriesSupportedIn E Z) : HasEntriesSupportedIn E (Z.map f) := fun a b c => by simp [h a b c]
theorem supported_mask (E) (x : Fin M × Fin M → R) : HasEntriesSupportedIn E (maskedMatrix E x) := fun a b c => by simp [maskedMatrix, c]
theorem HasEntriesSupportedIn.maskedMatrix_eq_self_of_supported (h : HasEntriesSupportedIn E Z) : maskedMatrix E (fun p => Z p.1 p.2) = Z := by
  ext a b; by_cases c : E a b <;> simp [RootExchange₄.maskedMatrix, c, h a b]
theorem mask_add₂ (x y : Fin M × Fin M → R) : maskedMatrix E (x + y) = maskedMatrix E x + maskedMatrix E y := by
  ext a b; by_cases c : E a b <;> simp [maskedMatrix, c]
def IsSquareZeroPattern (E : ℕ → ℕ → Prop) : Prop := ∀ a b c, E a b → E b c → False
theorem onePlus_add₂ (e : IsSquareZeroPattern E) (h : HasEntriesSupportedIn E Z) (h' : HasEntriesSupportedIn E W) : el (Z + W) = el Z * el W := Units.ext (by
  rw [Units.val_mul, onePlus_val (h.zero h e), onePlus_val (h'.zero h' e), onePlus_val ((h.add h').zero (h.add h') e)]
  simp [add_mul, mul_add, h.zero h' e, add_assoc])
theorem onePlus_comm (e : IsSquareZeroPattern E) (h : HasEntriesSupportedIn E Z) (h' : HasEntriesSupportedIn E W) : el Z * el W = el W * el Z := by rw [← onePlus_add₂ e h h', ← onePlus_add₂ e h' h, add_comm]
theorem mul_el_eq_el_mul_of_intertwine (u : GL (Fin M) R) (h : Z * Z = 0) (h' : W * W = 0) (e : u.val * Z = W * u.val) : u * el Z = el W * u := Units.ext (by
  rw [Units.val_mul, Units.val_mul, onePlus_val h, onePlus_val h', mul_add, add_mul, e]; simp)
theorem mul_el_eq_el_mul_el_mul (u : GL (Fin M) R) (e : IsSquareZeroPattern E) (h : HasEntriesSupportedIn E Z) (h' : HasEntriesSupportedIn E ((u.val - 1) * Z)) (h0 : Z * (u.val - 1) = 0) : u * el Z = el ((u.val - 1) * Z) * (el Z * u) := by
  rw [← mul_assoc, ← onePlus_add₂ e h' h]
  refine mul_el_eq_el_mul_of_intertwine u (h.zero h e) ((h'.add h).zero (h'.add h) e) ?_
  have : Z * u.val = Z := by rwa [mul_sub, mul_one, sub_eq_zero] at h0
  rw [add_mul, mul_assoc, this, sub_mul]; simp
theorem onePlus_map {R' : Type} [CommRing R'] (f : R →+* R') (h : Z * Z = 0) : GeneralLinearGroup.map f (el Z) = el (Z.map f) := Units.ext (by
  rw [onePlus_val (by rw [← Matrix.map_mul, h]; simp)]
  show (el Z).val.map f = _
  rw [onePlus_val h, Matrix.map_add _ (map_add f)]; simp)
theorem emb_el_eq_el_map {R' : Type} [CommRing R'] (f : R →ₙ+* R') (h : Z * Z = 0) : emb f (el Z) = el (Z.map f) := Units.ext (by
  rw [onePlus_val (by rw [← Matrix.map_mul, h]; simp)]
  show 1 + ((el Z).val - 1).map f = _
  rw [onePlus_val h, add_sub_cancel_left])
theorem continuous_onePlus {X : Type} [TopologicalSpace X] [TopologicalSpace R] [IsTopologicalRing R] {Z : X → Matrix (Fin M) (Fin M) R} (c : Continuous Z) (e : IsSquareZeroPattern E)
    (h : ∀ x, HasEntriesSupportedIn E (Z x)) : Continuous fun x => el (Z x) := by
  rw [Units.continuous_iff]
  exact ⟨(continuous_const.add c).congr fun x => (onePlus_val ((h x).zero (h x) e)).symm, (continuous_const.sub c).congr fun x => (onePlus_inv ((h x).zero (h x) e)).symm⟩
theorem continuous_mask [TopologicalSpace R] : Continuous (maskedMatrix E : (Fin M × Fin M → R) → _) := continuous_matrix fun a b => by
  by_cases c : E a b <;> simp only [maskedMatrix, of_apply, c, if_true, if_false] <;> fun_prop
theorem qs_el_of_row_lt {p : ℕ} (e : IsSquareZeroPattern E) (h : HasEntriesSupportedIn E Z) (e' : ∀ a b, E a b → a < p) : IsUnipotentFromRow p (el Z) := fun a b c _ => by
  rw [onePlus_val (h.zero h e), Matrix.add_apply, h a b fun d => absurd (e' _ _ d) (by omega), add_zero, one_apply]
theorem inc_ap (x : Fin n → R) (b : Fin M) : (inc R M n *ᵥ x) b = if h : b.val < n then x ⟨b, h⟩ else 0 := by
  simp only [mulVec, dotProduct, inc, of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨b, h⟩ (fun c _ d => if_neg fun e => d (Fin.ext e.symm)) (by simp), if_pos rfl]
  · exact Finset.sum_eq_zero fun c _ => if_neg (by omega)
theorem rw_ap (q) (x : Fin n → R) (a b : Fin M) : rw q x a b = if h : a.val = q ∧ b.val < n then x ⟨b, h.2⟩ else 0 := by
  by_cases h : a.val = q <;> simp [rw, vecMulVec_apply, bv, inc_ap, h]
theorem cl_ap (q) (x : Fin n → R) (a b : Fin M) : cl q x a b = if h : b.val = q ∧ a.val < n then x ⟨a, h.2⟩ else 0 := by
  by_cases h : b.val = q <;> simp [cl, vecMulVec_apply, bv, inc_ap, h]
theorem supported_rowMatrix (q) (x : Fin n → R) : HasEntriesSupportedIn (M := M) (fun a b => a = q ∧ b < n) (rw q x) := fun a b c => by rw [rw_ap, dif_neg c]
theorem supported_columnMatrix (q) (x : Fin n → R) : HasEntriesSupportedIn (M := M) (fun a b => b = q ∧ a < n) (cl q x) := fun a b c => by rw [cl_ap, dif_neg c]
theorem rw_map {R' F : Type} [CommRing R'] [FunLike F R R'] [ZeroHomClass F R R'] (f : F) (q) (x : Fin n → R) : (rw (M := M) q x).map f = rw q (f ∘ x) := by
  ext a b; simp only [map_apply, rw_ap]; split_ifs <;> simp
theorem cl_map {R' F : Type} [CommRing R'] [FunLike F R R'] [ZeroHomClass F R R'] (f : F) (q) (x : Fin n → R) : (cl (M := M) q x).map f = cl q (f ∘ x) := by
  ext a b; simp only [map_apply, cl_ap]; split_ifs <;> simp
theorem mask_map₂ {R' F : Type} [CommRing R'] [FunLike F R R'] [ZeroHomClass F R R'] (f : F) (x : Fin M × Fin M → R) : (maskedMatrix E x).map f = maskedMatrix E (f ∘ x) := by
  ext a b; simp only [map_apply, maskedMatrix, of_apply]; split_ifs <;> simp
variable {q : ℕ} (hq : n ≤ q)
include hq
theorem ab_rw : IsSquareZeroPattern fun a b => a = q ∧ b < n := fun a b c => by omega
theorem ab_cl : IsSquareZeroPattern fun a b => b = q ∧ a < n := fun a b c => by omega
theorem rw_sq (x : Fin n → R) : rw (M := M) q x * rw q x = 0 := (supported_rowMatrix q x).zero (supported_rowMatrix q x) (ab_rw hq)
theorem cl_sq (x : Fin n → R) : cl (M := M) q x * cl q x = 0 := (supported_columnMatrix q x).zero (supported_columnMatrix q x) (ab_cl hq)
theorem rw_add (x y : Fin n → R) : el (rw (M := M) q (x + y)) = el (rw q x) * el (rw q y) := by
  rw [← onePlus_add₂ (ab_rw hq) (supported_rowMatrix q x) (supported_rowMatrix q y), rw, mulVec_add, vecMulVec_add]; rfl
theorem cl_add (x y : Fin n → R) : el (cl (M := M) q (x + y)) = el (cl q x) * el (cl q y) := by
  rw [← onePlus_add₂ (ab_cl hq) (supported_columnMatrix q x) (supported_columnMatrix q y), cl, mulVec_add, add_vecMulVec]; rfl
theorem rw_cont [TopologicalSpace R] [IsTopologicalRing R] : Continuous fun x : Fin n → R => el (rw (M := M) q x) :=
  continuous_onePlus (by unfold rw; fun_prop) (ab_rw hq) (supported_rowMatrix q)
theorem cl_cont [TopologicalSpace R] [IsTopologicalRing R] : Continuous fun x : Fin n → R => el (cl (M := M) q x) :=
  continuous_onePlus (by unfold cl; fun_prop) (ab_cl hq) (supported_columnMatrix q)
theorem transpose_inclusion_mulVec_basis : (inc R M n)ᵀ *ᵥ bv q = 0 := by
  ext a; rw [mulVec, dotProduct]; refine Finset.sum_eq_zero fun b _ => ?_
  simp only [inc, bv, transpose_apply, of_apply]
  split_ifs <;> first | omega | simp
theorem up_cl (h : n ≤ M) (g : GL (Fin n) R) (z) : up h g * el (cl q z) = el (cl q (g.val *ᵥ z)) * up h g := by
  refine mul_el_eq_el_mul_of_intertwine _ (cl_sq hq _) (cl_sq hq _) ?_
  rw [show (up h g).val = 1 + inc R M n * (g.val - 1) * (inc R M n)ᵀ from rfl]
  rw [cl, cl, mul_vecMulVec, vecMulVec_mul, vecMul_add, add_mulVec, ← vecMul_vecMul, ← vecMul_vecMul, ← mulVec_transpose (inc R M n), transpose_inclusion_mulVec_basis hq, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, inc_mul h]
  simp [Matrix.mul_sub, sub_mulVec]
theorem up_rw (h : n ≤ M) (g : GL (Fin n) R) (x) : up h g * el (rw q (x ᵥ* g.val)) = el (rw q x) * up h g := by
  refine mul_el_eq_el_mul_of_intertwine _ (rw_sq hq _) (rw_sq hq _) ?_
  rw [show (up h g).val = 1 + inc R M n * (g.val - 1) * (inc R M n)ᵀ from rfl]
  rw [rw, rw, mul_vecMulVec, vecMulVec_mul, vecMul_add, add_mulVec, ← mulVec_mulVec _ (_ * _), transpose_inclusion_mulVec_basis hq, ← vecMul_transpose, ← vecMul_transpose (inc R M n) x,
    vecMul_vecMul x _ (_ * _ * _), ← Matrix.mul_assoc, ← Matrix.mul_assoc, inc_mul h]
  simp [Matrix.sub_mul, vecMul_sub]
  rw [← vecMul_vecMul, vecMul_transpose]
omit hq in
theorem rw_cl (h : n ≤ M) {a b : Fin M} (x z : Fin n → R) : (rw (M := M) a.val x * cl (M := M) b.val z) a b = x ⬝ᵥ z := by
  rw [rw, cl, vecMulVec_mul_vecMulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, inc_mul h]
  simp [vecMulVec_apply, bv]
end

end RootExchange₄
end GeneralLinearForms.Growth
