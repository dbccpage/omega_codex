import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.Semisimplification
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
variable {E : Type} [Field E] {m n k : ℕ}
theorem matrix_ext_vecMul {X Y : Matrix (Fin m) (Fin n) E} (h : ∀ v, v ᵥ* X = v ᵥ* Y) : X = Y := by
  ext i j; simpa using congrFun (h (Pi.single i 1)) j
theorem exists_matrix_vecMul_eq_linearMap (f : (Fin m → E) →ₗ[E] (Fin n → E)) : ∃ X : Matrix (Fin m) (Fin n) E, ∀ v, v ᵥ* X = f v :=
  ⟨LinearMap.toMatrixRight' f, fun v => by rw [← toLinearMapRight'_apply]; simp⟩
def trC (C : Submodule E (Fin m → E)) (X : Matrix (Fin m) (Fin m) E) : E :=
  if h : ∀ v ∈ C, v ᵥ* X ∈ C then LinearMap.trace E C (X.vecMulLinear.restrict (p := C) (q := C) h) else 0
theorem traceOnSubmodule_mul_comm (C : Submodule E (Fin m → E)) (D : Submodule E (Fin n → E)) (X : Matrix (Fin m) (Fin n) E) (Y : Matrix (Fin n) (Fin m) E)
    (h1 : ∀ v ∈ C, v ᵥ* X ∈ D) (h2 : ∀ v ∈ D, v ᵥ* Y ∈ C) : trC C (X * Y) = trC D (Y * X) := by
  rw [trC, trC, dif_pos fun v hv => by simpa using h2 _ (h1 v hv), dif_pos fun v hv => by simpa using h1 _ (h2 v hv)]
  have := LinearMap.trace_comp_comm' (X.vecMulLinear.restrict (p := C) (q := D) h1) (Y.vecMulLinear.restrict (p := D) (q := C) h2)
  convert this using 2
  exacts [LinearMap.ext fun v => Subtype.ext (vecMul_vecMul v.1 X Y).symm, LinearMap.ext fun v => Subtype.ext (vecMul_vecMul v.1 Y X).symm]
theorem traceOnSubmodule_add (C : Submodule E (Fin m → E)) (X Y : Matrix (Fin m) (Fin m) E) (h1 : ∀ v ∈ C, v ᵥ* X ∈ C) (h2 : ∀ v ∈ C, v ᵥ* Y ∈ C) :
    trC C (X + Y) = trC C X + trC C Y := by
  rw [trC, trC, trC, dif_pos fun v hv => by simpa [vecMul_add] using C.add_mem (h1 v hv) (h2 v hv), dif_pos h1, dif_pos h2, ← map_add]
  congr 1; exact LinearMap.ext fun v => Subtype.ext (vecMul_add X Y v.1)
theorem traceOnSubmodule_congr (C : Submodule E (Fin m → E)) {X Y : Matrix (Fin m) (Fin m) E} (h : ∀ v ∈ C, v ᵥ* X = v ᵥ* Y) : trC C X = trC C Y := by
  unfold trC
  split_ifs with a b b
  · congr 1; exact LinearMap.ext fun v => Subtype.ext (h v v.2)
  · exact absurd (fun v hv => by simpa [← h v hv] using a v hv) b
  · exact absurd (fun v hv => by simpa [h v hv] using b v hv) a
  · rfl
theorem traceOnSubmodule_top (X : Matrix (Fin m) (Fin m) E) : trC ⊤ X = X.trace := by
  rw [trC, dif_pos fun _ _ => Submodule.mem_top, ← trace_transpose, ← trace_toLin'_eq]
  have := LinearMap.trace_comp_comm' ((⊤ : Submodule E (Fin m → E)).subtype) (X.vecMulLinear.codRestrict ⊤ fun _ => trivial)
  convert this using 2
  · rfl
  · exact LinearMap.ext fun v => mulVec_transpose X v
def IsRowBasis (U : Matrix (Fin k) (Fin m) E) (C : Submodule E (Fin m → E)) : Prop := (∃ U' : Matrix (Fin m) (Fin k) E, U * U' = 1) ∧ ∀ v, v ∈ C ↔ ∃ y, y ᵥ* U = v
theorem rowBasis_iff_linearIndependent_and_span_eq {U : Matrix (Fin k) (Fin m) E} {C : Submodule E (Fin m → E)} : IsRowBasis U C ↔ LinearIndependent E U ∧ Submodule.span E (Set.range U) = C := by
  refine and_congr ?_ ?_
  · rw [show LinearIndependent E U ↔ _ from vecMul_injective_iff.symm]
    refine ⟨fun ⟨U', h⟩ x y (e : x ᵥ* U = y ᵥ* U) => by simpa [h] using congrArg (· ᵥ* U') e, fun h => ?_⟩
    obtain ⟨r, hr⟩ := U.vecMulLinear.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
    obtain ⟨U', h'⟩ := exists_matrix_vecMul_eq_linearMap r
    exact ⟨U', matrix_ext_vecMul fun v => by simpa [← h'] using LinearMap.congr_fun hr v⟩
  · rw [show Submodule.span E (Set.range U) = _ from (range_vecMulLinear U).symm, eq_comm, Submodule.ext_iff]; rfl
theorem IsRowBasis.rank {U : Matrix (Fin k) (Fin m) E} {C : Submodule E (Fin m → E)} (h : IsRowBasis U C) : Module.finrank E C = k := by
  obtain ⟨h', rfl⟩ := rowBasis_iff_linearIndependent_and_span_eq.1 h
  simpa using finrank_span_eq_card h'
theorem IsRowBasis.inj {U : Matrix (Fin k) (Fin m) E} {C : Submodule E (Fin m → E)} (h : IsRowBasis U C) {x y} (e : x ᵥ* U = y ᵥ* U) : x = y := by
  obtain ⟨U', h⟩ := h.1; simpa [h] using congrArg (· ᵥ* U') e
theorem IsRowBasis.trD {U : Matrix (Fin k) (Fin m) E} {C C' : Submodule E (Fin m → E)} (h : IsRowBasis U C) {X : Matrix _ _ E} {Y : Matrix (Fin k) (Fin k) E} (e : Y * U = U * X) {D : Submodule E (Fin k → E)}
    (hC : C' ≤ C) (hD : ∀ y, y ∈ D ↔ y ᵥ* U ∈ C') (hY : ∀ y ∈ D, y ᵥ* Y ∈ D) : trC C' X = trC D Y := by
  obtain ⟨U', h'⟩ := h.1
  rw [traceOnSubmodule_congr C' (Y := U' * (Y * U)), traceOnSubmodule_mul_comm C' D, Matrix.mul_assoc, h', Matrix.mul_one]
  · intro v hv; obtain ⟨y, rfl⟩ := (h.2 v).1 (hC hv); simpa [h', hD] using hv
  · intro y hy; simpa [hD] using hY y hy
  · intro v hv; obtain ⟨y, rfl⟩ := (h.2 v).1 (hC hv); simp [← Matrix.mul_assoc, h', e]
theorem IsRowBasis.tr {U : Matrix (Fin k) (Fin m) E} {C : Submodule E (Fin m → E)} (h : IsRowBasis U C) {X : Matrix _ _ E} {Y : Matrix (Fin k) (Fin k) E} (e : Y * U = U * X) : trC C X = Y.trace := by
  rw [h.trD e le_rfl (D := ⊤) (fun y => by simpa using (h.2 _).2 ⟨y, rfl⟩) (fun _ _ => trivial), traceOnSubmodule_top]
theorem split (W W' : Submodule E (Fin m → E)) (h : IsCompl W W') : ∃ (a b : ℕ) (I : Matrix (Fin a) (Fin m) E) (I' : Matrix (Fin m) (Fin a) E)
    (P : Matrix (Fin m) (Fin b) E) (P' : Matrix (Fin b) (Fin m) E), I * I' = 1 ∧ P' * P = 1 ∧ I' * I + P * P' = 1 ∧ (∀ x, x ᵥ* I ∈ W) ∧ (∀ x, x ᵥ* P' ∈ W') ∧
      (∀ v ∈ W, v ᵥ* P = 0) ∧ ∀ v ∈ W', v ᵥ* I' = 0 := by
  let e := (Module.finBasis E W).equivFun
  let e' := (Module.finBasis E W').equivFun
  obtain ⟨I, hI⟩ := exists_matrix_vecMul_eq_linearMap (W.subtype ∘ₗ e.symm.toLinearMap)
  obtain ⟨I', hI'⟩ := exists_matrix_vecMul_eq_linearMap (e.toLinearMap ∘ₗ W.projectionOnto W' h)
  obtain ⟨P', hP'⟩ := exists_matrix_vecMul_eq_linearMap (W'.subtype ∘ₗ e'.symm.toLinearMap)
  obtain ⟨P, hP⟩ := exists_matrix_vecMul_eq_linearMap (e'.toLinearMap ∘ₗ W'.projectionOnto W h.symm)
  refine ⟨_, _, I, I', P, P', matrix_ext_vecMul fun v => ?_, matrix_ext_vecMul fun v => ?_, matrix_ext_vecMul fun v => ?_, fun x => ?_, fun x => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [← vecMul_vecMul, hI, hI']; simp
  · rw [← vecMul_vecMul, hP', hP]; simp
  · rw [vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul, hI, hI', hP', hP]
    simpa using Submodule.projection_add_projection_eq_self h v
  · rw [hI]; simp
  · rw [hP']; simp
  · rw [hP]; simp [hv]
  · rw [hI']; simp [hv]
theorem eig {X : Matrix (Fin m) (Fin m) E} {x : E} : x ∈ X.charpoly.roots ↔ ∃ v ≠ 0, v ᵥ* X = x • v := by
  rw [Polynomial.mem_roots X.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_vecMul_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [vecMul_sub, sub_eq_zero, eq_comm]
  have : v ᵥ* scalar (Fin m) x = x • v := by ext; simp [mul_comm]
  rw [this]
theorem burnside_span_range_eq_top_of_irreducible [IsAlgClosed E] {G : Type} [Group G] (ρ : G →* Matrix (Fin m) (Fin m) E) (hm : 1 ≤ m)
    (h : ∀ N : Submodule E (Fin m → E), (∀ g, ∀ x ∈ N, x ᵥ* ρ g ∈ N) → N = ⊥ ∨ N = ⊤) : Submodule.span E (Set.range ρ) = ⊤ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let R : G →* Module.End E (Fin m → E) := ⟨⟨fun g => (ρ g⁻¹).vecMulLinear, by ext; simp⟩, fun a b => LinearMap.ext fun v => by simp⟩
  have h1 := TraceDivisibilityCharacters.KOfA.burnside_span_range_eq_top R fun N hN => h N fun g x hx => by simpa [R] using hN g⁻¹ x hx
  rw [eq_top_iff]
  intro X _
  have h2 : ∀ f ∈ Submodule.span E (Set.range R), ∃ Y ∈ Submodule.span E (Set.range ρ), ∀ v, v ᵥ* Y = f v := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact ⟨_, Submodule.subset_span ⟨g⁻¹, rfl⟩, fun _ => rfl⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ a b => obtain ⟨Y, a, a'⟩ := a; obtain ⟨Z, b, b'⟩ := b; exact ⟨Y + Z, add_mem a b, by simp [vecMul_add, a', b']⟩
    | smul c x _ a => obtain ⟨Y, a, a'⟩ := a; exact ⟨c • Y, Submodule.smul_mem _ _ a, by simp [vecMul_smul, a']⟩
  obtain ⟨Y, a, b⟩ := h2 X.vecMulLinear (h1 ▸ trivial)
  rwa [← matrix_ext_vecMul (X := Y) (Y := X) b]
theorem irr {s : Set (Matrix (Fin m) (Fin m) E)} (hs : Submodule.span E s = ⊤) (N : Submodule E (Fin m → E)) (h : ∀ X ∈ s, ∀ x ∈ N, x ᵥ* X ∈ N) : N = ⊥ ∨ N = ⊤ := by
  rw [or_iff_not_imp_left, eq_top_iff]
  intro h0 w _
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have h2 : ∀ X ∈ Submodule.span E s, v ᵥ* X ∈ N := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx => exact h _ hx _ hv
    | zero => simp
    | add x y _ _ a b => simpa [vecMul_add] using add_mem a b
    | smul c x _ a => simpa [vecMul_smul] using N.smul_mem c a
  obtain ⟨f, hf⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule E (Fin m → E)) →ₗ[E] (Fin m → E)) (by simpa using h0) w
  obtain ⟨X, hX⟩ := exists_matrix_vecMul_eq_linearMap f
  rw [← hf.2, ← hX]; exact h2 X (hs ▸ trivial)
theorem scal {s : Set (Matrix (Fin m) (Fin m) E)} (hs : Submodule.span E s = ⊤) (Y : Matrix (Fin m) (Fin m) E) (h : ∀ X ∈ s, X * Y = Y * X) : ∃ c : E, Y = c • 1 := by
  have h2 : ∀ X ∈ Submodule.span E s, X * Y = Y * X := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx => exact h _ hx
    | zero => simp
    | add x y _ _ a b => simp [add_mul, mul_add, a, b]
    | smul c x _ a => simp [a]
  obtain ⟨c, hc⟩ := (mem_range_scalar_iff_commute_single' (M := Y)).2 fun i j => h2 _ (hs ▸ trivial)
  exact ⟨c, by rw [← hc, scalar_apply, smul_one_eq_diagonal]⟩
end PadicSections.G.FunctionFieldLanglands.GenericPurity
