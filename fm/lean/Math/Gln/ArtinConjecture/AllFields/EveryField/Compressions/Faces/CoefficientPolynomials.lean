import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.CoefficientPairDefs
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open MonoidAlgebra
variable {A B R Q : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing Q] {M M' : Type*} [Monoid M] [Monoid M'] {x : A →+* R} {v c : M → R} {F G : A[M]}
set_option linter.unusedSectionVars false

@[simp] theorem lin_zero : lin x v 0 = 0 := by simp [lin]
@[simp] theorem lin_single (T a) : lin x v (single T a) = x a * v T := by simp [lin]
@[simp] theorem lin_add : lin x v (F + G) = lin x v F + lin x v G := by simp [lin, Finsupp.sum_add_index', add_mul]
@[simp] theorem lin_sub : lin x v (F - G) = lin x v F - lin x v G := by rw [eq_sub_iff_add_eq, ← lin_add, sub_add_cancel]
@[simp] theorem lin_smul (a : A) : lin x v (a • F) = x a * lin x v F := by induction F using induction_linear <;> simp [*, mul_add, mul_assoc]
theorem lin_map (f : B →+* A) (F : B[M]) : lin x v (mapRingHom M f F) = lin (x.comp f) v F := by induction F using induction_linear <;> simp [*]
theorem map_lin (f : R →+* Q) : f (lin x v F) = lin (f.comp x) (f ∘ v) F := by simp [lin, map_finsuppSum]
theorem lin_mul (h : ∀ a b, v (a * b) = v a * v b) : lin x v (F * G) = lin x v F * lin x v G := by
  induction F using induction_linear with
  | single => induction G using induction_linear <;> simp [*, mul_add, mul_mul_mul_comm]
  | _ => simp [*, add_mul]
theorem lin_num {t : M → A} {u} (h : ∀ T, u * v T = x (t T)) (F) : u * lin x v F = x (lin (.id A) t F) := by
  simp [lin, map_finsuppSum, Finsupp.mul_sum, ← h, mul_left_comm]

variable (x v F) in
def Kills : Prop := ∀ X Y, lin x (fun T => v (X * T * Y)) F = 0

theorem kills_iff : Kills x v F ↔ ∀ X Y, lin x v (X * F * Y) = 0 := by
  have k (X Y a b) : lin x v (single X a * F * single Y b) = x a * x b * lin x (fun T => v (X * T * Y)) F := by
    induction F using induction_linear <;> simp [*, mul_add, add_mul]; ring
  refine ⟨fun h X Y => ?_, fun h X Y => by simpa [k] using h (single X 1) (single Y 1)⟩
  unfold Kills at h
  induction X using induction_linear with
  | single => induction Y using induction_linear <;> simp [*, mul_add]
  | _ => simp [*, add_mul]

theorem Kills.map (h : Kills x v F) (f : R →+* Q) : Kills (f.comp x) (f ∘ v) F := fun X Y => (map_lin f).symm.trans ((congrArg f (h X Y)).trans f.map_zero)
theorem Kills.of_map {f : R →+* Q} (i : Function.Injective f) (h : Kills (f.comp x) (f ∘ v) F) : Kills x v F := fun X Y =>
  (map_eq_zero_iff f i).1 ((map_lin f).trans (h X Y))
theorem Kills.of_sum (h : Kills x v F) {ι : Type*} [Fintype ι] (e : ι → R) (l : ι → M) {u} (un : IsUnit u)
    (eq : ∀ T, u * c T = ∑ i, ∑ k, e i * e k * v (l i * T * l k)) : Kills x c F := fun X Y => by
  have (F : A[M]) : u * lin x (fun T => c (X * T * Y)) F = ∑ i, ∑ k, e i * e k * lin x (fun T => v (l i * X * T * (Y * l k))) F := by
    induction F using induction_linear with
    | zero => simp
    | add _ _ a b => simp only [lin_add, mul_add, a, b, Finset.sum_add_distrib]
    | single T a => simp only [lin_single]; rw [mul_left_comm, eq]; simp only [Finset.mul_sum, mul_assoc, mul_left_comm (x a)]
  simpa [h _ _, un.mul_right_eq_zero] using this F

theorem kills_thin {g T : A[M]} {a b : A} (un : IsUnit (lin x v g)) (th : ∀ X Y, lin x v (X * g * Y) * lin x v g = lin x v (X * g) * lin x v (g * Y))
    (e : x a * lin x v (g * T * g) = x b * lin x v (g * g)) : Kills x v (a • (g * T * g) - b • (g * g)) := kills_iff.2 fun X Y => by
  have k (T) : lin x v (X * (g * T * g) * Y) * lin x v g ^ 2 = lin x v (X * g) * lin x v (g * Y) * lin x v (g * T * g) := by
    have a := th X (T * g * Y); have b := th (g * T) Y
    simp only [mul_assoc (G := A[M])] at a b ⊢
    linear_combination lin x v g * a + lin x v (X * g) * b
  have k1 := k 1
  rw [mul_one] at k1
  rw [← (un.pow 2).mul_left_eq_zero]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, lin_sub, lin_smul]
  linear_combination x a * k T - x b * k1 + lin x v (X * g) * lin x v (g * Y) * e

def wrap (v : M → R) (K : R) (g : R[M]) (T : M) : R := K * lin (.id R) v (g * single T 1 * g)
theorem lin_wrap_eq_mul_lin (K g) : lin x (wrap v K g) F = K * lin (.id R) v (g * mapRingHom M x F * g) := by
  induction F using induction_linear with
  | single T a => rw [lin_single, wrap, mapRingHom_single, show single T (x a) = x a • single T (1 : R) by simp, mul_smul_comm, smul_mul_assoc, lin_smul, mul_left_comm]; rfl
  | _ => simp [*, mul_add, add_mul]

section
variable {g : A[M]} {a : M → A} {u : A} (h : ∀ T, Kills x v (u • (g * single T 1 * g) - a T • (g * g)))
include h
theorem exists_wrap_eq_of_isUnit_lin (un : IsUnit (lin x v (g * g))) : ∃ K, ∀ T, wrap v K (mapRingHom M x g) T = x (a T) := by
  obtain ⟨i, e⟩ := un.exists_left_inv
  refine ⟨i * x u, fun T => ?_⟩
  have k := h T 1 1
  have m := lin_map (x := .id R) (v := v) x (g * single T 1 * g)
  simp only [mul_one, one_mul, lin_sub, lin_smul, map_mul, mapRingHom_single, map_one, RingHom.id_comp] at k m
  rw [wrap, m]; linear_combination i * k + x (a T) * e

theorem wrap_mul (un : IsUnit (x u)) (K E) : ∃ K', ∀ T, wrap v K (mapRingHom M x g * E * mapRingHom M x g) T = K' * x (a T) := by
  obtain ⟨i, e⟩ := un.exists_left_inv
  have sm (a : A) (F : A[M]) : mapRingHom M x (a • F) = x a • mapRingHom M x F := by ext; simp
  refine ⟨i * wrap v K (mapRingHom M x g * E * mapRingHom M x g) 1, fun T => ?_⟩
  have k := (kills_iff (x := .id R) (v := v)).1 (fun X Y => (lin_map x _).trans (h T X Y)) (mapRingHom M x g * E) (E * mapRingHom M x g)
  simp only [wrap, ← one_def, mul_one, map_sub, sm, map_mul, mapRingHom_single, map_one, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, lin_sub, lin_smul,
    RingHom.id_apply, mul_assoc (G := R[M])] at k ⊢
  refine un.mul_left_cancel ?_
  rw [mul_assoc i, ← mul_assoc _ i, mul_comm _ i, e]; linear_combination K * k
end

structure Partners (y : A →+* Q) (𝔭 : Ideal A) (v' : M' → Q) (v : M → Q) where
  H : Subalgebra Q (Q[M'] × Q[M])
  eq : ∀ z ∈ H, lin (.id Q) v' z.1 = lin (.id Q) v z.2
  left : ∀ F', ∃ F, (F', F) ∈ H
  right : ∀ T, ∃ c ∉ 𝔭, ∃ F, (mapRingHom M' y F, single T (y c)) ∈ H

theorem Glue.partners {𝔭} {v' : M' → R} (Γ : Glue x 𝔭 v' v) (j : R →+* Q) {y} (e : j.comp x = y) (un : ∀ c ∉ 𝔭, IsUnit (y c)) :
    ∃ P : Partners y 𝔭 (j ∘ v') (j ∘ v), ∀ z ∈ P.H, ∀ K, Γ.Pair y (wrap (j ∘ v') K z.1) (wrap (j ∘ v) K z.2) := by
  let φ := (mapRingHom M' y).prodMap (mapRingHom M y)
  let H := Algebra.adjoin Q (Γ.G.toSubmonoid.map φ : Set (Q[M'] × Q[M]))
  have mem {z} (h : z ∈ Γ.G) : (mapRingHom M' y z.1, mapRingHom M y z.2) ∈ H := Algebra.subset_adjoin ⟨z, h, rfl⟩
  have eq (z) (h : z ∈ H) : lin (.id Q) (j ∘ v') z.1 = lin (.id Q) (j ∘ v) z.2 := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at h
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨z, h, rfl⟩ := h; simpa [φ, lin_map, map_lin, e] using congrArg j (Γ.eq z h)
    | zero => simp
    | add _ _ _ _ a b => simp [a, b]
    | smul _ _ _ a => simp [a]
  refine ⟨⟨H, eq, fun F => ?_, fun T => have ⟨c, hc, F, h⟩ := Γ.right T; ⟨c, hc, F, by simpa using mem h⟩⟩, fun z h K w hw => ?_⟩
  · induction F using induction_linear with
    | zero => exact ⟨0, H.zero_mem⟩
    | add _ _ a b => exact ⟨_, H.add_mem a.choose_spec b.choose_spec⟩
    | single T a =>
      obtain ⟨c, hc, F, h⟩ := Γ.left T
      obtain ⟨a, rfl⟩ := (un c hc).dvd (a := a)
      exact ⟨a • mapRingHom M y F, by simpa [mul_comm] using H.smul_mem (mem h) a⟩
  · rw [lin_wrap_eq_mul_lin, lin_wrap_eq_mul_lin]; exact congrArg _ (eq _ (H.mul_mem (H.mul_mem h (mem hw)) h))

theorem Partners.exists_free {𝔭 : Ideal A} (q : 𝔭.IsPrime) {y : R →+* Q} {v' : M' → Q} {v : M → Q} (P : Partners (y.comp x) 𝔭 v' v) (N : Subring R) (hx : ∀ a, x a ∈ N)
    (σ : B →+* R) (g : B[M]) (h : ∀ T, σ (g.coeff T) ∈ N) :
    ∃ c ∉ 𝔭, ∃ F : R[M'], (∀ T, F.coeff T ∈ N) ∧ (mapRingHom M' y F, y (x c) • mapRingHom M (y.comp σ) g) ∈ P.H := by
  rw [← g.sum_coeff_single]
  refine Finset.sum_induction _ (fun g => ∃ c ∉ 𝔭, ∃ F : R[M'], (∀ T, F.coeff T ∈ N) ∧ (mapRingHom M' y F, y (x c) • mapRingHom M (y.comp σ) g) ∈ P.H) ?_
    ⟨1, q.one_notMem, 0, by simp, by simp only [map_zero, smul_zero]; exact P.H.zero_mem⟩ fun T _ => ?_
  · rintro a b ⟨c, hc, F, f, m⟩ ⟨c', hc', F', f', m'⟩
    refine ⟨c * c', q.mul_notMem hc hc', x c' • F + x c • F', fun T => by simpa using add_mem (mul_mem (hx c') (f T)) (mul_mem (hx c) (f' T)), ?_⟩
    convert add_mem (P.H.smul_mem m (y (x c'))) (P.H.smul_mem m' (y (x c))) using 1
    ext <;> simp; ring
  · obtain ⟨c, hc, F, m⟩ := P.right T
    refine ⟨c, hc, σ (g.coeff T) • mapRingHom M' x F, fun U => by simpa using mul_mem (h T) (hx (F.coeff U)), ?_⟩
    convert P.H.smul_mem m (y (σ (g.coeff T))) using 1
    exact Prod.ext (by ext; simp) (by simp [mul_comm])

end ArtinAllFields.EF.Rat.CompressionFaces
