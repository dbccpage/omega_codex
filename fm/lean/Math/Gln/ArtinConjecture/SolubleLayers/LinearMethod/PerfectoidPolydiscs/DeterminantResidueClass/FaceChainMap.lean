import Mathlib
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
variable {𝕜 ι M M' B : Type} [CommRing 𝕜] [AddCommGroup M] [Module 𝕜 M] [AddCommGroup M'] [Module 𝕜 M'] [Ring B] [Algebra 𝕜 B]
  (D : B →ₗ[𝕜] B) (ρ : ι → B) (d : M →ₗ[𝕜] M) (π : ι → M →ₗ[𝕜] M) (σ : 𝕜) (e : M →ₗ[𝕜] B)

def faces : List ι → M →ₗ[𝕜] B
  | [] => e
  | i :: l => (LinearMap.mulLeft 𝕜 (D (ρ i)) ∘ₗ faces l + (σ * (-1) ^ l.length) • (LinearMap.mulLeft 𝕜 (ρ i) ∘ₗ faces l ∘ₗ π i ∘ₗ d)) ∘ₗ (.id - π i)

variable {D ρ d π σ e}

theorem faces_cons (i l x) : faces D ρ d π σ e (i :: l) x =
    D (ρ i) * faces D ρ d π σ e l (x - π i x) + (σ * (-1) ^ l.length) • (ρ i * faces D ρ d π σ e l (π i (d (x - π i x)))) := rfl

theorem D_faces (h0 : ∀ i b, D (ρ i * b) = D (ρ i) * b + ρ i * D b) (h1 : ∀ i b, D (D (ρ i) * b) = -(D (ρ i) * D b))
    (dd : ∀ x, d (d x) = 0) (hπ : ∀ i x, π i (d (π i x)) = d (π i x)) (l x) :
    D (faces D ρ d π 1 e l x) = (-1 : 𝕜) ^ l.length • (faces D ρ d π 1 e l (d x) + faces D ρ d π (-1) (D ∘ₗ e - e ∘ₗ d) l x) := by
  induction l generalizing x with
  | nil => simp [faces]
  | cons i l ih =>
    simp only [faces_cons, map_add, map_smul, h0, h1, ih, List.length_cons]
    simp only [map_sub, hπ, dd, map_zero, mul_smul_comm, mul_add, mul_sub, mul_zero]
    module

theorem faces_kill {j : ι} (hπ : ∀ x, π j (d (π j x)) = d (π j x)) (comm : ∀ i x, π j (π i x) = π i (π j x)) {l} (hj : j ∈ l) {x}
    (hx : π j x = x) : faces D ρ d π σ e l x = 0 := by
  induction hj generalizing x with
  | head l => simp [faces_cons, hx]
  | tail i _ ih =>
    have h : π j (x - π i x) = x - π i x := by rw [map_sub, comm, hx]
    rw [faces_cons, ih h, ih (by rw [comm, ← h, hπ])]; simp

theorem faces_top {x} (h : ∀ i, π i x = 0) (k : d x = 0) (l) : faces D ρ d π σ e l x = (l.map fun i => D (ρ i)).prod * e x := by
  induction l with
  | nil => simp [faces]
  | cons i l ih => simp [faces_cons, h, k, ih, mul_assoc]

theorem faces_sub {d' : M' →ₗ[𝕜] M'} {π' : ι → M' →ₗ[𝕜] M'} (e' : M' →ₗ[𝕜] B) (f : M →ₗ[𝕜] M') (hd : ∀ x, f (d x) = d' (f x))
    (hπ : ∀ i x, f (π i x) = π' i (f x)) {F : B} (hF : ∀ b, Commute F b) (l x) :
    F * faces D ρ d π σ e l x - faces D ρ d' π' σ e' l (f x) = faces D ρ d π σ (LinearMap.mulLeft 𝕜 F ∘ₗ e - e' ∘ₗ f) l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [faces_cons, ← ih, hπ, hd, map_sub f, mul_add, mul_sub, mul_smul_comm, (hF _).left_comm]
    module

variable {P : List ι → Set M}

theorem faces_deg (hP : ∀ T i, ∀ x ∈ P T, x - π i x ∈ P T ∧ π i (d x) ∈ P (i :: T)) (N : ℤ → Submodule 𝕜 B)
    (hN : ∀ k i, ∀ b ∈ N k, ρ i * b ∈ N k ∧ D (ρ i) * b ∈ N (1 + k)) (he : ∀ T, ∀ x ∈ P T, e x ∈ N (T.length - 1)) (l : List ι) {x}
    (hx : x ∈ P []) : faces D ρ d π σ e l x ∈ N (l.length - 1) := by
  suffices ∀ T, ∀ x ∈ P T, faces D ρ d π σ e l x ∈ N (l.length + T.length - 1) by simpa using this [] x hx
  induction l with
  | nil => simpa [faces]
  | cons i l ih =>
    intro T x hx
    have h := (hP T i x hx).1
    rw [faces_cons]
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · convert (hN _ i _ (ih _ _ h)).2 using 2; simp; ring
    · convert (hN _ i _ (ih _ _ (hP T i _ h).2)).1 using 2; simp; ring

variable (N : Submodule 𝕜 B) (hN : ∀ i, ∀ b ∈ N, ρ i * b ∈ N ∧ D (ρ i) * b ∈ N)
include hN

theorem faces_out {j : ι} (h : ∀ b, ρ j * b ∈ N ∧ D (ρ j) * b ∈ N) {l} (hj : j ∈ l) (x) : faces D ρ d π σ e l x ∈ N := by
  induction hj generalizing x with
  | head l => exact add_mem (h _).2 (N.smul_mem _ (h _).1)
  | tail i _ ih => exact add_mem (hN i _ (ih _)).2 (N.smul_mem _ (hN i _ (ih _)).1)

theorem faces_in (hP : ∀ T i, ∀ x ∈ P T, x - π i x ∈ P T ∧ π i (d x) ∈ P (i :: T)) {S : Set ι} (h : ∀ i ∈ S, ∀ b, D (ρ i) * b ∈ N)
    (he : ∀ T, (∀ i ∈ S, i ∈ T) → ∀ x ∈ P T, e x ∈ N) {l T : List ι} (hl : ∀ i ∈ S, i ∈ l ∨ i ∈ T) {x} (hx : x ∈ P T) :
    faces D ρ d π σ e l x ∈ N := by
  induction l generalizing T x with
  | nil => exact he T (by simpa using hl) x hx
  | cons i l ih =>
    have k := (hP T i x hx).1
    rw [faces_cons]
    refine add_mem ?_ (N.smul_mem _ (hN i _ (ih (by grind) (hP T i _ k).2)).1)
    by_cases hi : i ∈ S
    exacts [h i hi _, (hN i _ (ih (by grind) k)).2]

end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
