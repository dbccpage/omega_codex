import Gln.ArtinConjecture.GaloisFields.Families.TowerCompactness.LinearCompactness
set_option autoImplicit false
open ArtinSoluble.Z
noncomputable section
namespace ArtinGaloisProofs.WittModuleLinearCompactness
variable {p : ℕ} [Fact p.Prime] {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module (WittSubring p) (V j)]

def img (r : ∀ j, V (j + 1) →ₗ[WittSubring p] V j) (X : ∀ j, Set (V j)) : ℕ → ∀ j, Set (V j)
  | 0, j => X j
  | i + 1, j => r j '' img r X i (j + 1)

def dirs (r : ∀ j, V (j + 1) →ₗ[WittSubring p] V j) (M : ∀ j, Submodule (WittSubring p) (V j)) : ℕ → ∀ j, Submodule (WittSubring p) (V j)
  | 0, j => M j
  | i + 1, j => (dirs r M i (j + 1)).map (r j)

theorem tower (r : ∀ j, V (j + 1) →ₗ[WittSubring p] V j) (X : ∀ j, Set (V j)) (M : ∀ j, Submodule (WittSubring p) (V j))
    (hM : ∀ j, (M j).FG) (hne : ∀ j, (X j).Nonempty) (hco : ∀ j, ∀ x ∈ X j, ∀ y, y ∈ X j ↔ y - x ∈ M j)
    (hr : ∀ j, ∀ x ∈ X (j + 1), r j x ∈ X j) : ∃ e : ∀ j, V j, (∀ j, e j ∈ X j) ∧ ∀ j, r j (e (j + 1)) = e j := by
  have hrM : ∀ j, (M (j + 1)).map (r j) ≤ M j := by
    rintro j _ ⟨m, hm, rfl⟩
    obtain ⟨x, hx⟩ := hne (j + 1)
    simpa using (hco j _ (hr j x hx) _).1 (hr j (x + m) ((hco _ x hx _).2 (by simpa using hm)))
  have Pne : ∀ i j, (img r X i j).Nonempty := fun i => by
    induction i with
    | zero => exact hne
    | succ i ih => exact fun j => (ih (j + 1)).image _
  have Panti : ∀ i j, img r X (i + 1) j ⊆ img r X i j := fun i => by
    induction i with
    | zero => rintro j _ ⟨x, hx, rfl⟩; exact hr j x hx
    | succ i ih => exact fun j => Set.image_mono (ih (j + 1))
  have Qanti : ∀ i j, dirs r M (i + 1) j ≤ dirs r M i j := fun i => by
    induction i with
    | zero => exact hrM
    | succ i ih => exact fun j => Submodule.map_mono (ih (j + 1))
  have Pco : ∀ i j, ∀ x ∈ img r X i j, ∀ y, y ∈ img r X i j ↔ y - x ∈ dirs r M i j := fun i => by
    induction i with
    | zero => exact hco
    | succ i ih =>
      rintro j _ ⟨x, hx, rfl⟩ y
      refine ⟨?_, fun ⟨m, hm, e⟩ => ?_⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z - x, (ih _ x hx z).1 hz, map_sub _ _ _⟩
      · exact ⟨x + m, (ih _ x hx _).2 (by simpa using hm), by rw [map_add, e, add_sub_cancel]⟩
  have start : ∀ j, ∃ y, ∀ i, y ∈ img r X i j := fun j => by
    choose x hx using fun i => Pne i j
    obtain ⟨y, hy⟩ := cosets (fun i => dirs r M i j) (antitone_nat_of_succ_le fun i => Qanti i j) (hM j) x
      fun i => (Pco i j _ (hx i) _).1 (Panti i j (hx (i + 1)))
    exact ⟨y, fun i => (Pco i j _ (hx i) _).2 (hy i)⟩
  have step : ∀ j (y : V j), (∀ i, y ∈ img r X i j) → ∃ z, (∀ i, z ∈ img r X i (j + 1)) ∧ r j z = y := fun j y hy => by
    choose x hx e using fun i => hy (i + 1)
    obtain ⟨z, hz⟩ := cosets (fun i => dirs r M i (j + 1) ⊓ LinearMap.ker (r j))
      (antitone_nat_of_succ_le fun i => inf_le_inf_right _ (Qanti i (j + 1)))
      (Submodule.FG.of_le (hM (j + 1)) inf_le_left) x fun i => ⟨(Pco i _ _ (hx i) _).1 (Panti i _ (hx (i + 1))), by
        simp [e]⟩
    refine ⟨z, fun i => (Pco i _ _ (hx i) _).2 (hz i).1, ?_⟩
    have h0 : r j (z - x 0) = 0 := (hz 0).2
    rwa [map_sub, e, sub_eq_zero] at h0
  obtain ⟨y0, hy0⟩ := start 0
  choose next h1 h2 using step
  let e : ∀ j, {y : V j // ∀ i, y ∈ img r X i j} := fun j =>
    Nat.rec ⟨y0, hy0⟩ (fun j y => ⟨next j y.1 y.2, h1 j y.1 y.2⟩) j
  exact ⟨fun j => (e j).1, fun j => (e j).2 0, fun j => h2 j _ _⟩

end ArtinGaloisProofs.WittModuleLinearCompactness
