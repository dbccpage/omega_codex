import Mathlib
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
variable {R G C M : Type} [CommRing R] [Group G] [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M] (ρ : Representation R G C) (D : Module.End R C)

def aug : List G → Submodule R C
  | [] => ⊥
  | t :: T => (ρ t - 1).range ⊔ aug T

def boundariesSupAugmentation (T : List G) : Submodule R C := D.range ⊔ aug ρ T

def gp (T : List G) : Subgroup G := .closure {t | t ∈ T}

theorem mem_generatedSubgroup_of_mem {T : List G} {t} (h : t ∈ T) : t ∈ gp T := Subgroup.subset_closure h

structure Rises (T : List G) (τ : G) (φ : Module.End R C) : Prop where
  comm : ∀ t ∈ T, ∀ x, ρ t (φ x) = φ (ρ t x)
  rise : ∀ x, ρ τ (φ x) = φ (ρ τ x) + ρ τ x

def Central (S : List G) : Prop := ∀ ⦃τ T⦄, τ :: T <:+ S → ∀ σ ∈ S, σ * τ * (τ * σ)⁻¹ ∈ gp T

structure Reg (S : List G) : Prop where
  dd : ∀ x, D (D x) = 0
  comm : ∀ γ x, D (ρ γ x) = ρ γ (D x)
  central : Central S
  inj : ∀ ⦃τ T⦄, τ :: T <:+ S → ∀ x, ρ τ x - x ∈ aug ρ T → x ∈ aug ρ T
  rises : ∀ ⦃τ T⦄, τ :: T <:+ S → ∀ n, ∃ φ, Rises ρ T (τ ^ (Nat.factorial n)) φ ∧ ∀ x, D (φ x) = φ (D x)
  smooth : ∀ σ ∈ S, ∀ z, D z = 0 → ∃ n, ρ (σ ^ (Nat.factorial n)) z - z ∈ D.range

variable {ρ D} {S T : List G} {τ σ : G} {x z w : C}

theorem mem_aug : x ∈ aug ρ (τ :: T) ↔ ∃ w, x - (ρ τ w - w) ∈ aug ρ T := by simp [aug, Submodule.mem_sup, ← eq_sub_iff_add_eq']
theorem mem_boundaries_iff : x ∈ boundariesSupAugmentation ρ D T ↔ ∃ w, x - D w ∈ aug ρ T := by simp [boundariesSupAugmentation, Submodule.mem_sup, ← eq_sub_iff_add_eq']
theorem d_mem (x) : D x ∈ boundariesSupAugmentation ρ D T := Submodule.mem_sup_left ⟨x, rfl⟩
theorem aug_le : aug ρ T ≤ boundariesSupAugmentation ρ D T := le_sup_right
theorem boundaries_le_cons : boundariesSupAugmentation ρ D T ≤ boundariesSupAugmentation ρ D (τ :: T) := sup_le_sup_left le_sup_right _

theorem aug_le_iff {Q : Submodule R C} : aug ρ T ≤ Q ↔ ∀ t ∈ T, ∀ x, ρ t x - x ∈ Q := by
  induction T with
  | nil => simp [aug]
  | cons t T ih => rw [aug, sup_le_iff, ih]; simp [SetLike.le_def]

theorem sub_mem_aug (h : σ ∈ gp T) (x) : ρ σ x - x ∈ aug ρ T := by
  induction h using Subgroup.closure_induction generalizing x with
  | mem t h => exact aug_le_iff.1 le_rfl t h x
  | one => simp
  | mul a b _ _ h k => simpa using add_mem (h (ρ b x)) (k x)
  | inv a _ h => simpa using neg_mem (h (ρ a⁻¹ x))

theorem aug_comm (F : Module.End R C) (h : ∀ t ∈ T, ∀ x, ρ t (F x) = F (ρ t x)) (m : x ∈ aug ρ T) : F x ∈ aug ρ T :=
  (aug_le_iff (Q := (aug ρ T).comap F)).2 (fun t k x => by simpa [h t k] using sub_mem_aug (ρ := ρ) (mem_generatedSubgroup_of_mem k) (F x)) m

theorem map_mem_boundaries_of_commute (F : Module.End R C) (h : ∀ x ∈ aug ρ T, F x ∈ aug ρ T) (c : ∀ x, D (F x) = F (D x)) (m : x ∈ boundariesSupAugmentation ρ D T) : F x ∈ boundariesSupAugmentation ρ D T := by
  obtain ⟨w, k⟩ := mem_boundaries_iff.1 m
  exact mem_boundaries_iff.2 ⟨F w, by simpa [c] using h _ k⟩

theorem tail {α : Type} {τ : α} {T S} (s : τ :: T <:+ S) : T <:+ S := (List.suffix_cons _ _).trans s
theorem head {α : Type} {τ : α} {T S} (s : τ :: T <:+ S) : τ ∈ S := s.subset List.mem_cons_self

theorem Central.swap (h : Central S) (s : τ :: T <:+ S) (m : σ ∈ S) (x) : ρ σ (ρ τ x) - ρ τ (ρ σ x) ∈ aug ρ T := by
  simpa using sub_mem_aug (ρ := ρ) (h s σ m) (ρ τ (ρ σ x))

theorem Central.act (h : Central S) (s : T <:+ S) (m : σ ∈ S) (hx : x ∈ aug ρ T) : ρ σ x ∈ aug ρ T := by
  induction T generalizing x with
  | nil => simp_all [aug]
  | cons τ T ih =>
    obtain ⟨w, k⟩ := mem_aug.1 hx
    refine mem_aug.2 ⟨ρ σ w, ?_⟩
    convert add_mem (ih (tail s) k) (h.swap s m w) using 1
    simp only [map_sub]; abel

namespace Reg
variable (h : Reg ρ D S)
include h

theorem cycle (s : τ :: T <:+ S) (e : D z - (ρ τ w - w) ∈ aug ρ T) : D w ∈ aug ρ T :=
  h.inj s _ (by simpa [h.dd, h.comm] using neg_mem (aug_comm D (fun t _ x => (h.comm t x).symm) e))

theorem connect' (s : τ :: T <:+ S) (sm : ∀ z, D z ∈ aug ρ T → ∃ n, ρ (τ ^ (Nat.factorial n)) z - z ∈ boundariesSupAugmentation ρ D T) (e : D z - (ρ τ w - w) ∈ aug ρ T)
    (b : w ∈ boundariesSupAugmentation ρ D T) : z ∈ boundariesSupAugmentation ρ D (τ :: T) := by
  obtain ⟨u, k⟩ := mem_boundaries_iff.1 b
  have g : τ ∈ gp (τ :: T) := mem_generatedSubgroup_of_mem List.mem_cons_self
  rw [← Submodule.sub_mem_iff_left _ (aug_le (sub_mem_aug g u))]
  obtain ⟨n, m⟩ := sm (z - (ρ τ u - u)) (by
    convert add_mem e (sub_mem (h.central.act (tail s) (head s) k) k) using 1
    simp only [map_sub, h.comm]; abel)
  generalize z - (ρ τ u - u) = z at m ⊢
  obtain ⟨φ, r, c⟩ := h.rises s n
  convert sub_mem (aug_le (sub_mem_aug (pow_mem g (Nat.factorial n)) (φ z))) (boundaries_le_cons (add_mem m (map_mem_boundaries_of_commute φ (fun _ => aug_comm φ r.comm) c m))) using 1
  rw [r.rise, map_sub]; abel

theorem smooth' (s : T <:+ S) (m : σ ∈ S) (z) (c : D z ∈ aug ρ T) : ∃ n, ρ (σ ^ (Nat.factorial n)) z - z ∈ boundariesSupAugmentation ρ D T := by
  induction T generalizing z σ with
  | nil => exact (h.smooth σ m z c).imp fun _ => Submodule.mem_sup_left
  | cons τ T ih =>
    obtain ⟨w, e⟩ := mem_aug.1 c
    refine (ih (tail s) m w (h.cycle s e)).imp fun n => h.connect' s (ih (tail s) (head s)) ?_
    have (k : ℕ) : D (ρ (σ ^ k) z) - (ρ τ (ρ (σ ^ k) w) - ρ (σ ^ k) w) ∈ aug ρ T := by
      induction k with
      | zero => simpa
      | succ k ih =>
        convert add_mem (h.central.act (tail s) m ih) (h.central.swap s m (ρ (σ ^ k) w)) using 1
        simp only [pow_succ', map_mul, Module.End.mul_apply, map_sub, h.comm]; abel
    convert sub_mem (this (Nat.factorial n)) e using 1
    simp only [map_sub]; abel

theorem connect (s : τ :: T <:+ S) : D z - (ρ τ w - w) ∈ aug ρ T → w ∈ boundariesSupAugmentation ρ D T → z ∈ boundariesSupAugmentation ρ D (τ :: T) :=
  h.connect' s (h.smooth' (tail s) (head s))

theorem spans (P : ℕ → Module.End R C) (PD : ∀ n x, D (P (n + 1) x) = P n (D x)) (Pρ : ∀ n γ x, ρ γ (P n x) = P n (ρ γ x))
    (π : Representation R G M) (Q : Submodule R M) (j : List G → M →ₗ[R] C) (act : ∀ σ ∈ S, ∀ f ∈ Q, π σ f ∈ Q)
    (comm : ∀ σ ∈ S, ∀ τ ∈ S, ∀ f, π σ (π τ f) = π τ (π σ f)) (sm : ∀ σ ∈ S, ∀ f, ∃ n, π (σ ^ (Nat.factorial n)) f = f)
    (bd : ∀ ⦃τ T⦄, τ :: T <:+ S → ∀ f ∈ Q, (∀ t ∈ T, π t f = f) → D (j (τ :: T) (π τ f)) - (ρ τ (j T f) - j T (π τ f)) ∈ aug ρ T)
    (ri : ∀ ⦃τ T⦄, τ :: T <:+ S → ∀ n, ∃ φ, Rises π T (τ ^ (Nat.factorial n)) φ ∧ ∀ f ∈ Q, φ f ∈ Q ∧ (j T f ∈ boundariesSupAugmentation ρ D T → j T (φ f) ∈ boundariesSupAugmentation ρ D T))
    (base : ∀ z, D z = 0 → ∃ f ∈ Q, P 0 z - j [] f ∈ D.range) (s : T <:+ S) (c : D z ∈ aug ρ T) :
    ∃ f ∈ Q, (∀ t ∈ T, π t f = f) ∧ P T.length z - j T f ∈ boundariesSupAugmentation ρ D T := by
  induction T generalizing z with
  | nil => exact (base z c).imp fun f k => ⟨k.1, by simp, Submodule.mem_sup_left k.2⟩
  | cons τ T ih =>
    obtain ⟨w, e⟩ := mem_aug.1 c
    obtain ⟨f, q, fix, b⟩ := ih (tail s) (h.cycle s e)
    replace e := aug_comm (P T.length) (fun t _ => Pρ _ t) e
    simp only [map_sub, ← PD, ← Pρ] at e
    rw [List.length_cons]
    generalize P T.length w = w, P (T.length + 1) z = z at *
    have ac {x} : x ∈ boundariesSupAugmentation ρ D T → ρ τ x ∈ boundariesSupAugmentation ρ D T := map_mem_boundaries_of_commute _ (fun _ => h.central.act (tail s) (head s)) (h.comm τ)
    have up {x y} (k : D y - x ∈ aug ρ T) : x ∈ boundariesSupAugmentation ρ D T := (Submodule.sub_mem_iff_right _ (d_mem _)).1 (aug_le k)
    have fx {f} (k : ∀ t ∈ T, π t f = f) (t) (m : t ∈ T) : π t (π τ f) = π τ f := by rw [comm t ((tail s).subset m) τ (head s), k t m]
    obtain ⟨N, hN⟩ : ∃ N : Submodule R M, ∀ {f}, f ∈ N ↔ f ∈ Q ∧ (∀ t ∈ T, π t f = f) ∧ j T f ∈ boundariesSupAugmentation ρ D T :=
      ⟨Q ⊓ ((⨅ t ∈ T, (π t - 1).ker) ⊓ (boundariesSupAugmentation ρ D T).comap (j T)), by simp [sub_eq_zero]⟩
    have geo {u} (m : u ∈ N) (k : ℕ) : ∃ v ∈ N, π τ v - v = π (τ ^ k) u - u := by
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨v, n, e⟩ := ih
        obtain ⟨a, b, c⟩ := hN.1 n
        refine ⟨π τ v + u, add_mem (hN.2 ⟨act τ (head s) _ a, fx b, (Submodule.sub_mem_iff_right _ (ac c)).1 (up (bd s v a b))⟩) m, ?_⟩
        rw [pow_succ', map_mul, Module.End.mul_apply, ← eq_sub_iff_add_eq.1 e]
        simp only [map_add, map_sub]; abel
    obtain ⟨n, per⟩ := sm τ (head s) (π τ f - f)
    obtain ⟨φ, r, k⟩ := ri s n
    specialize k _ (sub_mem (act τ (head s) f q) q)
    obtain ⟨v, m, ev⟩ := geo (hN.2 ⟨k.1, fun t m => by rw [r.comm t m, (π t).map_sub, fx fix t m, fix t m], k.2 (by
      convert sub_mem (add_mem (up e) b) (add_mem (ac b) (up (bd s f q fix))) using 1
      simp only [map_sub]; abel)⟩) (Nat.factorial n)
    rw [r.rise, per, add_sub_cancel_left] at ev
    obtain ⟨q', fix', b'⟩ := hN.1 m
    have f1 : π τ (f - v) = f - v := by rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ev]
    have f2 (t) (m : t ∈ T) : π t (f - v) = f - v := by rw [map_sub, fix t m, fix' t m]
    refine ⟨f - v, sub_mem q q', List.forall_mem_cons.2 ⟨f1, f2⟩, h.connect s ?_ (add_mem b b')⟩
    convert sub_mem e (bd s _ (sub_mem q q') f2) using 1
    rw [f1]; simp only [map_sub, map_add]; abel

end ArtinAllFields.EF.Op.StandardFlagCohomology.Reg
