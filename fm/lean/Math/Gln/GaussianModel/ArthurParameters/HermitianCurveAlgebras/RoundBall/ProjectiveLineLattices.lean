import Mathlib

namespace ArthurParameters.Spectator.Round

open Function Module Filter

variable {k K : Type} [Field k] [CommRing K] [Algebra k K]

inductive Side | fin | inf | both deriving DecidableEq

instance : Fintype Side := ⟨{.fin, .inf, .both}, fun α => by cases α <;> simp⟩

namespace Side

instance : Preorder Side where
  le a b := a = b ∨ b = both
  le_refl _ := .inl rfl
  le_trans := by decide

theorem le_both (α : Side) : α ≤ both := .inr rfl

@[simp] def Ok : Side → (n i j : ℤ) → Prop
  | fin, n, _, _ => 0 ≤ n
  | inf, n, i, j => i + n ≤ j
  | both, _, _, _ => True

end Side

scoped macro "ok" : tactic => `(tactic| (simp only [Side.Ok] at * <;> omega))

theorem zpow_smul_smul (w : Kˣ) (a b : ℤ) (x : K) : w ^ a • w ^ b • x = w ^ (a + b) • x := by rw [zpow_add, mul_smul]

def sec (M : Side → Submodule k K) : Submodule k K := M .fin ⊓ M .inf

def Glues (M : Side → Submodule k K) : Prop := ∀ x ∈ M .both, ∃ a ∈ M .fin, x - a ∈ M .inf

structure Pencil (w : Kˣ) (M : ℤ → Side → Submodule k K) : Prop where
  le {j α x} : x ∈ M j α → x ∈ M j .both
  smul' {α : Side} {n i j x} : x ∈ M i α → α.Ok n i j → w ^ n • x ∈ M j α
  ev {x} : x ∈ M 0 .both → ∀ᶠ n : ℤ in atTop, w ^ n • x ∈ M 0 .fin ∧ x ∈ M n .inf

theorem finrank_map_unit (w : Kˣ) (A : Submodule k K) : finrank k (A.map (.mulLeft k w.1)) = finrank k A :=
  (Submodule.equivMapOfInjective (.mulLeft k w.1) w.isUnit.mul_right_injective A).finrank_eq.symm

namespace Pencil

variable {w : Kˣ} {M M' : ℤ → Side → Submodule k K} (P : Pencil w M) {α : Side} {i j : ℤ} {x : K}

include P

theorem smul (n : ℤ) (h : x ∈ M i α) (o : α.Ok n i j := by ok) : w ^ n • x ∈ M j α := P.smul' h o

theorem of (h : x ∈ M i α) (o : α.Ok 0 i j := by ok) : x ∈ M j α := by simpa using P.smul' h o

theorem mono (h : x ∈ M i α) (l : i ≤ j := by omega) : x ∈ M j α := P.of h (by cases α <;> ok)

theorem inf (P' : Pencil w M') : Pencil w fun j α => M j α ⊓ M' j α :=
  ⟨fun h => ⟨P.le h.1, P'.le h.2⟩, fun h o => ⟨P.smul' h.1 o, P'.smul' h.2 o⟩, fun h => ((P.ev h.1).and (P'.ev h.2)).mono fun _ h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

theorem sec_smul (n : ℤ) (h : x ∈ sec (M i)) (a : 0 ≤ n := by omega) (b : i + n ≤ j := by omega) : w ^ n • x ∈ sec (M j) := ⟨P.smul n h.1, P.smul n h.2⟩

theorem sec_mono (h : x ∈ sec (M i)) (l : i ≤ j := by omega) : x ∈ sec (M j) := ⟨P.mono h.1, P.mono h.2⟩

theorem glues_mono (h : Glues (M i)) (l : i ≤ j := by omega) : Glues (M j) := fun _ m =>
  let ⟨a, f, g⟩ := h _ (P.of m); ⟨a, P.mono f, P.mono g⟩

theorem step (h : Glues (M j)) (m : x ∈ sec (M (j + 1 + 1))) : ∃ a ∈ sec (M (j + 1)), x - w • a ∈ sec (M (j + 1)) := by
  obtain ⟨a, f, g⟩ := h _ (P.smul (-1) (P.le m.1))
  refine ⟨a, ⟨P.mono f, ?_⟩, sub_mem (P.of m.1) (by simpa using P.smul 1 f), by simpa [smul_sub] using P.smul (j := j + 1) 1 g⟩
  simpa using sub_mem (P.smul (j := j + 1) (-1) m.2) (P.mono g)

theorem finrank_step [Module.Finite k (sec (M (j + 1)))] (h : ∀ x ∈ sec (M (j + 1 + 1)), ∃ a ∈ sec (M (j + 1)), x - w • a ∈ sec (M (j + 1))) :
    finrank k (sec (M (j + 1 + 1))) + finrank k (sec (M j)) = 2 * finrank k (sec (M (j + 1))) := by
  have up {j x} (h : x ∈ sec (M j)) : w • x ∈ sec (M (j + 1)) := by simpa using P.sec_smul (j := j + 1) 1 h
  have := Submodule.finrank_sup_add_finrank_inf_eq (sec (M (j + 1))) ((sec (M (j + 1))).map (.mulLeft k w.1))
  have sup : sec (M (j + 1)) ⊔ (sec (M (j + 1))).map (.mulLeft k w.1) = sec (M (j + 1 + 1)) :=
    le_antisymm (sup_le (fun _ m => P.sec_mono m) (Submodule.map_le_iff_le_comap.2 fun _ => up))
      fun x m => let ⟨a, f, g⟩ := h x m; Submodule.mem_sup.2 ⟨_, g, _, ⟨a, f, rfl⟩, sub_add_cancel ..⟩
  have inf : sec (M (j + 1)) ⊓ (sec (M (j + 1))).map (.mulLeft k w.1) = (sec (M j)).map (.mulLeft k w.1) := by
    refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.2 fun a m => ⟨up m, a, P.sec_mono m, rfl⟩)
    rintro _ ⟨m, a, h, rfl⟩
    exact ⟨a, ⟨P.of h.1, by simpa [Units.smul_def] using P.smul (j := j) (-1) m.2⟩, rfl⟩
  rwa [sup, inf, finrank_map_unit, finrank_map_unit, ← two_mul] at this

theorem exists_sec (h : x ∈ M j α) : ∃ (n : ℤ) (l : ℕ), α.Ok n l 0 ∧ ∃ z ∈ sec (M (j + l)), w ^ n • z = x := by
  obtain ⟨n, ⟨a, b⟩, l⟩ := (tendsto_natCast_atTop_atTop.eventually ((P.ev (P.of (P.le h))).and (eventually_ge_atTop (-j)))).exists
  cases α
  · exact ⟨0, 2 * n, by ok, x, ⟨P.of h, P.of b⟩, by simp⟩
  · exact ⟨-n, n, by ok, _, ⟨P.of a, P.smul n h⟩, by simp⟩
  · exact ⟨-n, 3 * n, by ok, _, ⟨P.of a, P.smul n b⟩, by simp⟩

theorem generated (h : Glues (M j)) {N : Submodule k K} (le : sec (M (j + 1)) ≤ N) (hN : ∀ n x, α.Ok n 0 0 → x ∈ N → w ^ n • x ∈ N) : M (j + 1) α ≤ N := by
  intro x m
  obtain ⟨n, l, o, z, hz, rfl⟩ := P.exists_sec m
  clear m
  induction l generalizing n z with
  | zero => exact hN _ _ o (le (by simpa using hz))
  | succ l ih =>
    obtain ⟨a, f, g⟩ := P.step (j := j + l) (P.glues_mono h) (P.sec_mono hz)
    simpa [smul_sub, zpow_add, mul_smul] using add_mem (ih n (by cases α <;> ok) _ (P.sec_mono g)) (ih (n + 1) (by cases α <;> ok) _ (P.sec_mono f))

theorem exists_div {p : Polynomial k} (hp : p.Monic) (h : x ∈ M 0 .both) (j : ℤ) : ∃ z ∈ M 0 .both, x - p.aeval w.1 * z ∈ M j .inf := by
  obtain ⟨n, ⟨-, m⟩, l⟩ := ((P.ev h).and (eventually_ge_atTop j)).exists
  clear h
  induction n, l using Int.leInduction generalizing x with
  | base => exact ⟨0, zero_mem _, by simpa⟩
  | succ n l ih =>
    have : x - p.aeval w.1 * w ^ (-p.natDegree : ℤ) • x ∈ M n .inf := by
      have e (i : ℕ) (z : K) : w.1 ^ i * z = w ^ (i : ℤ) • z := by simp [Units.smul_def]
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Finset.sum_range_succ, hp.coeff_natDegree]
      simp only [smul_mul_assoc, e, zpow_smul_smul, add_neg_cancel, zpow_zero, one_smul, sub_add_cancel_right]
      exact neg_mem (sum_mem fun i h => Submodule.smul_mem _ _ (P.smul _ m (by have := Finset.mem_range.1 h; ok)))
    obtain ⟨z, a, b⟩ := ih this
    exact ⟨_, add_mem (P.smul (-p.natDegree) (P.le m)) a, by rwa [mul_add, ← sub_sub]⟩

theorem count [∀ j, Module.Finite k (sec (M j))] (zero : sec (M (-1)) = ⊥) {l : ℤ} (U : Submodule k K) (J : ℕ) (hJ : Glues (M (J - 1)))
    (no : U = ⊥ ∨ ¬Glues (M (l - 1)))
    (mul : ∀ f ∈ U, ∀ α, ∀ x ∈ M (-1) α, f * x ∈ M (l - 1) α)
    (div : ∀ f ∈ U, f ≠ 0 → ∃ p : Polynomial k, p.Monic ∧ ∀ x ∈ M 0 .both, ∃ z ∈ M 0 .both, f * z = p.aeval w.1 * x) :
    finrank k U + 2 * finrank k (sec (M (J - 1))) ≤ finrank k (sec (M (2 * J - 1))) := by
  let A := sec (M (J - 1))
  let B := sec (M (2 * J - 1))
  let v := w ^ (J : ℤ)
  let D := A ⊔ A.map (.mulLeft k v.1)
  have le : D ≤ B := sup_le (fun _ m => P.sec_mono m) (Submodule.map_le_iff_le_comap.2 fun _ m => P.sec_smul (j := 2 * J - 1) J m)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq A (A.map (.mulLeft k v.1))
  rw [finrank_map_unit, show A ⊓ _ = ⊥ from eq_bot_iff.2 <| by
    rintro _ ⟨m, a, h, rfl⟩
    simp [show a = 0 from zero.le ⟨P.of h.1, by simpa [v, Units.smul_def, -zpow_natCast] using P.smul (j := -1) (-J) m.2⟩], finrank_bot] at dim
  have quot := Subspace.finrank_add_finrank_dualAnnihilator_eq (D.comap B.subtype)
  rw [(Submodule.comapSubtypeEquivOfLe le).finrank_eq] at quot
  suffices finrank k U ≤ finrank k (D.comap B.subtype).dualAnnihilator by simp only [D, A, B] at dim quot this; omega
  obtain rfl | no := no
  · simp
  obtain ⟨x, hx, out⟩ : ∃ x ∈ M (l - 1) .both, x ∉ M (l - 1) .fin ⊔ M (l - 1) .inf := by
    contrapose! no
    exact fun x m => let ⟨a, f, b, g, e⟩ := Submodule.mem_sup.1 (no x m); ⟨a, f, by simpa [← e]⟩
  obtain ⟨φ, ne, ker⟩ := Submodule.exists_le_ker_of_notMem out
  have kf {f x} (hf : f ∈ U) (h : x ∈ M (-1) .fin) : φ (f * x) = 0 := ker (Submodule.mem_sup_left (mul f hf _ x h))
  have ki {f x} (hf : f ∈ U) (h : x ∈ M (-1) .inf) : φ (f * x) = 0 := ker (Submodule.mem_sup_right (mul f hf _ x h))
  let Φ : U →ₗ[k] Dual k B := (((LinearMap.mul k K).compr₂ φ).compl₁₂ U.subtype (.mulLeft k v⁻¹.1 ∘ₗ B.subtype))
  have mem (f : U) : Φ f ∈ (D.comap B.subtype).dualAnnihilator := (Submodule.mem_dualAnnihilator _).2 fun z h => by
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, e⟩ := Submodule.mem_sup.1 h
    change φ (f * (v⁻¹.1 * B.subtype z)) = 0
    rw [← e, LinearMap.mulLeft_apply, mul_add, Units.inv_mul_cancel_left, mul_add, map_add, kf f.2 (P.of hb.1), add_zero, ← zpow_neg]
    exact ki f.2 (P.smul (-J) ha.2)
  refine LinearMap.finrank_le_finrank_of_injective (f := Φ.codRestrict _ mem) ((injective_iff_map_eq_zero _).2 fun f e => by_contra fun n => ne ?_)
  obtain ⟨p, hp, H⟩ := div f f.2 (by simpa using n)
  obtain ⟨z, hz, small⟩ := P.exists_div hp (P.of hx) (l - 1)
  obtain ⟨z, hz, eq⟩ := H z hz
  obtain ⟨a, ha, hb⟩ := hJ _ (P.smul J hz)
  obtain ⟨b, hc, hd⟩ := hJ _ (P.smul (-J) (P.le ha))
  have h₁ : φ (x - f * z) = 0 := ker (Submodule.mem_sup_right (eq ▸ small))
  have h₂ := ki f.2 (P.smul (-J) hb)
  have h₃ := kf f.2 (P.of hc)
  have h₄ : φ (f * v⁻¹ • v • (w ^ (-J : ℤ) • a - b)) = 0 := congr(($e).1
    ⟨v • (w ^ (-J : ℤ) • a - b), by simpa [v, smul_sub] using sub_mem (P.of (j := 2 * J - 1) ha) (P.smul J hc), P.smul J hd⟩)
  simp only [zpow_neg, smul_sub, inv_smul_smul, mul_sub, map_sub] at h₁ h₂ h₄
  linear_combination h₁ + h₂ + h₃ + h₄

end Pencil

end ArthurParameters.Spectator.Round
