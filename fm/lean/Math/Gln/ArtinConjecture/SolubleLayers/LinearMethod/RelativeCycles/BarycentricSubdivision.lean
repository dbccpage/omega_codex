import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
namespace ArtinSoluble.L.FE.AltSd
open ArtinSoluble.Z.K
variable {V A : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup A]

def bar (s : List V) : V := (s.length : ℝ)⁻¹ • s.sum

theorem bar_ofFn {n : ℕ} (σ : Fin n → V) : bar (.ofFn σ) = (n : ℝ)⁻¹ • ∑ i, σ i := by simp [bar, List.sum_ofFn]

theorem bar_map (L : V →ₗ[ℝ] V) (s : List V) : bar (s.map L) = L (bar s) := by simp [bar, map_list_sum]

theorem bar_mem {S : Set V} (hS : Convex ℝ S) {n : ℕ} {s : List V} (e : s.length = n + 1) (h : ∀ x ∈ s, x ∈ S) : bar s ∈ S := by
  obtain ⟨σ, rfl⟩ := exists_ofFn e
  rw [bar_ofFn, Finset.smul_sum]
  refine hS.sum_mem (fun _ _ => by positivity) ?_ fun i _ => h _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  simp [Nat.cast_add_one_ne_zero]

def sd : ℕ → (List V → A) → List V → A
  | 0, c => c
  | n + 1, c => fun s => cob (sd n fun t => c (bar s :: t)) s

def ho : ℕ → (List V → A) → List V → A
  | 0, _ => fun _ => 0
  | n + 1, c => fun s => sd (n + 1) (fun t => c (bar s :: t)) s - c (bar s :: s) - cob (ho n fun t => c (bar s :: t)) s

theorem sd_sub (n : ℕ) (c d : List V → A) : sd n (fun t => c t - d t) = fun s => sd n c s - sd n d s := by
  induction n generalizing c d with
  | zero => rfl
  | succ n ih => simp only [sd, ih, cob_sub]

theorem ho_sub (n : ℕ) (c d : List V → A) : ho n (fun t => c t - d t) = fun s => ho n c s - ho n d s := by
  induction n generalizing c d with
  | zero => simp [ho]
  | succ n ih => ext s; simp only [ho, ih, cob_sub, sd_sub]; abel

theorem sd_cob (n : ℕ) (c : List V → A) : sd (n + 1) (cob c) = cob (sd n c) := by
  induction n generalizing c with
  | zero => ext s; simp only [sd, cob_cons, cob_sub, cob_cob, sub_zero]
  | succ n ih => ext s; rw [sd]; simp only [cob_cons, sd_sub, cob_sub, ih, cob_cob, sub_zero]

theorem ho_cob (n : ℕ) (c : List V → A) : ho (n + 1) (cob c) = fun s => sd (n + 1) c s - c s - cob (ho n c) s := by
  induction n generalizing c with
  | zero => ext s; simp only [ho, sd, cob_cons, cob_sub, cob_cob, cob_zero]; abel
  | succ n ih => ext s; rw [ho]; simp only [cob_cons, sd_sub, ho_sub, cob_sub, ih, sd_cob, cob_cob]; abel

theorem sd_map (L : V →ₗ[ℝ] V) (n : ℕ) (c : List V → A) (s : List V) : sd n c (s.map L) = sd n (fun t => c (t.map L)) s := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih => simp only [sd, cob_map, ih, bar_map, List.map_cons]

theorem ho_map (L : V →ₗ[ℝ] V) (n : ℕ) (c : List V → A) (s : List V) : ho n c (s.map L) = ho n (fun t => c (t.map L)) s := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih => simp only [ho, cob_map, ih, sd_map, bar_map, List.map_cons]

theorem cob_eq_zero {I : Type} {c : List I → A} {s : List I} (h : ∀ t, t ⊆ s → t.length + 1 = s.length → c t = 0) : cob c s = 0 :=
  (cob_congr h).trans cob_zero

theorem sd_eq_zero {S : Set V} (hS : Convex ℝ S) {n : ℕ} {c : List V → A} {s : List V} (e : s.length = n) (m : ∀ x ∈ s, x ∈ S)
    (h : ∀ t : List V, t.length = n → (∀ x ∈ t, x ∈ S) → c t = 0) : sd n c s = 0 := by
  induction n generalizing c s with
  | zero => exact h s e m
  | succ n ih =>
    exact cob_eq_zero fun t ht l => ih (by omega) (fun x hx => m x (ht hx)) fun u l hu =>
      h _ (by simpa) (List.forall_mem_cons.2 ⟨bar_mem hS e m, hu⟩)

theorem ho_eq_zero {S : Set V} (hS : Convex ℝ S) {n : ℕ} {c : List V → A} {s : List V} (e : s.length = n) (m : ∀ x ∈ s, x ∈ S)
    (h : ∀ t : List V, t.length = n + 1 → (∀ x ∈ t, x ∈ S) → c t = 0) : ho n c s = 0 := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    have k (u : List V) (l : u.length = n + 1) (hu : ∀ x ∈ u, x ∈ S) : c (bar s :: u) = 0 :=
      h _ (by simpa) (List.forall_mem_cons.2 ⟨bar_mem hS e m, hu⟩)
    simp only [ho]
    rw [sd_eq_zero hS e m k, k s e m, cob_eq_zero fun t ht l => ih (by omega) (fun x hx => m x (ht hx)) k]
    simp

open Equiv in
theorem sum_perm_succ {n : ℕ} (H : (Fin n → Fin (n + 1)) → A) : ∑ π : Perm (Fin (n + 1)), (π.sign : ℤ) • H (fun j => π j.succ) =
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 • ∑ π : Perm (Fin n), (π.sign : ℤ) • H fun j => i.succAbove (π j) := by
  let e (p : Fin (n + 1) × Perm (Fin n)) : Perm (Fin (n + 1)) := p.1.cycleRange.symm * Perm.decomposeFin.symm (0, p.2)
  have b : e.Bijective := by
    refine (Fintype.bijective_iff_injective_and_card e).2 ⟨?_, Fintype.card_congr Perm.decomposeFin.symm⟩
    rintro ⟨i, π⟩ ⟨j, ρ⟩ h
    obtain rfl : i = j := by simpa [e] using congr($h 0)
    simpa [e] using h
  rw [← b.sum_comp, Fintype.sum_prod_type]
  simp [e, Finset.smul_sum, mul_smul]

theorem sd_eq_sum (n : ℕ) (c : List V → A) : ∃ F : (Fin n → V) → A, ∀ σ : Fin n → V,
    sd n c (.ofFn σ) = ∑ π : Equiv.Perm (Fin n), (π.sign : ℤ) • F (σ ∘ π) := by
  induction n generalizing c with
  | zero => exact ⟨fun _ => c [], by simp [sd]⟩
  | succ n ih =>
    choose F hF using ih
    refine ⟨fun σ => F (fun t => c (bar (.ofFn σ) :: t)) fun j => σ j.succ, fun σ => ?_⟩
    have (π : Equiv.Perm (Fin (n + 1))) : bar (.ofFn (σ ∘ π)) = bar (.ofFn σ) := by
      simp only [bar_ofFn, Function.comp, Equiv.sum_comp π σ]
    simp only [sd, cob_ofFn, hF, this]
    exact (sum_perm_succ fun u => F (fun t => c (bar (.ofFn σ) :: t)) (σ ∘ u)).symm

theorem sd_perm {n : ℕ} (c : List V → A) (σ : Fin n → V) (π : Equiv.Perm (Fin n)) :
    sd n c (.ofFn (σ ∘ π)) = (π.sign : ℤ) • sd n c (.ofFn σ) := by
  obtain ⟨F, h⟩ := sd_eq_sum n c
  rw [h, h, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun ρ => ?_
  simp [smul_smul, ← mul_assoc, Function.comp_assoc]

theorem sd_deg {n : ℕ} (c : List V → A) {σ : Fin n → V} {i j : Fin n} (e : σ i = σ j) (ne : i ≠ j) : sd n c (.ofFn σ) = 0 := by
  obtain ⟨F, h⟩ := sd_eq_sum n c
  rw [h]
  have : σ ∘ Equiv.swap i j = σ := funext (Equiv.apply_swap_eq_self e)
  refine Finset.sum_ninvolution (Equiv.swap i j * ·) (fun π => ?_) (by simp [ne]) (by simp) (by simp)
  simp [← Function.comp_assoc, this, ne]

end ArtinSoluble.L.FE.AltSd
