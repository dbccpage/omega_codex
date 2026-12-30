import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.PolytopeVertices

namespace FormsAsCovers.Cover.Model
open Finset RamanujanBound RamanujanBound.Koszul FormsAsCovers.Tests.Sec

section
variable {Λ C M σ τ : Type} [Ring Λ] [CommRing C] [AddCommGroup M] [Module Λ M] [Module C M] [LinearOrder σ] [LinearOrder τ] {N : ℕ → Submodule Λ M}
  {x : σ → C} {u : τ → C} {a p q : ℕ} {b c : Finset σ → M}

def Low (q : ℕ) (c : Finset σ → M) : Prop := ∀ S, q ≤ #S → c S = 0

theorem exists_low (h : Low (q + 1) (d x b)) : ∃ c, Low q c ∧ d x c = d x b ∧ ∀ S, c S = b S ∨ c S = 0 := by
  refine ⟨fun S => if #S < q then b S else 0, fun S l => by simp [l.not_gt], funext fun S => ?_, fun S => by dsimp only; split <;> simp⟩
  obtain l | l := le_or_gt #S q
  · exact d_congr fun U s => by simp [(card_lt_card s).trans_le l]
  · exact (sum_eq_zero fun i m => by simp [card_erase_of_mem m, show ¬#S - 1 < q by omega]).trans (h S l).symm

theorem d_column (c : Finset σ → Finset τ → M) (S T) : d x c S T = d x (c · T) S := by simp [d_apply]

variable (N x) in
def Bounds (a : ℕ) (c : Finset σ → M) : Prop := ∃ b : Finset σ → M, (∀ S, b S ∈ N (a + #S)) ∧ d x b = c

theorem exactMod_iff : ExactMod x N ⊥ 0 ↔ ∀ a c, (∀ S, c S ∈ N (a + #S)) → d x c = 0 → Bounds N x a c := by
  simp [ExactMod, Bounds, funext_iff, sub_eq_zero.trans eq_comm]

variable (N x) in
def ExactBelow (p : ℕ) : Prop := ∀ a c, Low p c → (∀ S, c S ∈ N (a + #S)) → d x c = 0 → Bounds N x a c

variable (N) in
def Twice (a : ℕ) (c : Finset σ → Finset τ → M) : Prop := ∀ S T, c S T ∈ N (a + #S + #T)

variable (rx : ∀ i, Raises N (x i))
include rx

theorem Twice.d {c : Finset σ → Finset τ → M} (h : Twice N a c) : Twice N a (d x c) := fun S T => by
  rw [d_column, add_right_comm]; exact d_raises rx (fun S => add_right_comm a #S #T ▸ h S T) S

variable (ru : ∀ j, Raises N (u j)) (ex : ExactMod u N ⊥ 0)
include ru ex

theorem ExactBelow.chase (h : ExactBelow N x p) (l : q ≤ p) {b : Finset σ → Finset τ → M} (m : Twice N a b) (low : Low (q + 1) (d x b)) (z : d u ∘ d x b = 0) :
    ∃ v, Twice N a v ∧ d u ∘ d x v = d x b := by
  induction q generalizing b with
  | zero =>
    obtain ⟨c, z, e, -⟩ := exists_low low
    exact ⟨0, fun _ _ => zero_mem _, by simp [← e, show c = 0 from funext (z · (Nat.zero_le _))]⟩
  | succ q ih =>
    obtain ⟨c, low, e, part⟩ := exists_low low
    replace m : Twice N a c := fun S T => by obtain e | e := part S <;> rw [e]; exacts [m S T, zero_mem _]
    rw [← e] at z ⊢
    rw [← d_comp] at z
    choose w mem eq using fun T : Finset τ => h (a + #T) (fun S => d u (c S) T) (fun S k => by simp [low S (l.trans k)])
      (fun S => add_right_comm a #S #T ▸ d_raises ru (m S) T) (funext fun S => (d_column (d u ∘ c) S T).symm.trans (congrFun₂ z S T))
    replace eq : d x (fun S T => w T S) = d u ∘ c := funext₂ fun S T => (d_column ..).trans (congrFun (eq T) S)
    obtain ⟨v, mv, ev⟩ := ih (by omega) (b := fun S T => w T S) (fun S T => add_right_comm a #T #S ▸ mem T S) (fun S k => by simp [eq, low S k])
      (by ext1; simp [eq])
    choose r mr er using fun S => exactMod_iff.1 ex (a + #S) ((c - d x v) S) (fun T => sub_mem (m S T) (mv.d rx S T))
      ((map_sub ..).trans (sub_eq_zero.2 (congrFun (ev.trans eq) S).symm))
    exact ⟨r, mr, by rw [← d_comp, show d u ∘ r = _ from funext er]; simp⟩

theorem ExactBelow.bounds (h : ExactBelow N x p) (low : Low (p + 1) c) (m : ∀ S, c S ∈ N (a + #S)) (all : ∀ j, Bounds N x (a + 1) (u j • c)) : Bounds N x a c := by
  choose b mem e using all
  let z (S) (T : Finset τ) := if T = ∅ then c S else 0
  let w (S) (T : Finset τ) := (∑ j ∈ T, sign j T • if T.erase j = ∅ then b j else 0) S
  have eq : d x w = d u ∘ z := funext₂ fun S T => by
    rw [d_column, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun j _ => by by_cases k : T.erase j = ∅ <;> simp only [map_zsmul, z, k, ite_true, ite_false, e] <;> simp
  obtain ⟨v, mv, ev⟩ := h.chase rx ru ex le_rfl (a := a) (b := w) (fun S T => by
    simp only [w, Finset.sum_apply, Pi.smul_apply]
    refine sum_mem fun j i => zsmul_mem ?_ _
    split_ifs with k
    · rw [← card_erase_add_one i, k, add_right_comm]; exact mem j S
    · exact zero_mem _) (fun S l => by simp [eq, z, low S l, ← Pi.zero_def]) (by ext1; simp [eq])
  refine ⟨(v · ∅), (mv · ∅), funext fun S => ?_⟩
  obtain ⟨r, -, k⟩ := exactMod_iff.1 ex (a + #S) (d x v S - z S) (fun T => sub_mem (mv.d rx S T) (by by_cases k : T = ∅ <;> simp [z, k, m]))
    ((map_sub ..).trans (sub_eq_zero.2 (congrFun (ev.trans eq) S)))
  simpa [d_apply u, z, d_column, sub_eq_zero] using (congrFun k ∅).symm

theorem exactMod_of_torsion [Finite τ] {e : ℕ} (kills : ∀ j a c, (∀ S, c S ∈ N (a + #S)) → d x c = 0 → Bounds N x (a + e) (u j ^ e • c)) [Fintype σ] : ExactMod x N ⊥ 0 := by
  suffices ∀ p, ExactBelow N x p from exactMod_iff.2 fun a c => this (Fintype.card σ + 1) a c fun S l => absurd S.card_le_univ (by omega)
  intro p
  induction p with
  | zero => exact fun a c z _ _ => ⟨0, fun _ => zero_mem _, by simp [show c = 0 from funext (z · (Nat.zero_le _))]⟩
  | succ p h =>
  suffices ∀ (k : τ → ℕ) a c, Low (p + 1) c → (∀ S, c S ∈ N (a + #S)) → (∀ j, Bounds N x (a + k j) (u j ^ k j • c)) → Bounds N x a c from
    fun a c l m z => this _ a c l m (kills · a c m z)
  intro k
  induction k using WellFoundedLT.induction with | _ k ih
  intro a c low m all
  by_cases! z : ∃ j, k j = 0
  · exact z.elim fun j z => by simpa [z] using all j
  refine h.bounds rx ru ex low m fun j => ih (Function.update k j (k j - 1)) (by simpa using Nat.pos_of_ne_zero (z j)) _ _ (fun S l => by simp [low S l])
    (fun S => add_right_comm a #S 1 ▸ ru j (m S)) fun i => ?_
  obtain rfl | ne := eq_or_ne i j
  · rw [Function.update_self, smul_smul, pow_sub_one_mul (z i), show a + 1 + (k i - 1) = a + k i by have := z i; omega]; exact all i
  obtain ⟨b, m, e⟩ := all i
  rw [Function.update_of_ne ne]
  exact ⟨u j • b, fun S => by convert ru j (m S) using 2; omega, by rw [map_smul, e, smul_comm]⟩

end

open Grand Grand.Variety GaussianFoundations.Laurent
variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {r : ℕ} {X : Variety K E r} {L : Val E → ℝ} {x : Fin (r + 1) → Cen X}

variable (L x) in
def Reaches (φ : E) : Prop := ∃ b : Fin (r + 1) → X.Lim, (∀ i, b i ∈ X.𝒜 (r • L)) ∧ ∑ i, x i * b i = X.unit ((r + 1) • φ)

theorem reaches (h : IsParams X L x) {φ} (m : ∀ G : Val E, G φ ≤ L G) : Reaches L x φ :=
  (X.exists_solution (g := fun (_ : Unit) i => x i) (a := fun _ => X.unit ((r + 1) • φ)) (D := fun _ => r • L) <| .of_forall fun n ξ k =>
    (h.onto (X.isPolytope_narrow n) (add_comm ((r + 1) • L) _ ▸ X.unit_mem (fun G => (map_nsmul ..).trans_le (nsmul_le_nsmul_right (m G) _)) _ ξ k)).imp
      fun _ h => ⟨add_comm (r • L) _ ▸ h.1, fun _ => h.2⟩).imp fun _ h => ⟨h.1, h.2 ()⟩

theorem isParams_of_reaches (l : IsPolytope L) (mem : ∀ i, (x i).1 ∈ X.𝒜 L) {τ : Type} [Fintype τ] {φ : τ → E} (le : ∀ j (G : Val E), G (φ j) ≤ L G)
    (ge : ∀ G : Val E, ∃ j, L G ≤ G (φ j)) (h : ∀ j, Reaches L x (φ j)) : IsParams X L x := by
  let : LinearOrder τ := .lift' _ (Fintype.equivFin τ).injective
  refine ⟨mem, fun {Q} q => ?_⟩
  have raises {f : Cen X} (m : f.1 ∈ X.𝒜 L) : Raises (fun a => X.Γ (Q + a • L)) f := fun a v h => X.Γ_mono (le_of_eq (by module)) (m _ v h)
  refine exactMod_of_torsion (u := (cenUnit X <| φ ·)) (e := r + 1) (raises <| mem ·) (fun j => raises (X.unit_mem (le j))) (exactMod_iff.2 fun a c m z => ?_) fun j a c m z => ?_
  · have e (T : Finset τ) : 0 + (Q + a • L) + ∑ _ ∈ T, L = Q + (a + #T) • L := by rw [sum_const]; module
    obtain ⟨b, k, eq⟩ := (exactFrom X).koszul (cenUnit X) (fun φ P _ v m => X.map_Γ φ P ▸ Submodule.mem_map_of_mem m) (φ := φ) (fun _ => l) le ge (q.add (l.nsmul a))
      (c := c) (fun T => e T ▸ m T) z
    exact ⟨b, fun T => X.Γ_mono (e T).le (k T), eq⟩
  obtain ⟨b, mb, e⟩ := h j
  refine ⟨∑ i, contract i (b i • c), fun S => ?_, funext fun S => ?_⟩
  · rw [Finset.sum_apply]
    refine sum_mem fun i _ => ?_
    rw [contract]; split_ifs with n
    exacts [zero_mem _, zsmul_mem (X.Γ_mono (le_of_eq (by rw [card_insert_of_notMem n]; module)) (mb i _ _ (m _))) _]
  have (i : Fin (r + 1)) : d x (contract i (b i • c)) S = ((x i).1 * b i) • c S := by
    have zero : d x (b i • c) = 0 := (d_comp x (DistribSMul.toLinearMap (Cen X) X.Amb (b i)) c).trans (by simp [z])
    have := d_contract x i (b i • c) S
    rw [zero, show contract i 0 S = (0 : X.Amb) by simp [contract], add_zero] at this
    exact this.trans (mul_smul (x i).1 (b i) (c S)).symm
  simp only [map_sum, Finset.sum_apply, this, ← sum_smul, e, AddChar.map_nsmul_eq_pow]; rfl

end FormsAsCovers.Cover.Model
