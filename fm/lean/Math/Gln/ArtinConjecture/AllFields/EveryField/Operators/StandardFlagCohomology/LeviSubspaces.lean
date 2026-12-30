import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.StandardSites
import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.CubesAtPoint
noncomputable section
open scoped Classical
open Matrix Module
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
open Ch ArtinAllFields.Cx EndAndLeviPositions
variable {p j N a₀ m d d' : ℕ} {k K E E' : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {ℬ : Set ℕ}
  [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E']

variable (N k K E E' a₀ ℬ) in
structure Blocks where
  θ : SquareMatrix₁₃ N K →ₗ[k] E × E'
  onto : ∀ z, ∃ l ∈ upper k (insert a₀ ℬ), θ l = z
  fst : ∀ l, (θ l).1 = 0 ↔ ∀ r c, ¬ Root (insert a₀ ℬ) r c → ¬ Root (insert a₀ ℬ) c r → r.1 < a₀ → l r c = 0
  snd : ∀ l, (θ l).2 = 0 ↔ ∀ r c, ¬ Root (insert a₀ ℬ) r c → ¬ Root (insert a₀ ℬ) c r → a₀ ≤ r.1 → l r c = 0

namespace Blocks
variable (B : Blocks N a₀ k K E E' ℬ)

def fl (U : Submodule k E × Submodule k E') : Submodule k (SquareMatrix₁₃ N K) := upper k (insert a₀ ℬ) ⊓ (U.1.prod U.2).comap B.θ

theorem mono : Monotone B.fl := fun _ _ h _ m => ⟨m.1, h.1 m.2.1, h.2 m.2.2⟩

theorem leviSubspaceLift_bot : B.fl ⊥ = off k (¬ Root (insert a₀ ℬ) · ·) := by
  ext l
  refine (and_congr_right' ((B.fst l).and (B.snd l))).trans ⟨fun h r c n => ?_, fun h => ⟨fun r c ⟨_, _, _⟩ => h r c fun ⟨_, _, _⟩ => by omega,
    fun r c n _ _ => h r c n, fun r c n _ _ => h r c n⟩⟩
  exact (em _).elim (h.1 r c) fun m => (lt_or_ge _ _).elim (h.2.1 r c n m) (h.2.2 r c n m)

theorem leviSubspaceLift_le {U} {W : Submodule k (SquareMatrix₁₃ N K)} (b : B.fl ⊥ ≤ W) (h : U.1.prod U.2 ≤ (upper k (insert a₀ ℬ) ⊓ W).map B.θ) : B.fl U ≤ W := fun l m => by
  obtain ⟨l', k, e⟩ := h m.2
  exact (W.sub_mem_iff_left k.2).1 (b ⟨Submodule.sub_mem _ m.1 k.1, by simp [e]⟩)

theorem leviSubspaceLift_sup (U W) : B.fl (U ⊔ W) = B.fl U ⊔ B.fl W := by
  refine (B.leviSubspaceLift_le (le_sup_of_le_left (B.mono bot_le)) ((Submodule.prod_sup_prod _ _ _ _).ge.trans (sup_le (fun z m => ?_) fun z m => ?_))).antisymm
    (B.mono.le_map_sup _ _) <;> obtain ⟨l, u, rfl⟩ := B.onto z
  exacts [⟨l, ⟨u, Submodule.mem_sup_left ⟨u, m⟩⟩, rfl⟩, ⟨l, ⟨u, Submodule.mem_sup_right ⟨u, m⟩⟩, rfl⟩]

theorem iff {W} : (∀ a ∈ insert a₀ ℬ, Btw (st N K a) W) ∧ Split (st N K a₀) W ↔ ∃ U, B.fl U = W := by
  have sp {l l' : SquareMatrix₁₃ N K} (a : ∀ r c : Fin N, c.1 < N → a₀ ≤ r.1 → l' r c = 0) (b : ∀ r c : Fin N, c.1 < a₀ → 0 ≤ r.1 → (l - l') r c = 0) : B.θ l' = ((B.θ l).1, 0) :=
    Prod.ext (.symm (by simpa [sub_eq_zero] using (B.fst _).2 fun r c n _ h => b r c (not_le.1 fun k => n ⟨a₀, .inl rfl, h, k⟩) (by simp)))
      ((B.snd _).2 fun r c _ _ => a r c c.2)
  rw [btw_iff, ← B.leviSubspaceLift_bot]
  simp only [Split, st, ← stp_zero_eq_bot, ← stp_eq_top_of_le le_rfl, mem_parab]
  constructor
  · rintro ⟨⟨a, b⟩, s⟩
    refine ⟨((W.map B.θ).comap (.inl ..), (W.map B.θ).comap (.inr ..)), (B.leviSubspaceLift_le a ?_).antisymm fun l m => ?_⟩
    · rw [inf_of_le_right b]; exact Submodule.prod_le_iff .. |>.2 ⟨Submodule.map_comap_le .., Submodule.map_comap_le ..⟩
    obtain ⟨l', k, x, y⟩ := s l m
    exact ⟨b m, ⟨l', k, sp x y⟩, _, W.sub_mem m k, by ext <;> simp [sp x y]⟩
  rintro ⟨U, rfl⟩
  refine ⟨⟨B.mono bot_le, inf_le_left⟩, fun l m => ⟨.of fun r c => if r.1 < a₀ then l r c else 0, (and_iff_right_of_imp ?_).2
    ⟨fun r c _ h => if_neg h.not_gt, fun r c h _ => sub_eq_zero.2 (ite_eq_left_iff.2 fun n => (m.1 r c ⟨a₀, .inl rfl, h, not_lt.1 n⟩).symm).symm⟩⟩⟩
  exact fun h => ⟨fun r c k => by simp [m.1 r c k], by simpa [sp h.1 h.2] using m.2.1⟩

variable (p j) in
def vx (U : Submodule k E × Submodule k E') : (area p j N k K a₀ ℬ).vx := ⟨(1, B.fl U), one_smul _ _, B.iff.2 ⟨U, rfl⟩⟩

theorem spans [Fact p.Prime] [Fact j.Prime] [NeZero N] [FiniteDimensional k E] [FiniteDimensional k E'] (fin : ℬ.Finite) (hd : finrank k E = d)
    (hd' : finrank k E' = d') (le : m ≤ d + d') (y : (area p j N k K a₀ ℬ).O) {𝒵}
    (mem : ∀ (o : Fin d ⊕ Fin d' ≃ Fin m) e e', (∀ T ≠ ∅, T ≠ .univ → ¬ Has p j (B.fl (sp e e' T)) y.1 ∧ ¬ Kills j (B.fl (sp e e' T)) y.1) →
      (fun T => B.vx p j (sp e e' {i | o i ∈ T})) ∈ 𝒵) : Spans (y ∈ (ok p j N a₀ k K ∅ fin).supp.Z ·) m 𝒵 := by
  have ki {U : Submodule k (SquareMatrix₁₃ N K)} (h : Kills j U y.1) : ∃ ξ : SquareMatrix₁₃ N K, ξ.det ≠ 0 ∧ ∀ r c, (∀ x, single r c x ∈ U) → ξ c r = 0 :=
    (near_det h (xi_det y.2.1)).imp fun ξ h => ⟨h.2, fun r c m => (traceForm_nondegenerate ℚ K).1 _ fun x => by simpa [trace_mul_single] using h.1 _ (m x)⟩
  have e (s) : y ∈ (ok p j N a₀ k K ∅ fin).supp.Z s ↔ Has p j (⨆ v ∈ s, v.1.2) y.1 ∧ Kills j (⨅ v ∈ s, v.1.2) y.1 := by
    have im {α β γ : Type} [CompleteLattice γ] (f : α → β) (F : β → γ) (s : List α) : ⨆ v ∈ s.map f, F v = ⨆ v ∈ s, F (f v) ∧ ⨅ v ∈ s.map f, F v = ⨅ v ∈ s, F (f v) :=
      ⟨eq_of_forall_ge_iff (by simp), eq_of_forall_le_iff (by simp)⟩
    change _ ∧ _ ∧ _ ↔ _
    rw [(im ..).1, (im ..).2]; simp
  simp only [e]
  refine spans_of_lattice hd hd' le (·.1.2) (B.vx p j) B.leviSubspaceLift_sup (fun U W => (B.mono.map_inf_le U W).antisymm fun l ⟨a, b⟩ => ⟨a.1, ⟨a.2.1, b.2.1⟩, a.2.2, b.2.2⟩)
    (fun v => B.iff.1 v.2.2) (Has p j · y.1) (Kills j · y.1) has_inf kills_sup (fun h => ?_) (fun h => subsingleton_of_forall_eq 0 fun x => ?_)
    (fun h => subsingleton_of_forall_eq 0 fun x => ?_) mem
  · obtain ⟨l, m, n⟩ := near_det h y.2.1.2
    exact n (det_eq_zero_of_column_eq_zero 0 fun r => B.leviSubspaceLift_bot.le m r 0 fun ⟨_, _, _, h⟩ => by simp at h; omega)
  · obtain ⟨l, -, e⟩ := B.onto (x, 0)
    obtain ⟨ξ, n, z⟩ := ki h
    obtain ⟨o, _⟩ : ∃ o : Fin N, o.1 = 0 := ⟨0, rfl⟩
    exact (congrArg Prod.fst e).symm.trans ((B.fst l).2 fun _ _ _ _ _ => (n (det_eq_zero_of_column_eq_zero o fun c => z o c fun x =>
      ⟨fun _ _ ⟨_, _, _⟩ => if_neg (by omega), trivial, (B.snd _).2 fun _ _ _ _ _ => if_neg (by omega)⟩)).elim)
  · obtain ⟨l, -, e⟩ := B.onto (0, x)
    obtain ⟨ξ, n, z⟩ := ki h
    obtain ⟨o, _⟩ : ∃ o : Fin N, o.1 = N - 1 := ⟨.rev 0, rfl⟩
    exact (congrArg Prod.snd e).symm.trans ((B.snd l).2 fun _ _ _ _ _ => (n (det_eq_zero_of_row_eq_zero o fun r => z r o fun x =>
      ⟨fun _ _ ⟨_, _, _⟩ => if_neg (by omega), (B.fst _).2 fun _ _ n _ _ => if_neg fun _ => n ⟨a₀, .inl rfl, by omega⟩, trivial⟩)).elim)

end ArtinAllFields.EF.Op.StandardFlagCohomology.Blocks
