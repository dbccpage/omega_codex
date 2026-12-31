import Gln.GaussianModel.FiniteCovers.CostFunction.Forcing
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Function Plane.Band Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} {Ω Ω' Ω'' S α β : Type}

def Controls (l : Lens Ω' Ω) (v : Ω → α) (g : Equiv.Perm Ω') : Prop := ∀ ⦃a s⦄, v a = v (l.get s) → g (l.set a s) = l.set a (g s)

namespace Controls
variable {l : Lens Ω' Ω} {v : Ω → α} {g g' : Equiv.Perm Ω'}

theorem one : Controls l v 1 := fun _ _ _ => rfl

variable (h : Controls l v g)
include h

theorem get (s) : l.get (g s) = l.get s := by simpa using congrArg l.get (h (a := l.get s) (s := s) rfl)

theorem mul (k : Controls l v g') : Controls l v (g * g') := fun a s e => by
  simp only [Equiv.Perm.mul_apply]; rw [k e, h (by rwa [k.get])]

theorem symm : Controls l v g.symm := fun a s e => by
  obtain ⟨s, rfl⟩ := g.surjective s
  rw [h.get] at e; simp [← h e]

theorem mono {w : Ω → β} (f : v.FactorsThrough w) : Controls l w g := fun _ _ e => h (f e)

theorem lift (m : Lens Ω'' Ω') : Controls (m.trans l) v (m.perm g) := fun a s e => by simp [h (s := m.get s) e]

theorem rest {s s'} (e : v (l.get s) = v (l.get s')) (r : l.rest s = l.rest s') : l.rest (g s) = l.rest (g s') := by
  rw [← l.rest_eq_iff.1 r, h e.symm, l.rest_set]

theorem commute {γ : Equiv.Perm Ω} (e : ∀ a, v (γ a) = v a) : Commute (l.perm γ) g := Equiv.ext fun s => by simp [h (e _), h.get]

theorem d2_le [Finite Ω'] [Nonempty Ω'] [Fintype Ω] (M : Model G Ω') (k : Ω → β) :
    d2 (M.gate g • (M.restrict l).neg k) ((M.restrict l).neg k) ≤ 2 * √(given v k) := by
  have := Fintype.ofFinite Ω'
  rw [M.neg_restrict, M.gate_smul_neg, M.d2_neg, two_mul, ← l.uniform.given_eq v k]
  refine (M.d2_flag_le _ _).trans (add_le_add ?_ ?_) <;> refine Real.sqrt_le_sqrt (given_mono ?_ ?_) <;>
    simp only [FactorsThrough, Prod.mk.injEq, h.symm.get]
  · exact fun s s' a e => ⟨a.1, h.symm.rest e a.2⟩
  · exact fun _ _ a => a.1
  · exact fun s s' a e => ⟨a.1, by simpa using h.rest (by simpa only [h.symm.get] using e) a.2⟩
  · exact fun _ _ a => a.1

end Controls

variable [AddCommGroup S] {φ φ' : Z → Ω → S}

@[simps] def record (φ : Ω → S) : Equiv.Perm (Ω × S) :=
  ⟨fun s => (s.1, s.2 + φ s.1), fun s => (s.1, s.2 - φ s.1), fun _ => by simp, fun _ => by simp⟩

@[simps] def records (h : Stepwise φ) : Perms Z (Ω × S) := ⟨fun z => record (φ z), h.comp _⟩

theorem controls_record {l : Lens Ω' Ω} {v : Ω → α} {φ : Ω' → S} (h : φ.FactorsThrough fun s => v (l.get s)) :
    Controls (Lens.fst.trans l) v (record φ) := fun a s e => by simpa using h (by simpa using e)

theorem perms_ext {g h : Perms Z Ω} (e : ∀ z s, g.1 z s = h.1 z s) : g = h := Subtype.ext (funext fun z => Equiv.ext (e z))

open Classical in
def entry (N : ℕ) [Nonempty Ω] (v : Ω → α) (s : Ω) : Ω → ZMod N := Pi.single (invFun v (v s)) 1

theorem entry_factors (N : ℕ) [Nonempty Ω] (v : Ω → α) : (entry N v).FactorsThrough v := fun _ _ e => by simp only [entry, e]

theorem sum_entry {N : ℕ} [Nonempty Ω] [Fintype Ω] [Module (ZMod N) S] (v : Ω → α) (f : α → S) (s) : ∑ c, entry N v s c • f (v c) = f (v s) := by
  classical simp [entry, Pi.single_apply, invFun_eq]

variable [Fact (G.sites ⊆ P.sitesᶜ)]

theorem commute_records {M : Model G (Ω × S)} (h : Stepwise φ) {g : Perms Z Ω} (e : ∀ z s, φ z (g.1 z s) = φ z s) :
    Commute (M.gates (records h)) ((M.restrict .fst).gates g) := by
  rw [M.gates_restrict]; exact Commute.map (perms_ext fun z s => by simp [e]) _

theorem conj_records {M : Model G (Ω × S)} (h : Stepwise φ) (g : Perms Z Ω) :
    ((M.restrict .fst).gates g)⁻¹ * M.gates (records h) * (M.restrict .fst).gates g = M.gates (records (h.map₂ g.2 fun φ g s => φ (g s))) := by
  rw [M.gates_restrict, ← map_inv, ← map_mul, ← map_mul]; exact congrArg _ (perms_ext fun z s => by simp)

theorem exists_word (N : ℕ) [NeZero N] [Finite Ω] [Nonempty Ω] [Finite S] [Module (ZMod N) S] (M : Model G (Ω × S)) :
    ∃ M₁ M₂ : Model G (Ω × (Ω → ZMod N)), M₁.restrict .fst = M.restrict .fst ∧ M₂.restrict .fst = M.restrict .fst ∧
      ∀ {v : Z → Ω → α} {w : Z → Ω → β} {φ : Z → Ω → S} (a : Stepwise v) (b : Stepwise w) (c : Stepwise φ), ∃ g : P.Gates,
        (∀ z, (M.restrict .fst).Spare (g.1 z)) ∧ ∀ z, (φ z).FactorsThrough (fun s => (v z s, w z s)) → (M.gates (records c)).1 z =
          (let x := M₁.gates (records (a.comp (entry N))); let y := M₂.gates (records (b.comp (entry N))); let k := x⁻¹ * g * x * g⁻¹
            y⁻¹ * k * y * k⁻¹).1 z := by
  have := Fintype.ofFinite Ω
  obtain ⟨M, rfl⟩ := M.exists_extend (Lens.prod .id (.fst : Lens (S × (Ω → ZMod N) × (Ω → ZMod N)) S))
  refine ⟨M.restrict (.prod .id (.trans .snd .fst)), M.restrict (.prod .id (.trans .snd .snd)), ?_, ?_, fun {v w φ} a b c => ?_⟩
  iterate 2 simp [Model.restrict, Lens.trans]
  let f (x : (Ω → α) × (Ω → β) × (Ω → S)) (t : (Ω → ZMod N) × (Ω → ZMod N)) : S :=
    ∑ i, t.1 i • ∑ j, t.2 j • extend (fun s => (x.1 s, x.2.1 s)) x.2.2 0 (x.1 i, x.2.1 j)
  let g (x) : Equiv.Perm (Ω × S × (Ω → ZMod N) × (Ω → ZMod N)) :=
    ⟨fun s => (s.1, s.2.1 + f x s.2.2, s.2.2), fun s => (s.1, s.2.1 - f x s.2.2, s.2.2), fun _ => by simp, fun _ => by simp⟩
  refine ⟨M.gates ⟨_, (a.prod (b.prod c)).comp g⟩, fun z => ?_, fun z h => ?_⟩
  · convert M.spare_restrict_gate_of_commute .fst (γ := g (v z, w z, φ z)) fun _ _ => rfl using 1
    exacts [by simp [Model.restrict, Lens.trans], rfl]
  simp only [Model.gates_restrict, ← map_inv, ← map_mul]
  refine congrArg M.gate (Equiv.ext fun ⟨s, r, t, t'⟩ => ?_)
  have : f (v z, w z, φ z) (t + entry N (v z) s, t' + entry N (w z) s) =
      f (v z, w z, φ z) (t + entry N (v z) s, t') + f (v z, w z, φ z) (t, t' + entry N (w z) s) - f (v z, w z, φ z) (t, t') + φ z s := by
    have e : f (v z, w z, φ z) (entry N (v z) s, entry N (w z) s) = φ z s := by
      simp only [f]
      rw [sum_entry (v z) fun x => ∑ j, entry N (w z) s j • extend (fun s => (v z s, w z s)) (φ z) 0 (x, w z j),
        sum_entry (w z) fun y => extend (fun s => (v z s, w z s)) (φ z) 0 (v z s, y)]
      exact h.extend_apply 0 s
    rw [← e]; simp only [f, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]; abel
  simp [g, this]; abel

theorem word_le {Γ : Type*} [Group Γ] {ℓ : Γ → ℝ} (mul : ∀ a b, ℓ (a * b) ≤ ℓ a + ℓ b) (inv : ∀ a, ℓ a⁻¹ = ℓ a) (x y g : Γ) :
    ℓ (y⁻¹ * (x⁻¹ * g * x * g⁻¹) * y * (x⁻¹ * g * x * g⁻¹)⁻¹) ≤ 4 * ℓ x + 2 * ℓ y + 4 * ℓ g := by
  have (a b : Γ) : ℓ (a⁻¹ * b * a * b⁻¹) ≤ 2 * ℓ a + 2 * ℓ b := by linarith [mul (a⁻¹ * b * a) b⁻¹, mul (a⁻¹ * b) a, mul a⁻¹ b, inv a, inv b]
  linarith [this y (x⁻¹ * g * x * g⁻¹), this x g]

end FiniteCoverTheory.Cost.Tests
