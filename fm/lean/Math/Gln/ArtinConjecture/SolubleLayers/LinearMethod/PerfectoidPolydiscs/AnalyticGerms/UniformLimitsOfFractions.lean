import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Polynomials
noncomputable section
open Filter Topology
open MvPolynomial (eval)
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {I J : Type} {N N' : Set (I → ℂ_[p])} {F G : (I → ℂ_[p]) → ℂ_[p]}
namespace AnalyticGerms₂

theorem add_le {a b c : ℂ_[p]} {ε : ℝ} (h : ‖a‖ ≤ ε) (k : ‖b‖ ≤ ε) (e : c = a + b := by ring) : ‖c‖ ≤ ε := e ▸ C.Rec.Ser.add_le' h k
theorem sub_le {a b c : ℂ_[p]} {ε : ℝ} (h : ‖a‖ ≤ ε) (k : ‖b‖ ≤ ε) (e : c = a - b := by ring) : ‖c‖ ≤ ε := e ▸ C.Rec.Ser.sub_le' h k
theorem ne_zero {a : ℂ_[p]} (h : 1 ≤ ‖a‖) : a ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h)

variable (N) in
def frac : Subalgebra ℂ_[p] ((I → ℂ_[p]) → ℂ_[p]) where
  carrier := {F | ∃ P Q : MvPolynomial I ℂ_[p], ∀ u ∈ N, 1 ≤ ‖eval u Q‖ ∧ F u = eval u P / eval u Q}
  algebraMap_mem' c := ⟨.C c, 1, by simp⟩
  mul_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', k⟩ => ⟨P * P', Q * Q', fun u m => by
    simp [one_le_mul_of_one_le_of_one_le, h u m, k u m, div_mul_div_comm]⟩
  add_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', k⟩ => ⟨P * Q' + Q * P', Q * Q', fun u m => by
    simp [one_le_mul_of_one_le_of_one_le, h u m, k u m, div_add_div _ _ (ne_zero (h u m).1) (ne_zero (k u m).1)]⟩

variable (N) in
def alg : Subalgebra ℂ_[p] ((I → ℂ_[p]) → ℂ_[p]) where
  carrier := {F | (∃ B, ∀ u ∈ N, ‖F u‖ ≤ B) ∧ ∀ ε > 0, ∃ g ∈ frac N, ∀ u ∈ N, ‖F u - g u‖ ≤ ε}
  algebraMap_mem' c := ⟨⟨‖c‖, fun _ _ => le_rfl⟩, fun ε e => ⟨_, (frac N).algebraMap_mem c, by simp [e.le]⟩⟩
  add_mem' := fun ⟨⟨_, b⟩, h⟩ ⟨⟨_, b'⟩, k⟩ => ⟨⟨_, fun u m => norm_add_le_of_le (b u m) (b' u m)⟩, fun ε e =>
    let ⟨g, a, h⟩ := h ε e; let ⟨g', a', k⟩ := k ε e; ⟨_, add_mem a a', fun u m => add_le (h u m) (k u m) (add_sub_add_comm ..)⟩⟩
  mul_mem' := fun ⟨⟨B, b⟩, h⟩ ⟨⟨B', b'⟩, k⟩ => ⟨⟨_, fun u m => norm_mul_le_of_le (b u m) (b' u m)⟩, fun ε e => by
    obtain ⟨d, d0, l⟩ := exists_pos_mul_lt e B'
    obtain ⟨d', d0', l'⟩ := exists_pos_mul_lt e (B + d)
    obtain ⟨g, a, h⟩ := h d d0
    obtain ⟨g', a', k⟩ := k d' d0'
    exact ⟨_, mul_mem a a', fun u m => add_le ((norm_mul_le_of_le (b' u m) (h u m)).trans l.le)
      ((norm_mul_le_of_le (norm_sub_le_of_le (b u m) (h u m)) (k u m)).trans l'.le) (by simp only [Pi.mul_apply]; ring)⟩⟩

theorem of_frac (h : F ∈ frac N) {B} (b : ∀ u ∈ N, ‖F u‖ ≤ B) : F ∈ alg N := ⟨⟨B, b⟩, fun ε e => ⟨F, h, by simp [e.le]⟩⟩
theorem const (c : ℂ_[p]) : (fun _ => c) ∈ alg N := (alg N).algebraMap_mem c
theorem coord (i : I) {B} (b : ∀ u ∈ N, ‖u i‖ ≤ B) : (· i) ∈ alg N := of_frac ⟨.X i, 1, by simp⟩ b

theorem mono (h : F ∈ alg N) (le : N' ⊆ N) : F ∈ alg N' := ⟨h.1.imp fun _ b u m => b u (le m), fun ε e =>
  let ⟨g, ⟨P, Q, a⟩, k⟩ := h.2 ε e; ⟨g, ⟨P, Q, fun u m => a u (le m)⟩, fun u m => k u (le m)⟩⟩

theorem limit (h : ∀ ε > 0, ∃ G ∈ alg N, ∀ u ∈ N, ‖F u - G u‖ ≤ ε) : F ∈ alg N :=
  let ⟨_, ⟨⟨B, b⟩, _⟩, k⟩ := h 1 one_pos
  ⟨⟨1 + B, fun u m => by simpa using norm_add_le_of_le (k u m) (b u m)⟩, fun ε e =>
    let ⟨_, a, h⟩ := h ε e; let ⟨g, a, k⟩ := a.2 ε e; ⟨g, a, fun u m => add_le (h u m) (k u m)⟩⟩

theorem of_eq (h : F ∈ alg N) (eq : ∀ u ∈ N, F u = G u) : G ∈ alg N := limit fun ε e => ⟨F, h, fun u m => by simp [eq u m, e.le]⟩

theorem series {g : ℕ → (I → ℂ_[p]) → ℂ_[p]} {b : ℕ → ℝ} (h : ∀ n, g n ∈ alg N) (t : Tendsto b atTop (𝓝 0))
    (le : ∀ n, ∀ u ∈ N, ‖g n u‖ ≤ b n) (s : ∀ u ∈ N, HasSum (g · u) (F u)) : F ∈ alg N := limit fun ε e => by
  obtain ⟨r, l⟩ := eventually_atTop.1 (t.eventually (ge_mem_nhds e))
  refine ⟨∑ n ∈ .range r, g n, sum_mem fun n _ => h n, fun u m => ?_⟩
  rw [Finset.sum_apply]
  exact C.Rec.Ser.hasSum_norm_le ((hasSum_nat_add_iff' r).2 (s u m)) e.le fun n => (le _ u m).trans (l _ (by omega))

theorem inv (h : F ∈ alg N) {c : ℝ} (c0 : 0 < c) (le : ∀ u ∈ N, c ≤ ‖F u‖) : F⁻¹ ∈ alg N := by
  refine ⟨⟨c⁻¹, fun u m => (norm_inv _).trans_le (inv_anti₀ c0 (le u m))⟩, fun ε e => ?_⟩
  obtain ⟨g, ⟨P, Q, a⟩, k⟩ := h.2 (min (c / 2) (ε * (c * (c / 2)))) (by positivity)
  simp only [le_min_iff] at k
  have l (u) (m : u ∈ N) : c / 2 ≤ ‖g u‖ := by linarith [norm_sub_norm_le (F u) (g u), (k u m).1, le u m]
  obtain ⟨z, hz⟩ := NormedField.exists_lt_norm ℂ_[p] (c / 2)⁻¹
  have z0 : z ≠ 0 := norm_pos_iff.1 (hz.trans' (by positivity))
  refine ⟨g⁻¹, ⟨.C z * Q, .C z * P, fun u m => ⟨?_, by simp [a u m, mul_div_mul_left _ _ z0]⟩⟩, fun u m => ?_⟩
  · have : c / 2 ≤ ‖eval u P‖ := (l u m).trans (by rw [(a u m).2, norm_div]; exact div_le_self (norm_nonneg _) (a u m).1)
    rw [map_mul, MvPolynomial.eval_C, norm_mul, ← inv_mul_cancel₀ (half_pos c0).ne']; gcongr
  · rw [Pi.inv_apply, Pi.inv_apply, inv_sub_inv (norm_pos_iff.1 (c0.trans_le (le u m))) (norm_pos_iff.1 ((half_pos c0).trans_le (l u m))),
      norm_div, norm_mul, norm_sub_rev]
    exact div_le_of_le_mul₀ (by positivity) e.le ((k u m).2.trans (by gcongr; exacts [le u m, l u m]))

theorem comp {M : Set (J → ℂ_[p])} {Φ : (J → ℂ_[p]) → I → ℂ_[p]} (h : F ∈ alg N) (a : ∀ i, (Φ · i) ∈ alg M) (maps : ∀ u ∈ M, Φ u ∈ N) :
    (fun u => F (Φ u)) ∈ alg M := limit fun ε e => by
  obtain ⟨g, ⟨P, Q, b⟩, k⟩ := h.2 ε e
  have poly (P : MvPolynomial I ℂ_[p]) : (fun u => eval (Φ u) P) ∈ alg M := by
    induction P using MvPolynomial.induction_on <;> simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exacts [const _, (alg M).add_mem ‹_› ‹_›, (alg M).mul_mem ‹_› (a _)]
  exact ⟨_, mul_mem (poly P) (inv (poly Q) one_pos fun u m => (b _ (maps u m)).1), fun u m => by
    simpa [(b _ (maps u m)).2, div_eq_mul_inv] using k _ (maps u m)⟩

structure Sat (s : Finset I) (δ : ℝ) (N : Set (I → ℂ_[p])) : Prop where
  pos : 0 < δ
  mem : ∀ u ∈ N, ∀ v : I → ℂ_[p], (∀ i ∈ s, ‖v i - u i‖ < δ) → v ∈ N

structure Thick (l : Filter (I → ℂ_[p])) : Prop where
  bdd : ∀ i, ∃ B, ∀ᶠ u in l, ‖u i‖ ≤ B
  sat : ∀ M ∈ l, ∃ N ∈ l, N ⊆ M ∧ ∃ s δ, Sat s δ N

def germs (l : Filter (I → ℂ_[p])) : Subalgebra ℂ_[p] ((I → ℂ_[p]) → ℂ_[p]) where
  carrier := {F | ∀ᶠ N in l.smallSets, F ∈ alg N}
  algebraMap_mem' c := .of_forall fun _ => const c
  add_mem' h k := (Eventually.and h k).mono fun _ h => add_mem h.1 h.2
  mul_mem' h k := (Eventually.and h k).mono fun _ h => mul_mem h.1 h.2

variable {l : Filter (I → ℂ_[p])}

theorem mem_germs : F ∈ germs l ↔ ∃ N ∈ l, F ∈ alg N := eventually_smallSets' fun _ _ le h => mono h le

theorem germs_congr (h : F ∈ germs l) (e : F =ᶠ[l] G) : G ∈ germs l :=
  (Eventually.and h (eventually_smallSets_forall.2 e)).mono fun _ h => of_eq h.1 h.2

theorem germs_inv (h : F ∈ germs l) {c : ℝ} (c0 : 0 < c) (e : ∀ᶠ u in l, c ≤ ‖F u‖) : F⁻¹ ∈ germs l :=
  (Eventually.and h (eventually_smallSets_forall.2 e)).mono fun _ h => inv h.1 c0 h.2

theorem Thick.coord (t : Thick l) (i : I) : (· i) ∈ germs l := let ⟨_, h⟩ := t.bdd i; mem_germs.2 ⟨_, h, AnalyticGerms₂.coord i fun _ h => h⟩

theorem Thick.exists (t : Thick l) {P : Set (I → ℂ_[p]) → Prop} (h : ∀ᶠ N in l.smallSets, P N) : ∃ N ∈ l, P N ∧ ∃ s δ, Sat s δ N :=
  let ⟨M, m, h⟩ := eventually_smallSets.1 h; let ⟨N, m, le, s⟩ := t.sat M m; ⟨N, m, h N le, s⟩

end AnalyticGerms₂
end ArtinSoluble.L.BerkovichSpaces
