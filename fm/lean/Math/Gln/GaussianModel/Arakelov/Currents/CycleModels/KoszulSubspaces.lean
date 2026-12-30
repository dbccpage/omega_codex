import Gln.GaussianModel.Arakelov.GradedModules.KoszulEstimates
import Gln.GaussianModel.Arakelov.GradedModules.SegreProducts

noncomputable section
namespace Arakelov.Current
open Finset Function Arakelov.Graded
open GaussianVarieties.Jets (kos kos_apply)
open QuaternionForms (Gauge)
open scoped ENNReal
variable {G A C Λ M σ τ : Type} [AddCommGroup G] [Ring A] [CommRing C] [Ring Λ] [AddCommGroup M] [Module Λ M] [LinearOrder σ] [Fintype σ] [LinearOrder τ] [Fintype τ] {r : ℕ}
  (μ : Gauge Λ)

abbrev chains (σ : Type) (L : G → Submodule Λ M) (u a : G) : Submodule Λ (Finset σ → M) := .pi .univ fun V => L (a + #V • u)

def koszulHomologySize (z : σ → Module.End Λ M) (L : G → Submodule Λ M) (u a : G) := μ.homology (kos z) (chains σ L u a) (chains σ L u a)

abbrev IsExact (z : σ → Module.End Λ M) (L : G → Submodule Λ M) (u a : G) : Prop := koszulHomologySize (.strict Λ) z L u a = 0

variable {z : σ → Module.End Λ M} {L : G → Submodule Λ M} {u v a : G}

theorem isExact_iff : IsExact z L u a ↔ ∀ c ∈ chains σ L u a, kos z c = 0 → ∃ b ∈ chains σ L u a, kos z b = c := Gauge.strict_eq_zero.trans (forall_congr' fun _ => and_imp)

theorem koszulHomologySize_congr {G' : Type} [AddCommGroup G'] {L' : G' → _} {u' a'} (h : ∀ n ≤ Fintype.card σ, L (a + n • u) = L' (a' + n • u')) : koszulHomologySize μ z L u a = koszulHomologySize μ z L' u' a' := by
  simp only [koszulHomologySize, chains, h _ (card_le_univ _)]

theorem homology_eq {𝒜 : Graded G A} {T : 𝒜.Mod Λ} {s : σ → A} (i : ∀ a, T a →ₗ[Λ] M) (inj : ∀ a, Injective (i a)) (range : ∀ a, (i a).range = L a)
    (comm : ∀ a b j m, a + u = b → i b (T.act a b (s j) m) = z j (i a m)) : T.homology μ s (a + #· • u) = koszulHomologySize μ z L u a := by
  rw [koszulHomologySize, show chains σ L u a = Submodule.map (LinearMap.piMap fun V => i (a + #V • u)) ⊤ by ext; simp [← range, funext_iff, Classical.skolem],
    μ.homology_map (d := T.koszul s _) (fun m => funext fun V => ?_) (.piMap fun _ => inj _), μ.homology_top]; rfl
  simp only [LinearMap.coe_piMap, Pi.map_apply, Mod.koszul_apply, kos_apply, map_sum, map_zsmul]
  exact sum_congr rfl fun j k => by rw [comm _ _ _ _ (by rw [← card_erase_add_one k]; module)]

theorem kos_single (m : M) (V) : kos z (Pi.single ∅ m) V = ∑ j, if V = {j} then z j m else 0 := by
  rw [kos_apply, ← Fintype.sum_ite_mem]
  refine sum_congr rfl fun j _ => ?_
  obtain rfl | n := eq_or_ne V {j}
  · simp [RamanujanBound.Koszul.sign, filter_singleton]
  · simp +contextual [n, Pi.single_apply, erase_eq_empty_iff, ne_empty_of_mem (a := j)]

theorem IsExact.mem (h : IsExact z L u a) (comm : ∀ i j, Commute (z i) (z j)) (inj : ∀ m, (∀ j, z j m = 0) → m = 0) {m} (k : ∀ j, z j m ∈ L (a + u)) : m ∈ L a := by
  obtain ⟨b, i, e⟩ := isExact_iff.1 h (kos z (Pi.single ∅ m)) (fun V _ => by rw [kos_single]; exact sum_mem fun j _ => by split_ifs <;> simp [*]) (GaussianVarieties.Jets.kos_kos comm _)
  rw [← sub_eq_zero.1 (inj (b ∅ - m) fun j => by simpa [kos_apply, RamanujanBound.Koszul.sign, filter_singleton, sub_eq_zero] using congrFun e {j})]
  simpa using i ∅ trivial

theorem mem_of_pow (stable : ∀ j a, ∀ m ∈ L a, z j m ∈ L (a + u)) (comm : ∀ i j, Commute (z i) (z j)) (n : ℕ) (e : σ → ℕ) (l : ∑ j, e j < n)
    (closed : ∀ k < n, ∀ m, (∀ j, z j m ∈ L (a + k • u + u)) → m ∈ L (a + k • u)) {m} (h : ∀ j, (z j ^ e j) m ∈ L (a + e j • u)) : m ∈ L a := by
  induction n generalizing a e m with
  | zero => cases l
  | succ n ih =>
    by_cases! k : ∃ j, e j = 0
    · exact k.elim fun j e => by simpa [e] using h j
    refine (by simpa using closed 0 n.succ_pos m : (∀ j, z j m ∈ L (a + u)) → m ∈ L a) fun j => ih (update e j (e j - 1)) ?_ (fun k l => ?_) fun i => ?_
    · exact (sum_lt_sum (g := e) (by grind) ⟨j, by simp [Nat.pos_of_ne_zero (k j)]⟩).trans_le (by omega)
    · rw [add_assoc a, ← succ_nsmul']; exact closed _ (by omega)
    obtain rfl | n := eq_or_ne i j
    · obtain ⟨t, e⟩ := Nat.exists_eq_add_one_of_ne_zero (k i); simpa [e, pow_succ, succ_nsmul', add_assoc] using h i
    · rw [update_of_ne n, add_right_comm, ← Module.End.mul_apply, (comm i j).pow_left]; exact stable _ _ _ (h i)

variable (ρ : C →+* Module.End Λ M) (L)

def keeps : Graded G C where
  deg e := ⟨⟨⟨{f | ∀ a, ∀ m ∈ L a, ρ f m ∈ L (a + e)}, by simp +contextual [add_mem]⟩, by simp⟩, by simp⟩
  one_mem := by simp
  mul_mem' {_ _ f g} h k _ _ i := by simpa [mul_comm f g, add_assoc] using k _ _ (h _ _ i)

abbrev kept : (keeps L ρ).Mod Λ := .ofFamily (ρ.fromOpposite fun _ _ => .map (.all ..) _) L fun a _ _ h m i => by simpa using h a m i

variable {L ρ}

theorem kept_act {a b f} (h : f ∈ (keeps L ρ).deg (b - a)) (m) : ((kept L ρ).act a b f m).1 = ρ f m.1 := by simp [h]

theorem along_kept {y : σ → (keeps L ρ).Central} (h : ∀ j, (y j).deg = u) : (kept L ρ).along μ y a = koszulHomologySize μ (fun j => ρ (y j).val) L u a :=
  .trans (congrArg ((kept L ρ).homology μ _) (by simp [h])) (homology_eq μ (T := kept L ρ) (s := fun j => (y j).val) (u := u) (a := a) (L · |>.subtype) (fun _ => Subtype.val_injective) (by simp) fun _ _ j _ e => kept_act ((y j).maps (by rwa [h])) _)

def toAxes {y : Fin (r + 1) → C} (h : ∀ j, y j ∈ (keeps L ρ).deg u) : (keeps L ρ).Axes r := ⟨⊤, u, trivial, y, h, fun _ => .all _⟩

theorem koszulHomologySize_le {y : Fin (r + 1) → C} {z : σ → C} {c : ℕ} {ε} (pos : 0 < c) (p : ∀ j, y j ∈ (keeps L ρ).deg u) (q : ∀ k, z k ∈ (keeps L ρ).deg v)
    (divide : ∀ j, ∃ g : σ → C, (∀ k, g k ∈ (keeps L ρ).deg (c • u - v)) ∧ ∑ k, z k * g k = y j ^ c)
    (small : ∀ m ≤ Fintype.card σ, ∀ n ≤ Axes.reach r c, koszulHomologySize μ (ρ <| y ·) L u (a + m • v + n • u) ≤ ε) : koszulHomologySize μ (ρ <| z ·) L v a ≤ Axes.loss r c * 2 ^ Fintype.card σ * ε :=
  (along_kept μ (y := fun k => ⟨v, z k, q k, .all _⟩) fun _ => rfl).ge.trans <| (toAxes p).along_le μ (fun k => ⟨v, z k, q k, .all _⟩) pos
    (fun _ _ j => (divide j).imp fun _ h => ⟨h.1, fun _ b c _ _ m => congrArg ((kept L ρ).act b c · m) h.2.symm⟩) fun V n l => by
      rw [← Mod.along_axis, along_kept μ (u := u) fun _ => rfl, sum_const]; exact small _ (card_le_univ V) n l

variable (σ τ) in
theorem exists_segre (r : ℕ) : ∃ n, ∀ {G C Λ M : Type} [AddCommGroup G] [CommRing C] [Ring Λ] [AddCommGroup M] [Module Λ M] {L : G → Submodule Λ M} {ρ : C →+* _} {u v a : G} {x : σ → C}
    {y : τ → C} {s : Fin r → σ × τ}, Surjective s → (∀ j, x j ∈ (keeps L ρ).deg u) → (∀ j, y j ∈ (keeps L ρ).deg v) →
      (∀ p ≤ n, ∀ q ≤ (n : ℕ), IsExact (ρ <| x ·) L u (a + p • u + q • v) ∧ IsExact (ρ <| y ·) L v (a + p • u + q • v)) → IsExact (fun j => ρ (x (s j).1 * y (s j).2)) L (u + v) a := by
  obtain ⟨n, l⟩ : ∃ n, Fintype.card σ ≤ n ∧ Fintype.card τ ≤ n ∧ 0 < n := ⟨Fintype.card σ + Fintype.card τ + 1, by omega⟩
  refine ⟨Fintype.card (Fin r) + n * n, fun {_ _ Λ _ _ _ _ _ _ L ρ u v a x y s} onto hx hy h => ?_⟩
  let X j : (keeps L ρ).Central := ⟨u, _, hx j, .all _⟩
  let Y j : (keeps L ρ).Central := ⟨v, _, hy j, .all _⟩
  have := (kept L ρ).along_segre (.strict Λ) (x := X) (y := Y) (u := u) (v := v) (a := a) (ε := 0) (fun _ => rfl) (fun _ => rfl) onto l fun p i q j => by
    rw [along_kept _ (y := X) (u := u) fun _ => rfl, along_kept _ (y := Y) (u := v) fun _ => rfl]; exact (h p i q j).imp Eq.le Eq.le
  rw [along_kept _ (u := u + v) fun _ => rfl, mul_zero] at this; exact bot_unique this

end Arakelov.Current
