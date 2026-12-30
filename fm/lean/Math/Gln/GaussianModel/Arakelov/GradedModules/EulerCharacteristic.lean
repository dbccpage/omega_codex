import Gln.GaussianModel.Arakelov.GradedModules.CentralForms

noncomputable section
open Finset Function
open scoped ENNReal

namespace QuaternionForms.Gauge
variable {Λ M : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] (μ : Gauge Λ) {d : Module.End Λ M} {P Q : Submodule Λ M}

theorem length_eq (dd : ∀ m, d (d m) = 0) (q : ∀ m ∈ Q, d m ∈ P) : μ P ⊥ = μ.homology d P Q + (μ (Q.map d) ⊥ + μ (P.map d) ⊥) := by
  rw [← add_assoc, homology, μ.add_of_le (Submodule.map_le_iff_le_comap.2 fun m k => by exact ⟨q m k, dd m⟩) bot_le, add_comm, μ.map_add_ker]

end QuaternionForms.Gauge

namespace Arakelov.Graded.Mod
open QuaternionForms (Gauge)
variable {G A Λ σ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} [LinearOrder σ] {S U : 𝒜.Mod Λ} (T : 𝒜.Mod Λ) (μ : Gauge Λ)
  {s : σ → A} {d : Finset σ → G} {p : Prop} {r : ℕ} {x : 𝒜.Axes r} {a : G}

theorem enorm_sub_toReal {u v w : ℝ≥0∞} (h : u ≤ w) (k : v ≤ w) : ‖u.toReal - v.toReal‖ₑ ≤ w := by
  obtain rfl | n := eq_or_ne w ⊤
  · exact le_top
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_of_le_toReal (abs_sub_le_of_nonneg_of_le (by simp) (ENNReal.toReal_mono n h) (by simp) (ENNReal.toReal_mono n k))

def parity (d : Finset σ → G) (p : Prop) : Submodule Λ (∀ V, T (d V)) := .pi {V | ¬(Even #V ↔ p)} fun _ => ⊥

def half (s : σ → A) (d : Finset σ → G) (p : Prop) := μ.homology (T.koszul s d) (T.parity d p) (T.parity d ¬p)

def euler (s : σ → A) (d : Finset σ → G) : ℝ := (T.half μ s d True).toReal - (T.half μ s d False).toReal

theorem koszul_parity {q} (e : q ↔ ¬p) (m) (h : m ∈ T.parity d p) : T.koszul s d m ∈ T.parity d q := fun V (n : ¬_) =>
  (T.koszul_apply ..).trans <| sum_eq_zero fun j k => by
    rw [← card_erase_add_one k, Nat.even_add_one, e, not_iff_not] at n
    simp [show m (V.erase j) = 0 from h _ n]

theorem half_le : T.half μ s d p ≤ T.homology μ s d := by
  classical
  refine μ.le_of_map .id (fun _ h => h.2) fun m h ⟨b, e⟩ => ?_
  let c (V) := if Even #V ↔ p then 0 else b V
  have k : c ∈ T.parity d ¬p := fun V n => ite_eq_left (by simp at n; tauto)
  refine ⟨c, k, funext fun V => ?_⟩
  by_cases n : Even #V ↔ p
  · have := T.koszul_parity (s := s) (p := p) .rfl (b - c) (fun V (n : ¬_) => by simp [c, n]) V (by simp [n])
    rw [map_sub, e] at this; exact (sub_eq_zero.1 this).symm
  · exact (T.koszul_parity not_not.symm _ k V n).trans (h.1 V n).symm

theorem euler_le : ‖T.euler μ s d‖ₑ ≤ T.homology μ s d := enorm_sub_toReal (T.half_le μ) (T.half_le μ)

theorem euler_eq [Fintype σ] (dd : ∀ m, T.koszul s d (T.koszul s d m) = 0) (fin : ∀ V, T.length μ (d V) ≠ ⊤) :
    T.euler μ s d = ∑ V, (-1) ^ #V * T.len μ (d V) := by
  classical
  have e (p) : ∑ V, (if Even #V ↔ p then T.len μ (d V) else 0) = (T.half μ s d p).toReal +
      (μ ((T.parity d ¬p).map (T.koszul s d)) ⊥ + μ ((T.parity d p).map (T.koszul s d)) ⊥).toReal := by
    have e : μ (T.parity d p) ⊥ = ∑ V, if Even #V ↔ p then T.length μ (d V) else 0 := by
      convert μ.pi (M := (T <| d ·)) (fun V => if Even #V ↔ p then ⊤ else ⊥) (fun _ => ⊥) using 2
      · ext; refine forall_congr' fun V => ?_; by_cases h : Even #V ↔ p <;> simp [h]
      · simp
      · split <;> simp
    have f (V) (_ : V ∈ univ) : (if Even #V ↔ p then T.length μ (d V) else 0) ≠ ⊤ := by split <;> simp [fin]
    rw [μ.length_eq dd (T.koszul_parity not_not.symm)] at e
    have g := ENNReal.add_ne_top.1 (e.trans_ne (ENNReal.sum_ne_top.2 f))
    rw [half, ← ENNReal.toReal_add g.1 g.2, e, ENNReal.toReal_sum f]; simp only [apply_ite]; simp +contextual [len]
  have a := e True; have b := e False
  rw [not_true_eq_false] at a; rw [not_false_eq_true, add_comm (μ _ _)] at b
  rw [euler, ← add_sub_add_right_eq_sub, ← a, ← b, ← sum_sub_distrib]
  exact sum_congr rfl fun V _ => by rw [neg_one_pow_eq_ite]; by_cases h : Even #V <;> simp only [h] <;> simp

theorem sum_len_le [Fintype σ] (y : σ → 𝒜.Central) (fin : ∀ V : Finset σ, T.length μ (a + ∑ j ∈ V, (y j).deg) ≠ ⊤) :
    ‖∑ V : Finset σ, (-1) ^ #V * T.len μ (a + ∑ j ∈ V, (y j).deg)‖ₑ ≤ T.along μ y a :=
  T.euler_eq μ (T.koszul_koszul y fun _ => rfl) fin ▸ T.euler_le μ

theorem euler_eq_fwdDiff (fin : ∀ k ≤ r + 1, T.length μ (a + k • x.unit) ≠ ⊤) :
    (fwdDiff x.unit)^[r + 1] (T.len μ) a = (-1) ^ (r + 1) * T.euler μ x.form (x.from a) := by
  rw [T.euler_eq μ T.koszul_sq fun V => fin _ ((card_le_univ V).trans (by simp)), fwdDiff_iter_eq_sum_shift, ← powerset_univ,
    sum_powerset_apply_card fun k => (-1) ^ k * T.len μ (a + k • x.unit), card_fin, mul_sum]
  refine sum_congr rfl fun k m => ?_
  rw [zsmul_eq_mul]; push_cast
  rw [pow_sub₀ _ (by simp) (mem_range_succ_iff.1 m), ← inv_pow, inv_neg_one]; ring

variable {T}

theorem Regular.fwdDiff {W} (h : T.Regular x W) (m : a ∈ W) (fin : ∀ k ≤ r + 1, T.length μ (a + k • x.unit) ≠ ⊤) :
    (fwdDiff x.unit)^[r + 1] (T.len μ) a = 0 := by
  simpa [-iterate_succ, T.euler_eq_fwdDiff μ fin] using (T.euler_le μ).trans_eq (h.koszulDefect_eq_zero_of_regular μ m)

theorem euler_add {φ : S.Hom T} {ψ : T.Hom U} (dd : ∀ m, T.koszul s d (T.koszul s d m) = 0) (h : ∀ V, Short φ ψ (d V))
    (a : S.homology μ s d ≠ ⊤) (b : T.homology μ s d ≠ ⊤) (c : U.homology μ s d ≠ ⊤) : T.euler μ s d = S.euler μ s d + U.euler μ s d := by
  let g : (∀ V, S (d V)) →ₗ[Λ] ∀ V, T (d V) := .pi fun V => φ _ ∘ₗ .proj V
  let f : (∀ V, T (d V)) →ₗ[Λ] ∀ V, U (d V) := .pi fun V => ψ _ ∘ₗ .proj V
  have u (p) : T.parity d p ⊓ f.ker = (S.parity d p).map g := by
    refine le_antisymm (fun m k => ?_) (Submodule.map_le_iff_le_comap.2 fun m k =>
      ⟨fun V n => by simp [g, show m V = 0 from k V n], funext fun V => (h V).exact.apply_apply_eq_zero _⟩)
    choose v e using fun V => ((h V).exact _).1 (congrFun k.2 V)
    exact ⟨v, fun V n => (h V).injective (((e V).trans (k.1 V n)).trans (map_zero _).symm), funext e⟩
  have v (p) : (T.parity d p).map f = U.parity d p := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun m k V n => by simp [f, show m V = 0 from k V n]) fun m k => ?_
    choose v e using fun V => (h V).surjective (m V)
    classical
    exact ⟨fun V => if m V = 0 then 0 else v V, fun V n => ite_eq_left (k V n), funext fun V => by simp +contextual [f, apply_ite, e]⟩
  have := congrArg ENNReal.toReal (μ.herbrand (f := f) (d' := U.koszul s d) (P := T.parity d True) (Q := T.parity d False) dd
    (fun _ => funext (ψ.koszul _)) (T.koszul_parity (by simp)) (T.koszul_parity (by simp)))
  simp only [u, v, μ.homology_map (f := g) (d := S.koszul s d) (d' := T.koszul s d) (fun _ => funext (φ.koszul _)) (.piMap fun V => (h V).injective)] at this
  have n {T : 𝒜.Mod Λ} (k : T.homology μ s d ≠ ⊤) := And.intro (ne_top_of_le_ne_top k (T.half_le μ (p := True))) (ne_top_of_le_ne_top k (T.half_le μ (p := False)))
  simp only [half, euler, not_true_eq_false, not_false_eq_true] at n ⊢
  simp [ENNReal.toReal_add, n a, n b, n c] at this
  linarith

end Arakelov.Graded.Mod
