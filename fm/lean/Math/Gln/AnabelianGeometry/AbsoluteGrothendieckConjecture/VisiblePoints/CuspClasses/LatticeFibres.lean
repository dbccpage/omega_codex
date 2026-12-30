import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.W80.Ind
open AbsoluteGrothendieck.W72
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def fib_red (k : ℕ) {h : ℕ} (a : Fin h → ℤ_[p]) : Fin h → ZMod (p ^ k) := fun i => PadicInt.toZModPow k (a i)
def fib_lift (k : ℕ) {h : ℕ} (t : Fin h → ZMod (p ^ k)) : Fin h → ℤ_[p] := fun i => ((t i).val : ℤ_[p])

theorem fib_cong (k : ℕ) {h : ℕ} (a a' : Fin h → ℤ_[p]) : Cong k a a' ↔ fib_red k a = fib_red k a' := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  rfl

theorem lattice_reduce_lift_mod_pow_eq (k : ℕ) {h : ℕ} (t : Fin h → ZMod (p ^ k)) : fib_red k (fib_lift k t) = t := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  funext i
  simp only [fib_red, fib_lift, map_natCast, ZMod.natCast_zmod_val]

theorem fib_add (k : ℕ) {h : ℕ} (a a' : Fin h → ℤ_[p]) : fib_red k (a + a') = fib_red k a + fib_red k a' := by
  funext i
  simp only [fib_red, Pi.add_apply, map_add]

theorem fib_map (k : ℕ) {hA h : ℕ} (π : (Fin hA → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) {a a' : Fin hA → ℤ_[p]}
    (e : fib_red k a = fib_red k a') : fib_red k (π a) = fib_red k (π a') := by
  rw [← fib_cong] at e ⊢
  choose c hc using e
  have h1 : a - a' = (p : ℤ_[p]) ^ k • c := funext hc
  intro i
  refine ⟨π c i, ?_⟩
  rw [← Pi.sub_apply, ← map_sub, h1, map_smul]
  rfl

open Classical in
theorem fib_card {hA h : ℕ} (k : ℕ) (π : (Fin hA → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]))
    (hπ : Function.Surjective π) : ∃ Ξ : Finset (Fin hA → ℤ_[p]), (∀ a, ∃ ξ ∈ Ξ, Cong k a ξ) ∧
      (∀ ξ ∈ Ξ, ∀ ξ' ∈ Ξ, Cong k ξ ξ' → ξ = ξ') ∧
      ∀ b : Fin h → ℤ_[p], (Ξ.filter fun ξ => Cong k (π ξ) b).card = p ^ (k * (hA - h)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp⟩
  have hinj : Function.Injective (fib_lift (p := p) k (h := hA)) := Function.LeftInverse.injective (lattice_reduce_lift_mod_pow_eq k)
  refine ⟨Finset.univ.image (fib_lift k), fun a => ⟨fib_lift k (fib_red k a),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [fib_cong, lattice_reduce_lift_mod_pow_eq]⟩, ?_, fun b => ?_⟩
  · intro ξ hξ ξ' hξ' hc
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hξ
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hξ'
    rw [fib_cong, lattice_reduce_lift_mod_pow_eq, lattice_reduce_lift_mod_pow_eq] at hc
    rw [hc]
  let f : (Fin hA → ZMod (p ^ k)) →+ (Fin h → ZMod (p ^ k)) :=
    AddMonoidHom.mk' (fun t => fib_red k (π (fib_lift k t))) fun s t => by
      rw [← fib_add, ← map_add]
      exact fib_map k π (by rw [fib_add, lattice_reduce_lift_mod_pow_eq, lattice_reduce_lift_mod_pow_eq, lattice_reduce_lift_mod_pow_eq])
  have hf : ∀ y, y ∈ Set.range f := fun y => by
    obtain ⟨a, ha⟩ := hπ (fib_lift k y)
    refine ⟨fib_red k a, ?_⟩
    change fib_red k (π (fib_lift k (fib_red k a))) = y
    rw [fib_map k π (lattice_reduce_lift_mod_pow_eq k (fib_red k a)), ha, lattice_reduce_lift_mod_pow_eq]
  have hle : h ≤ hA := le_of_fin_surjective ℤ_[p] π hπ
  have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Finset.sum_congr rfl fun y _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf (fib_red k b)),
    Finset.sum_const, smul_eq_mul] at h1
  simp only [Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const, Fintype.card_fin] at h1
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
  have h2 : (p ^ k) ^ hA = (p ^ k) ^ h * p ^ (k * (hA - h)) := by
    rw [pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
  rw [h2] at h1
  rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero _ (pow_ne_zero _ hp))) h1]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fib_cong]
  rfl

end
end AbsoluteGrothendieck.W80.Ind
