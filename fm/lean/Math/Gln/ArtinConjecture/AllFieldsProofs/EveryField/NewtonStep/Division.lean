import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option maxSynthPendingDepth 3
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.NewtonStepAlgebra
open ArtinSoluble IsLocalRing
variable {R : Type} [CommRing R] [CA.IsCNL R]

theorem jac : Ring.jacobson R = maximalIdeal R := IsLocalRing.ringJacobson_eq_maximalIdeal R

theorem mem_of_forall {J : Ideal R} {a : R} (h : ∀ n : ℕ, a ∈ J ⊔ maximalIdeal R ^ n) : a ∈ J := by
  by_cases hJ : J = ⊤
  · simp [hJ]
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJ
  have : IsLocalRing (R ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have ne : (maximalIdeal R).map (Ideal.Quotient.mk J) ≠ ⊤ := by
    intro e
    have := congrArg (Ideal.comap (Ideal.Quotient.mk J)) e
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.2 (le_maximalIdeal hJ), Ideal.comap_top] at this
    exact (maximalIdeal.isMaximal R).ne_top this
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot (R ⧸ J), ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ ne, Submodule.mem_iInf]
  intro n
  rw [← Ideal.map_pow]
  obtain ⟨j, hj, x, hx, rfl⟩ := Submodule.mem_sup.1 (h n)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add]
  exact Ideal.mem_map_of_mem _ hx

theorem exists_sec (J : Ideal R) :
    ∃ σ : R → R, (∀ a, σ a - a ∈ J) ∧ ∀ (n : ℕ) (a b : R), a - b ∈ J ⊔ maximalIdeal R ^ n → σ a - σ b ∈ maximalIdeal R ^ n := by
  let P : ℕ → (R → R) → Prop := fun n r => (∀ a, a - r a ∈ J ⊔ maximalIdeal R ^ n) ∧ ∀ a b, a - b ∈ J ⊔ maximalIdeal R ^ n → r a = r b
  have next' : ∀ n r, P n r → ∃ r', P (n + 1) r' ∧ ∀ a, r a - r' a ∈ maximalIdeal R ^ n := by
    rintro n r ⟨h1, h2⟩
    choose j hj x hx e using fun a => Submodule.mem_sup.1 (h1 a)
    let o : R → R := fun a => (Ideal.Quotient.mk (J ⊔ maximalIdeal R ^ (n + 1)) a).out
    have ho : ∀ a, a - o a ∈ J ⊔ maximalIdeal R ^ (n + 1) := fun a => Ideal.Quotient.eq.1 (Quotient.out_eq _).symm
    refine ⟨fun a => r (o a) + x (o a), ⟨fun a => ?_, fun a b h => ?_⟩, fun a => ?_⟩
    · rw [show a - (r (o a) + x (o a)) = (a - o a) + j (o a) by linear_combination -e (o a)]
      exact add_mem (ho a) (Ideal.mem_sup_left (hj _))
    · simp only [o, Ideal.Quotient.eq.2 h]
    · rw [h2 a (o a) (sup_le_sup_left (Ideal.pow_le_pow_right n.le_succ) J (ho a))]
      simpa using neg_mem (hx (o a))
  choose next hnext using next'
  let r : (n : ℕ) → {r // P n r} := fun n => Nat.rec ⟨fun _ => 0, fun a => by simp, fun _ _ _ => rfl⟩
    (fun n r => ⟨next n r.1 r.2, (hnext n r.1 r.2).1⟩) n
  have cau : ∀ {m n}, m ≤ n → ∀ a, (r m).1 a - (r n).1 a ∈ maximalIdeal R ^ m := by
    intro m n le
    induction n, le using Nat.le_induction with
    | base => simp
    | succ n le ih =>
      intro a
      simpa using add_mem (ih a) (Ideal.pow_le_pow_right le ((hnext n (r n).1 (r n).2).2 a))
  choose L hL using fun a => IsPrecomplete.prec' (I := maximalIdeal R) (M := R) (fun n => (r n).1 a)
    (fun {m n} le => SModEq.sub_mem.2 (by simpa using cau le a))
  have hL : ∀ a n, (r n).1 a - L a ∈ maximalIdeal R ^ n := fun a n => by simpa using SModEq.sub_mem.1 (hL a n)
  refine ⟨L, fun a => mem_of_forall fun n => ?_, fun n a b h => ?_⟩
  · simpa using neg_mem (add_mem ((r n).2.1 a) (Ideal.mem_sup_right (hL a n)))
  · simpa [(r n).2.2 a b h] using sub_mem (hL b n) (hL a n)

theorem isUnit_natCast {p N : ℕ} [Fact p.Prime] (hN : ¬ p ∣ N) (hp : ¬ IsUnit (p : R)) : IsUnit (N : R) := by
  by_contra h
  have := Int.cast_one (R := R) ▸ congrArg (Int.cast (R := R)) (((Nat.coprime_iff_gcd_eq_one.1
    ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hN))) ▸ Nat.gcd_eq_gcd_ab p N : ((1 : ℕ) : ℤ) = _)
  exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_iff_one _ |>.2 <| this ▸ by
    push_cast; exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_right _ _ h))

theorem exists_root {N : ℕ} (hN : IsUnit (N : R)) :
    ∃ r : R → R, ∀ a, a - 1 ∈ maximalIdeal R → r a - 1 ∈ maximalIdeal R ∧ r a ^ N = a := by
  have := fun a (ha : a - 1 ∈ maximalIdeal R) => HenselianRing.is_henselian (R := R) (I := maximalIdeal R)
    (Polynomial.X ^ N - Polynomial.C a) (Polynomial.monic_X_pow_sub_C a fun h => by simp [h] at hN) 1
    (by simpa using neg_mem ha) (by simpa [Polynomial.derivative_X_pow] using hN.map (Ideal.Quotient.mk (maximalIdeal R)))
  classical
  refine ⟨fun a => if h : a - 1 ∈ maximalIdeal R then (this a h).choose else 1, fun a ha => ?_⟩
  simp only [dif_pos ha]
  exact ⟨(this a ha).choose_spec.2, sub_eq_zero.1 (by simpa [Polynomial.IsRoot] using (this a ha).choose_spec.1)⟩

theorem sub_mem_of_pow {N : ℕ} (hN : IsUnit (N : R)) {I : Ideal R} {a b : R} (ha : a - 1 ∈ maximalIdeal R)
    (hb : b - 1 ∈ maximalIdeal R) (h : a ^ N - b ^ N ∈ I) : a - b ∈ I := by
  rw [← geom_sum₂_mul] at h
  refine (Ideal.unit_mul_mem_iff_mem I ?_).1 h
  refine (residue_ne_zero_iff_isUnit _).1 ?_
  have ra : residue R a = 1 := by rw [← sub_eq_zero, ← map_one (residue R), ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.2 ha
  have rb : residue R b = 1 := by rw [← sub_eq_zero, ← map_one (residue R), ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.2 hb
  simpa [ra, rb] using (hN.map (residue R)).ne_zero

theorem exists_div {u : R} {𝔟 I₀ : Ideal R} (inj : ∀ b ∈ 𝔟, u * b ∈ I₀ → b ∈ I₀) (m l : ℕ) :
    ∃ c : ℕ, ∀ (N : ℕ), ∀ b ∈ 𝔟, u ^ m * b ∈ Ideal.span {u ^ (m + l)} * 𝔟 ⊔ I₀ ⊔ maximalIdeal R ^ (N + c) →
      b ∈ Ideal.span {u ^ l} * 𝔟 ⊔ I₀ ⊔ maximalIdeal R ^ N := by
  have inj' : ∀ (k : ℕ), ∀ b ∈ 𝔟, u ^ k * b ∈ I₀ → b ∈ I₀ := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun b hb h => inj b hb (ih _ (Ideal.mul_mem_left _ u hb) (by rwa [← mul_assoc, ← pow_succ]))
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal R) (Ideal.span {u ^ m} * 𝔟 ⊔ I₀)
  refine ⟨c, fun N b hb h => ?_⟩
  obtain ⟨i, hi, x, hx, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨w, hw, i₀, hi₀, rfl⟩ := Submodule.mem_sup.1 hi
  obtain ⟨w, hw', rfl⟩ := Ideal.mem_span_singleton_mul.1 hw
  have mem : u ^ m * (b - u ^ l * w) - i₀ ∈ Ideal.span {u ^ m} * 𝔟 ⊔ I₀ :=
    sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_mul.2 ⟨_, sub_mem hb (Ideal.mul_mem_left _ _ hw'), rfl⟩)) (Ideal.mem_sup_right hi₀)
  have ex : x = u ^ m * (b - u ^ l * w) - i₀ := by linear_combination e + w * pow_add u m l
  have : x ∈ maximalIdeal R ^ N * (Ideal.span {u ^ m} * 𝔟 ⊔ I₀) := by
    have : x ∈ maximalIdeal R ^ (N + c) • (⊤ : Submodule R R) ⊓ (Ideal.span {u ^ m} * 𝔟 ⊔ I₀) := ⟨by simpa using hx, ex ▸ mem⟩
    rw [hc _ le_add_self, Nat.add_sub_cancel, smul_eq_mul] at this
    exact Ideal.mul_mono_right inf_le_right this
  rw [Ideal.mul_sup, ← mul_assoc, mul_comm _ (Ideal.span _), mul_assoc] at this
  obtain ⟨y, hy, i₁, hi₁, rfl⟩ := Submodule.mem_sup.1 this
  obtain ⟨y, hy', rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
  have hy𝔟 : y ∈ 𝔟 := Ideal.mul_le_right (I := maximalIdeal R ^ N) hy'
  have hi₁' : i₁ ∈ I₀ := Ideal.mul_le_right (I := maximalIdeal R ^ N) hi₁
  have mb : b - u ^ l * w - y ∈ 𝔟 := 𝔟.sub_mem (𝔟.sub_mem hb (𝔟.mul_mem_left (u ^ l) hw')) hy𝔟
  have he : u ^ m * (b - u ^ l * w - y) ∈ I₀ := by
    rw [show u ^ m * (b - u ^ l * w - y) = i₀ + i₁ by linear_combination -ex]
    exact I₀.add_mem hi₀ hi₁'
  have key : b - u ^ l * w - y ∈ I₀ := inj' m _ mb he
  rw [show b = u ^ l * w + (b - u ^ l * w - y) + y by ring]
  exact add_mem (Ideal.mem_sup_left (add_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_mul.2 ⟨w, hw', rfl⟩))
    (Ideal.mem_sup_right key))) (Ideal.mem_sup_right (Ideal.mul_le_left hy'))

end ArtinAllFieldsProofs.NewtonStepAlgebra
