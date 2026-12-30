import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Multiplicative
variable {p : ℕ} [hp : Fact p.Prime]
theorem padicInt_dvd_iff_toZMod_eq_zero (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
theorem padicInt_pow_dvd_iff_toZModPow_eq_zero (j : ℕ) (x : ℤ_[p]) : (p : ℤ_[p]) ^ j ∣ x ↔ PadicInt.toZModPow j x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
section
variable {A : Type} [Group A] {E : A → ℤ_[p]} (h : ∀ a b, E (a * b) = E a + E b)
include h
theorem additiveClass_apply_one_eq_zero : E 1 = 0 := by simpa using h 1 1
theorem additive_apply_inv (a : A) : E a⁻¹ = -E a := eq_neg_of_add_eq_zero_left (by rw [← h, inv_mul_cancel, additiveClass_apply_one_eq_zero h])
theorem additive_apply_pow (a : A) (n : ℕ) : E (a ^ n) = n * E a := by
  induction n with
  | zero => simp [additiveClass_apply_one_eq_zero h]
  | succ n i => rw [pow_succ, h, i]; push_cast; ring
end
variable {A : Type} [Group A] {Λ : Submodule ℤ_[p] (A → ℤ_[p])} (hom : ∀ E ∈ Λ, ∀ a b, E (a * b) = E a + E b) {s : ℕ} (b : Module.Basis (Fin s) ℤ_[p] Λ)
omit [Group A] in
theorem forall_dvd_apply_of_dvd_basis {x : A} {q : ℤ_[p]} (h : ∀ i, q ∣ (b i).1 x) : ∀ E ∈ Λ, q ∣ E x := fun E hE => by
  have e := congrArg (fun l : Λ => l.1 x) (b.sum_repr ⟨E, hE⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [← e]
  exact Finset.dvd_sum fun i _ => (h i).mul_left _
variable (J : Subgroup A) (ij : ∀ E ∈ Λ, (∀ d ∈ J, (p : ℤ_[p]) ∣ E d) → ∃ E' ∈ Λ, E = (p : ℤ_[p]) • E')
include hom ij
theorem exists_mem_toZMod_basis_eq (v : Fin s → ZMod p) : ∃ d ∈ J, ∀ i, PadicInt.toZMod ((b i).1 d) = v i := by
  let H : AddSubgroup (Fin s → ZMod p) :=
    { carrier := {v | ∃ d ∈ J, ∀ i, PadicInt.toZMod ((b i).1 d) = v i}
      zero_mem' := ⟨1, one_mem _, fun i => by rw [additiveClass_apply_one_eq_zero (hom _ (b i).2), map_zero]; rfl⟩
      add_mem' := fun ⟨d, m, e⟩ ⟨d', m', e'⟩ => ⟨d * d', mul_mem m m', fun i => by rw [hom _ (b i).2, map_add, e, e']; rfl⟩
      neg_mem' := fun ⟨d, m, e⟩ => ⟨d⁻¹, inv_mem m, fun i => by rw [additive_apply_inv (hom _ (b i).2), map_neg, e]; rfl⟩ }
  by_contra hne
  have lt : AddSubgroup.toZModSubmodule p H < ⊤ := lt_top_iff_ne_top.2 fun t => hne (show v ∈ AddSubgroup.toZModSubmodule p H from t ▸ trivial)
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  let c : Fin s → ℤ_[p] := fun i => ((f fun k => if i = k then 1 else 0).val : ℤ_[p])
  have hc : ∀ i, PadicInt.toZMod (c i) = f fun k => if i = k then 1 else 0 := fun i => by simp [c]
  have hE : ∀ d ∈ J, (p : ℤ_[p]) ∣ (∑ i, c i • b i : Λ).1 d := fun d hd => (padicInt_dvd_iff_toZMod_eq_zero _).2 (by
    have t := hf (show (fun i => PadicInt.toZMod ((b i).1 d)) ∈ AddSubgroup.toZModSubmodule p H from ⟨d, hd, fun _ => rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at t
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hc]
    exact (Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]).trans t)
  obtain ⟨E', hE', e⟩ := ij _ (Subtype.coe_prop _) hE
  have e2 : (∑ i, c i • b i : Λ) = (p : ℤ_[p]) • (⟨E', hE'⟩ : Λ) := Subtype.ext e
  refine f0 (LinearMap.ext fun w => ?_)
  rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have t := congrArg (fun l => b.repr l i) e2
  simp only [b.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at t
  rw [← hc, t, map_mul, map_natCast, ZMod.natCast_self, zero_mul, smul_zero]
theorem freeQuotientInertia_key (j : ℕ) (v : Fin s → ℤ_[p]) : ∃ d ∈ J, ∀ i, (p : ℤ_[p]) ^ j ∣ (b i).1 d - v i := by
  induction j generalizing v with
  | zero => exact ⟨1, one_mem _, fun i => by simp⟩
  | succ j ih =>
    obtain ⟨d, m, e⟩ := ih v
    choose u hu using e
    obtain ⟨d', m', e'⟩ := exists_mem_toZMod_basis_eq hom b J ij fun i => PadicInt.toZMod (-u i)
    refine ⟨d * d' ^ p ^ j, mul_mem m (pow_mem m' _), fun i => ?_⟩
    obtain ⟨z, hz⟩ := (padicInt_dvd_iff_toZMod_eq_zero _).2 (show PadicInt.toZMod ((b i).1 d' + u i) = 0 by rw [map_add, e', map_neg, neg_add_cancel])
    refine ⟨z, ?_⟩
    rw [hom _ (b i).2, additive_apply_pow (hom _ (b i).2), pow_succ, mul_assoc, ← hz]
    push_cast
    linear_combination hu i
include b in
theorem level_normal_and_index_eq_pow (j : ℕ) (U : Subgroup A) (hU : ∀ d, d ∈ U ↔ ∀ E ∈ Λ, (p : ℤ_[p]) ^ j ∣ E d) : U.Normal ∧ U.index = p ^ (s * j) ∧ ∀ u, ∃ d ∈ J, u * d⁻¹ ∈ U := by
  let φ : A →* Multiplicative (Fin s → ZMod (p ^ j)) := .mk' (fun d => ofAdd fun i => PadicInt.toZModPow j ((b i).1 d)) fun x y => by
    rw [← ofAdd_add]; congr 1; funext i; rw [hom _ (b i).2, map_add]; rfl
  have k : φ.ker = U := Subgroup.ext fun d => by
    rw [hU, MonoidHom.mem_ker]
    exact ⟨fun e => forall_dvd_apply_of_dvd_basis b fun i => (padicInt_pow_dvd_iff_toZModPow_eq_zero j _).2 (congrFun (ofAdd_eq_one.1 e) i), fun e => ofAdd_eq_one.2 (funext fun i => (padicInt_pow_dvd_iff_toZModPow_eq_zero j _).1 (e _ (b i).2))⟩
  have sj : Function.Surjective φ := fun w => by
    have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    obtain ⟨d, -, e⟩ := freeQuotientInertia_key hom b J ij j fun i => (((toAdd w) i).val : ℤ_[p])
    refine ⟨d, toAdd.injective (funext fun i => ?_)⟩
    have := (padicInt_pow_dvd_iff_toZModPow_eq_zero j _).1 (e i)
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at this
    exact this
  refine ⟨k ▸ inferInstance, ?_, fun u => ?_⟩
  · rw [← k, Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ sj).toEquiv, Nat.card_congr toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, mul_comm]
  · obtain ⟨d, m, e⟩ := freeQuotientInertia_key hom b J ij j fun i => (b i).1 u
    refine ⟨d, m, (hU _).2 (forall_dvd_apply_of_dvd_basis b fun i => ?_)⟩
    rw [hom _ (b i).2, additive_apply_inv (hom _ (b i).2), ← sub_eq_add_neg, ← neg_sub]
    exact (dvd_neg).2 (e i)
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
