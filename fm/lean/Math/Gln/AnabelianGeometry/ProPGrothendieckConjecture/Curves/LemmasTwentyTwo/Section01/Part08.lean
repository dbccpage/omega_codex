import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part39

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Finset
open ProPGrothendieck.CurveTowers.W (Lw IsTransversal₂ nT NormCongruentModulo)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : A.P.Su p}
theorem powers_transversal_layer {H : Subgroup Y.Q} {χ : H →* Multiplicative ℤ_[p]} {d : H} (h : χ d = ofAdd 1) (k : ℕ) : IsTransversal₂ (B.CharacterLevelSubgroup₂ χ k) H fun i : Fin (p ^ k) => d.1 ^ i.1 := by
  have key : ∀ (b : H) (i : ℕ), (d.1 ^ i)⁻¹ * b.1 ∈ B.CharacterLevelSubgroup₂ χ k ↔ (p : ℤ_[p]) ^ k ∣ (χ b).toAdd - i := fun b i => by
    rw [show (d.1 ^ i)⁻¹ * b.1 = ((d ^ i)⁻¹ * b : H).1 from rfl, W.mem_mapsIntoFinitePadicExtension_iff_dvd, map_mul, map_inv, map_pow, h, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, neg_add_eq_sub]
  refine ⟨fun i => (d ^ i.1).2, fun b m => ⟨⟨_, PadicInt.appr_lt (χ ⟨b, m⟩).toAdd k⟩, (key ⟨b, m⟩ _).2 (g2_as _ k), fun j o => Fin.ext ?_⟩⟩
  have := dvd_sub ((key ⟨b, m⟩ j.1).1 o) (g2_as (χ ⟨b, m⟩).toAdd k)
  rw [sub_sub_sub_cancel_left, show (((χ ⟨b, m⟩).toAdd.appr k : ℕ) : ℤ_[p]) - (j.1 : ℕ) = (((χ ⟨b, m⟩).toAdd.appr k : ℤ) - (j.1 : ℤ) : ℤ) by push_cast; rfl, PadicInt.pow_p_dvd_int_iff] at this
  exact ((Nat.modEq_iff_dvd.2 (by exact_mod_cast this)).eq_of_lt_of_lt j.2 (PadicInt.appr_lt _ k))
theorem sum_range_mul_eq_sum_sum₄ {M : Type} [AddCommMonoid M] (F : ℕ → M) (q c : ℕ) : ∑ n ∈ range (q * c), F n = ∑ j ∈ range q, ∑ i ∈ range c, F (j + i * q) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [sum_range_succ, Nat.mul_comm q c, Nat.add_comm (c * q) j]
theorem eq_sum_conj_norm_tower {l : Lw Y} {V : Subgroup Y.Q} {d : Y.Q} {e w : ℕ → Y.Q → ℤ_[p]} (nc : l.IsNormCompatibleCuspidalFamily V d e w) (dV : d ∈ V) (nl : ∀ k (g : Y.Q), ∀ x ∈ B.CharacterLevelSubgroup₂ l.τ k, g⁻¹ * x * g ∈ B.CharacterLevelSubgroup₂ l.τ k) (mo : ∀ k, B.CharacterLevelSubgroup₂ l.τ (k + 1) ≤ B.CharacterLevelSubgroup₂ l.τ k) (k : ℕ) :
    ∀ x ∈ B.CharacterLevelSubgroup₂ l.τ k ⊓ V, e 0 x = ∑ n ∈ range (p ^ k), e k ((d ^ n)⁻¹ * x * d ^ n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x m
    rw [ih x ⟨mo k m.1, m.2⟩, pow_succ, sum_range_mul_eq_sum_sum₄]
    refine sum_congr rfl fun n _ => ?_
    rw [((nc k).2.2 _ (mul_mem (mul_mem (inv_mem (pow_mem dV n)) m.2) (pow_mem dV n))).2 (nl _ _ x m.1)]
    exact sum_congr rfl fun i _ => congrArg (e (k + 1)) (by rw [pow_add]; group)
theorem norm_of_compatible_norms {V : Subgroup Y.Q} {χ : V →* Multiplicative ℤ_[p]} {d : V} (h : χ d = ofAdd 1) (k : ℕ) (f : V →* Multiplicative ℤ_[p]) (E : B.CharacterLevelSubgroup₂ χ k →* Multiplicative ℤ_[p]) (fi : ((B.CharacterLevelSubgroup₂ χ k).subgroupOf V).FiniteIndex) (ε : Y.Q → ℤ_[p])
    (hE : ∀ x, (E x).toAdd = ε x) (s : ∀ x : V, x.1 ∈ B.CharacterLevelSubgroup₂ χ k → (f x).toAdd = ∑ n ∈ range (p ^ k), ε ((d.1 ^ n)⁻¹ * x * d.1 ^ n)) : NormCongruentModulo f E 0 := by
  have le : B.CharacterLevelSubgroup₂ χ k ≤ V := Subgroup.map_subtype_le _
  have nl : ∀ (g x : V), x.1 ∈ B.CharacterLevelSubgroup₂ χ k → g.1⁻¹ * x.1 * g.1 ∈ B.CharacterLevelSubgroup₂ χ k := fun g x m => (W.mem_mapsIntoFinitePadicExtension_iff_dvd (g⁻¹ * x * g)).2 (by simpa only [map_mul, map_inv, inv_mul_cancel_comm] using (W.mem_mapsIntoFinitePadicExtension_iff_dvd x).1 m)
  have key : ∀ x : V, x.1 ∈ B.CharacterLevelSubgroup₂ χ k → nT le E x = f x := fun x m => by
    rw [W.transferNorm_eq_prod_of_isTransversal le (powers_transversal_layer h k) E x (π := id) (c := fun i => ⟨_, nl (d ^ i.1) x m⟩) fun i => by simp [mul_assoc]]
    refine toAdd.injective ?_
    rw [toAdd_prod, s x m, ← Fin.sum_univ_eq_sum_range fun n => ε ((d.1 ^ n)⁻¹ * x * d.1 ^ n)]
    exact Fintype.sum_congr _ _ fun i => hE _
  refine ⟨le, fi, fun g => zero_dvd_iff.2 (sub_eq_zero.2 ?_)⟩
  have := key (g ^ p ^ k) ((W.mem_mapsIntoFinitePadicExtension_iff_dvd (g ^ p ^ k)).2 (by rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]; exact dvd_mul_right _ _))
  rw [map_pow, map_pow] at this
  replace := congrArg toAdd this
  rw [toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero k hp.out.ne_zero)) this
end ProPGrothendieck.CurveTowers.V
