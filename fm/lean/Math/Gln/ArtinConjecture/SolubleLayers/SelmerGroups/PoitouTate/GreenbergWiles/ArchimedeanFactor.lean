import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.Shapiro
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
noncomputable section
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃
open Function Filter
variable {M N Q A : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q] [AddCommGroup A] {a : M →+ M} {b : N →+ N} {c : Q →+ Q}

def part (a : M →+ M) : ℕ := Nat.card (AddMonoidHom.id M + a).range

theorem part_pos [Finite M] : 0 < part a := Nat.card_pos

theorem part_mul (h : ∀ x, a (a x) = x) (o : Odd (Nat.card M)) : part a * part (-a) = Nat.card M := by
  have : (AddMonoidHom.id M + -a).range = (AddMonoidHom.id M + a).ker := by
    refine le_antisymm (by rintro _ ⟨x, rfl⟩; simp [h]) fun x (e : x + a x = 0) => ?_
    obtain ⟨k, hk⟩ := o
    have := hk ▸ card_nsmul_eq_zero' (x := x)
    refine ⟨(k + 1) • x, ?_⟩
    show (k + 1) • x + -a ((k + 1) • x) = x
    rw [map_nsmul, eq_neg_of_add_eq_zero_right e, smul_neg, neg_neg, ← add_smul, show k + 1 + (k + 1) = 2 * k + 1 + 1 by ring, succ_nsmul, this, zero_add]
  rw [part, part, this, ← AddSubgroup.index_ker, AddSubgroup.index_mul_card]

theorem eq_of_both {x y x' y' : ℕ} (l : x ≤ x') (l' : y ≤ y') (e : x' * y' ≤ x * y) (h : 0 < y') : x = x' :=
  l.antisymm (Nat.le_of_mul_le_mul_right (e.trans (Nat.mul_le_mul_left _ l')) h)

theorem part_le [Finite N] (i : M →+ N) (π : N →+ Q) (inj : Injective i) (surj : Surjective π) (z : ∀ x, π (i x) = 0)
    (hi : ∀ x, i (a x) = b (i x)) (hπ : ∀ x, π (b x) = c (π x)) : part a * part c ≤ part b := by
  have : ∀ y : (AddMonoidHom.id Q + c).range, ∃ x ∈ (AddMonoidHom.id N + b).range, π x = y := by
    rintro ⟨_, y, rfl⟩; obtain ⟨x, rfl⟩ := surj y; exact ⟨_, ⟨x, rfl⟩, by simp [hπ]⟩
  choose l m e using this
  rw [part, part, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun x => ⟨i x.1 + l x.2, add_mem (Exists.elim x.1.2 fun y h => ⟨i y, by simp [← h, hi]⟩) (m _)⟩) ?_
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h := Subtype.mk.inj h
  obtain rfl : y = y' := by simpa [z, e] using congrArg π h
  simpa [inj.eq_iff] using h

theorem part_dual [Finite M] [Finite A] [IsAddCyclic A] (B : M →+ N →+ A) (sep : ∀ y, (∀ x, B x y = 0) → y = 0)
    (o : Odd (Nat.card A)) (hb : ∀ y, b (b y) = y) (h : ∀ x y, B (a x) y = B x (b y)) : part b ≤ part a := by
  have : Finite ((AddMonoidHom.id M + a).range →+ A) := DFunLike.finite _
  refine (Nat.card_le_card_of_injective ((B.comp (AddMonoidHom.id M + a).range.subtype).flip.comp (AddSubgroup.subtype _))
    ((injective_iff_map_eq_zero _).2 ?_)).trans card_hom_le
  rintro ⟨_, y, rfl⟩ e
  refine Subtype.ext (sep _ fun x => (Nat.Coprime.nsmul_right_bijective o.coprime_two_right).1 ?_)
  have : B (x + a x) (y + b y) = 0 := DFunLike.congr_fun e ⟨_, x, rfl⟩
  simp only [map_add, AddMonoidHom.add_apply, h, hb, AddMonoidHom.id_apply] at this ⊢
  linear_combination (norm := abel) this

variable {p : ℕ} [hp : Fact p.Prime] {U : Subgroup GQ} {ρ : U → M →+ M} {σ : U → N →+ N} {τ : U → Q →+ Q} {𝓕 : Filter U} {n : ℕ}

open Classical in
def ar (U : Subgroup GQ) ⦃M : Type⦄ [AddCommGroup M] (ρ : U → M →+ M) : ℕ :=
  if ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U then Nat.card M ^ (U.index / 2) else part (-ind ρ Qb.conj)

theorem conj_mul_self : Qb.conj * Qb.conj = 1 := AlgEquiv.ext fun x => Qb.toC.injective (by simp [Qb.toComplex_conj])

theorem tw_conj (t : IsTorsionKilledByPow p A) (a : A) : tw (ratCyclotomicCharacter p) A Qb.conj a = -a := by
  obtain ⟨n, t⟩ := t
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ n)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne (p ^ n))
  have e : Qb.toC z ^ (k + 1) = 1 := by rw [← hk, ← map_pow, hz.1, map_one]
  refine (pmul_eq_of_cast t (Cheb.toZModPow_padicCyclotomicCharacter hz (show Qb.conj z = z ^ k from Qb.toC.injective ?_)) a).trans (eq_neg_of_add_eq_zero_left ?_)
  · rw [Qb.toComplex_conj, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one e k.succ_ne_zero), map_pow]
    exact inv_eq_of_mul_eq_one_left e
  · rw [← succ_nsmul, ← hk, t]

theorem odd_card [Finite M] (o : Odd n) (t : ∀ x : M, n • x = 0) : Odd (Nat.card M) := Nat.not_even_iff_odd.1 fun e =>
  (exists_prime_addOrderOf_dvd_card' 2 e.two_dvd).elim fun x h => o.not_two_dvd_nat (h ▸ addOrderOf_dvd_of_nsmul_eq_zero (t x))

theorem Mod.bot (m : Mod 𝓕 n ρ) : Mod ((⊥ : Filter GQ).comap Subtype.val) n ρ := ⟨m.1, m.2, m.3, m.4, by simp⟩

variable [Finite (GQ ⧸ U)]

theorem ar_pos [Finite M] : 0 < ar U ρ := by unfold ar; split_ifs; exacts [pow_pos Nat.card_pos _, part_pos]

theorem Mod.invol (m : Mod 𝓕 n ρ) (x) : ind ρ Qb.conj (ind ρ Qb.conj x) = x := by
  have := mod_ind eventually_bot (fun _ => tendsto_bot) m.bot
  rw [← this.mul, conj_mul_self, this.one]

variable [Finite A] (ok : (∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U) ∨ p ≠ 2) (t : IsTorsionKilledByPow p A)
include ok t

theorem archimedeanFactor_mul {i π} (s : Short ρ σ τ i π) (m : Mod 𝓕 (Nat.card A) σ) : ar U σ = ar U ρ * ar U τ := by
  unfold ar; split_ifs with cx
  · rw [s.card, mul_pow]
  have := m.finite
  have o := odd_card (odd_card (hp.1.odd_of_ne_two (ok.resolve_left cx)).pow t.choose_spec) m.tors
  have o' := Nat.odd_mul.1 (s.card ▸ o)
  have hi : ∀ x, i.compLeft (GQ ⧸ U) (ind ρ Qb.conj x) = ind σ Qb.conj (i.compLeft _ x) := fun _ => funext fun _ => s.left _ _
  have hπ : ∀ x, π.compLeft (GQ ⧸ U) (ind σ Qb.conj x) = ind τ Qb.conj (π.compLeft _ x) := fun _ => funext fun _ => s.right _ _
  have inj : Injective (i.compLeft (GQ ⧸ U)) := s.inj.comp_left
  have surj : Surjective (π.compLeft (GQ ⧸ U)) := s.surj.comp_left
  have z : ∀ x, π.compLeft (GQ ⧸ U) (i.compLeft _ x) = 0 := fun _ => funext fun _ => s.exact.apply_apply_eq_zero _
  refine (eq_of_both (part_le _ _ inj surj z (by simp [hi]) (by simp [hπ])) (part_le _ _ inj surj z hi hπ) ?_ part_pos).symm
  rw [mul_mul_mul_comm]
  simp only [mul_comm (part (-_))]
  rw [part_mul m.invol, part_mul fun x => inj (by rw [hi, hi, m.invol]), part_mul (surj.forall.2 fun x => by rw [← hπ, ← hπ, m.invol])] <;>
    simp only [Nat.card_fun]
  exacts [by rw [s.card, mul_pow], o'.2.pow, o'.1.pow, o.pow]

theorem archimedeanFactor_dual [IsAddCyclic A] {B : M →+ N →+ A} (d : Dual 𝓕 (fun u : U => tw (ratCyclotomicCharacter p) A u) ρ σ B) (e : Nat.card N = Nat.card M) :
    ar U σ * ar U ρ = Nat.card M ^ U.index ∧ ∀ g, ar U σ ≤ Nat.card (Set.range fun f => f + ind ρ (g * Qb.conj * g⁻¹) f) := by
  have := d.left.finite; have := d.right.finite
  unfold ar; split_ifs with cx
  · obtain ⟨Y, hY, -⟩ := exists_half conj_mul_self cx
    rw [e, ← pow_add]
    exact ⟨congrArg _ (by omega), fun g => card_norm _ (by simp [conj_mul_self]) fun h => by simpa [mul_assoc] using cx (h * g)⟩
  have o := odd_card (hp.1.odd_of_ne_two (ok.resolve_left cx)).pow t.choose_spec
  obtain ⟨B, D⟩ := dual_ind (α := tw (ratCyclotomicCharacter p) A) (n := 0) eventually_bot (fun _ => tendsto_bot)
    ⟨‹_›, by simp, by simp [tw, pmul_one t], by simp [tw, pmul_mul t], by simp⟩ ⟨d.1.bot, d.2.bot, d.3, d.4, d.5⟩
  have adj : ∀ x y, B (ind ρ Qb.conj x) y = -B x (ind σ Qb.conj y) := fun x y => by rw [← tw_conj t, ← D.equiv, d.2.invol]
  have m₁ := part_mul d.1.invol (odd_card o D.1.tors); have m₂ := part_mul d.2.invol (odd_card o D.2.tors)
  rw [Nat.card_fun] at m₁ m₂
  have : part (-ind σ Qb.conj) = part (ind ρ Qb.conj) := eq_of_both (part_dual B D.sepRight o (by simp [d.2.invol]) (by simp [adj]))
    (part_dual (a := -ind ρ Qb.conj) B D.sepRight o d.2.invol (by simp [adj])) (by rw [m₁, mul_comm, m₂, e]) part_pos
  rw [this]
  refine ⟨m₁, fun g => Nat.card_le_card_of_injective (fun x => ⟨ind ρ g x, Exists.elim x.2 fun y h =>
    ⟨ind ρ g y, by simp [← h, ← D.1.mul]⟩⟩) fun x y h => ?_⟩
  simpa [← D.1.mul, D.1.one] using congrArg (fun x => ind ρ g⁻¹ x.1) h

end ArtinSoluble.PoitouTate₃.GreenbergWiles₃
