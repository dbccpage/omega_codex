import Mathlib
namespace ArtinSoluble.R.Cube
open Topology

variable {G E E' Pl : Type} [Group G] [TopologicalSpace G] [Group E] [Group E'] [MulAction G Pl]

structure HomOn (H : Subgroup G) (f : G → E) : Prop where
  mul : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b
  cont : ∀ᶠ g in 𝓝 1, g ∈ H → f g = 1

namespace HomOn
variable {H H' : Subgroup G} {f l : G → E}

theorem one (h : HomOn H f) : f 1 = 1 := by simpa using h.mul 1 H.one_mem 1 H.one_mem

theorem inv (h : HomOn H f) {a : G} (ha : a ∈ H) : f a⁻¹ = (f a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.mul _ (inv_mem ha) _ ha, inv_mul_cancel, h.one])

theorem pow (h : HomOn H f) {a : G} (ha : a ∈ H) (n : ℕ) : f (a ^ n) = f a ^ n := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, h.mul _ (pow_mem ha _) _ ha, ih, pow_succ]

theorem conj (h : HomOn H f) {a b : G} (ha : a ∈ H) (hb : b ∈ H) : f (a * b * a⁻¹) = f a * f b * (f a)⁻¹ := by
  rw [h.mul _ (mul_mem ha hb) _ (inv_mem ha), h.mul _ ha _ hb, h.inv ha]

theorem conj_eq_one (h : HomOn H f) {a b : G} (ha : a ∈ H) (hb : b ∈ H) : f (a * b * a⁻¹) = 1 ↔ f b = 1 := by
  rw [h.conj ha hb]; simp

theorem mono (h : HomOn H f) (hl : H' ≤ H) : HomOn H' f :=
  ⟨fun a ha b hb => h.mul a (hl ha) b (hl hb), h.cont.mono fun _ h1 h2 => h1 (hl h2)⟩

theorem comp (h : HomOn H f) (π : E →* E') : HomOn H fun g => π (f g) :=
  ⟨fun a ha b hb => by rw [h.mul a ha b hb, map_mul], h.cont.mono fun _ h1 h2 => by rw [h1 h2, map_one]⟩

theorem const : HomOn H fun _ => (1 : E) := ⟨by simp, by simp⟩

theorem mul_central (h : HomOn H f) (h' : HomOn H l) (hc : ∀ g ∈ H, l g ∈ Subgroup.center E) :
    HomOn H fun g => f g * l g := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · rw [h.mul a ha b hb, h'.mul a ha b hb]
    exact Commute.mul_mul_mul_comm (Subgroup.mem_center_iff.1 (hc a ha) (f b)) _ _
  · filter_upwards [h.cont, h'.cont] with g h1 h2 h3; simp [h1 h3, h2 h3]

theorem div_central (h : HomOn H f) (h' : HomOn H l) (hc : ∀ g ∈ H, (f g)⁻¹ * l g ∈ Subgroup.center E) :
    HomOn H fun g => (f g)⁻¹ * l g := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · rw [h.mul a ha b hb, h'.mul a ha b hb, ← mul_assoc ((f a)⁻¹ * l a), ← Subgroup.mem_center_iff.1 (hc a ha)]
    group
  · filter_upwards [h.cont, h'.cont] with g h1 h2 h3; simp [h1 h3, h2 h3]

def comap (h : HomOn H f) (M : Subgroup E) : Subgroup G where
  carrier := {g | g ∈ H ∧ f g ∈ M}
  one_mem' := ⟨H.one_mem, h.one ▸ M.one_mem⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, h.mul _ ha.1 _ hb.1 ▸ mul_mem ha.2 hb.2⟩
  inv_mem' ha := ⟨inv_mem ha.1, h.inv ha.1 ▸ inv_mem ha.2⟩

theorem isOpen_comap [IsTopologicalGroup G] (h : HomOn H f) (hH : IsOpen (H : Set G)) (M : Subgroup E) :
    IsOpen (h.comap M : Set G) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  filter_upwards [h.cont, hH.mem_nhds H.one_mem] with g h1 h2
  exact ⟨h2, h1 h2 ▸ M.one_mem⟩

end HomOn

def Stab (B : Subgroup G) (Z : Set Pl) : Prop := ∀ g ∈ B, ∀ w, g • w ∈ Z ↔ w ∈ Z

structure Arith (p : ℕ) (D I : Pl → Subgroup G) (Bdd : Set Pl → Prop) (B : Subgroup G) (Al : Set Pl) : Prop where
  I_le : ∀ w, I w ≤ D w
  conj_D : ∀ (g : G) {w x}, x ∈ D w → g * x * g⁻¹ ∈ D (g • w)
  conj_I : ∀ (g : G) {w x}, x ∈ I w → g * x * g⁻¹ ∈ I (g • w)
  stab : Stab B Al
  bdd_empty : Bdd ∅
  bdd_union : ∀ {S T}, Bdd S → Bdd T → Bdd (S ∪ T)
  ram : ∀ H : Subgroup G, IsOpen (H : Set G) → ∃ S, Bdd S ∧ ∀ w ∉ S, I w ≤ H
  gw : ∀ H ≤ B, IsOpen (H : Set G) → ∀ T, Bdd T → ∀ (E : Type) [Group E] (A : Subgroup E), Nat.card A = p →
    ∀ l : Pl → G → E, (∀ w, HomOn (D w ⊓ H) (l w)) → (∀ w ∈ T, ∀ g ∈ D w ⊓ H, l w g ∈ A) →
    ∃ ν : G → E, HomOn H ν ∧ (∀ g ∈ H, ν g ∈ A) ∧ (∀ w ∈ T, ∃ h ∈ H, ∀ g ∈ D (h • w) ⊓ H, ν g = l (h • w) g) ∧
      ∀ w ∉ T, w ∉ Al → ∀ g ∈ I w ⊓ H, ν g = 1
  unr : ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ (w : Pl) (E E' : Type) [Group E] [Group E'] [Finite E], IsPGroup p E →
    ∀ (π : E →* E') (f : G → E'), HomOn (D w ⊓ H) f → (∀ g ∈ I w ⊓ H, f g = 1) → (∀ g ∈ D w ⊓ H, f g ∈ π.range) →
    ∃ l : G → E, HomOn (D w ⊓ H) l ∧ (∀ g ∈ I w ⊓ H, l g = 1) ∧ ∀ g ∈ D w ⊓ H, π (l g) = f g
  hasse : ∀ H ≤ B, IsOpen (H : Set G) → ∀ (E E' : Type) [Group E] [Group E'] (π : E →* E'), Function.Surjective π →
    π.ker ≤ Subgroup.center E → Nat.card π.ker = p → ∀ f : G → E', HomOn H f →
    (∀ w, ∃ l : G → E, HomOn (D w ⊓ H) l ∧ ∀ g ∈ D w ⊓ H, π (l g) = f g) →
    ∃ l : G → E, HomOn H l ∧ ∀ g ∈ H, π (l g) = f g

structure Adm (p : ℕ) (D I : Pl → Subgroup G) (B : Subgroup G) (Al Z : Set Pl) (H : Subgroup G) : Prop where
  le : H ≤ B
  isOpen : IsOpen (H : Set G)
  pow : ∃ k : ℕ, ∀ g ∈ B, g ^ p ^ k ∈ H
  unr : ∀ w ∉ Al, I w ⊓ B ≤ H
  split : ∀ w ∈ Z, D w ⊓ B ≤ H

omit [MulAction G Pl] in
theorem Adm.comap [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime] {D I : Pl → Subgroup G} {B H : Subgroup G} {Al Z : Set Pl}
    (hH : Adm p D I B Al Z H) [Finite E] (hE : IsPGroup p E) {f : G → E} (hf : HomOn H f) (M : Subgroup E)
    (h1 : ∀ w ∉ Al, ∀ g ∈ I w ⊓ H, f g ∈ M) (h2 : ∀ w ∈ Z, ∀ g ∈ D w ⊓ H, f g ∈ M) :
    Adm p D I B Al Z (hf.comap M) := by
  refine ⟨fun g hg => hH.le hg.1, hf.isOpen_comap hH.isOpen M, ?_,
    fun w hw g hg => ⟨hH.unr w hw hg, h1 w hw g ⟨hg.1, hH.unr w hw hg⟩⟩,
    fun w hw g hg => ⟨hH.split w hw hg, h2 w hw g ⟨hg.1, hH.split w hw hg⟩⟩⟩
  obtain ⟨k, hk⟩ := hH.pow
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hE
  refine ⟨k + n, fun g hg => ?_⟩
  rw [pow_add, pow_mul]
  exact ⟨pow_mem (hk g hg) _, by rw [hf.pow (hk g hg), ← hn, pow_card_eq_one']; exact M.one_mem⟩

theorem exists_central {p : ℕ} [hp : Fact p.Prime] [Finite E] (hE : IsPGroup p E) (K : Subgroup E) [K.Normal] (hK : K ≠ ⊥) :
    ∃ A : Subgroup E, A ≤ K ∧ A ≤ Subgroup.center E ∧ A.Normal ∧ Nat.card A = p ∧ Nat.card (E ⧸ A) < Nat.card E := by
  have dv : ∀ K : Subgroup E, K ≠ ⊥ → p ∣ Nat.card K := fun K hK =>
    (hE.to_subgroup K).card_eq_or_dvd.resolve_left (by rwa [Subgroup.card_eq_one])
  obtain ⟨b, hb, hb1⟩ := (hE.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point K
    (dv K hK) (a := 1) (fun g => smul_one g)
  have hbc : (b : E) ∈ K ⊓ Subgroup.center E := ⟨b.2, Subgroup.mem_center_iff.2 fun g =>
    mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (hb (ConjAct.toConjAct g)))⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p (dv (K ⊓ Subgroup.center E) fun h => by
    rw [h] at hbc; exact hb1 (Subtype.ext (Subgroup.mem_bot.1 hbc).symm))
  have hc : Subgroup.zpowers (a : E) ≤ Subgroup.center E := Subgroup.zpowers_le.2 a.2.2
  have hcard : Nat.card (Subgroup.zpowers (a : E)) = p := by rw [Nat.card_zpowers, Subgroup.orderOf_coe, ha]
  refine ⟨_, Subgroup.zpowers_le.2 a.2.1, hc, ⟨fun x hx g => ?_⟩, hcard, ?_⟩
  · rwa [Subgroup.mem_center_iff.1 (hc hx), mul_inv_cancel_right]
  · rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (a : E)), hcard]
    exact lt_mul_of_one_lt_right Nat.card_pos hp.out.one_lt

end ArtinSoluble.R.Cube
