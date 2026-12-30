import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TrivialIntersection

noncomputable section

namespace PadicSections
namespace G

open scoped BigOperators

namespace FiniteDegreeOnLGroup

variable {G : Type} [Group G] {M : Type} [AddCommGroup M]

theorem dif_append (φ : G → M) : ∀ (a b : List G) (g : G),
    IteratedRightDifference φ (a ++ b) g = IteratedRightDifference (IteratedRightDifference φ b) a g
  | [], _, _ => rfl
  | h :: a, b, g => by
    show IteratedRightDifference φ (a ++ b) (g * h) - IteratedRightDifference φ (a ++ b) g =
      IteratedRightDifference (IteratedRightDifference φ b) a (g * h) - IteratedRightDifference (IteratedRightDifference φ b) a g
    rw [dif_append φ a b, dif_append φ a b]

theorem dif_sub (φ₁ φ₂ : G → M) : ∀ (hs : List G) (g : G),
    IteratedRightDifference (fun y => φ₁ y - φ₂ y) hs g = IteratedRightDifference φ₁ hs g - IteratedRightDifference φ₂ hs g
  | [], _ => rfl
  | h :: hs, g => by
    show IteratedRightDifference (fun y => φ₁ y - φ₂ y) hs (g * h) - IteratedRightDifference (fun y => φ₁ y - φ₂ y) hs g =
      (IteratedRightDifference φ₁ hs (g * h) - IteratedRightDifference φ₁ hs g) - (IteratedRightDifference φ₂ hs (g * h) - IteratedRightDifference φ₂ hs g)
    rw [dif_sub φ₁ φ₂ hs, dif_sub φ₁ φ₂ hs]; abel

theorem dif_trans (z : G) (hz : ∀ y, y * z = z * y) (φ : G → M) : ∀ (hs : List G) (g : G),
    IteratedRightDifference (fun y => φ (y * z)) hs g = IteratedRightDifference φ hs (g * z)
  | [], _ => rfl
  | h :: hs, g => by
    show IteratedRightDifference (fun y => φ (y * z)) hs (g * h) - IteratedRightDifference (fun y => φ (y * z)) hs g =
      IteratedRightDifference φ hs (g * z * h) - IteratedRightDifference φ hs (g * z)
    rw [dif_trans z hz φ hs, dif_trans z hz φ hs, mul_assoc g z h, ← hz h, ← mul_assoc]

theorem dif_central (z : G) (hz : ∀ y, y * z = z * y) (φ : G → M) (hs : List G) (g : G) :
    IteratedRightDifference φ (hs ++ [z]) g = IteratedRightDifference φ (z :: hs) g := by
  rw [dif_append]
  show IteratedRightDifference (fun y => φ (y * z) - φ y) hs g = IteratedRightDifference φ hs (g * z) - IteratedRightDifference φ hs g
  rw [dif_sub, dif_trans z hz]

theorem dif_rep (z : G) (hz : ∀ y, y * z = z * y) (φ : G → M) : ∀ (t : ℕ) (hs : List G) (g : G),
    IteratedRightDifference φ (hs ++ List.replicate t z) g = IteratedRightDifference φ (List.replicate t z ++ hs) g
  | 0, hs, g => by simp
  | t + 1, hs, g => by
    have e1 : hs ++ List.replicate (t + 1) z = (hs ++ [z]) ++ List.replicate t z := by
      simp [List.replicate_succ]
    rw [e1, dif_rep z hz φ t (hs ++ [z]) g, ← List.append_assoc, dif_central z hz]
    rfl

theorem dif_zero : ∀ (hs : List G) (g : G), IteratedRightDifference (fun _ : G => (0 : M)) hs g = 0
  | [], _ => rfl
  | h :: hs, g => by
    show IteratedRightDifference (fun _ : G => (0 : M)) hs (g * h) - IteratedRightDifference (fun _ : G => (0 : M)) hs g = 0
    rw [dif_zero hs, dif_zero hs, sub_self]

theorem filt (z : G) (hz : ∀ y, y * z = z * y) (m₁ : ℕ)
    (hinv : ∀ ψ : G → M, (∀ g, ψ (g * z) = ψ g) → HasDifferenceDegreeLt ψ m₁) :
    ∀ (t : ℕ) (f : G → M), (∀ g, IteratedRightDifference f (List.replicate t z) g = 0) →
      HasDifferenceDegreeLt f (t * m₁)
  | 0, f, hf => by
    intro hs hl g
    rw [zero_mul, List.length_eq_zero_iff] at hl
    subst hl; exact hf g
  | t + 1, f, hf => by
    intro hs hl g
    have hsplit := List.take_append_drop (t * m₁) hs
    have hlb : (hs.drop (t * m₁)).length = m₁ := by rw [List.length_drop, hl]; ring_nf; omega
    have hla : (hs.take (t * m₁)).length = t * m₁ := by
      rw [List.length_take, hl]; exact min_eq_left (by nlinarith)
    rw [← hsplit, dif_append]
    refine filt z hz m₁ hinv t _ (fun g' => ?_) _ hla g
    rw [← dif_append, ← dif_rep z hz, dif_append]
    refine hinv _ (fun y => ?_) _ hlb g'
    have := hf y
    rw [List.replicate_succ] at this
    exact sub_eq_zero.mp this

theorem deg_of_quot (N : Subgroup G) [N.Normal] (ψ : G → M)
    (hψ : ∀ g, ∀ n ∈ N, ψ (g * n) = ψ g) (m : ℕ)
    (h : HasDifferenceDegreeLt (fun q : G ⧸ N => ψ q.out) m) : HasDifferenceDegreeLt ψ m := by
  have e : ψ = fun g => (fun q : G ⧸ N => ψ q.out) (QuotientGroup.mk' N g) := by
    funext g
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
    show ψ g = ψ (Quotient.out (g : G ⧸ N))
    rw [hn, hψ g n n.2]
  rw [e]; exact FoxDerivativeFiniteDegree.degLt_comp _ _ m h

theorem rep_zero {l : ℕ} [Fact l.Prime] (z : G) (hzl : z ^ l = 1) (f : G → ZMod l) (g : G) :
    IteratedRightDifference f (List.replicate l z) g = 0 := by
  let T : Module.End (ZMod l) (G → ZMod l) :=
    { toFun := fun f g => f (g * z), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hT : ∀ (n : ℕ) (f : G → ZMod l) (g : G), ((T ^ n) f) g = f (g * z ^ n) := by
    intro n; induction n with
    | zero => intro f g; simp
    | succ n ih =>
      intro f g
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ]
      show f (g * z ^ n * z) = _
      rw [mul_assoc]
  have hD : ∀ (n : ℕ) (f : G → ZMod l) (g : G),
      IteratedRightDifference f (List.replicate n z) g = (((T - 1) ^ n) f) g := by
    intro n; induction n with
    | zero => intro f g; rfl
    | succ n ih =>
      intro f g
      rw [List.replicate_succ, pow_succ', Module.End.mul_apply]
      show IteratedRightDifference f (List.replicate n z) (g * z) - IteratedRightDifference f (List.replicate n z) g = _
      rw [ih, ih]; rfl
  have hinj : Function.Injective (algebraMap (ZMod l) (Module.End (ZMod l) (G → ZMod l))) :=
    (algebraMap (ZMod l) (Module.End (ZMod l) (G → ZMod l))).injective
  have : CharP (Module.End (ZMod l) (G → ZMod l)) l := charP_of_injective_algebraMap hinj l
  rw [hD, sub_pow_char_of_commute l (Commute.one_right T), one_pow]
  show ((T ^ l) f) g - f g = 0
  rw [hT, hzl, mul_one, sub_self]

theorem deg_mono (φ : G → M) (m k : ℕ) (h : HasDifferenceDegreeLt φ m) : HasDifferenceDegreeLt φ (k + m) := by
  intro hs hl g
  rw [← List.take_append_drop k hs, dif_append]
  have hz : ∀ g', IteratedRightDifference φ (hs.drop k) g' = 0 :=
    fun g' => h _ (by rw [List.length_drop, hl]; omega) g'
  have : IteratedRightDifference φ (hs.drop k) = fun _ => 0 := funext hz
  rw [this, dif_zero]

theorem fin_deg (l : ℕ) [Fact l.Prime] : ∀ (n : ℕ) (Q : Type) [Group Q] [Finite Q], IsPGroup l Q →
    Nat.card Q = n → ∃ m, ∀ φ : Q → ZMod l, HasDifferenceDegreeLt φ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q _ _ hQ hn
  rcases hQ.card_eq_or_dvd with h1 | hdvd
  · haveI : Subsingleton Q := (Nat.card_eq_one_iff_unique.1 h1).1
    refine ⟨1, fun φ hs hl g => ?_⟩
    rcases hs with _ | ⟨h, _ | ⟨h', t⟩⟩
    · simp at hl
    · show φ (g * h) - φ g = 0
      rw [Subsingleton.elim (g * h) g, sub_self]
    · simp at hl
  · haveI : Nontrivial Q := by
      rw [← Finite.one_lt_card_iff_nontrivial]
      have := Nat.le_of_dvd Nat.card_pos hdvd
      have := (Fact.out : l.Prime).two_le; omega
    haveI := hQ.center_nontrivial
    have hc : l ∣ Nat.card (Subgroup.center Q) := by
      rcases (hQ.to_subgroup (Subgroup.center Q)).card_eq_or_dvd with h1 | h
      · exact absurd h1 (Finite.one_lt_card_iff_nontrivial.2 inferInstance).ne'
      · exact h
    obtain ⟨z0, hz0⟩ := exists_prime_orderOf_dvd_card' l hc
    set z : Q := (z0 : Q) with hzdef
    have hzo : orderOf z = l := by rw [hzdef, Subgroup.orderOf_coe, hz0]
    have hz : ∀ y : Q, y * z = z * y := fun y => Subgroup.mem_center_iff.1 z0.2 y
    let N := Subgroup.zpowers z
    haveI hNn : N.Normal := ⟨fun n hn g => by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
      rw [((Commute.zpow_right (show Commute g z from hz g) k).eq : g * z ^ k = z ^ k * g), mul_assoc,
        mul_inv_cancel, mul_one]
      exact Subgroup.zpow_mem_zpowers z k⟩
    have hcardQ : Nat.card Q = Nat.card (Q ⧸ N) * l := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, Nat.card_zpowers, hzo]
    have hlt : Nat.card (Q ⧸ N) < n := by
      have := (Fact.out : l.Prime).two_le
      have hpos : 0 < Nat.card (Q ⧸ N) := Nat.card_pos
      rw [← hn, hcardQ]; nlinarith
    obtain ⟨m₁, hm₁⟩ := ih _ hlt (Q ⧸ N) (hQ.to_quotient N) rfl
    have hinv : ∀ ψ : Q → ZMod l, (∀ g, ψ (g * z) = ψ g) → HasDifferenceDegreeLt ψ m₁ := by
      intro ψ hψ
      refine deg_of_quot N ψ (fun g n hn => ?_) m₁ (hm₁ _)
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
      induction k using Int.induction_on with
      | zero => simp
      | succ k ihk => rw [zpow_add_one, ← mul_assoc, hψ, ihk (Subgroup.zpow_mem_zpowers z k)]
      | pred k ihk =>
        rw [← ihk (Subgroup.zpow_mem_zpowers z _), ← hψ (g * z ^ (-(k : ℤ) - 1)), mul_assoc,
          ← zpow_add_one, sub_add_cancel]
    refine ⟨l * m₁, fun φ => filt z hz m₁ hinv l φ (fun g => ?_)⟩
    exact rep_zero z (by rw [← hzo]; exact pow_orderOf_eq_one z) φ g

end FiniteDegreeOnLGroup

open FiniteDegreeOnLGroup in
theorem finiteDegree_on_lGroup_holds : InvariantFunctionFiniteDegree := by
  intro l hl G _ N hN k hk φ hφ
  haveI : Fact l.Prime := ⟨hl⟩
  have hcard : Nat.card (G ⧸ N) = l ^ k := hk
  haveI : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hl.ne_zero)
  obtain ⟨m, hm⟩ := fin_deg l _ (G ⧸ N) (IsPGroup.of_card hcard) rfl
  exact ⟨m, deg_of_quot N φ hφ m (hm _)⟩

end G
end PadicSections
