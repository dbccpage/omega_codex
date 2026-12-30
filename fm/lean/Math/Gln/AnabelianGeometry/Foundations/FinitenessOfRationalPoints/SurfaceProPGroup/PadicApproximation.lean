import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.DeviationSymbols

set_option linter.unusedSectionVars false

open Matrix

namespace PadicSections
namespace B
namespace DeviationSymbols

section Zp
variable {p : ℕ} [Fact p.Prime]

theorem padicInt_pow_dvd_intCast_iff (k : ℕ) (n : ℤ) : (p : ℤ_[p]) ^ k ∣ (n : ℤ_[p]) ↔ (p : ℤ) ^ k ∣ n := by
  constructor
  · intro h
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    have h1 : PadicInt.toZModPow k (n : ℤ_[p]) = 0 := by
      obtain ⟨c, hc⟩ := h
      rw [hc, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    rw [map_intCast] at h1
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd n (p ^ k)).1 h1
    exact_mod_cast this
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc]; push_cast; ring⟩

theorem exists_int_pow_dvd_padicInt_sub (x : ℤ_[p]) (k : ℕ) : ∃ n : ℤ, (p : ℤ_[p]) ^ k ∣ x - n := by
  refine ⟨(PadicInt.appr x k : ℤ), ?_⟩
  have := PadicInt.appr_spec k x
  rw [Ideal.mem_span_singleton] at this
  simpa using this

theorem isUnit_of_int {n : ℤ} (h : ¬ (p : ℤ) ∣ n) : IsUnit (n : ℤ_[p]) := by
  by_contra hu
  have h1 : ‖(n : ℤ_[p])‖ < 1 := PadicInt.mem_nonunits.1 hu
  rw [PadicInt.norm_lt_one_iff_dvd] at h1
  have h2 := (padicInt_pow_dvd_intCast_iff (p := p) 1 n).1 (by simpa using h1)
  exact h (by simpa using h2)

theorem dvd_of_kappa {ι E : Type} (κ : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] (E → ℤ_[p])) (n : ℕ)
    (y : ι → ℤ_[p]) (h : ∀ e, (p : ℤ_[p]) ^ n ∣ κ y e) : ∀ b, (p : ℤ_[p]) ^ n ∣ y b := by
  choose z hz using h
  have hk : κ y = (p : ℤ_[p]) ^ n • z := by ext e; simp [hz]
  intro b
  have hy : y = (p : ℤ_[p]) ^ n • κ.symm z := by rw [← map_smul, ← hk, κ.symm_apply_apply]
  rw [hy]
  exact ⟨κ.symm z b, by simp⟩

theorem padicInt_linearEquiv_symm_apply_eq_sum {ι E : Type} [Fintype E] [DecidableEq E]
    (κ : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] (E → ℤ_[p])) (z : E → ℤ_[p]) (b : ι) :
    κ.symm z b = ∑ e, z e * κ.symm (Pi.single e 1) b := by
  have hz : z = ∑ e, z e • Pi.single e (1 : ℤ_[p]) := by
    ext e'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  simp [map_sum, map_smul, Finset.sum_apply]

theorem wedge_of_kappa {ι E : Type} [Fintype E] [DecidableEq E]
    (κ : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] (E → ℤ_[p])) (n : ℕ) (a c : ι → ℤ_[p])
    (h : ∀ e e', (p : ℤ_[p]) ^ n ∣ κ a e * κ c e' - κ a e' * κ c e) :
    ∀ b b', (p : ℤ_[p]) ^ n ∣ a b * c b' - a b' * c b := by
  intro b b'
  have ha : ∀ b, a b = ∑ e, κ a e * κ.symm (Pi.single e 1) b := fun b => by
    rw [← padicInt_linearEquiv_symm_apply_eq_sum, κ.symm_apply_apply]
  have hc : ∀ b, c b = ∑ e, κ c e * κ.symm (Pi.single e 1) b := fun b => by
    rw [← padicInt_linearEquiv_symm_apply_eq_sum, κ.symm_apply_apply]
  have key : a b * c b' - a b' * c b = ∑ e, ∑ e', κ.symm (Pi.single e 1) b *
      κ.symm (Pi.single e' 1) b' * (κ a e * κ c e' - κ a e' * κ c e) := by
    rw [ha b, hc b', ha b', hc b, Finset.sum_mul_sum, Finset.sum_mul_sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e' _ => ?_)
    ring
  rw [key]
  exact Finset.dvd_sum (fun e _ => Finset.dvd_sum (fun e' _ => (h e e').mul_left _))

end Zp

section Surf
variable {p : ℕ} [Fact p.Prime] {w r : ℕ} {Λ : WeightedWordData p w} {F : Type} [Group F]
  (Φ : WordSymbolFiltration Λ r F) {ι : Type} [Fintype ι] [DecidableEq ι] (κ : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] (Λ.E → ℤ_[p]))
  (ab : F → (ι → ℤ_[p])) (gen : Λ.E → F)

theorem ab_one (hab : ∀ a b, ab (a * b) = ab a + ab b) : ab 1 = 0 := by
  have := hab 1 1
  rw [mul_one] at this
  calc ab 1 = ab 1 + ab 1 - ab 1 := by abel
    _ = ab 1 - ab 1 := by rw [← this]
    _ = 0 := sub_self _

theorem ab_inv (hab : ∀ a b, ab (a * b) = ab a + ab b) (f : F) : ab f⁻¹ = - ab f := by
  have := hab f⁻¹ f
  rw [inv_mul_cancel, ab_one ab hab] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem add_le_wordWeight_cons_cons (hwt : ∀ a, Λ.wt a = w) (a b : Λ.E) (l : List Λ.E) :
    w + w ≤ wordWeight Λ.wt (a :: b :: l) := by
  simp only [wordWeight, List.map_cons, List.sum_cons, hwt]
  omega

theorem S_of_ab (hwt : ∀ a, Λ.wt a = w)
    (hsym : ∀ m, w ≤ m → ∀ f ∈ Φ.S m, ∀ a, ∃ z : ℤ_[p],
      ((Φ.sg m f [a] : ℤ) : ℤ_[p]) - κ (ab f) a = (p : ℤ_[p]) ^ (m - w + r) * z)
    {n : ℕ} (hn : n ≤ r) (hrw : r ≤ w) (f : F) (h : ∀ a, (p : ℤ_[p]) ^ n ∣ κ (ab f) a) :
    f ∈ Φ.S (w + n) := by
  refine (Φ.auxiliary_compat w (w + n) le_rfl (by omega) (by omega) f (mem_w Φ f)).1 ?_
  rw [memFil]
  intro l
  match l with
  | [] => rw [Λ.P_nil _ (Φ.symbol_mem_P w le_rfl f (mem_w Φ f))]; exact dvd_zero _
  | [a] =>
    rw [LeadingPartWeight.wordWeight_singleton, hwt, show w + n - w = n by omega]
    obtain ⟨z, hz⟩ := hsym w le_rfl f (mem_w Φ f) a
    rw [← padicInt_pow_dvd_intCast_iff]
    have e : ((Φ.sg w f [a] : ℤ) : ℤ_[p]) = κ (ab f) a + (p : ℤ_[p]) ^ (w - w + r) * z := by
      rw [← hz]; ring
    rw [e, Nat.sub_self, zero_add]
    exact dvd_add (h a) (Dvd.dvd.mul_right (pow_dvd_pow _ hn) _)
  | a :: b :: l' =>
    have := add_le_wordWeight_cons_cons hwt a b l'
    rw [show w + n - wordWeight Λ.wt (a :: b :: l') = 0 by omega, pow_zero]
    exact one_dvd _

theorem hasLeadingPart_pow (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)
    (der_single : ∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a))
    (hwt : ∀ a, Λ.wt a = w) (hab : ∀ a b, ab (a * b) = ab a + ab b)
    (hgab : ∀ a, κ (ab (gen a)) = Pi.single a 1)
    (hsym : ∀ m, w ≤ m → ∀ f ∈ Φ.S m, ∀ a, ∃ z : ℤ_[p],
      ((Φ.sg m f [a] : ℤ) : ℤ_[p]) - κ (ab f) a = (p : ℤ_[p]) ^ (m - w + r) * z)
    {φ : MulAut F} {n : ℕ} (hn : r ≤ n) (A M : Matrix ι ι ℤ_[p])
    (hR : ∀ f, ab (φ f) = (1 + (p : ℤ_[p]) ^ n • A + (p : ℤ_[p]) ^ (2 * n) • M) *ᵥ ab f)
    (hdeg : ∀ a, (gen a)⁻¹ * φ (gen a) ∈ Φ.S (w + n) ∧
      Φ.sg (w + n) ((gen a)⁻¹ * φ (gen a)) - prj 1 (Φ.sg (w + n) ((gen a)⁻¹ * φ (gen a))) ∈
        Fil p Λ.wt (w + n + r))
    (Aint : Matrix Λ.E Λ.E ℤ)
    (hA : ∀ b a, (p : ℤ_[p]) ^ r ∣ κ (A *ᵥ κ.symm (Pi.single a 1)) b - Aint b a) (a : Λ.E) :
    Φ.sg (w + n) ((gen a)⁻¹ * φ (gen a)) - (p : ℤ) ^ n • der Aint (Finsupp.single [a] 1) ∈
      Fil p Λ.wt (w + n + r) := by
  obtain ⟨hX, hd⟩ := hdeg a
  have key : prj 1 (Φ.sg (w + n) ((gen a)⁻¹ * φ (gen a))) -
      (p : ℤ) ^ n • der Aint (Finsupp.single [a] 1) ∈ Fil p Λ.wt (w + n + r) := by
    rw [memFil]
    intro l
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, LeadingPartWeight.prj_apply, der_single_apply der der_single,
      smul_eq_mul]
    by_cases hl : l.length = 1
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hl
      simp only [List.length_singleton, if_true, List.cons.injEq, and_true,
        Finset.sum_ite_eq', Finset.mem_univ, LeadingPartWeight.wordWeight_singleton, hwt]
      rw [show w + n + r - w = n + r by omega, ← padicInt_pow_dvd_intCast_iff]
      obtain ⟨z, hz⟩ := hsym (w + n) (by omega) _ hX b
      obtain ⟨y, hy⟩ := hA b a
      have hab1 : κ (ab ((gen a)⁻¹ * φ (gen a))) =
          (p : ℤ_[p]) ^ n • κ (A *ᵥ κ.symm (Pi.single a 1)) +
            (p : ℤ_[p]) ^ (2 * n) • κ (M *ᵥ κ.symm (Pi.single a 1)) := by
        have hs : ab (gen a) = κ.symm (Pi.single a 1) := by rw [← hgab a, κ.symm_apply_apply]
        rw [hab, ab_inv ab hab, hR, hs, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, Matrix.smul_mulVec]
        simp only [map_add, map_smul, map_neg]
        abel
      rw [hab1] at hz
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz
      have e : (((Φ.sg (w + n) ((gen a)⁻¹ * φ (gen a)) [b] - (p : ℤ) ^ n * Aint b a : ℤ) :
          ℤ_[p])) = (p : ℤ_[p]) ^ (n + r) * (z + y + (p : ℤ_[p]) ^ (n - r) *
            κ (M *ᵥ κ.symm (Pi.single a 1)) b) := by
        push_cast
        have h2 : (p : ℤ_[p]) ^ (2 * n) = (p : ℤ_[p]) ^ (n + r) * (p : ℤ_[p]) ^ (n - r) := by
          rw [← pow_add]; congr 1; omega
        have h3 : (Aint b a : ℤ_[p]) = κ (A *ᵥ κ.symm (Pi.single a 1)) b - (p : ℤ_[p]) ^ r * y := by
          rw [← hy]; ring
        rw [show w + n - w + r = n + r by omega] at hz
        rw [h3]
        linear_combination hz + h2 * κ (M *ᵥ κ.symm (Pi.single a 1)) b
      rw [e]
      exact dvd_mul_right _ _
    · have h0 : ∀ b : Λ.E, ¬ [b] = l := fun b hb => hl (by rw [← hb]; rfl)
      simp [hl, h0]
  have := AddSubgroup.add_mem _ hd key
  convert this using 1; abel

end Surf

end DeviationSymbols
end B
end PadicSections
