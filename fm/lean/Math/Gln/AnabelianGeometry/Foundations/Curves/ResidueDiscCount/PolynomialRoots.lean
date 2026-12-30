import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.Statements
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem norm_sub_lt_one_iff_residue_eq_key {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (z : Ω) (c : b.O) :
    ‖b.j (z - c.1)‖ < 1 ↔ ∃ hz : z ∈ b.O, b.r ⟨z, hz⟩ = b.r c := by
  have hO := b.ok.2.2.1
  have hloc : IsLocalHom b.r := b.ok.1.2.2
  constructor
  · intro h
    have h1 : z - c.1 ∈ b.O := (hO _).2 h.le
    have hz : z ∈ b.O := by simpa using b.O.add_mem _ _ h1 c.2
    refine ⟨hz, ?_⟩
    by_contra hne
    have hx : b.r (⟨z, hz⟩ - c) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.2 hne
    have hu : IsUnit (⟨z, hz⟩ - c : b.O) := isUnit_of_map_unit b.r _ (Ne.isUnit hx)
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have hy' : (z - c.1) * y.1 = 1 := by
      have := congrArg Subtype.val hy; simpa using this
    have h2 : ‖b.j (z - c.1)‖ * ‖b.j y.1‖ = 1 := by
      rw [← norm_mul, ← map_mul, hy', map_one, norm_one]
    have h3 : ‖b.j y.1‖ ≤ 1 := (hO _).1 y.2
    nlinarith [norm_nonneg (b.j (z - c.1)), norm_nonneg (b.j y.1)]
  · rintro ⟨hz, he⟩
    have h1 : z - c.1 ∈ b.O := b.O.sub_mem hz c.2
    have hle : ‖b.j (z - c.1)‖ ≤ 1 := (hO _).1 h1
    refine lt_of_le_of_ne hle fun heq => ?_
    have hne : z - c.1 ≠ 0 := by
      intro h0; rw [h0, map_zero, norm_zero] at heq; exact zero_ne_one heq
    have hinv : (z - c.1)⁻¹ ∈ b.O := (hO _).2 (by rw [map_inv₀, norm_inv, heq, inv_one])
    have hu : IsUnit (⟨z, hz⟩ - c : b.O) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, ?_⟩
      apply Subtype.ext
      show (z - c.1) * (z - c.1)⁻¹ = 1
      exact mul_inv_cancel₀ hne
    have := hu.map b.r
    rw [map_sub, he, sub_self] at this
    exact not_isUnit_zero this

theorem exists_eq_X_sub_C_mul_of_integral_root {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (g : Polynomial b.O)
    (z' : b.O) (hr : (g.map b.O.subtype).IsRoot z'.1) : ∃ h : Polynomial b.O, g = (X - C z') * h := by
  have hr' : g.IsRoot z' := by
    have e : (g.map b.O.subtype).eval (b.O.subtype z') = b.O.subtype (g.eval z') := by
      rw [eval_map, eval₂_hom]
    have h2 : b.O.subtype (g.eval z') = 0 := by rw [← e]; exact hr
    exact Subtype.val_injective (by simpa using h2)
  exact ⟨_, ((mul_divByMonic_eq_iff_isRoot).2 hr').symm⟩

theorem exists_eq_one_sub_C_mul_X_mul_of_root {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (g : Polynomial b.O)
    (z : Ω) (hz : z ∉ b.O) (hr : (g.map b.O.subtype).IsRoot z) : ∃ (w : b.O) (h : Polynomial b.O), b.r w = 0 ∧
      g = (1 - C w * X) * h ∧ g.map b.O.subtype = (X - C z) * (C (-z⁻¹) * h.map b.O.subtype) := by
  have hloc : IsLocalHom b.r := b.ok.1.2.2
  have hz0 : z ≠ 0 := fun h => hz (h ▸ b.O.zero_mem)
  have hw : z⁻¹ ∈ b.O := (b.O.mem_or_inv_mem z).resolve_left hz
  obtain ⟨H, hH⟩ : ∃ H, g.map b.O.subtype = (X - C z) * H := ⟨_, ((mul_divByMonic_eq_iff_isRoot).2 hr).symm⟩
  have e' : C z⁻¹ * C z = (1 : Polynomial Ω) := by rw [← C_mul, inv_mul_cancel₀ hz0, C_1]
  have hG : g.map b.O.subtype = (1 - C z⁻¹ * X) * (C (-z) * H) := by
    rw [hH, C_neg]; linear_combination (-(X * H)) * e'
  have hc : ∀ k, (C (-z) * H).coeff k ∈ b.O := by
    have key : ∀ k, (g.map b.O.subtype).coeff k = (C (-z) * H).coeff k - z⁻¹ * (X * (C (-z) * H)).coeff k := by
      intro k; rw [hG, sub_mul, one_mul, mul_assoc, coeff_sub]; simp only [coeff_C_mul]
    have hgk : ∀ k, (g.map b.O.subtype).coeff k ∈ b.O := fun k => by rw [coeff_map]; exact (g.coeff k).2
    intro k
    induction k with
    | zero => have := key 0; rw [coeff_X_mul_zero, mul_zero, sub_zero] at this; rw [← this]; exact hgk 0
    | succ k ihk =>
      have := key (k + 1); rw [coeff_X_mul] at this
      have e2 : (C (-z) * H).coeff (k + 1) = (g.map b.O.subtype).coeff (k + 1) + z⁻¹ * (C (-z) * H).coeff k := by
        rw [this]; ring
      rw [e2]; exact b.O.add_mem _ _ (hgk _) (b.O.mul_mem _ _ hw ihk)
  obtain ⟨h, hh0⟩ : C (-z) * H ∈ lifts b.O.subtype := (lifts_iff_coeff_lifts _).2 fun k => ⟨⟨_, hc k⟩, rfl⟩
  have hh : h.map b.O.subtype = C (-z) * H := hh0
  refine ⟨⟨z⁻¹, hw⟩, h, ?_, ?_, ?_⟩
  · by_contra hne
    have hu : IsUnit (⟨z⁻¹, hw⟩ : b.O) := isUnit_of_map_unit b.r _ (Ne.isUnit hne)
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have hy' : z⁻¹ * y.1 = 1 := by have := congrArg Subtype.val hy; simpa using this
    have : y.1 = z := by field_simp at hy'; linear_combination hy'
    exact hz (this ▸ y.2)
  · apply map_injective b.O.subtype (fun x y hxy => Subtype.ext hxy)
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X, hh, hG]; rfl
  · rw [hh, hH, C_neg, C_neg]; linear_combination (-((X - C z) * H)) * e'

theorem residueDiscRootCount_holds : ResidueDiscRootCount := by
  intro l _ Ω κ _ _ b g c hg
  haveI : IsAlgClosed Ω := b.ok.1.1
  have hinj : Function.Injective b.O.subtype := fun x y hxy => Subtype.ext hxy
  suffices H : ∀ n (g : Polynomial b.O), (g.map b.O.subtype).roots.card = n → g.map b.r ≠ 0 →
      (g.map b.r).rootMultiplicity (b.r c) =
        ((g.map b.O.subtype).roots.filter (fun z => ‖b.j (z - c.1)‖ < 1)).card from H _ g rfl hg
  intro n
  induction n with
  | zero =>
    intro g hn hg
    have h0 : (g.map b.O.subtype).roots = 0 := Multiset.card_eq_zero.1 hn
    rw [h0, Multiset.filter_zero, Multiset.card_zero]
    have hg0 : g = C (g.coeff 0) := by
      apply map_injective _ hinj
      rw [IsAlgClosed.roots_eq_zero_iff] at h0
      rw [h0, map_C, coeff_map]
    rw [hg0, map_C, rootMultiplicity_C]
  | succ n ih =>
    intro g hn hg
    have hG0 : g.map b.O.subtype ≠ 0 := by
      intro h; rw [h, roots_zero] at hn; simp at hn
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hn]; exact Nat.succ_pos n)
    have hr : (g.map b.O.subtype).IsRoot z := (mem_roots hG0).1 hz
    have hk := norm_sub_lt_one_iff_residue_eq_key b z c
    by_cases hzO : z ∈ b.O
    · obtain ⟨h, hgh⟩ := exists_eq_X_sub_C_mul_of_integral_root b g ⟨z, hzO⟩ hr
      have hGm : g.map b.O.subtype = (X - C z) * h.map b.O.subtype := by
        rw [hgh, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]; rfl
      have hbar : g.map b.r = (X - C (b.r ⟨z, hzO⟩)) * h.map b.r := by
        rw [hgh, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
      have hroots : (g.map b.O.subtype).roots = {z} + (h.map b.O.subtype).roots := by
        rw [hGm, roots_mul (hGm ▸ hG0), roots_X_sub_C]
      have hcard : (h.map b.O.subtype).roots.card = n := by
        have := hn; rw [hroots, Multiset.card_add, Multiset.card_singleton] at this; omega
      have hh : h.map b.r ≠ 0 := by intro h0; apply hg; rw [hbar, h0, mul_zero]
      rw [hroots, Multiset.filter_add, Multiset.card_add, ← ih h hcard hh, hbar,
        rootMultiplicity_mul (hbar ▸ hg), rootMultiplicity_X_sub_C, Multiset.filter_singleton]
      by_cases he : b.r c = b.r ⟨z, hzO⟩
      · rw [if_pos he, if_pos (hk.2 ⟨hzO, he.symm⟩)]; simp
      · have hn' : ¬ ‖b.j (z - c.1)‖ < 1 := fun hlt => by
          obtain ⟨_, h2⟩ := hk.1 hlt; exact he h2.symm
        rw [if_neg he, if_neg hn']; simp
    · obtain ⟨w, h, hw0, hgh, hGm⟩ := exists_eq_one_sub_C_mul_X_mul_of_root b g z hzO hr
      have hbar : g.map b.r = h.map b.r := by
        rw [hgh, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X, hw0,
          C_0, zero_mul, sub_zero, one_mul]
      have hz0 : z ≠ 0 := fun h => hzO (h ▸ b.O.zero_mem)
      have hroots : (g.map b.O.subtype).roots = {z} + (h.map b.O.subtype).roots := by
        rw [hGm, roots_mul (hGm ▸ hG0), roots_X_sub_C, roots_C_mul _ (neg_ne_zero.2 (inv_ne_zero hz0))]
      have hcard : (h.map b.O.subtype).roots.card = n := by
        have := hn; rw [hroots, Multiset.card_add, Multiset.card_singleton] at this; omega
      have hh : h.map b.r ≠ 0 := hbar ▸ hg
      have hn' : ¬ ‖b.j (z - c.1)‖ < 1 := fun hlt => hzO (hk.1 hlt).1
      rw [hroots, Multiset.filter_add, Multiset.card_add, ← ih h hcard hh, hbar, Multiset.filter_singleton, if_neg hn']
      simp

end PadicSections.G.LocalCurveModels
