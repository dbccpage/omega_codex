import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.Counting
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.SemilinearMap
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

theorem card_subtype_ne_zero_eq_sub_one₂ {α : Type u} [Zero α] (P : α → Prop) (h0 : P 0) :
    Nat.card {c : α // P c ∧ c ≠ 0} = Nat.card {c // P c} - 1 := by
  have e1 : Nat.card {c // P c} = ({c | P c} : Set α).ncard := Nat.card_coe_set_eq _
  have e2 : Nat.card {c : α // P c ∧ c ≠ 0} = (({c | P c} : Set α) \ {0}).ncard := by
    rw [← Nat.card_coe_set_eq]; rfl
  rw [e1, e2, Set.ncard_sdiff_singleton_of_mem (s := {c | P c}) h0]

theorem fixedLinesCountCastEqOne_of_lang (q : ℕ) (hLg : LangSemilinearFixedSpan.{u} q) (hB : CurveBasicProperties.{u}) : FixedLinesCountCastEqOne.{u} q := by
  intro k F _ _ _ _ _ hq _ hF g hg m D hD hL
  obtain ⟨-, hU, hDiv, hL0, -, -, -⟩ := hB k F hF
  obtain ⟨u, hu0, hu⟩ := hD
  have : FiniteDimensional k (LSp D) := (hg.1 D).1
  obtain ⟨n, b, hb⟩ := hLg k hq (LSp D) m.s m.s_pos (TwistedFrobeniusMap m D u hu)
    (twistedFrobeniusMap_bij m hu hu0) (twistedFrobeniusMap_smul m hu)
  have hQ1 : 1 < q ^ m.s := Nat.one_lt_pow m.s_pos.ne' hq.one_lt
  have hn : 0 < n := by
    have e := Module.finrank_eq_card_basis b
    rw [Fintype.card_fin] at e
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact absurd (Submodule.finrank_eq_zero.1 (e.trans h0)) hL
    · exact h0
  have hfix : Nat.card {w : LSp D // TwistedFrobeniusMap m D u hu w = w} = (q ^ m.s) ^ n := by
    rw [card_fixed_semilinear_eq_pow (q ^ m.s) n b _ (twistedFrobeniusMap_smul m hu) hb,
      card_pow_prime_pow_eq_self q m.s hq m.s_pos]
  have hZcard : Nat.card {w : LSp D // TwistedFrobeniusMap m D u hu w = w ∧ w ≠ 0} =
      (q ^ m.s) ^ n - 1 := by
    rw [card_subtype_ne_zero_eq_sub_one₂ (fun w : LSp D => TwistedFrobeniusMap m D u hu w = w) (map_zero _), hfix]
  have hmucard : Nat.card {c : k // c ^ (q ^ m.s) = c ∧ c ≠ 0} = q ^ m.s - 1 := by
    rw [card_subtype_ne_zero_eq_sub_one₂ (fun c : k => c ^ (q ^ m.s) = c) (zero_pow (pow_pos hq.pos _).ne'),
      card_pow_prime_pow_eq_self q m.s hq m.s_pos]
  have hz0 : ∀ z : {w : LSp D // TwistedFrobeniusMap m D u hu w = w ∧ w ≠ 0}, ((z.1 : LSp D) : F) ≠ 0 :=
    fun z h => z.2.2 (Subtype.ext h)
  choose dv hdv using fun z : {w : LSp D // TwistedFrobeniusMap m D u hu w = w ∧ w ≠ 0} => hDiv _ (hz0 z)
  have hval : ∀ (c : k) (w : LSp D), ((c • w : LSp D) : F) = algebraMap k F c * w := fun c w => by
    rw [SetLike.val_smul, Algebra.smul_def]
  have hdiv_fix : ∀ {w : LSp D} {E : HDiv k F}, TwistedFrobeniusMap m D u hu w = w →
      IsDivOf k F (w : F) E → HDiv.push m.pi D - D + HDiv.push m.pi E = E := fun hw hE =>
    PadicSections.K.HyperellipticPrincipalDivisors.div_unique hU (by have := twistedFrobeniusMap_div m hu hE; rwa [hw] at this) hE
  have hmem : ∀ z, m.IsRat (D + dv z) ∧ (∀ V, 0 ≤ (D + dv z) V) ∧ D + dv z - D ∈ Prin k F := by
    intro z
    refine ⟨?_, fun V => ?_, ?_⟩
    · have h := hdiv_fix z.2.1 (hdv z)
      show HDiv.push m.pi (D + dv z) = D + dv z
      rw [map_add]
      calc HDiv.push m.pi D + HDiv.push m.pi (dv z)
          = (HDiv.push m.pi D - D + HDiv.push m.pi (dv z)) + D := by abel
        _ = D + dv z := by rw [h]; abel
    · rw [Finsupp.add_apply]
      exact add_nonneg_of_isDivOf_of_inL hU (hdv z) (mem_lSp_iff_inL.1 z.1.2) V
    · rw [add_sub_cancel_left]; exact ⟨_, hz0 z, hdv z⟩
  let ρ : {w : LSp D // TwistedFrobeniusMap m D u hu w = w ∧ w ≠ 0} →
      {E : HDiv k F // m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F} :=
    fun z => ⟨D + dv z, hmem z⟩
  have hρ : Function.Surjective ρ := by
    rintro ⟨E, hR, hE0, f0, hf00, hf0⟩
    have hf0L : f0 ∈ LSp D := mem_lSp_iff_inL.2 (inL_of_isDivOf_of_add_nonneg₂ hf0 fun V => by
      rw [Finsupp.sub_apply]; linarith [hE0 V])
    have hφ0 : IsDivOf k F (TwistedFrobeniusMap m D u hu ⟨f0, hf0L⟩ : F) (E - D) := by
      have h := twistedFrobeniusMap_div m hu (f := ⟨f0, hf0L⟩) hf0
      have e : HDiv.push m.pi D - D + HDiv.push m.pi (E - D) = E - D := by
        rw [map_sub, show HDiv.push m.pi E = E from hR]; abel
      rwa [e] at h
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_mul_of_isDivOf hL0 hf00 hf0 hφ0
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, twistedFrobeniusMap_val] at hc
      exact mul_ne_zero hu0 ((map_ne_zero _).2 hf00) hc
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (show 0 < q ^ m.s - 1 by omega)
    have ha0 : a ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at ha; exact inv_ne_zero hc0 ha.symm
    have hac : a ^ (q ^ m.s) * c = a := by
      rw [← Nat.sub_add_cancel hQ1.le, pow_succ, ha]; field_simp
    have hfx : TwistedFrobeniusMap m D u hu (a • ⟨f0, hf0L⟩) = a • ⟨f0, hf0L⟩ := by
      ext
      rw [twistedFrobeniusMap_smul, hval, hval, hc, ← mul_assoc, ← map_mul, hac]
    have hnz : a • (⟨f0, hf0L⟩ : LSp D) ≠ 0 :=
      smul_ne_zero ha0 (fun h => hf00 (congrArg Subtype.val h))
    let z : {w : LSp D // TwistedFrobeniusMap m D u hu w = w ∧ w ≠ 0} := ⟨a • ⟨f0, hf0L⟩, hfx, hnz⟩
    refine ⟨z, Subtype.ext ?_⟩
    show D + dv z = E
    have h2 : IsDivOf k F ((a • (⟨f0, hf0L⟩ : LSp D) : LSp D) : F) (E - D) := by
      rw [hval]; exact isDivOf_algebraMap_mul₂ hf0 ha0
    rw [PadicSections.K.HyperellipticPrincipalDivisors.div_unique hU (hdv z) h2]; abel
  have exists_place_above₆ : ∀ E, Nat.card {z // ρ z = E} = q ^ m.s - 1 := by
    intro E
    obtain ⟨z0, hz0E⟩ := hρ E
    rw [← hmucard]
    have hmap : ∀ c : {c : k // c ^ (q ^ m.s) = c ∧ c ≠ 0},
        TwistedFrobeniusMap m D u hu (c.1 • z0.1) = c.1 • z0.1 ∧ c.1 • z0.1 ≠ 0 := fun c =>
      ⟨by rw [twistedFrobeniusMap_smul, z0.2.1, c.2.1], smul_ne_zero c.2.2 z0.2.2⟩
    have hmapE : ∀ c : {c : k // c ^ (q ^ m.s) = c ∧ c ≠ 0}, ρ ⟨c.1 • z0.1, hmap c⟩ = E :=
      fun c => by
        rw [← hz0E]; apply Subtype.ext
        show D + dv ⟨c.1 • z0.1, hmap c⟩ = D + dv z0
        rw [PadicSections.K.HyperellipticPrincipalDivisors.div_unique hU (hdv ⟨c.1 • z0.1, hmap c⟩)
          (show IsDivOf k F ((c.1 • z0.1 : LSp D) : F) (dv z0) by
            rw [hval]; exact isDivOf_algebraMap_mul₂ (hdv z0) c.2.2)]
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun c => ⟨⟨c.1 • z0.1, hmap c⟩, hmapE c⟩) ⟨?_, ?_⟩)
    · intro c c' h
      have h1 : c.1 • z0.1 = c'.1 • z0.1 := congrArg (fun x => x.1.1) h
      exact Subtype.ext (smul_left_injective k z0.2.2 h1)
    · rintro ⟨z, hzE⟩
      have hd : dv z = dv z0 := by
        have := congrArg Subtype.val (hzE.trans hz0E.symm)
        exact add_left_cancel this
      have hz' : IsDivOf k F ((z.1 : LSp D) : F) (dv z0) := hd ▸ hdv z
      obtain ⟨c, hc⟩ := exists_eq_algebraMap_mul_of_isDivOf hL0 (hz0 z0) (hdv z0) hz'
      have hc0 : c ≠ 0 := by
        rintro rfl; rw [map_zero, zero_mul] at hc; exact hz0 z hc
      have hzc : z.1 = c • z0.1 := Subtype.ext (by rw [hval]; exact hc)
      have hcq : c ^ (q ^ m.s) = c := by
        have h1 := z.2.1
        rw [hzc, twistedFrobeniusMap_smul, z0.2.1] at h1
        exact smul_left_injective k z0.2.2 h1
      refine ⟨⟨c, hcq, hc0⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact hzc.symm
  have hZfin : Finite {w : LSp D // TwistedFrobeniusMap m D u hu w = w ∧ w ≠ 0} :=
    Nat.finite_of_card_ne_zero (by rw [hZcard]; have := Nat.one_lt_pow hn.ne' hQ1; omega)
  have hcount := card_eq_card_mul_of_card_fiber ρ hρ _ exists_place_above₆
  rw [hZcard] at hcount
  have hSfin : Finite {E : HDiv k F // m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F} :=
    Finite.of_surjective ρ hρ
  refine ⟨Set.finite_coe_iff.1 hSfin, ?_⟩
  have hQk : ((q ^ m.s : ℕ) : k) = 0 := by simp [CharP.cast_eq_zero, m.s_pos.ne']
  have hQn : (((q ^ m.s) ^ n : ℕ) : k) = 0 := by simp [CharP.cast_eq_zero, m.s_pos.ne', hn.ne']
  have h1 := congrArg (Nat.cast : ℕ → k) hcount
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (pow_pos hq.pos _)), Nat.cast_mul, Nat.cast_sub hQ1.le,
    hQn, hQk, Nat.cast_one] at h1
  linear_combination h1

end O
end PadicSections
