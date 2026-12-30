import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.ValuationUnit

noncomputable section

open Classical

namespace PadicSections.G.SumOfResidues

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.PlaceValuationUnits

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def ResiduesOverPlace (rp : C.CurvePlace₂ → C.CurvePlace₂) (y : C.CurvePlace₂) (t f : C.F) : C.CurvePlace₂ → Ω := fun x =>
  if rp x = y then C.cf x (t - algebraMap Ω C.F (C.vl x t)) 1 f else 0

def LinearFactorProduct₄ (t : C.F) (A : Multiset Ω) : C.F := (A.map fun b => t - algebraMap Ω C.F b).prod

variable (p : ℕ) (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
  (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) {rp : C.CurvePlace₂ → C.CurvePlace₂} {y : C.CurvePlace₂} {t : C.F}
  (hF : ∀ x, rp x = y → t ∈ x.1 ∧ B.IsUnif x (t - algebraMap Ω C.F (C.vl x t)) ∧
    ∀ x', rp x' = y → C.vl x' t = C.vl x t → x' = x)

include hp hU hC hF

theorem fiberResidueSum_add (f g : C.F) : ResiduesOverPlace rp y t (f + g) = ResiduesOverPlace rp y t f + ResiduesOverPlace rp y t g := by
  funext x
  simp only [ResiduesOverPlace, Pi.add_apply]
  split_ifs with hx
  · exact laurentCoeff_add₄ p K k Ω hp hU C hC (hF x hx).2.1 1 f g
  · simp

theorem fiberResidueSum_smul (b : Ω) (f : C.F) : ResiduesOverPlace rp y t (b • f) = b • ResiduesOverPlace rp y t f := by
  funext x
  simp only [ResiduesOverPlace, Pi.smul_apply, smul_eq_mul]
  split_ifs with hx
  · exact laurentCoeff_smul₃ p K k Ω hp hU C hC (hF x hx).2.1 1 b f
  · simp

theorem fiberResidueSum_eq_zero_of_regular (f : C.F) (hf : ∀ x, rp x = y → f ∈ x.1) : ResiduesOverPlace rp y t f = 0 := by
  funext x
  simp only [ResiduesOverPlace, Pi.zero_apply]
  split_ifs with hx
  · exact laurentCoeff_eq_zero_of_regular p K k Ω hp hU C hC (hF x hx).2.1 (hf x hx) one_pos
  · rfl

theorem val_prod (x : C.CurvePlace₂) (hx : rp x = y) (A : Multiset Ω) :
    x.1.valuation (LinearFactorProduct₄ t A) = x.1.valuation (t - algebraMap Ω C.F (C.vl x t)) ^ (A.count (C.vl x t)) := by
  induction A using Multiset.induction_on with
  | empty => simp [LinearFactorProduct₄]
  | cons b A ih =>
    simp only [LinearFactorProduct₄, Multiset.map_cons, Multiset.prod_cons, map_mul] at ih ⊢
    rw [ih]
    by_cases hb : b = C.vl x t
    · subst hb
      rw [Multiset.count_cons_self, pow_succ, mul_comm]
    · rw [Multiset.count_cons_of_ne (Ne.symm hb),
        val_unit p K k Ω hp hU C hC x (hF x hx).1 (Ne.symm hb), one_mul]

theorem linearFactorProduct_ne_zero (A : Multiset Ω) (hA : ∀ b ∈ A, ∃ x, rp x = y ∧ C.vl x t = b) : LinearFactorProduct₄ t A ≠ 0 := by
  rw [LinearFactorProduct₄]
  apply Multiset.prod_ne_zero
  intro h0
  obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.1 h0
  obtain ⟨x, hx, rfl⟩ := hA b hb
  have := B.Voc_unif_ne_zero x (hF x hx).2.1
  rw [hb0, map_zero] at this
  exact this rfl

theorem supp_fin (H : C.F) (hH : ∀ x, rp x = y → H ∈ x.1) (A : Multiset Ω) :
    (Function.support (ResiduesOverPlace rp y t (H * (LinearFactorProduct₄ t A)⁻¹))).Finite := by
  have hsub : Function.support (ResiduesOverPlace rp y t (H * (LinearFactorProduct₄ t A)⁻¹)) ⊆
      {x | rp x = y ∧ C.vl x t ∈ A} := by
    intro x hx
    simp only [Function.mem_support, ResiduesOverPlace] at hx
    split_ifs at hx with hrx
    · refine ⟨hrx, ?_⟩
      by_contra hA
      apply hx
      refine laurentCoeff_eq_zero_of_regular p K k Ω hp hU C hC (hF x hrx).2.1 ?_ one_pos
      refine x.1.mul_mem _ _ (hH x hrx) ?_
      rw [← x.1.valuation_le_one_iff, map_inv₀, val_prod p k hp hU hC hF x hrx A,
        Multiset.count_eq_zero.2 hA, pow_zero, inv_one]
    · exact absurd rfl hx
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.of_finite_image (f := fun x => C.vl x t) ?_ ?_
  · refine (A.toFinset.finite_toSet).subset ?_
    rintro b ⟨x, ⟨-, hb⟩, rfl⟩
    exact Multiset.mem_toFinset.2 hb
  · rintro x ⟨hx, -⟩ x' ⟨hx', -⟩ h
    exact ((hF x hx).2.2 x' hx' h.symm).symm


theorem T_ne (b : Ω) (hb : ∃ x, rp x = y ∧ C.vl x t = b) : t - algebraMap Ω C.F b ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := hb
  intro h0
  have := B.Voc_unif_ne_zero x (hF x hx).2.1
  rw [h0, map_zero] at this
  exact this rfl

theorem res (n : ℕ) : ∀ (A : Multiset Ω), Multiset.card A = n →
    (∀ b ∈ A, ∃ x, rp x = y ∧ C.vl x t = b) →
    ∑ᶠ x, ResiduesOverPlace rp y t (LinearFactorProduct₄ t A)⁻¹ x = if n = 1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA
  by_cases hd : ∃ b ∈ A, ∃ b' ∈ A, b ≠ b'
  · obtain ⟨b, hb, b', hb', hbb⟩ := hd
    have hb'e : b' ∈ A.erase b := (Multiset.mem_erase_of_ne (Ne.symm hbb)).2 hb'
    have hbe : b ∈ A.erase b' := (Multiset.mem_erase_of_ne hbb).2 hb
    have hA1 : ∀ c ∈ A.erase b, ∃ x, rp x = y ∧ C.vl x t = c :=
      fun c hc => hA c (Multiset.mem_of_mem_erase hc)
    have hA2 : ∀ c ∈ A.erase b', ∃ x, rp x = y ∧ C.vl x t = c :=
      fun c hc => hA c (Multiset.mem_of_mem_erase hc)
    have hc1 : Multiset.card (A.erase b) = n - 1 := by rw [Multiset.card_erase_of_mem hb, hn]; rfl
    have hc2 : Multiset.card (A.erase b') = n - 1 := by rw [Multiset.card_erase_of_mem hb', hn]; rfl
    have hcard : 2 ≤ n := by
      have := Multiset.card_erase_of_mem hb
      have h2 := Multiset.card_pos_iff_exists_mem.2 ⟨b', hb'e⟩
      omega
    set Q := LinearFactorProduct₄ t ((A.erase b).erase b') with hQ
    have hQne : Q ≠ 0 := linearFactorProduct_ne_zero p k hp hU hC hF _ fun c hc =>
      hA c (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hc))
    have e1 : LinearFactorProduct₄ t (A.erase b) = (t - algebraMap Ω C.F b') * Q := by
      rw [hQ, LinearFactorProduct₄, LinearFactorProduct₄]
      exact (Multiset.prod_map_erase (f := fun b => t - algebraMap Ω C.F b) hb'e).symm
    have e2 : LinearFactorProduct₄ t (A.erase b') = (t - algebraMap Ω C.F b) * Q := by
      rw [hQ, LinearFactorProduct₄, LinearFactorProduct₄, Multiset.erase_comm]
      exact (Multiset.prod_map_erase (f := fun b => t - algebraMap Ω C.F b) hbe).symm
    have e3 : LinearFactorProduct₄ t A = (t - algebraMap Ω C.F b) * ((t - algebraMap Ω C.F b') * Q) := by
      rw [← e1, LinearFactorProduct₄, LinearFactorProduct₄]
      exact (Multiset.prod_map_erase (f := fun b => t - algebraMap Ω C.F b) hb).symm
    have hTb := T_ne p k hp hU hC hF b (hA b hb)
    have hTb' := T_ne p k hp hU hC hF b' (hA b' hb')
    have hbb0 : b' - b ≠ 0 := sub_ne_zero.2 (Ne.symm hbb)
    have hid : (LinearFactorProduct₄ t A)⁻¹ = (b' - b)⁻¹ • ((LinearFactorProduct₄ t (A.erase b))⁻¹ + (-1 : Ω) • (LinearFactorProduct₄ t (A.erase b'))⁻¹) := by
      rw [e1, e2, e3, Algebra.smul_def, Algebra.smul_def, map_inv₀, map_sub, map_neg, map_one]
      have hc : algebraMap Ω C.F b' - algebraMap Ω C.F b ≠ 0 := by
        rw [← map_sub]; exact (map_ne_zero _).2 hbb0
      field_simp
      ring
    have hs1 := supp_fin p k hp hU hC hF 1 (fun x _ => x.1.one_mem) (A.erase b)
    have hs2 := supp_fin p k hp hU hC hF 1 (fun x _ => x.1.one_mem) (A.erase b')
    rw [one_mul] at hs1 hs2
    rw [hid, fiberResidueSum_smul p k hp hU hC hF, fiberResidueSum_add p k hp hU hC hF, fiberResidueSum_smul p k hp hU hC hF]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← mul_finsum _ _, finsum_add_distrib hs1 (by
      refine hs2.subset fun x hx => ?_
      simp only [Function.mem_support] at hx ⊢
      intro h0; apply hx; rw [h0, mul_zero]), ← mul_finsum _ _,
      ih (n - 1) (by omega) _ hc1 hA1, ih (n - 1) (by omega) _ hc2 hA2]
    rw [if_neg (show ¬ n = 1 by omega)]
    ring
  · push Not at hd
    by_cases hA0 : A = 0
    · subst hA0
      have : (LinearFactorProduct₄ t (0 : Multiset Ω))⁻¹ = 1 := by simp [LinearFactorProduct₄]
      rw [this, fiberResidueSum_eq_zero_of_regular p k hp hU hC hF 1 (fun x _ => x.1.one_mem)]
      simp only [Pi.zero_apply, finsum_zero]
      rw [if_neg]
      intro h1
      rw [Multiset.card_zero] at hn
      omega
    · obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hA0
      have hrep : A = Multiset.replicate n b :=
        Multiset.eq_replicate.2 ⟨hn, fun b' hb' => hd b' hb' b hb⟩
      obtain ⟨x₀, hx₀, hvb⟩ := hA b hb
      have hP : LinearFactorProduct₄ t A = (t - algebraMap Ω C.F b) ^ n := by
        rw [hrep, LinearFactorProduct₄, Multiset.map_replicate, Multiset.prod_replicate]
      rw [finsum_eq_single _ x₀]
      · simp only [ResiduesOverPlace, if_pos hx₀, hP, hvb]
        rw [← hvb]
        exact laurentCoeff_one_inv_pow p K k Ω hp hU C hC (hvb ▸ (hF x₀ hx₀).2.1) n
      · intro x hxx
        simp only [ResiduesOverPlace]
        split_ifs with hx
        · refine laurentCoeff_eq_zero_of_regular p K k Ω hp hU C hC (hF x hx).2.1 ?_ one_pos
          rw [← x.1.valuation_le_one_iff, map_inv₀, hP, map_pow,
            val_unit p K k Ω hp hU C hC x (hF x hx).1 (fun h => hxx ((hF x₀ hx₀).2.2 x hx (h.trans hvb.symm))),
            one_pow, inv_one]
        · rfl

end PadicSections.G.SumOfResidues
