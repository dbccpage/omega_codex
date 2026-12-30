import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Part01
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.FiniteGeneration
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace DenominatorResidueOne
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem red_mul {i : Fin M.n} {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x * y) = M.red i x * M.red i y := by
  rw [reduction_eq_residueMap M i (mul_mem hx hy), reduction_eq_residueMap M i hx, reduction_eq_residueMap M i hy, ← map_mul]
  rfl

theorem ev_V (i : Fin M.n) (q : Polynomial b.O) : aeval M.t (q.map b.O.subtype) ∈ M.V i := by
  rw [← polynomialEvalValuationRing_coe M i]; exact (PolynomialEvalValuationRing M i q).2

theorem ev_red (i : Fin M.n) (q : Polynomial b.O) :
    M.red i (aeval M.t (q.map b.O.subtype)) = aeval (M.red i M.t) (q.map b.r) := by
  rw [reduction_eq_residueMap M i (ev_V M i q)]
  have := residueMap_polynomialEvalValuationRing M i q
  rw [← this]
  congr 1
  exact Subtype.ext (polynomialEvalValuationRing_coe M i q).symm

theorem ev_P (q : Polynomial b.O) (P : HPlace Ω F) (ht : M.t ∈ P.1) : aeval M.t (q.map b.O.subtype) ∈ P.1 :=
  IntegralClosureFiniteness.adj_mem P.2.1 ht (Polynomial.aeval_mem_adjoin_singleton Ω M.t)

theorem fac (R : Multiset Ω) (h : ∀ c ∈ R, c ≠ 0) :
    (R.map fun c => X - C c).prod = C (R.map fun c => -c).prod * (R.map fun c => 1 - C c⁻¹ * X).prod := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
    rw [ih (fun c hc => h c (Multiset.mem_cons_of_mem hc))]
    have ha := h a (Multiset.mem_cons_self a R)
    have : (X - C a : Polynomial Ω) = C (-a) * (1 - C a⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ ha, C_neg, C_neg, C_1]; ring
    rw [this]; ring

theorem root_step (hA : ChartIntegralityCriterion) {N : ℕ} (e : Fin N → F) (heI : ∀ s, e s ∈ IntegralOverChart b M.t) (hIn : ResiduesIndependent M e)
    (hSp : ResiduesSpanning M e) {a : F} (ha : a ∈ IntegralOverChart b M.t) (p : Fin N → Polynomial b.O) (D' : Polynomial b.O)
    (c : b.O)
    (hrel : aeval M.t (((X - C c) * D').map b.O.subtype) * a = ∑ s, aeval M.t ((p s).map b.O.subtype) * e s) :
    aeval M.t (D'.map b.O.subtype) * a = ∑ s, aeval M.t ((p s /ₘ (X - C c)).map b.O.subtype) * e s := by
  have hps : ∀ s, p s = (X - C c) * (p s /ₘ (X - C c)) + C ((p s).eval c) := fun s => by
    have h := modByMonic_add_div (p s) (X - C c)
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    rw [add_comm]; exact h.symm
  have hιC : ∀ q : b.O, aeval M.t ((C q).map b.O.subtype) = algebraMap Ω F (q : Ω) := fun q => by simp
  set T := aeval M.t ((X - C c : Polynomial b.O).map b.O.subtype) with hTdef
  set a'' := aeval M.t (D'.map b.O.subtype) * a - ∑ s, aeval M.t ((p s /ₘ (X - C c)).map b.O.subtype) * e s
    with ha''
  have hkey : T * a'' = ∑ s, algebraMap Ω F (((p s).eval c : b.O) : Ω) * e s := by
    have h1 : ∀ s, aeval M.t ((p s).map b.O.subtype) =
        T * aeval M.t ((p s /ₘ (X - C c)).map b.O.subtype) + algebraMap Ω F (((p s).eval c : b.O) : Ω) := fun s => by
      conv_lhs => rw [hps s]
      rw [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul, hιC]
    rw [Polynomial.map_mul, map_mul] at hrel
    simp only [h1, add_mul, Finset.sum_add_distrib] at hrel
    have hS : ∑ s, T * aeval M.t ((p s /ₘ (X - C c)).map b.O.subtype) * e s =
        T * ∑ s, aeval M.t ((p s /ₘ (X - C c)).map b.O.subtype) * e s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [ha'']
    linear_combination hrel + hS
  have heV : ∀ s i, e s ∈ M.V i := fun s i => ((hA l Ω κ F b M (e s)).1 (heI s)).1 i
  have haA := (hA l Ω κ F b M a).1 ha
  have hγ : ∀ s, (p s).eval c = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨s1, hs1⟩ := hne
    obtain ⟨s0, -, hmax⟩ := Finset.univ.exists_max_image (fun s => ‖b.j (((p s).eval c : b.O) : Ω)‖)
      ⟨s1, Finset.mem_univ _⟩
    have hΓ : (((p s0).eval c : b.O) : Ω) ≠ 0 := by
      intro h
      have h1 := hmax s1 (Finset.mem_univ _)
      rw [h, map_zero, norm_zero] at h1
      have h2 : (((p s1).eval c : b.O) : Ω) ≠ 0 := fun h' => hs1 (Subtype.ext h')
      exact (norm_ne_zero_iff.2 ((_root_.map_ne_zero b.j).2 h2)) (le_antisymm h1 (norm_nonneg _))
    set Γ : Ω := (((p s0).eval c : b.O) : Ω) with hΓdef
    have hq : ∀ s, (((p s).eval c : b.O) : Ω) / Γ ∈ b.O := fun s => by
      rw [b.ok.2.2.1, map_div₀, norm_div]
      exact div_le_one_of_le₀ (hmax s (Finset.mem_univ _)) (norm_nonneg _)
    set y := algebraMap Ω F Γ⁻¹ * a'' with hydef
    have hty : T * y = ∑ s, aeval M.t ((C (⟨(((p s).eval c : b.O) : Ω) / Γ, hq s⟩ : b.O)).map b.O.subtype) * e s := by
      simp only [hιC]
      rw [show T * y = algebraMap Ω F Γ⁻¹ * (T * a'') by rw [hydef]; ring, hkey, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_assoc, ← map_mul, inv_mul_eq_div]
    have hyV : ∀ i, y ∈ M.V i := by
      intro i
      have hT1 : (M.V i).valuation T = 1 := by
        have := polynomialEvalValuationRing_unit M i (p := X - C c)
          (by rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; exact X_sub_C_ne_zero _)
        rwa [polynomialEvalValuationRing_coe] at this
      have hR := (LtL_M1b_P34.red_sum M e heV (fun s => C ⟨(((p s).eval c : b.O) : Ω) / Γ, hq s⟩) i).1
      rw [← hty] at hR
      rw [← ValuationSubring.valuation_le_one_iff] at hR ⊢
      rwa [map_mul, hT1, one_mul] at hR
    have hyP : ∀ P : HPlace Ω F, M.t ∈ P.1 → y ∈ P.1 := by
      intro P ht
      rw [hydef, ha'']
      exact mul_mem (P.2.1 _) (sub_mem (mul_mem (ev_P M _ P ht) (haA.2 P ht))
        (sum_mem fun s _ => mul_mem (ev_P M _ P ht) (((hA l Ω κ F b M (e s)).1 (heI s)).2 P ht)))
    have hyI : y ∈ IntegralOverChart b M.t := (hA l Ω κ F b M y).2 ⟨hyV, hyP⟩
    obtain ⟨q, hqy⟩ := hSp y hyI
    have hπ := hIn (fun s => (C (⟨(((p s).eval c : b.O) : Ω) / Γ, hq s⟩ : b.O)).map b.r - (X - C c).map b.r * q s)
      (fun i => by
        have h1 := (LtL_M1b_P34.red_sum M e heV (fun s => C ⟨(((p s).eval c : b.O) : Ω) / Γ, hq s⟩) i).2
        rw [← hty, red_mul M (ev_V M i _) (hyV i), ev_red, hqy i, Finset.mul_sum] at h1
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib]
        rw [← h1]
        simp only [mul_assoc, sub_self])
    have h0 := congrFun hπ s0
    have h1 : b.r ⟨(((p s0).eval c : b.O) : Ω) / Γ, hq s0⟩ = 1 := by
      have : (⟨(((p s0).eval c : b.O) : Ω) / Γ, hq s0⟩ : b.O) = 1 := Subtype.ext (div_self hΓ)
      rw [this, map_one]
    simp only [Pi.zero_apply] at h0
    rw [Polynomial.map_C, h1, sub_eq_zero] at h0
    have h2 := congrArg (Polynomial.eval (b.r c)) h0
    simp at h2
  have hG0 : ∑ s, algebraMap Ω F (((p s).eval c : b.O) : Ω) * e s = 0 := by simp [hγ]
  rw [hG0] at hkey
  have hT0 : T ≠ 0 := fun h => M.ff.2.1
    ⟨_, (by rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; exact X_sub_C_ne_zero _), h⟩
  exact sub_eq_zero.1 ((mul_eq_zero.1 hkey).resolve_left hT0)

theorem eq_C_unit_mul_of_no_root {D : Polynomial b.O} (hD : D.map b.r ≠ 0) (hroot : ∀ c : b.O, ¬ D.IsRoot c) :
    ∃ (E : Polynomial b.O) (u : b.O), IsUnit u ∧ E.map b.r = 1 ∧ D = C u * E := by
  have hΩ : IsAlgClosed Ω := b.ok.1.1
  have hlocal : IsLocalHom b.r := b.ok.1.2.2
  have hD0 : D ≠ 0 := fun h => hD (by rw [h, Polynomial.map_zero])
  have hD'0 : D.map b.O.subtype ≠ 0 := (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hD0
  have hsplit : C (D.map b.O.subtype).leadingCoeff * ((D.map b.O.subtype).roots.map fun c => X - C c).prod =
      D.map b.O.subtype :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := D.map b.O.subtype))
  set R := (D.map b.O.subtype).roots with hRdef
  have hRO : ∀ c ∈ R, c ∉ b.O := by
    intro c hc hcO
    apply hroot ⟨c, hcO⟩
    have h1 := (Polynomial.mem_roots hD'0).1 hc
    rw [Polynomial.IsRoot, Polynomial.eval_map] at h1
    have h2 : Polynomial.eval₂ b.O.subtype (b.O.subtype ⟨c, hcO⟩) D = b.O.subtype (D.eval ⟨c, hcO⟩) :=
      Polynomial.eval₂_at_apply _ _
    exact Subtype.ext (by rw [ZeroMemClass.coe_zero]; exact h2.symm.trans h1)
  have hR0 : ∀ c ∈ R, c ≠ 0 := fun c hc h => hRO c hc (h ▸ b.O.zero_mem)
  have hinv : ∀ c ∈ R, c⁻¹ ∈ b.O := fun c hc => (b.O.mem_or_inv_mem c).resolve_left (hRO c hc)
  have hr0 : ∀ c (hc : c ∈ R), b.r ⟨c⁻¹, hinv c hc⟩ = 0 := by
    intro c hc
    by_contra h
    have hu : IsUnit (⟨c⁻¹, hinv c hc⟩ : b.O) := isUnit_of_map_unit b.r _ (Ne.isUnit h)
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    apply hRO c hc
    have h3 : c⁻¹ * (w : Ω) = 1 := congrArg Subtype.val hw
    have : (w : Ω) = c := by
      calc (w : Ω) = c * (c⁻¹ * w) := by field_simp [hR0 c hc]
        _ = c := by rw [h3, mul_one]
    exact this ▸ w.2
  set E := (R.pmap (fun c hc => (1 - C (⟨c⁻¹, hinv c hc⟩ : b.O) * X : Polynomial b.O)) (fun c hc => hc)).prod
    with hEdef
  have hE1 : E.map b.r = 1 := by
    rw [hEdef, Polynomial.map_multiset_prod, Multiset.map_pmap]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_pmap.1 hx
    simp [hr0 c hc]
  have hEΩ : E.map b.O.subtype = (R.map fun c => 1 - C c⁻¹ * X).prod := by
    rw [hEdef, Polynomial.map_multiset_prod, Multiset.map_pmap]
    congr 1
    rw [Multiset.pmap_congr (g := fun c _ => (1 - C c⁻¹ * X : Polynomial Ω)) (H₂ := fun c hc => hc) R
      (fun c _ _ _ => by simp), Multiset.pmap_eq_map]
  have h0E : (E.map b.O.subtype).eval 0 = 1 := by
    rw [hEΩ, Polynomial.eval_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx
    simp
  have hfacD : D.map b.O.subtype = C ((D.map b.O.subtype).leadingCoeff * (R.map fun c => -c).prod) *
      E.map b.O.subtype := by
    rw [hEΩ, C_mul, mul_assoc, ← fac R hR0, hsplit]
  have hμ : (D.map b.O.subtype).leadingCoeff * (R.map fun c => -c).prod = (D.coeff 0 : Ω) := by
    have h := congrArg (Polynomial.eval 0) hfacD
    rw [eval_mul, eval_C, h0E, mul_one] at h
    rw [← h, ← coeff_zero_eq_eval_zero, coeff_map]; rfl
  have hDE : D = C (D.coeff 0) * E := by
    apply Polynomial.map_injective b.O.subtype Subtype.val_injective
    rw [Polynomial.map_mul, Polynomial.map_C]
    convert hfacD using 2
    rw [hμ]; rfl
  have hu : IsUnit (D.coeff 0) := by
    have h := congrArg (Polynomial.map b.r) hDE
    rw [Polynomial.map_mul, Polynomial.map_C, hE1, mul_one] at h
    have hne : b.r (D.coeff 0) ≠ 0 := fun h0 => hD (by rw [h, h0, C_0])
    exact isUnit_of_map_unit b.r _ (Ne.isUnit hne)
  exact ⟨E, D.coeff 0, hu, hE1, hDE⟩

end
end DenominatorResidueOne

theorem denominatorResidueOne_of_criterion (hA : ChartIntegralityCriterion) : DenominatorResidueOne := by
  intro l _ Ω κ F _ _ _ _ b M N e heI hIn hSp a ha
  have hev : ∀ q : Polynomial b.O, q.eval₂ (ArtinSchreierPicard.up b.O) M.t = aeval M.t (q.map b.O.subtype) := fun q => by
    rw [aeval_def, eval₂_map]; rfl
  simp only [hev]
  suffices key : ∀ n (p : Fin N → Polynomial b.O) (D : Polynomial b.O), D.natDegree = n → D.map b.r ≠ 0 →
      aeval M.t (D.map b.O.subtype) * a = ∑ s, aeval M.t ((p s).map b.O.subtype) * e s →
      ∃ (p' : Fin N → Polynomial b.O) (d : Polynomial b.O), d.map b.r = 1 ∧
        aeval M.t (d.map b.O.subtype) * a = ∑ s, aeval M.t ((p' s).map b.O.subtype) * e s from
    fun p D hD hrel => key _ p D rfl hD hrel
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p D hn hD hrel
    by_cases hroot : ∃ c : b.O, D.IsRoot c
    · obtain ⟨c, hc⟩ := hroot
      have hDf : (X - C c) * (D /ₘ (X - C c)) = D := mul_divByMonic_eq_iff_isRoot.2 hc
      have hD'r : (D /ₘ (X - C c)).map b.r ≠ 0 := by
        intro h; apply hD; rw [← hDf, Polynomial.map_mul, h, mul_zero]
      have hD'0 : D /ₘ (X - C c) ≠ 0 := fun h => hD'r (by rw [h, Polynomial.map_zero])
      have hdeg : (D /ₘ (X - C c)).natDegree < n := by
        have h2 : D.natDegree = 1 + (D /ₘ (X - C c)).natDegree := by
          conv_lhs => rw [← hDf]
          rw [natDegree_mul (X_sub_C_ne_zero c) hD'0, natDegree_X_sub_C]
        omega
      rw [← hDf] at hrel
      exact ih _ hdeg _ _ rfl hD'r (DenominatorResidueOne.root_step M hA e heI hIn hSp ha p _ c hrel)
    · push Not at hroot
      obtain ⟨E, u, hu, hE1, hDE⟩ := DenominatorResidueOne.eq_C_unit_mul_of_no_root hD hroot
      refine ⟨fun s => C (↑hu.unit⁻¹ : b.O) * p s, E, hE1, ?_⟩
      rw [hDE, Polynomial.map_mul, map_mul, Polynomial.map_C, aeval_C] at hrel
      simp only [Polynomial.map_mul, Polynomial.map_C, map_mul, aeval_C, mul_assoc]
      have hinv1 : algebraMap Ω F (b.O.subtype (↑hu.unit⁻¹ : b.O)) * algebraMap Ω F (b.O.subtype u) = 1 := by
        rw [← map_mul, ← map_mul, IsUnit.val_inv_mul, map_one, map_one]
      rw [← Finset.mul_sum, ← hrel]
      linear_combination -(aeval M.t (E.map b.O.subtype) * a) * hinv1

end PadicSections.G.LocalCurveModels
