import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.LiftedUniformisers
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ComponentReductionValues
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem exists_chart_separating_reduced_places (h0 : M0) (h1 : M1) (h3 : M3) (N : GaussModel b F) (S : Finset N.SpecialFibrePlace) (w : N.SpecialFibrePlace)
    (hw : N.red w.1 N.t ∈ w.2.1) :
    ∃ (u' : F) (_ : IsFunField Ω F ∧ Transcendental Ω u' ∧ Function.Injective N.V ∧ ∀ U, LiesOverGaussPoint₂ b u' U ↔ ∃ i, N.V i = U),
      IntegralOverChart b u' = IntegralOverChart b N.t ∧ (∀ P : HPlace Ω F, N.t ∈ P.1 ↔ u' ∈ P.1) ∧
      (∀ i, Algebra.IsSeparable κ⟮N.red i u'⟯ (N.Fb i)) ∧
      (∀ x : N.SpecialFibrePlace, N.red x.1 N.t ∈ x.2.1 ↔ N.red x.1 u' ∈ x.2.1) ∧
      ∃ c : b.O, ArtinSchreierPicard.Val w.2 (N.red w.1 u') (b.r c) ∧ ∀ x ∈ S, x ≠ w → N.red x.1 N.t ∈ x.2.1 →
        (∃ a ∈ IntegralOverChart b N.t, ∀ c, ¬ (ArtinSchreierPicard.Val w.2 (N.red w.1 a) c ∧ ArtinSchreierPicard.Val x.2 (N.red x.1 a) c)) →
        ¬ ArtinSchreierPicard.Val x.2 (N.red x.1 u') (b.r c) := by
  haveI hκ : IsAlgClosed κ := b.ok.1.2.1
  haveI hch : CharP κ l := ((h0 l Ω F).2 κ b).1
  have htV := parameter_mem_gaussValuation N
  have hOV : ∀ i, ∀ c ∈ b.O, algebraMap Ω F c ∈ N.V i := fun i c hc => ((Gs_t_V N i).1 c).2 hc
  have hItV : ∀ i, ∀ a ∈ IntegralOverChart b N.t, a ∈ N.V i := fun i a ha => mem_valuationSubring_of_integralOverChart b ha (N.V i) (hOV i) (htV i)
  have hFb : ∀ i, CharP (N.Fb i) l := fun i => charP_of_injective_algebraMap (algebraMap κ (N.Fb i)).injective l
  have hdeg : ∀ i (x : HPlace κ (N.Fb i)), x.deg = 1 := fun i => (PadicSections.V.CBaseT_base κ (N.Fb i) (N.rd i).1).2.2.2.2.2.1
  obtain ⟨hBfin, m, hm3⟩ := h3 l Ω κ F b N
  set A : Finset N.SpecialFibrePlace := (hBfin.toFinset ∪ S ∪ {w}).filter (fun x => N.red x.1 N.t ∈ x.2.1) with hA
  have hAc : ∀ x ∈ A, N.red x.1 N.t ∈ x.2.1 := fun x hx => (Finset.mem_filter.1 hx).2
  have hAB : ∀ x : N.SpecialFibrePlace, ¬ N.Gd x → N.red x.1 N.t ∈ x.2.1 → x ∈ A := fun x hg hx =>
    Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (hBfin.mem_toFinset.2 hg)), hx⟩
  have hAS : ∀ x ∈ S, N.red x.1 N.t ∈ x.2.1 → x ∈ A := fun x hx hc =>
    Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hx), hc⟩
  have hAw : w ∈ A := Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_singleton_self w), hw⟩
  obtain ⟨p, f, L, hpu, hfp, hLI, hLr, hLA⟩ := exists_lifted_simple_zeros N A hAc m hAB (hm3 N.t (Or.inl rfl))
  set va : (x : N.SpecialFibrePlace) → N.Fb x.1 → κ := fun x g => if h : ∃ c, ArtinSchreierPicard.Val x.2 g c then h.choose else 0 with hvadef
  have hva : ∀ x (g : N.Fb x.1), g ∈ x.2.1 → ArtinSchreierPicard.Val x.2 g (va x g) := by
    intro x g hg
    have he : ∃ c, ArtinSchreierPicard.Val x.2 g c := PadicSections.V.exists_value_of_deg_eq_one x.2 (hdeg x.1 x.2) ((x.2.1.valuation_le_one_iff g).2 hg)
    simp only [hvadef, dif_pos he]; exact he.choose_spec
  have hvI : ∀ x : N.SpecialFibrePlace, N.red x.1 N.t ∈ x.2.1 → ∀ a ∈ IntegralOverChart b N.t, ArtinSchreierPicard.Val x.2 (N.red x.1 a) (va x (N.red x.1 a)) :=
    fun x hx a ha => hva x _ (red_mem_place_of_integralOverChart N x.1 (htV _) ha x.2 hx)
  set Pr : N.SpecialFibrePlace → Prop := fun x => ∃ a ∈ IntegralOverChart b N.t, ∀ c, ¬ (ArtinSchreierPicard.Val w.2 (N.red w.1 a) c ∧ ArtinSchreierPicard.Val x.2 (N.red x.1 a) c)
    with hPr
  set sep : N.SpecialFibrePlace → F := fun x => if h : Pr x then h.choose else 0 with hsepdef
  have hsepI : ∀ x, sep x ∈ IntegralOverChart b N.t := by
    intro x; simp only [hsepdef]; split_ifs with h
    · exact h.choose_spec.1
    · exact isIntegral_zero
  have hsepS : ∀ x, Pr x → ∀ c, ¬ (ArtinSchreierPicard.Val w.2 (N.red w.1 (sep x)) c ∧ ArtinSchreierPicard.Val x.2 (N.red x.1 (sep x)) c) := by
    intro x hx; simp only [hsepdef, dif_pos hx]; exact hx.choose_spec.2
  set S' := S.filter (fun x => x ≠ w ∧ N.red x.1 N.t ∈ x.2.1 ∧ Pr x) with hS'
  have hbb : ∀ a ∈ IntegralOverChart b N.t, ∃ D : ℕ, ∀ D' ≥ D, (∀ U : ValuationSubring F, (∀ c ∈ b.O, algebraMap Ω F c ∈ U) →
      N.t ∉ U → U.valuation a ≤ U.valuation N.t ^ D') ∧ ∀ i (x : HPlace κ (N.Fb i)), N.red i N.t ∉ x.1 →
      x.1.valuation (N.red i a) ≤ x.1.valuation (N.red i N.t) ^ D' := by
    intro a ha
    obtain ⟨D0, hD0⟩ := exists_valuation_le_pow_of_integralOverChart b ha
    choose Di hDi using fun i => exists_valuation_red_le_pow N i (htV i) ha
    refine ⟨D0 + ∑ i, Di i, fun D' hD' => ⟨fun U hO hU => ?_, fun i x hx => ?_⟩⟩
    · have h1' : 1 ≤ U.valuation N.t :=
        le_of_lt (by rw [← not_le]; exact fun h' => hU ((U.valuation_le_one_iff _).1 h'))
      exact (hD0 U hO hU).trans (pow_le_pow_right₀ h1' (by omega))
    · have h1' : 1 ≤ x.1.valuation (N.red i N.t) :=
        le_of_lt (by rw [← not_le]; exact fun h' => hx ((x.1.valuation_le_one_iff _).1 h'))
      have : Di i ≤ ∑ j, Di j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      exact (hDi i x hx).trans (pow_le_pow_right₀ h1' (by omega))
  choose Ds hDs using fun x => hbb (sep x) (hsepI x)
  choose DL hDL using fun i => hbb (L i) (hLI i)
  set Dt := ∑ y ∈ S', Ds y + ∑ i, DL i with hDt
  have hDsle : ∀ y ∈ S', Ds y ≤ Dt := fun y hy =>
    le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (Ds j)) hy) (Nat.le_add_right _ _)
  have hDLle : ∀ i, DL i ≤ Dt := fun i =>
    le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (DL j)) (Finset.mem_univ i)) (Nat.le_add_left _ _)
  set e := Dt + 1 with he
  set n := l ^ e with hn
  have hl1 : 1 < l := (Fact.out : l.Prime).one_lt
  have hDn : Dt < n := lt_trans (Nat.lt_succ_self Dt) (Nat.lt_pow_self hl1)
  set δ : N.SpecialFibrePlace → κ := fun x => va x (N.red x.1 N.t) ^ n - va w (N.red w.1 N.t) ^ n with hδ
  set ee : N.SpecialFibrePlace → N.SpecialFibrePlace → κ := fun y x => va x (N.red x.1 (sep y)) - va w (N.red w.1 (sep y)) with hee'
  have hee : ∀ x ∈ S', ee x x ≠ 0 := by
    intro x hx
    obtain ⟨-, -, hxc, hxP⟩ := Finset.mem_filter.1 hx
    intro h0
    apply hsepS x hxP (va w (N.red w.1 (sep x)))
    refine ⟨hvI w hw _ (hsepI x), ?_⟩
    have := hvI x hxc _ (hsepI x)
    rwa [sub_eq_zero.1 h0] at this
  obtain ⟨lam, hlam⟩ := exists_add_linear_combination_ne_zero S' δ ee hee
  choose lt hlt using fun y => b.ok.2.1 (lam y)
  set s0 := ∑ y ∈ S', ArtinSchreierPicard.up b.O (lt y) * sep y with hs0
  have hs0I : s0 ∈ IntegralOverChart b N.t := sum_up_mul_mem_It b S' lt sep (fun y _ => hsepI y)
  have hred0 : ∀ i, N.red i s0 = ∑ y ∈ S', algebraMap κ (N.Fb i) (lam y) * N.red i (sep y) := by
    intro i
    rw [hs0, red_sum_const_mul N i S' lt sep (fun y _ => hItV i _ (hsepI y))]
    simp only [hlt]
  have hchoice : ∀ i, IsUnif (p i) (N.red i N.t ^ n + N.red i s0 - algebraMap κ (N.Fb i)
        (va ⟨i, p i⟩ (N.red i N.t) ^ n + va ⟨i, p i⟩ (N.red i s0))) ∨
      IsUnif (p i) (N.red i N.t ^ n + N.red i s0 + f i - algebraMap κ (N.Fb i)
        (va ⟨i, p i⟩ (N.red i N.t) ^ n + va ⟨i, p i⟩ (N.red i s0))) := fun i => by
    haveI := hFb i
    exact isUnif_frobenius_add_or_isUnif_add l (p i) e (by omega) (hvI ⟨i, p i⟩ (hpu i) _ (chart_mem_integralOverChart b _))
      (hvI ⟨i, p i⟩ (hpu i) _ hs0I) (hfp i)
  set εO : Fin N.n → b.O := fun i => if IsUnif (p i) (N.red i N.t ^ n + N.red i s0 - algebraMap κ (N.Fb i)
        (va ⟨i, p i⟩ (N.red i N.t) ^ n + va ⟨i, p i⟩ (N.red i s0))) then 0 else 1 with hεO
  set s1 := ∑ i, ArtinSchreierPicard.up b.O (εO i) * L i with hs1
  have hs1I : s1 ∈ IntegralOverChart b N.t := sum_up_mul_mem_It b Finset.univ εO L (fun i _ => hLI i)
  have hred1 : ∀ i, N.red i s1 = ∑ j, algebraMap κ (N.Fb i) (b.r (εO j)) * N.red i (L j) := fun i => by
    rw [hs1, red_sum_const_mul N i Finset.univ εO L (fun j _ => hItV i _ (hLI j))]
  have hred1' : ∀ i, N.red i s1 = algebraMap κ (N.Fb i) (b.r (εO i)) * f i := fun i => by
    rw [hred1 i, Finset.sum_eq_single i]
    · rw [hLr i i, Pi.single_eq_same]
    · intro j _ hji
      rw [hLr j i, Pi.single_eq_of_ne (Ne.symm hji), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  set s := s0 + s1 with hs
  have hsI : s ∈ IntegralOverChart b N.t := add_mem_integralOverChart b hs0I hs1I
  have hsV : ∀ i, s0 ∈ N.V i ∧ s1 ∈ N.V i := fun i => ⟨hItV i _ hs0I, hItV i _ hs1I⟩
  have hredu : ∀ i, N.red i (N.t ^ n + s) = N.red i N.t ^ n + N.red i s0 + N.red i s1 := fun i => by
    rw [hs, ← add_assoc, gaussModel_red_add N i (add_mem (pow_mem (htV i) n) (hsV i).1) (hsV i).2,
      gaussModel_red_add N i (pow_mem (htV i) n) (hsV i).1, gaussModel_red_pow N i (htV i)]
  have hp : ∀ i, ∃ (q : HPlace κ (N.Fb i)) (γ : κ), IsUnif q (N.red i (N.t ^ n + s) - algebraMap κ (N.Fb i) γ) := by
    intro i
    refine ⟨p i, va ⟨i, p i⟩ (N.red i N.t) ^ n + va ⟨i, p i⟩ (N.red i s0), ?_⟩
    rw [hredu i, hred1' i]
    by_cases hc : IsUnif (p i) (N.red i N.t ^ n + N.red i s0 - algebraMap κ (N.Fb i)
        (va ⟨i, p i⟩ (N.red i N.t) ^ n + va ⟨i, p i⟩ (N.red i s0)))
    · have : εO i = 0 := by simp only [hεO, if_pos hc]
      rw [this, map_zero, map_zero, zero_mul, add_zero]; exact hc
    · have : εO i = 1 := by simp only [hεO, if_neg hc]
      rw [this, map_one, map_one, one_mul]; exact (hchoice i).resolve_left hc
  have hDg : ∀ U : ValuationSubring F, (∀ c ∈ b.O, algebraMap Ω F c ∈ U) → N.t ∉ U →
      U.valuation s ≤ U.valuation N.t ^ Dt := by
    intro U hO hU
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · exact valuation_sum_const_mul_le U S' (fun y => ((lt y : b.O) : Ω)) sep _ (fun y _ => hO _ (lt y).2)
        (fun y hy => ((hDs y) Dt (hDsle y hy)).1 U hO hU)
    · exact valuation_sum_const_mul_le U Finset.univ (fun i => ((εO i : b.O) : Ω)) L _ (fun i _ => hO _ (εO i).2)
        (fun i _ => ((hDL i) Dt (hDLle i)).1 U hO hU)
  have hDr : ∀ i (x : HPlace κ (N.Fb i)), N.red i N.t ∉ x.1 →
      x.1.valuation (N.red i s) ≤ x.1.valuation (N.red i N.t) ^ Dt := by
    intro i x hx
    rw [hs, gaussModel_red_add N i (hsV i).1 (hsV i).2, hred0 i, hred1 i]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · exact valuation_sum_const_mul_le x.1 S' lam (fun y => N.red i (sep y)) _ (fun y _ => x.2.1 _)
        (fun y hy => ((hDs y) Dt (hDsle y hy)).2 i x hx)
    · exact valuation_sum_const_mul_le x.1 Finset.univ (fun j => b.r (εO j)) (fun j => N.red i (L j)) _ (fun j _ => x.2.1 _)
        (fun j _ => ((hDL j) Dt (hDLle j)).2 i x hx)
  obtain ⟨hff, hIt, polarization_condition, hsepar, comp_eq_chart⟩ := LtL_Cnb_F_key h0 h1 N w.1 hsI hDg hDr hDn hp
  set γ : N.SpecialFibrePlace → κ := fun x => va x (N.red x.1 N.t) ^ n + ∑ y ∈ S', lam y * va x (N.red x.1 (sep y)) with hγ
  have hVal : ∀ x ∈ A, ArtinSchreierPicard.Val x.2 (N.red x.1 (N.t ^ n + s)) (γ x) := by
    intro x hx
    haveI := hFb x.1
    have hxc := hAc x hx
    rw [hredu x.1]
    have v1 := val_pow_char_pow l x.2 (hvI x hxc _ (chart_mem_integralOverChart b _)) e
    have v2 : ArtinSchreierPicard.Val x.2 (N.red x.1 s0) (∑ y ∈ S', lam y * va x (N.red x.1 (sep y))) := by
      rw [hred0 x.1]
      exact place_val_sum x.2 S' _ _ fun y _ => place_val_const_mul x.2 (hvI x hxc _ (hsepI y)) (lam y)
    have v3 : ArtinSchreierPicard.Val x.2 (N.red x.1 s1) 0 := by
      rw [hred1 x.1]
      have := place_val_sum x.2 Finset.univ _ _ fun j _ => place_val_const_mul x.2 (hLA x hx j) (b.r (εO j))
      simpa only [mul_zero, Finset.sum_const_zero] using this
    have := place_val_add x.2 (place_val_add x.2 v1 v2) v3
    simpa only [add_zero] using this
  obtain ⟨c, hc⟩ := b.ok.2.1 (γ w)
  refine ⟨N.t ^ n + s, hff, hIt, polarization_condition, hsepar, comp_eq_chart, c, by rw [hc]; exact hVal w hAw, ?_⟩
  intro x hxS hxw hxc hxP hV
  have hx' : x ∈ S' := Finset.mem_filter.2 ⟨hxS, hxw, hxc, hxP⟩
  rw [hc] at hV
  have heq := eq_of_place_val x.2 (hVal x (hAS x hxS hxc)) hV
  apply hlam x hx'
  have : δ x + ∑ y ∈ S', lam y * ee y x = γ x - γ w := by
    simp only [hδ, hee', hγ, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [this, heq, sub_self]

end ComponentReductionValues
end PadicSections.G.LocalCurveModels
