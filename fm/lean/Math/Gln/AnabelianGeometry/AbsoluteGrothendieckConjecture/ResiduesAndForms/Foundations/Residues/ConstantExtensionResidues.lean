import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ExactForms

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section Base

variable {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k']

theorem constExt_div (A B : k[X]) :
    constExt k k' (algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B) =
      algebraMap k'[X] (RatFunc k') (A.map (algebraMap k k')) /
        algebraMap k'[X] (RatFunc k') (B.map (algebraMap k k')) := by
  rw [constExt, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  rfl

theorem constExt_alg (A : k[X]) :
    constExt k k' (algebraMap k[X] (RatFunc k) A) =
      algebraMap k'[X] (RatFunc k') (A.map (algebraMap k k')) := by
  have h := constExt_div (k' := k') A 1
  rwa [map_one, div_one, Polynomial.map_one, map_one, div_one] at h

theorem constExtResidue_constExt_X : constExt k k' RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, constExt_alg, Polynomial.map_X, RatFunc.algebraMap_X]

theorem res_map_constExt {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hirr' : Irreducible (p.map (algebraMap k k'))) (g : RatFunc k) :
    res (p.map (algebraMap k k')) (constExt k k' g) = algebraMap k k' (res p g) := by
  obtain ⟨hR0, S, hS⟩ := exact_principalNum_spec hp hirr g
  have hB' : g.denom = p ^ poleOrd p g * poleCofactor p g :=
    (exact_split hp hirr g.denom_ne_zero).1
  have hC' : ¬ p ∣ poleCofactor p g := (exact_split hp hirr g.denom_ne_zero).2
  have hC0 : poleCofactor p g ≠ 0 := by
    intro h0; apply g.denom_ne_zero; rw [hB', h0, mul_zero]
  have hcop : IsCoprime (p.map (algebraMap k k')) ((poleCofactor p g).map (algebraMap k k')) :=
    ((hirr.coprime_iff_not_dvd).2 hC').map (mapRingHom (algebraMap k k'))
  have hW : ¬ p.map (algebraMap k k') ∣ (poleCofactor p g).map (algebraMap k k') := fun hd =>
    hirr'.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hd)
  have hpm : (p.map (algebraMap k k')) ^ poleOrd p g = (p ^ poleOrd p g).map (algebraMap k k') :=
    (Polynomial.map_pow _ _).symm
  have e : algebraMap k'[X] (RatFunc k') (g.num.map (algebraMap k k')) /
      algebraMap k'[X] (RatFunc k') ((p.map (algebraMap k k')) ^ poleOrd p g *
        (poleCofactor p g).map (algebraMap k k')) = constExt k k' g := by
    conv_rhs => rw [← RatFunc.num_div_denom g]
    rw [constExt_div, hpm, ← Polynomial.map_mul, ← hB']
  rw [exact_res_eq (hp.map _) hirr' _ _ _ (Polynomial.map_ne_zero hC0) hW
    ((principalNum p g).map (algebraMap k k')) ?_ ?_ _ e]
  · rw [hpm, natDegree_map, coeff_map]; rfl
  · rw [hpm, degree_map, degree_map]; exact hR0
  · rw [hpm, ← Polynomial.map_mul, ← Polynomial.map_sub]
    exact Polynomial.map_dvd _ ⟨S, hS⟩

theorem resInfty_map (g : RatFunc k) :
    resInfty (constExt k k' g) = algebraMap k k' (resInfty g) := by
  have e : algebraMap k'[X] (RatFunc k') (g.num.map (algebraMap k k')) /
      algebraMap k'[X] (RatFunc k') (g.denom.map (algebraMap k k')) = constExt k k' g := by
    conv_rhs => rw [← RatFunc.num_div_denom g]
    rw [constExt_div]
  rw [exact_resInfty_eq _ _ ((RatFunc.monic_denom g).map _) _ e,
    ← map_modByMonic _ (RatFunc.monic_denom g), natDegree_map, coeff_map]
  unfold resInfty
  rw [map_neg]

theorem res_zero_of_monic_irreducible {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) : res p 0 = 0 := by
  have := exact_res_eq hp hirr 0 1 0 one_ne_zero (fun h => hirr.not_isUnit (isUnit_of_dvd_one h))
    0 (by rw [pow_zero, degree_zero, degree_one]; exact WithBot.bot_lt_coe 0) (by simp) 0
    (by simp)
  simpa using this

theorem resInfty_zero : resInfty (0 : RatFunc k) = 0 := by
  have := exact_resInfty_eq (0 : k[X]) 1 monic_one 0 (by simp)
  simpa using this

end Base

section Gen

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem baseRes_zero (V : Place k F) : baseRes V 0 = 0 := by
  unfold baseRes
  split_ifs with h
  · exact res_zero_of_monic_irreducible h.choose_spec.1 h.choose_spec.2.1
  · exact resInfty_zero

end Gen

section ConstExt

variable {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k']
  [IsAlgClosed k]
  {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
  {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F']
  [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']

theorem algebraMap_mem_comap_place_of_isConstExt {ι : F →+* F'} (hι : IsConstExt k k' ι) (V' : Place k' F') (c : k) :
    algebraMap k F c ∈ V'.1.comap ι := by
  rw [ValuationSubring.mem_comap, hι.const]
  exact V'.2.1 _

theorem mem_of_not_over {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'}
    (h : ∀ V : Place k F, ¬ Over ι V' V) (f : F) : ι f ∈ V'.1 := by
  by_cases htop : V'.1.comap ι = ⊤
  · have : f ∈ V'.1.comap ι := by rw [htop]; exact ValuationSubring.mem_top f
    exact this
  · exact (h ⟨V'.1.comap ι, algebraMap_mem_comap_place_of_isConstExt hι V', htop⟩ rfl).elim

theorem map_ratFunc_X_of_isConstExt {ι : F →+* F'} (hι : IsConstExt k k' ι) :
    ι (algebraMap (RatFunc k) F RatFunc.X) = algebraMap (RatFunc k') F' RatFunc.X := by
  rw [hι.base, constExtResidue_constExt_X]


theorem placeResidue_constExt_eq_zero_of_not_over {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'}
    (h : ∀ V : Place k F, ¬ Over ι V' V) (f : F) : placeResidue V' (ι f) = 0 := by
  have hf := mem_of_not_over hι h f
  have hx := mem_of_not_over hι h (algebraMap (RatFunc k) F RatFunc.X)
  rw [map_ratFunc_X_of_isConstExt hι] at hx
  have hcut : IsCut V' (ι f) 0 := by
    refine ⟨⟨?_, ?_⟩, fun W _ _ => ⟨?_, ?_⟩⟩
    · rw [zero_sub, neg_one_mul]; exact neg_mem hf
    · rw [zero_sub, neg_one_mul]; exact mul_mem (pow_mem hx 2) (neg_mem hf)
    · rw [zero_mul]; exact zero_mem _
    · rw [zero_mul, mul_zero]; exact zero_mem _
  rw [resF_eq_baseRes_trace_of_isCut V' hcut, zero_mul, map_zero, baseRes_zero]

theorem cut_over {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'}
    {V : Place k F} (h : Over ι V' V) (huniq : ∀ W' : Place k' F', Over ι W' V → W' = V')
    {f e : F} (hc : IsCut V f e) : IsCut V' (ι f) (ι e) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have hx := map_ratFunc_X_of_isConstExt hι
  refine ⟨⟨?_, ?_⟩, fun W' hW' hcW' => ?_⟩
  · rw [← map_one ι, ← map_sub, ← map_mul, ext_mem_over h]; exact h1
  · rw [← hx, ← map_one ι, ← map_sub, ← map_mul, ← map_pow, ← map_mul, ext_mem_over h]
    exact h2
  · by_cases htop : W'.1.comap ι = ⊤
    · have m : ∀ y : F, ι y ∈ W'.1 := fun y => by
        have : y ∈ W'.1.comap ι := by rw [htop]; exact ValuationSubring.mem_top y
        exact this
      exact ⟨by rw [← map_mul]; exact m _, by rw [← hx, ← map_pow, ← map_mul, ← map_mul]; exact m _⟩
    · let W : Place k F := ⟨W'.1.comap ι, algebraMap_mem_comap_place_of_isConstExt hι W', htop⟩
      have hW : Over ι W' W := rfl
      have hWV : W ≠ V := fun hWV => hW' (huniq W' (by rw [← hWV]; exact hW))
      have hcomap : W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) := by
        ext g
        show ι (algebraMap (RatFunc k) F g) ∈ W'.1 ↔ algebraMap (RatFunc k) F g ∈ V.1
        rw [← ext_mem_over h, hι.base]
        exact SetLike.ext_iff.1 hcW' (constExt k k' g)
      obtain ⟨a1, a2⟩ := h3 W hWV hcomap
      exact ⟨by rw [← map_mul, ext_mem_over hW]; exact a1,
        by rw [← hx, ← map_pow, ← map_mul, ← map_mul, ext_mem_over hW]; exact a2⟩

theorem baseRes_over {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'}
    {V : Place k F} (h : Over ι V' V) (g : RatFunc k) :
    baseRes V' (constExt k k' g) = algebraMap k k' (baseRes V g) := by
  by_cases hinf : LiesOverInfty V
  · have hinf' : LiesOverInfty V' := by
      unfold LiesOverInfty at hinf ⊢
      rw [← map_ratFunc_X_of_isConstExt hι, ← not_le, V'.1.valuation_le_one_iff, ext_mem_over h,
        ← V.1.valuation_le_one_iff, not_le]
      exact hinf
    rw [baseRes_of_liesOverInfty hinf', baseRes_of_liesOverInfty hinf, resInfty_map]
  · obtain ⟨p, hp, hirr, hV⟩ := not_not.mp ((not_congr (liesOverInfty_iff_thm V)).mp hinf)
    have hdeg : p.natDegree = 1 :=
      natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
    have hpa : p = X - C (-(p.coeff 0)) := by
      conv_lhs => rw [hp.eq_X_add_C hdeg]
      rw [C_neg, sub_neg_eq_add]
    have hirr' : Irreducible (p.map (algebraMap k k')) := by
      rw [hpa, Polynomial.map_sub, map_X, map_C]; exact irreducible_X_sub_C _
    have hV' : LiesOver V' (p.map (algebraMap k k')) := by
      unfold LiesOver at hV ⊢
      rw [← constExt_alg, ← hι.base, valuation_lt_one_over_thm hι h]
      exact hV
    rw [baseRes_of_liesOver (hp.map _) hirr' hV', baseRes_of_liesOver hp hirr hV,
      res_map_constExt hp hirr hirr']

theorem placeResidue_over_of_trace {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'}
    {V : Place k F} (h : Over ι V' V) (huniq : ∀ W' : Place k' F', Over ι W' V → W' = V')
    (htr : ∀ y : F, Algebra.trace (RatFunc k') F' (ι y) =
      constExt k k' (Algebra.trace (RatFunc k) F y))
    (f : F) (hcut : ∃ e : F, IsCut V f e) :
    placeResidue V' (ι f) = algebraMap k k' (placeResidue V f) := by
  obtain ⟨e, he⟩ := hcut
  rw [resF_eq_baseRes_trace_of_isCut V' (cut_over hι h huniq he), resF_eq_baseRes_trace_of_isCut V he,
    ← map_mul, htr, baseRes_over hι h]

theorem finsum_of_over {ι : F →+* F'} (hι : IsConstExt k k' ι)
    (hex : ∀ V : Place k F, ∃! V' : Place k' F', Over ι V' V) (f : F)
    (hover : ∀ (V' : Place k' F') (V : Place k F), Over ι V' V →
      placeResidue V' (ι f) = algebraMap k k' (placeResidue V f)) :
    ∑ᶠ V' : Place k' F', placeResidue V' (ι f) = algebraMap k k' (∑ᶠ V : Place k F, placeResidue V f) := by
  let σ : Place k F → Place k' F' := fun V => (hex V).exists.choose
  have hσ : ∀ V, Over ι (σ V) V := fun V => (hex V).exists.choose_spec
  have hinj : Function.Injective σ := by
    intro V W hVW
    have e1 : V.1 = W.1 := by
      have a := hσ V
      have b := hσ W
      unfold Over at a b
      rw [← a, ← b, hVW]
    exact Subtype.ext e1
  have hsub : Function.support (fun V' : Place k' F' => placeResidue V' (ι f)) ⊆ Set.range σ := by
    intro V' hV'
    by_contra hno
    apply hV'
    refine placeResidue_constExt_eq_zero_of_not_over hι (fun V hV => hno ⟨V, ?_⟩) f
    exact ((hex V).unique (hσ V) hV)
  rw [← finsum_mem_support, ← Set.inter_eq_right.2 hsub, finsum_mem_inter_support,
    finsum_mem_range hinj]
  have e2 : ∀ V, placeResidue (σ V) (ι f) = algebraMap k k' (placeResidue V f) := fun V => hover _ _ (hσ V)
  simp only [e2]
  by_cases hfin : (Function.support fun V : Place k F => placeResidue V f).Finite
  · exact ((algebraMap k k').toAddMonoidHom.map_finsum hfin).symm
  · have hinf : (Function.support fun V : Place k F => algebraMap k k' (placeResidue V f)).Infinite := by
      have : (Function.support fun V : Place k F => algebraMap k k' (placeResidue V f)) =
          Function.support fun V : Place k F => placeResidue V f := by
        ext V; simp
      rw [this]; exact hfin
    rw [finsum_of_infinite_support hinf, finsum_of_infinite_support hfin, map_zero]

end ConstExt

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
