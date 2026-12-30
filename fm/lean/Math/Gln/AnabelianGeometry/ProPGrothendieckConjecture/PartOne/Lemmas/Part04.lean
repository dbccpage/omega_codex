import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part05

noncomputable section
open Classical
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.ZeroSetFiniteness PadicSections.G.LocalCurveModels.ValuationChartEvaluation ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf OnK)
theorem gr_of (ri : RimStatement) : OrderReadAtTwoPoints := by
  intro l _ Ω κ F _ _ _ _ b M₀ w
  obtain ⟨M, w₀, w₁, s, c, c0, c1, eV, hm, ne, sm, u₀, u₁, hs⟩ := ri l Ω κ F b M₀ w
  have : IsAlgClosed Ω := b.ok.1.1
  have hu := (PadicSections.V.CBaseT_base Ω F M.ff.1).2.1
  obtain ⟨-, T, hT⟩ := cyclotomicLemma_allLayersGenusZero l Ω κ F b M w₀
  replace hT : ∀ Q, M.PlaceReducesTo₂ Q w₀ ↔ ∀ x ∈ T, ∃ c, ‖b.j c‖ < 1 ∧ Val Q x c := fun Q => (hT Q).trans (forall₂_congr fun x _ =>
    ⟨fun ⟨c, p, q⟩ => ⟨c, DivisorPointSums.small_of_r b c q, p⟩, fun ⟨c, p, q⟩ => ⟨⟨c, _⟩, q, LtL_D1_PtA.r_zero p⟩⟩)
  have one := fun z => gr_one (z := z) sm c0 ne u₀ u₁ fun Q o => (hs Q o).1
  have s0 := valuation_eq_one_of_reduction_ne_zero₂ (Voc_unif_ne_zero _ u₀)
  have s1 := valuation_eq_one_of_reduction_ne_zero₂ (Voc_unif_ne_zero _ u₁)
  have sn : s ≠ 0 := by rintro rfl; simp at s0
  have sQ : ∀ Q, M.PlaceReducesTo₂ Q w₀ → Q.1.valuation s = 1 := fun Q o => ((Q.1.valuation_le_one_iff s).2 (hs Q o).1).antisymm (by
    have := (Q.1.valuation_le_one_iff _).2 (hs Q o).2
    rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 sn))] at this)
  have : ∀ R, ∃ ζ, M.PlaceReducesTo₂ R w₀ → Val R s ζ ∧ ‖b.j ζ‖ < 1 ∧ ∀ Q t, M.PlaceReducesTo₂ Q w₀ → IsUnif Q t → Q.1.valuation (s - algebraMap Ω F ζ) = Q.1.valuation t ^ (if Q = R then 1 else 0 : ℤ) := fun R => by
    by_cases o : M.PlaceReducesTo₂ R w₀
    swap
    · exact ⟨0, fun p => (o p).elim⟩
    obtain ⟨ζ, v⟩ := val_ex M.ff.1 R (hs R o).1
    have n : ζ ≠ 0 := mt (gr_v0 v).2 (sQ R o).not_lt
    have p1 := (gr_m2 sm (fun Q o => (hs Q o).1) (gr_mem s0) (by
      have := ((M.V w₁.1).valuation_le_one_iff _).1 (valuation_algebraMap_mul_lt_one₂ c1 (gr_inv s1)).le
      rwa [Algebra.smul_def, mul_inv, inv_inv, mul_inv_cancel_left₀ ((map_ne_zero _).2 c0)] at this) (.inl rfl) o v).2.2 u₀.1
    rw [Algebra.smul_def] at u₁ s1
    have p2 := (gr_m2 sm (fun Q o => mul_mem (Q.2.1 c) (hs Q o).2) (((M.V w₀.1).valuation_le_one_iff _).1 (valuation_algebraMap_mul_lt_one₂ c1 (gr_inv s0)).le) (gr_mem s1) (.inr rfl) o
      (place_val_mul (val_alg c) (place_val_inv v n))).2.2 u₁.1
    rw [← div_eq_mul_inv, map_div₀, norm_div, div_lt_one (by simpa using n)] at p2
    obtain ⟨R', -, r⟩ := one ζ p2 p1
    obtain rfl := (r R o).1.1 v
    exact ⟨ζ, fun _ => ⟨v, p1, fun Q t p => (r Q p).2 t⟩⟩
  choose ζ hζ using this
  let φ : HPlace Ω F → F := fun R => if M.PlaceReducesTo₂ R w₀ then 1 - algebraMap Ω F (ζ R) * s⁻¹ else 1
  have φ1 : ∀ R Q t, M.PlaceReducesTo₂ Q w₀ → IsUnif Q t → Q.1.valuation (φ R) = Q.1.valuation t ^ (if Q = R then 1 else 0 : ℤ) := fun R Q t o ht => by
    by_cases p : M.PlaceReducesTo₂ R w₀
    · rw [show φ R = (s - algebraMap Ω F (ζ R)) * s⁻¹ from (if_pos p).trans (by rw [sub_mul, mul_inv_cancel₀ sn]), map_mul, gr_inv (sQ Q o), mul_one, (hζ R p).2.2 Q t o ht]
    · rw [show φ R = 1 from if_neg p, if_neg fun e : Q = R => p (e ▸ o), map_one, zpow_zero]
  have φ2 : ∀ R, w₀.2.1.valuation (M.red w₀.1 (φ R)) = 1 := fun R => by
    by_cases p : M.PlaceReducesTo₂ R w₀
    · rw [show φ R = _ from if_pos p, gr_nr (one_mem _) (valuation_algebraMap_mul_lt_one₂ (hζ R p).2.1 (gr_inv s0)), gaussModel_red_one₃, map_one]
    · rw [show φ R = 1 from if_neg p, gaussModel_red_one₃, map_one]
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c three_pos
  have z0 : z ≠ 0 := fun e => c0 (by simp [e])
  have zp : 0 < ‖b.j z‖ := by simpa using z0
  rw [map_pow, norm_pow] at c1 one
  have z1 : ‖b.j z‖ < 1 := lt_of_pow_lt_pow_left₀ 3 zero_le_one (by rwa [one_pow])
  obtain ⟨Q, q1, q2⟩ := one z (pow_lt_self_of_lt_one₀ zp z1 (by norm_num)) z1
  obtain ⟨Q', q1', q2'⟩ := one (z ^ 2) (by rw [map_pow, norm_pow]; exact pow_lt_pow_right_of_lt_one₀ zp z1 (by norm_num)) (by rw [map_pow, norm_pow]; exact pow_lt_one₀ zp.le z1 two_ne_zero)
  refine ⟨Q, Q', z, z0, z1, insert s (insert (algebraMap Ω F z) T), fun σ g n f ok iso fx n0 ff ⟨D, f0, hD⟩ o x y ho hx hy => ?_⟩
  have fs : σ.σ s = s := fx s (by simp)
  have gz : g z = z := (algebraMap Ω F).injective ((ok z).symm.trans (fx _ (by simp)))
  have pv : ∀ (R : HPlace Ω F) {a} c, σ.σ a = a → (Val (R.push σ) a (g c) ↔ Val R a c) := fun R a c e => by rw [← gr_push ok (V := R), e]
  have po : ∀ R : HPlace Ω F, M.PlaceReducesTo₂ (R.push σ) w₀ ↔ M.PlaceReducesTo₂ R w₀ := fun R => by
    rw [hT, hT]
    exact forall₂_congr fun a m => g.surjective.exists.trans (exists_congr fun c => by rw [iso, pv R c (fx a (by simp [m]))])
  have pD : HDiv.push σ D = D := Finsupp.ext fun R => by
    obtain ⟨t, ht⟩ := hu R
    have := LtL_XTo_A.div_push σ hD R t ht
    rw [ff, hD R t ht, map_nsmul] at this
    simpa [n0] using (gr_exp ht).injective this.symm
  let P := D.prod fun R m => φ R ^ m
  have P1 : σ.σ P = P := by
    conv_rhs => unfold P; rw [← pD]
    refine (map_finsuppProd ..).trans (.symm ((Finsupp.prod_mapDomain_index_inj (HPlace.push_injective σ)).trans (Finsupp.prod_congr fun R _ => ?_)))
    rw [map_zpow₀]
    congr 1
    by_cases p : M.PlaceReducesTo₂ R w₀
    · rw [show φ R = _ from if_pos p, show φ _ = _ from if_pos ((po R).2 p), map_sub, map_mul, map_inv₀, map_one, fs, ok, val_uniq (hζ _ ((po R).2 p)).1 ((pv R _ fs).2 (hζ R p).1)]
    · rw [show φ R = 1 from if_neg p, show φ _ = 1 from if_neg (mt (po R).1 p), map_one]
  have P2 : ∀ R, M.PlaceReducesTo₂ R w₀ → R.1.valuation P ^ n = R.1.valuation f := fun R p => by
    obtain ⟨t, ht⟩ := hu R
    rw [map_finsuppProd, Finsupp.prod_eq_single R (fun R' _ e => by rw [map_zpow₀, φ1 R' R t p ht, if_neg e.symm, zpow_zero, one_zpow]) fun _ => by simp,
      map_zpow₀, φ1 R R t p ht, if_pos rfl, zpow_one, hD R t ht, ← zpow_natCast, ← zpow_mul']
    simp
  have P3 : w₀.2.1.valuation (M.red w₀.1 P) = 1 := Finset.prod_induction _ (fun a => w₀.2.1.valuation (M.red w₀.1 a) = 1) (fun _ _ => gr_mul) (by rw [gaussModel_red_one₃, map_one]) fun R _ => valuation_reduction_zpow_eq_one (φ2 R) _
  obtain ⟨e, E, d, hE⟩ := ho w.1
  have e0 : e ≠ 0 := fun p => d.1 (by rw [p, map_zero, zero_mul, red_zero])
  have mx := fun z R => gr_max (z := z) sm (Q := R) (fun R p => by
    rw [map_mul, map_mul, map_mul, map_zpow₀, map_zpow₀, valuation_const_eq_one e0, sQ R p, one_zpow, one_mul, mul_one, zpow_neg, zpow_natCast, P2 R p, mul_inv_cancel₀ ((map_ne_zero _).2 f0)])
    (gr_mul (gr_tr eV hm u₀ d) (valuation_reduction_zpow_eq_one P3 (-n)))
  rw [← hE] at mx
  have key : ∀ R ξ x, ξ ≠ 0 → g ξ = ξ → M.PlaceReducesTo₂ R w₀ → (∀ Q, M.PlaceReducesTo₂ Q w₀ → (Val Q s ξ ↔ Q = R)) → IsSizeAtPlace b σ n f R x → ∃ β ≠ 0, g β = β ∧ x = ‖b.j ξ‖ ^ o w * ‖b.j β‖ ^ n / ‖b.j e‖ := by
    rintro R ξ _ ξ0 gξ p r ⟨u, γ, γ0, fu, v, rfl⟩
    have vs := (r R p).2 rfl
    have pR : R.push σ = R := (r _ ((po R).2 p)).1 (gξ ▸ (pv R ξ fs).2 vs)
    have v1 : R.1.valuation (P * u) = 1 := (pow_eq_one_iff_of_nonneg zero_le n0).1 (by rw [map_mul, mul_pow, P2 R p, ← map_pow, ← map_mul, val_one v γ0])
    obtain ⟨β, vβ⟩ := val_ex M.ff.1 R (gr_mem v1)
    have β0 : β ≠ 0 := mt (gr_v0 vβ).2 v1.not_lt
    have u0 : u ≠ 0 := by rintro rfl; simp at v1
    have k := mx _ R p (by
      convert place_val_mul (place_val_mul (place_val_mul (val_alg e) v) (place_val_zpow vs ξ0 (-o w))) (place_val_zpow vβ β0 (-n)) using 1
      simp only [zpow_neg, zpow_natCast, mul_pow, mul_inv]
      field_simp)
    refine ⟨β, β0, val_uniq (pR ▸ (pv R β (by rw [map_mul, P1, fu])).2 vβ) vβ, ?_⟩
    have : ‖b.j e‖ ≠ 0 := by simpa using e0
    have : ‖b.j β‖ ≠ 0 := by simpa using β0
    have : ‖b.j ξ‖ ^ o w ≠ 0 := zpow_ne_zero _ (by simpa using ξ0)
    simp only [map_mul, norm_mul, zpow_neg, zpow_natCast, map_inv₀, norm_inv, map_zpow₀, norm_zpow, map_pow, norm_pow] at k
    field_simp at k ⊢
    linarith
  obtain ⟨β, β0, gβ, rfl⟩ := key Q z x z0 gz q1 (fun R p => (q2 R p).1) hx
  obtain ⟨β', β0', gβ', rfl⟩ := key Q' (z ^ 2) y (pow_ne_zero _ z0) (by rw [map_pow, gz]) q1' (fun R p => (q2' R p).1) hy
  refine ⟨β' / β, div_ne_zero β0' β0, by rw [map_div₀, gβ, gβ'], ?_⟩
  have : ‖b.j e‖ ≠ 0 := by simpa using e0
  have : ‖b.j β‖ ≠ 0 := by simpa using β0
  have : ‖b.j z‖ ^ o w ≠ 0 := zpow_ne_zero _ zp.ne'
  rw [map_div₀, norm_div, div_pow, map_pow, norm_pow, sq, mul_zpow]
  field_simp
end ProPGrothendieck.PlaceModelReduction.L
