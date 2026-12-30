import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.PadicNorms
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.SelfDualLattice
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.LinearCoordinates
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Products
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.ProductSections
import Gln.AbelianVarieties.ThetaFunctions.PrincipalTorus.Defs

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M L : Fld} [NumberField K] [NumberField M] [NumberField L] {A : AbVar K} {e : Qb →+* ℂ}
  {ε : ℚ → Qb} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair (Fin g)}

theorem PrincipalTorusUnderPower.law (z : PrincipalTorusUnderPower X π W φ l) :
    ∃ c θ, ComplexPlaceModel e W c ε θ ∧ ∀ γ : Gal K, IsIdentityModEight ε π φ γ → ∀ N : ℕ, N ≠ 0 → ∃ U, TorusPolarisation.Acts ε θ γ.1 N U ∧
      ∀ a, N • a ∈ ThetaAlgebraization.IntegralVectors₂ _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.bg
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ : ∃ (d : ℂ) (G : RationalVectorPair n → Qb), ∀ a, ThetaSeriesValue W (re a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.avg s X.md
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := exists_ratThetaTranslate_ne_zero ⟨s, X.md.ex, y2⟩ 0
  have b1 := CharacterLemmas.nsmul_pq_mem_integralVectors2 two_ne_zero β
  generalize pq β = b at b1 hβ
  have g0 : G b ≠ 0 := fun z => hβ (by simp [ratThetaTranslate, z])
  obtain ⟨c, θ, md, θ1⟩ : ∃ c θ, ComplexPlaceModel e W c ε θ ∧ θ b = 1 := ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.md.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ g0]⟩, div_self g0⟩
  have c0 := left_ne_zero_of_mul (exists_ratThetaTranslate_ne_zero md 0).choose_spec
  have t' : ThetaRelations₂ 2 ε θ := ThetaRelations₂.of_map e.injective (RingHom.id _) c0 (by
    convert thetaRelations_theta_re s two_ne_zero using 2
    exacts [md.ex _, (md.th _).symm])
  obtain ⟨R, r₁, r₂⟩ := hol_prod_and_tr_invariant iso s X.md.sg
  refine ⟨c, θ, md, fun γ ⟨f, k, k0, hk⟩ N N0 => ?_⟩
  have : Countable Qb := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (by simp))
  obtain ⟨σ, hσ⟩ := AnalyticThetaSeries.K.exists_aut e (e.comp (γ.1 : Qb →+* Qb))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.wk f
  have l0 := iso.ne
  obtain ⟨J, hJ⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [hJ]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ ThetaAlgebraization.IntegralVectors₂ _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ ThetaAlgebraization.IntegralVectors₂ _, U' a ∈ ThetaAlgebraization.IntegralVectors₂ _ := fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have es := theta_char_sum_eq_prod t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ ThetaAlgebraization.IntegralVectors₂ _ → ∀ a', J • a' ∈ ThetaAlgebraization.IntegralVectors₂ _ → γ.1 (ε (sy a a')) = ε (sy (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), es, es, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := exists_continuousLinearMap_extending_rat U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have rl : ∀ x, ∃ a ∈ ThetaAlgebraization.IntegralVectors₂ n, re a = lat x := fun x =>
    (WAll.re_rat (ThetaTorsionValues.rat_lat x)).imp fun a k => ⟨WAll.re_lat.2 ⟨x, k⟩, k⟩
  have dJ : 16 * l ∣ J := hJ ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := AlgebraizationLemmas.core (σ := σ) (m := 16 * l) s s ⟨8 * l, by ring⟩ (r₂ _ X.md.sg.hol).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := exists_ratThetaTranslate_ne_zero X.md 0
      obtain ⟨a, ha⟩ := z.onto fun _ => pq β
      refine Function.ne_iff.2 ⟨re a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.md.th]
      intro o
      refine k ?_
      rw [ratThetaTranslate, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := rl x
      rw [← q, ← re_nsmul₂]
      refine (r₂ _ X.md.sg.hol).2 _ fun i => ?_
      obtain ⟨y, p⟩ := WAll.re_lat.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by ring, mul_smul, re_nsmul₂, mul_smul, p]
      exact translate_two_smul_lattice_theta X.md.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := rl x
      rw [← q, ← re_nsmul₂]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((ThetaAlgebraization.IntegralVectors₂ _).comap (nsmulAddMonoidHom J)).map ratVectorInclusion.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := rl x
      obtain ⟨a, rfl⟩ := exists_eq_nsmul_ratVector two_ne_zero a
      obtain ⟨y, p⟩ := WAll.re_lat.1 (fx a (CharacterLemmas.up (by decide) m))
      refine ⟨y, ?_⟩
      rw [ThetaTorsionValues.lat_add, ThetaTorsionValues.lat_smul, ← p, ← q, Int.cast_ofNat, ← Nat.cast_ofNat (R := ℝ), ← re_nsmul₂,
        ← re_add_ratVector, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := rl x
      obtain ⟨a', m', q'⟩ := rl x'
      obtain ⟨a, rfl⟩ := exists_eq_nsmul_ratVector m0 a
      rw [← q, ← q', ← re_nsmul₂] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (WAll.re_inj ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ := WAll.re_lat.1 (mem_lattice_of_sy_integral (a := a) fun w n => by
        obtain ⟨j, hj⟩ := CharacterLemmas.exists_int_sy_of_mem_La m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (CharacterLemmas.up dJ m) w (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), WLaw.e_two t', map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := exists_int_of_ex_two_mul_eq_one (r := (sy a w : ℚ)) (by
          rw [← map_one e, ← u, md.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, re_nsmul₂, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, ThetaSeriesValue X.Ω (R i (re a))) = _ * ∏ i, F (R i (V' (re a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.md.th, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (ex (sym (re a) (re a'))) = ex (sym (V' (re a)) (V' (re a')))
      rw [hV, hV, sym_re_re, sym_re_re, Complex.ofReal_ratCast, Complex.ofReal_ratCast, ← md.ex, ← md.ex,
        hσ, sg a m a' m'])
    (fun x => (rl x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨pq β, CharacterLemmas.up dJ (CharacterLemmas.nsmul_pq_mem_integralVectors2 m0 β), re_pq_eq_pt₂ β⟩
  have key : ∀ a, J • a ∈ ThetaAlgebraization.IntegralVectors₂ _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) := fun a m => by
    have : σ (ThetaSeriesValue W (re a)) = d' * ThetaSeriesValue W (V' (re a)) := hd _ ⟨a, m, rfl⟩
    rwa [hV, md.th, md.th, map_mul, hσ, ← mul_assoc] at this
  have k0 := key b (CharacterLemmas.up (Dvd.dvd.trans ⟨8 * l, by ring⟩ dJ) b1)
  obtain ⟨w, w1, w2, w3⟩ := exists_lattice_shift_exp_eq_one t' two_ne_zero fx b1
  rw [w2, t'.per b w w1, w3, θ1, one_mul, map_one, map_one, mul_one, mul_one] at k0
  have up : ∀ {a : RationalVectorPair n}, N • a ∈ ThetaAlgebraization.IntegralVectors₂ _ → J • a ∈ ThetaAlgebraization.IntegralVectors₂ _ := CharacterLemmas.up (hJ ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), k0]

end ThetaUniformization.UniformizationLemmas

end
