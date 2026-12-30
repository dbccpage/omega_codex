import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.CharacterLemmas
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Defs
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.IsometryDefs
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.SymplecticExtension
import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.ProjectiveMap

namespace ConjugateThetaModels

open Five TorusPolarisation ThetaAlgebraization AnalyticThetaSeries.K Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] {M : Fld}
  [NumberField M] {E : ℚ → Qb} {θ : RationalVectorPair n → Qb} {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ ThetaAlgebraization.IntegralVectors₂ n)}
  {θ' : RationalVectorPair n' → Qb} {Φ' : Gal M →* AddMonoid.End (RationalVectorPair n' ⧸ ThetaAlgebraization.IntegralVectors₂ n')} {e : Qb →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem re_nsmul₂ (k : ℕ) (a : RationalVectorPair n) : re (k • a) = (k : ℝ) • re a := by ext <;> simp [re]

omit [DecidableEq n'] [Fintype n'] in
theorem exists_continuousLinearMap_extending_rat (φ : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n') : ∃ T : V n →L[ℝ] V n', ∀ a, T (re a) = re (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => re (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' re re_add_ratVector).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' re re_add_ratVector).toRatLinearMap.comp φ) fun i => by
      have : re (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [re, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (re (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem translate_two_smul_lattice_theta (h : InSiegelHalfSpace₂ Ω) (l : (n → ℤ) × (n → ℤ)) : tr 1 ((2 : ℝ) • lat l) (ThetaSeriesValue Ω) = ThetaSeriesValue Ω := by
  have := h.tr_lat ((2 : ℤ) • l)
  rw [ThetaTorsionValues.lat_smul, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem tr_two_lattice_tr_theta (h : InSiegelHalfSpace₂ Ω) {u l : RationalVectorPair n} (hu : 2 • u ∈ ThetaAlgebraization.IntegralVectors₂ n) (hl : l ∈ ThetaAlgebraization.IntegralVectors₂ n) :
    tr 1 (re (2 • l)) (tr 1 (re u) (ThetaSeriesValue Ω)) = tr 1 (re u) (ThetaSeriesValue Ω) := by
  obtain ⟨z, hz⟩ := CharacterLemmas.exists_int_sy_of_mem_La hu hl
  obtain ⟨x, hx⟩ := WAll.re_lat.1 hl
  have := tr_tr 1 (re u) (re (2 • l)) (ThetaSeriesValue Ω)
  rw [re_nsmul₂ 2 l, hx, Nat.cast_ofNat, translate_two_smul_lattice_theta h] at this
  rw [tr_tr, re_nsmul₂ 2 l, hx, Nat.cast_ofNat, this, add_comm, ThetaTorsionValues.sym_swap (re u)]
  congr 1
  refine ThetaTorsionValues.ex_congr z ?_
  rw [← hx, ThetaTorsionValues.sym_smul_left, ThetaTorsionValues.sym_swap, ← Rat.cast_intCast (α := ℂ), ← hz, ← Complex.ofReal_ratCast,
    ← sym_re_re, re_nsmul₂, ThetaTorsionValues.sym_smul_left]
  push_cast
  ring

theorem tr_lattice_prod_tr_theta (h : Iso Ω Ω' φ N) (hΩ : InSiegelHalfSpace₂ Ω) (hΩ' : InSiegelHalfSpace₂ Ω') : ∃ T : ι → V n → V n',
    (∀ i a, T i (re a) = re (φ i a)) ∧ ∀ u : ι → RationalVectorPair n', (∀ i, 2 • u i ∈ ThetaAlgebraization.IntegralVectors₂ n') →
      Hol Ω 1 (fun a => ∏ i, tr 1 (re (u i)) (ThetaSeriesValue Ω') (T i a)) ∧ ∀ l, tr 1 (((2 * N : ℕ) : ℝ) • lat l)
        (fun a => ∏ i, tr 1 (re (u i)) (ThetaSeriesValue Ω') (T i a)) = fun a => ∏ i, tr 1 (re (u i)) (ThetaSeriesValue Ω') (T i a) := by
  choose T hT using fun i => exists_continuousLinearMap_extending_rat (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => denseRange_re.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, sym_re_re]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨Hol.prod hΩ (l := fun _ => 1) (fun _ => hΩ')
    (fun _ => hΩ'.hol.tr hΩ' _) (fun i => (T i).toLinearMap) A (fun i x => denseRange_re.induction_on
      (p := fun x => per Ω' (T i x) = A i *ᵥ per Ω x) x
      (isClosed_eq (by unfold per cx; fun_prop) (by unfold per cx; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := WAll.re_rat (ThetaTorsionValues.rat_lat l)
  have w1 := WAll.re_lat.2 ⟨l, hw⟩
  rw [tr, ← s, ← hw, ← re_nsmul₂, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (tr_two_lattice_tr_theta hΩ' (hu i) (h.den i w w1)) _

noncomputable def ratThetaTranslate (E : ℚ → Qb) (θ : RationalVectorPair n → Qb) (b a : RationalVectorPair n) : Qb := E (sy b a) * θ (a + b)

omit [DecidableEq n] in
theorem tr_theta_re_eq_ratThetaTranslate (k : ComplexPlaceModel e Ω c E θ) (b a : RationalVectorPair n) :
    tr 1 (re b) (ThetaSeriesValue Ω) (re a) = c * e (ratThetaTranslate E θ b a) := by
  rw [tr, ← re_add_ratVector, k.th, ratThetaTranslate, map_mul, k.ex, sym_re_re, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

omit [Fintype n] [DecidableEq n] in
theorem re_pq_eq_pt₂ {m : ℕ} (b : ThetaIndex n m) : re (pq b) = pt b := by ext <;> simp [re, pq, pt]

theorem vec_two_eq_ratThetaTranslate (k : ComplexPlaceModel e Ω c E θ) (a : RationalVectorPair n) (b : ThetaIndex n 2) :
    AnalyticThetaSeries.K.vec 2 Ω (re ((2 : ℚ)⁻¹ • a)) b = c * e (ratThetaTranslate E θ (pq b) a) := by
  rw [AnalyticThetaSeries.K.vec, ← re_nsmul₂, ← re_pq_eq_pt₂, tr_theta_re_eq_ratThetaTranslate k, two_nsmul, ← add_smul]
  norm_num

theorem exists_ratThetaTranslate_ne_zero (k : ComplexPlaceModel e Ω c E θ) (a : RationalVectorPair n) : ∃ b : ThetaIndex n 2, c * e (ratThetaTranslate E θ (pq b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.vec_ne even_two two_ne_zero _)).imp fun b h => vec_two_eq_ratThetaTranslate k a b ▸ h

theorem Iso.avg (h : Iso Ω Ω' φ N) (hΩ : InSiegelHalfSpace₂ Ω) (k' : ComplexPlaceModel e Ω' c' E θ') :
    ∃ (y : RationalVectorPair n) (u : RationalVectorPair n') (d : ℂ), (2 * N) • y ∈ ThetaAlgebraization.IntegralVectors₂ n ∧ 2 • u ∈ ThetaAlgebraization.IntegralVectors₂ n' ∧
      ∀ a, ThetaSeriesValue Ω (re a) = d * e (∑ b : ThetaIndex n (2 * N),
        let x := (2 * N) • pq b
        E (x.1 ⬝ᵥ x.2 + sy x a + sy y (a + x)) *
          ∏ i, E (sy u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := tr_lattice_prod_tr_theta h hΩ k'.sg
  obtain ⟨β, hβ⟩ := exists_ratThetaTranslate_ne_zero k' 0
  obtain ⟨s1, s2⟩ := t2 (fun _ => pq β) fun i => CharacterLemmas.nsmul_pq_mem_integralVectors2 two_ne_zero _
  have v : ∀ a, ∏ i, tr 1 (re (pq β)) (ThetaSeriesValue Ω') (T i (re a)) =
      c' ^ Fintype.card ι * e (∏ i, ratThetaTranslate E θ' (pq β) (φ i a)) := fun a => by
    simp only [t1, tr_theta_re_eq_ratThetaTranslate k', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_prod]
  generalize hF : (fun a => ∏ i, tr 1 (re (pq β)) (ThetaSeriesValue Ω') (T i a)) = F at s1 s2
  replace v : ∀ a, F (re a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using ThetaTorsionValues.P_eq hΩ (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (ThetaTorsionValues.sum_P (m := 2 * N) (F := F)) (re 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-pq b, pq β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (CharacterLemmas.nsmul_pq_mem_integralVectors2 N2 b), CharacterLemmas.nsmul_pq_mem_integralVectors2 two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (re (a - pq b))
  rw [Pi.smul_apply, tr, ← re_pq_eq_pt₂, ← re_add_ratVector, sub_add_cancel, sym_re_re, smul_eq_mul, ThetaTorsionValues.P,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (ThetaTorsionValues.ex_ne _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : lat (ThetaTorsionValues.up x) = re ((2 * N) • pq x) := by
    rw [re_nsmul₂, re_pq_eq_pt₂, ThetaTorsionValues.pt_eq, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((ThetaTorsionValues.up x).1 ⬝ᵥ (ThetaTorsionValues.up x).2 : ℤ) : ℂ) =
      (((2 * N) • pq x).1 ⬝ᵥ ((2 * N) • pq x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • pq x = (fun i => (x.1 i : ℚ), fun i => (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [ThetaTorsionValues.up, dotProduct]
  simp only [Pi.smul_apply, ThetaTorsionValues.S, tr, smul_eq_mul, e₁, e₂, ← re_pq_eq_pt₂, ← re_add_ratVector, sym_re_re, v]
  generalize (2 * N) • pq x = w, pq b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← ThetaTorsionValues.ex_add, ← ThetaTorsionValues.ex_add, mul_left_comm (c' ^ _), ← mul_assoc (ex _) (ex _), ← ThetaTorsionValues.ex_add]
  congr 2
  simp only [sy, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, add_dotProduct, neg_dotProduct, dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end ConjugateThetaModels
