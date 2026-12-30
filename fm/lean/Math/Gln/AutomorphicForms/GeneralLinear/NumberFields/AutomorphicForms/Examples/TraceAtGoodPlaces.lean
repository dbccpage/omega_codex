import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.ModularitySteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.DiscriminantForm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.GoodReduction

open NumberField Filter Complex RamanujanSelberg CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.Main.Top GeneralLinearForms.SatakeSystemBackground

theorem natSqrt_ne_zero_of_ne_zero {p : ℕ} (h : p ≠ 0) : rt p ≠ 0 := by simpa [rt] using h
theorem natSqrt_sq_eq (p : ℕ) : rt p ^ 2 = p := by rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; simp
theorem prime_placeNorm (v : Pl ℚ) : (nm v).Prime := by
  obtain ⟨p, hp, e⟩ := s_ClassicalHecke_St_q3a.2.1 v
  rwa [show nm v = p by rw [q] at e; exact_mod_cast e]

theorem roots_one (b : ℕ → ℂ) (p : ℕ) : ClassicalNewforms.roots (1 : DirichletCharacter ℂ 1) b p = two (b p) 1 := by
  rw [ClassicalNewforms.roots, chi_one]
  refine Multiset.filter_eq_self.2 fun z hz z0 => ?_
  have := prod_two (b p) 1
  rw [Multiset.prod_eq_zero (show 0 ∈ two (b p) 1 from z0 ▸ hz)] at this
  exact zero_ne_one this

theorem quarter (h6 : ClassicalAdelicEigenformStep) (h17 : St_even) : Quarter := by
  obtain ⟨E, _, _, _, r, ir, ⟨τ⟩⟩ := h17
  obtain ⟨κ, N, χ, f, b, e, η, n, ⟨-, ⟨-, h⟩ | ⟨rfl, -⟩⟩, -⟩ := ClassicalNewforms.converse E r ir
  · simpa using h (ofRealHom.comp τ) 1 fun y => by simp
  · refine ⟨N, χ, b, _, (h6.maass N n.pos χ 0 f b ⟨by simpa [ClassicalNewforms.IsForm] using n.form, n.ne, fun p hp d z => ?_⟩).2⟩
    have := congrFun (n.eigen p hp d) z
    have z0 := natSqrt_ne_zero_of_ne_zero hp.ne_zero
    have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    simp only [ClassicalNewforms.hecke, ClassicalNewforms.ArchimedeanType.k, zero_sub, zpow_neg, zpow_one, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, div_eq_div_iff z0 (inv_ne_zero z0)]
    have := natSqrt_sq_eq p
    simp only [rt] at this z0
    field_simp
    rw [this, mul_comm]

theorem trace_int (W : WeierstrassCurve ℤ) (v : Pl ℚ) (h : ¬nm v ∣ W.Δ.natAbs) :
    GaussianFoundations.EllipticCurves.trace (W.map (Int.castRingHom ℚ)) v = weierstrassFrobeniusTrace (W.map (Int.castRingHom (ZMod (nm v)))) := by
  have hp := prime_placeNorm v
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have := Fintype.ofFinite (𝓞 ℚ ⧸ v.asIdeal)
  have n : Fintype.card (𝓞 ℚ ⧸ v.asIdeal) = nm v := by rw [nm, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have m : GaussianFoundations.EllipticCurves.IsModel (W.map (Int.castRingHom ℚ)) v (W.map (Int.castRingHom (𝓞 ℚ))) := by
    refine ⟨fun d => h ((s_ClassicalHecke_St_q3a.2.2 v _ hp rfl _).1 ?_), 1, ?_⟩
    · rw [WeierstrassCurve.map_Δ, eq_intCast] at d
      rw [← Int.cast_natCast, Int.natCast_natAbs]
      rcases abs_choice W.Δ with e | e <;> rw [e]
      · exact d
      · rw [Int.cast_neg]; exact neg_mem d
    · rw [one_smul, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]; exact congrArg _ (RingHom.ext_int ..)
  have := GaussianFoundations.SlidingFunctions.Elliptic.count_equiv (W.map (Int.castRingHom (ZMod (nm v)))) (ZMod.ringEquivOfPrime _ hp n)
  rw [WeierstrassCurve.map_map] at this
  rw [(GaussianFoundations.SlidingFunctions.Elliptic.of_model m).2, WeierstrassCurve.map_map, RingHom.ext_int (.comp _ _) (.comp (ZMod.ringEquivOfPrime _ hp n).toRingHom (Int.castRingHom _)), this, weierstrassFrobeniusTrace, Nat.card_zmod]
  rfl

theorem modularity (h16 : St_ell) (h20 : St_back) (R : MainTheorems₃.Result) (V : MainTheorems₃.Varieties) : Modularity := fun W hW => by
  have : (W.map (Int.castRingHom ℚ)).IsElliptic := ⟨by simpa using hW⟩
  obtain ⟨φ, c, s, i⟩ := (h16 R V ℚ (W.map (Int.castRingHom ℚ))).2.2.2 ⟨Rat.castHom ℝ⟩
  have g : ∀ᶠ v : Pl ℚ in cofinite, ¬nm v ∣ W.Δ.natAbs := by
    refine (Ideal.finite_factors (I := Ideal.span {(W.Δ.natAbs : 𝓞 ℚ)}) (by simpa using hW)).subset fun v h => ?_
    exact Ideal.dvd_span_singleton.2 ((s_ClassicalHecke_St_q3a.2.2 v _ (prime_placeNorm v) rfl _).2 (by simpa using h))
  obtain ⟨N, f, c, ξ, n, e, b⟩ := h20 R φ (fun p => weierstrassFrobeniusTrace (W.map (Int.castRingHom (ZMod p))) / rt p) 1
    ⟨c, by filter_upwards [s, g] with v s g; rwa [ofCurve, trace_int W v g] at s⟩ odd_one (by simpa using i)
  refine ⟨N, n.pos, f, (e 1).trans (by simp [n.coeff.1]), ?_⟩
  filter_upwards [b, eventually_gt_atTop N] with p b lt hp
  have z0 := natSqrt_ne_zero_of_ne_zero hp.ne_zero
  refine ⟨(e p).trans (by rw [b hp, pow_one, mul_div_cancel₀ _ z0]), fun z => ?_⟩
  have := congrFun (n.all p hp) z
  have u : (1 : DirichletCharacter ℂ N) p = 1 := MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt n.pos lt))
  simp only [ClassicalNewforms.hecke, ClassicalNewforms.ArchimedeanType.k, u, Nat.cast_one, add_sub_cancel_right, zpow_one, one_mul, Pi.smul_apply, smul_eq_mul] at this
  refine ((div_eq_iff z0).1 this).trans ?_
  refine Eq.trans ?_ (congrArg (· * f z) (e p).symm)
  simp only [pow_one]; ring

theorem powers (h9 : St_tau) (R : MainTheorems₃.Result) : ∀ m ≥ 1, ∃ f : RamanujanSelberg.Form ℚ, f.n = m + 1 ∧ ∀ᶠ v in cofinite, Sat v f.φ (ClassicalNewforms.sym m (delta v)) := fun m hm => by
  have := s_Ra_adelesLocallyCompact ℚ
  obtain ⟨⟨f, -, h⟩, -⟩ := h9
  have ei (x : ℂ) (p : ℕ) (hp : p.Prime) : ClassicalNewforms.hecke (.hol 11) (1 : DirichletCharacter ℂ 1) (x • ⇑f) p = normalisedTau p • x • ⇑f := funext fun z => by
    have := h.3 p hp (fun d => hp.ne_one (Nat.dvd_one.1 d)) z
    simp only [ClassicalNewforms.hecke, ClassicalNewforms.ArchimedeanType.k, Pi.smul_apply, smul_eq_mul, normalisedTau, ← Finset.mul_sum]
    rw [show ((11 : ℕ) : ℤ) + 1 - 1 = 12 - 1 by norm_num, div_mul_eq_mul_div, mul_left_comm (tau p), ← this]
    congr 1; ring
  have nw : ClassicalNewforms.IsNew (.hol 11) (1 : DirichletCharacter ℂ 1) f normalisedTau :=
    ⟨⟨one_pos, ⟨⟨f, rfl⟩, fun γ hγ z => (h.1 γ hγ z).trans (by norm_cast)⟩, fun z => h.2 (DFunLike.coe_injective z), fun p hp _ => by simpa using ei 1 p hp⟩,
      by rintro g ⟨M, d, -, -, lt, dv, -⟩; obtain rfl : M = 0 := by omega
         simp at dv⟩
  obtain ⟨x, b, e, η, n⟩ := ClassicalNewforms.atkinLehner.normal nw
  have eb (p : ℕ) (hp : p.Prime) : b p = normalisedTau p := smul_left_injective ℂ n.ne ((n.all p hp).symm.trans (ei x p hp))
  obtain ⟨⟨r, F, y⟩, ⟨⟨u, s⟩, -⟩, rfl, -⟩ := ((ClassicalNewforms.adelic R _ _ _ _ _ _ _ n).2 squarefree_one rfl m hm).2
  have s : ∀ᶠ v in cofinite, Sat v (F 0).φ (ClassicalNewforms.sym m (delta v)) := by
    filter_upwards [s] with v ⟨a, s, e⟩
    have u : y 0 = 0 := u 0
    simp only [ClassicalNewforms.sys, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, u, neg_zero, Real.rpow_zero, ofReal_one, mul_one, Multiset.map_id'] at e
    rw [roots_one, eb _ (prime_placeNorm v)] at e
    exact (show ClassicalNewforms.sym m (delta v) = a 0 from e) ▸ s 0
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  obtain ⟨v, hv⟩ := s.exists
  refine ⟨F 0, ?_, s⟩
  rw [← hv.1, ClassicalNewforms.sym, Multiset.card_map, Finset.card_val, Finset.card_univ, Sym.card_sym_eq_multichoose, Multiset.card_coe, delta, card_two, Nat.multichoose_two]

theorem modularityExamplesConclusion_of_steps (h6 : ClassicalAdelicEigenformStep) (h9 : St_tau) (h16 : St_ell) (h17 : St_even) (h20 : St_back) : ModularityExamplesConclusion :=
  ⟨quarter h6 h17, fun R => ⟨modularity h16 h20 R, powers h9 R⟩⟩

end GeneralLinearForms.Examples₂
