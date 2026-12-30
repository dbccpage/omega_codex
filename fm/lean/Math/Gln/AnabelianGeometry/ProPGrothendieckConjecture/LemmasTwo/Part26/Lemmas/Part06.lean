import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Filter Topology Multiplicative
theorem multiplicative_zmod_pow_self₂ {l : ℕ} (x : Multiplicative (ZMod l)) : x ^ l = 1 := toAdd.injective (by rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul])
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
structure ramifiedLayerSetting (p l : ℕ) (D I : Subgroup P) (U : OpenNormalSubgroup P) : Prop where
  hp : p.Prime
  hl : l.Prime
  ne : l ≠ p
  cD : IsClosed (D : Set P)
  ID : I ≤ D
  nI : ∀ u ∈ D, ∀ t ∈ I, u * t * u⁻¹ ∈ I
  pI : ∀ d ∈ I, Tendsto (fun k => d ^ p ^ k) atTop (𝓝 1)
  on : ∀ V : OpenNormalSubgroup P, ¬ p ∣ V.toSubgroup.index → ∀ y, ∃ d ∈ D, y * d⁻¹ ∈ V.toSubgroup
  iU : U.toSubgroup.index = p
  rU : ¬ (I : Set P) ⊆ U
namespace ramifiedLayerSetting
variable {p l : ℕ} {D I : Subgroup P} {U : OpenNormalSubgroup P} (h : ramifiedLayerSetting p l D I U)
include h
omit [IsTopologicalGroup P] in
theorem dec (x : P) : ∃ t ∈ I, t⁻¹ * x ∈ U.toSubgroup := by
  obtain ⟨T, TI, TU⟩ := Set.not_subset.1 h.rU
  have := Fact.mk h.hp
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_prime_card (G := P ⧸ U.toSubgroup) h.iU (g := (T : P ⧸ U.toSubgroup)) (g' := x) fun e => TU ((QuotientGroup.eq_one_iff T).1 e))
  exact ⟨T ^ i, I.zpow_mem TI i, QuotientGroup.eq.1 (by rw [QuotientGroup.mk_zpow]; exact hi)⟩
theorem onU (V : OpenNormalSubgroup P) (i : ¬ p ∣ V.toSubgroup.index) (y : P) : ∃ d : U.toSubgroup, d.1 ∈ D ∧ y * d.1⁻¹ ∈ V.toSubgroup := by
  obtain ⟨d, dD, hd⟩ := h.on V i y
  obtain ⟨t, tI, ht⟩ := h.dec d
  refine ⟨⟨t⁻¹ * d, ht⟩, D.mul_mem (D.inv_mem (h.ID tI)) dD, ?_⟩
  have := V.toSubgroup.mul_mem hd (proP_element_mem_of_not_dvd_index h.hp (h.pI t tI) V i)
  simpa [mul_assoc] using this
omit [IsTopologicalGroup P] in
theorem kill {f : U.toSubgroup →* Multiplicative (ZMod l)} (cf : Continuous f) {y : U.toSubgroup} (m : y.1 ∈ I) : f y = 1 := by
  have := Fact.mk h.hl
  obtain ⟨V, e, i⟩ := exists_openNormal_eq_ker_not_dvd_index h.hl h.hp h.ne isPGroup_multiplicative_zmod₆ f ((IsLocallyConstant.iff_continuous _).2 cf)
  have : y ∈ V.toSubgroup := proP_element_mem_of_not_dvd_index h.hp (tendsto_subtype_rng.2 (by simpa using h.pI _ m)) V i
  rw [e] at this
  exact this
theorem cj {f : U.toSubgroup →* Multiplicative (ZMod l)} (cf : Continuous f) {u : U.toSubgroup} (m : u.1 ∈ D) (x : P) : f (MulAut.conjNormal x u) = f u := by
  obtain ⟨t, tI, ht⟩ := h.dec x⁻¹
  let w : U.toSubgroup := ⟨t⁻¹ * x⁻¹, ht⟩
  have e1 : MulAut.conjNormal x u = w⁻¹ * MulAut.conjNormal t⁻¹ u * w := Subtype.ext (by simp [w, mul_assoc])
  have e2 : f (MulAut.conjNormal t⁻¹ u * u⁻¹) = 1 := h.kill cf (by
    have := I.mul_mem (I.inv_mem tI) (h.nI _ m _ tI)
    simpa [mul_assoc] using this)
  rw [map_mul, map_inv f u, mul_inv_eq_one] at e2
  rw [e1, map_mul, map_mul, e2, map_inv, mul_comm, mul_inv_cancel_left]
theorem ex {f : U.toSubgroup →* Multiplicative (ZMod l)} (cf : Continuous f) : ∃ f' : P →* Multiplicative (ZMod l), Continuous f' ∧ ∀ u : U.toSubgroup, u.1 ∈ D → f' u = f u := by
  have : U.toSubgroup.FiniteIndex := ⟨by rw [h.iU]; exact h.hp.ne_zero⟩
  obtain ⟨_, T, t, hT⟩ := exists_transfer_eq_prod_conjNormal₂ U.toSubgroup f
  have cT : Continuous T := continuous_of_continuousAt_one T ((U.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (1 : U.toSubgroup))).1 (Continuous.continuousAt (by
    exact Continuous.congr (f := fun u : U.toSubgroup => ∏ k, f (MulAut.conjNormal (t k) u)) (continuous_finset_prod _ fun k _ => cf.comp
      (Continuous.subtype_mk (show Continuous fun y : U.toSubgroup => t k * y * (t k)⁻¹ by fun_prop) _)) fun u => (hT u).symm)))
  obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime (k := l) (n := p) ((Nat.coprime_primes h.hp h.hl).2 h.ne.symm) h.hl.one_lt
  refine ⟨T ^ j, cT.pow j, fun u m => ?_⟩
  rw [MonoidHom.pow_apply, hT, Finset.prod_congr rfl fun k _ => h.cj cf m (t k), Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    show Nat.card (P ⧸ U.toSubgroup) = p from h.iU, ← pow_mul, pow_eq_pow_mod _ (multiplicative_zmod_pow_self₂ _), hj, pow_one]
theorem un {f f' : P →* Multiplicative (ZMod l)} (cf : Continuous f) (cf' : Continuous f') (e : ∀ u : U.toSubgroup, u.1 ∈ D → f u = f' u) : f = f' := by
  have := Fact.mk h.hl
  obtain ⟨V, k, i⟩ := exists_openNormal_eq_ker_not_dvd_index h.hl h.hp h.ne isPGroup_multiplicative_zmod₆ (f / f') ((IsLocallyConstant.iff_continuous _).2 (cf.div' cf'))
  refine MonoidHom.ext fun y => ?_
  obtain ⟨d, dD, hd⟩ := h.onU V i y
  rw [k, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, MonoidHom.div_apply, MonoidHom.div_apply, e d dD, div_self', div_eq_one] at hd
  exact hd
theorem kf {z : U.toSubgroup} (m : z.1 ∈ D) (n : ∀ V : OpenNormalSubgroup P, ¬ p ∣ V.toSubgroup.index → z.1 ∈ V.toSubgroup) {f : U.toSubgroup →* Multiplicative (ZMod l)} (cf : Continuous f) : f z = 1 := by
  have := Fact.mk h.hl
  obtain ⟨f', c, e⟩ := h.ex cf
  obtain ⟨V, k, i⟩ := exists_openNormal_eq_ker_not_dvd_index h.hl h.hp h.ne isPGroup_multiplicative_zmod₆ f' ((IsLocallyConstant.iff_continuous _).2 c)
  have := n V i
  rw [k] at this
  rw [← e z m]
  exact this
end ramifiedLayerSetting
end ProPGrothendieck.MotivicMarkedExtensions.T1
