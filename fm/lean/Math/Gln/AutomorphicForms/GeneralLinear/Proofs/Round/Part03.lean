import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Part05

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.Round
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Rq GaussianFoundations.Artin IsDedekindDomain.HeightOneSpectrum

namespace RoundPart03
variable {k : Type} [Field k] [NumberField k]

lemma sg_ne (α : 𝓞 k) (v : Pl k) : sg α v ≠ 0 := by unfold sg; split_ifs <;> simp

lemma fin (α : 𝓞 k) {ξ : k} (h : ξ ≠ 0) : Function.HasFiniteMulSupport fun v : Pl k => sg α v ^ od v ξ := by
  refine ((Support.finite (𝓞 k) ξ).union (Support.finite (𝓞 k) ξ⁻¹)).subset fun v hv => ?_
  by_contra hn
  simp only [Support, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, map_inv₀] at hn
  have h0 : 0 < v.valuation k ξ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h)
  exact hv (by simp [od, le_antisymm hn.1 ((inv_le_one₀ h0).1 hn.2)])

def mu (v : Pl k) (𝔞 : Ideal (𝓞 k)) : ℕ := (Associates.mk v.asIdeal).count (Associates.mk 𝔞).factors

lemma ideal {β : 𝓞 k} {r : ℕ} {ψ : Ideal (𝓞 k) → ℂ} (h : Ray r ψ) (hv : ∀ v : Pl k, Away r v.asIdeal → ψ v.asIdeal = sg β v)
    (𝔞 : Ideal (𝓞 k)) (ha : Away r 𝔞) : ψ 𝔞 = ∏ᶠ v : Pl k, sg β v ^ mu v 𝔞 := by
  have hf : ∀ 𝔟 : Ideal (𝓞 k), 𝔟 ≠ 0 → Function.HasFiniteMulSupport fun v : Pl k => sg β v ^ mu v 𝔟 := fun 𝔟 hb =>
    (Ideal.finite_factors hb).subset fun v hv' => by
      by_contra hn
      exact hv' (by simp [mu, not_not.1 (mt (Associates.count_ne_zero_iff_dvd hb v.irreducible).1 hn)])
  induction 𝔞 using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl (ha.ne_bot h.1)
  | h₂ x hx =>
    obtain rfl := Ideal.isUnit_iff.1 hx
    rw [h.top, eq_comm]
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    rw [mu, ← Ideal.one_eq_top, Associates.mk_one, Associates.factors_one, Associates.count_zero v.associates_irreducible, pow_zero]
  | h₃ a p ha0 hp ih =>
    obtain ⟨h1, h2⟩ := away_mul.1 ha
    let w : Pl k := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    have hw : ∏ᶠ v : Pl k, sg β v ^ mu v p = sg β w := by
      rw [finprod_eq_single _ w fun v hv' => ?_]
      · rw [show mu w p = 1 from Associates.count_self w.associates_irreducible, pow_one]
      · rw [show mu v p = 0 from Associates.count_eq_zero_of_ne v.associates_irreducible w.associates_irreducible fun e =>
          hv' (HeightOneSpectrum.ext (associated_iff_eq.1 (Associates.mk_eq_mk_iff_associated.1 e))), pow_zero]
    rw [h.2 h1 h2, ih h2, hv w h1, ← hw, ← finprod_mul_distrib (hf p hp.ne_zero) (hf a ha0)]
    refine finprod_congr fun v => ?_
    rw [← pow_add, mu, mu, mu, ← Associates.mk_mul_mk, Associates.count_mul (by simpa using hp.ne_zero) (by simpa using ha0)
      v.associates_irreducible]

lemma den {r : ℕ} (hr : r ≠ 0) (η : k) (h : ∀ v : Pl k, (r : 𝓞 k) ∈ v.asIdeal → v.valuation k η ≤ 1) :
    ∃ b c : 𝓞 k, (r : 𝓞 k) ∣ b - 1 ∧ (c : k) = b * η := by
  let D : Ideal (𝓞 k) := (1 : Submodule (𝓞 k) k).comap (LinearMap.toSpanSingleton (𝓞 k) k η)
  have hD : ∀ b, b ∈ D ↔ ∃ c : 𝓞 k, (c : k) = b * η := fun b => by simp [D, Submodule.mem_one, Algebra.smul_def]
  have : Away r D := by
    rw [away_iff_isCoprime, Ideal.isCoprime_iff_sup_eq]
    by_contra hn
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
    have hrm : (r : 𝓞 k) ∈ m := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    let w : Pl k := ⟨m, hm.isPrime, fun e => hr (by simpa [e] using hrm)⟩
    obtain ⟨c, d, e⟩ := w.exists_primeCompl_mul_eq_of_integer η (h w hrm)
    exact d.2 (hle (Ideal.mem_sup_left ((hD _).2 ⟨c, by rw [mul_comm]; exact e.symm⟩)))
  obtain ⟨b, hb, h1⟩ := away_iff.1 this
  obtain ⟨c, hc⟩ := (hD b).1 hb
  exact ⟨b, c, h1, hc⟩

end RoundPart03
open RoundPart03

theorem l_mul : L_mul := fun k _ _ α ξ η hξ hη => by
  rw [fa, fa, fa, ← finprod_mul_distrib (fin α hξ) (fin α hη)]
  refine finprod_congr fun v => ?_
  rw [← zpow_add₀ (sg_ne α v), od, od, od, map_mul,
    WithZero.log_mul ((Valuation.ne_zero_iff _).2 hξ) ((Valuation.ne_zero_iff _).2 hη), neg_add]

theorem round_lemma2 : RoundDef1 := fun k _ _ β r ψ S h hv hS => by
  have hr : r ≠ 0 := by have := h.1; omega
  have hr' : (r : k) ≠ 0 := Nat.cast_ne_zero.2 hr
  have key : ∀ a : 𝓞 k, (r : 𝓞 k) ∣ a - 1 → ψ (Ideal.span {a}) = fa β a := fun a ha => by
    have h0 : a ≠ 0 := fun e => (away_span ha).ne_zero h.1 (by simp [e])
    rw [ideal h hv _ (away_span ha), fa]
    refine finprod_congr fun v => ?_
    rw [od, show v.valuation k (a : k) = _ from v.valuation_of_algebraMap a, v.intValuation_if_neg h0, WithZero.log_exp, neg_neg,
      zpow_natCast, mu]
  refine ⟨S.sup fun v => (od v (r : k)).toNat, fun ξ hξ hp hn => ?_⟩
  obtain ⟨b, c, hb, hc⟩ := den hr ((ξ - 1) / r) fun v hv' => by
    have hvS : v ∈ S := by_contra fun e => hS v e hv'
    have h0 := (Valuation.ne_zero_iff (v.valuation k)).2 hr'
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h0), ← WithZero.exp_log h0]
    refine (hn v hvS).trans (WithZero.exp_le_exp.2 ?_)
    have := Finset.le_sup (f := fun v => (od v (r : k)).toNat) hvS
    have e : od v (r : k) = -WithZero.log (v.valuation k r) := rfl
    omega
  have hb0 : (b : k) ≠ 0 := (away_span hb).ne_zero h.1
  have ha : ((b + r * c : 𝓞 k) : k) = b * ξ := by
    change (b : k) + r * c = _
    rw [hc]; field_simp; ring
  have h1 := h.congr (b := b + (r : 𝓞 k) * c) (away_span hb) (by simp) fun φ => by
    rw [ha, ← mul_assoc, map_mul, map_mul]
    exact mul_pos (mul_self_pos.2 (by simpa using hb0)) (hp φ)
  rw [key b hb, key _ (by rw [add_sub_right_comm]; exact hb.add (dvd_mul_right _ _)), ha, l_mul k β _ _ hb0 hξ] at h1
  have h2 := l_mul k β _ _ hb0 (inv_ne_zero hb0)
  rw [mul_inv_cancel₀ hb0, show fa β (1 : k) = 1 by simp [fa, od]] at h2
  exact (mul_eq_left₀ (left_ne_zero_of_mul_eq_one h2.symm)).1 h1.symm

end GeneralLinearForms.Proofs₂.Round
