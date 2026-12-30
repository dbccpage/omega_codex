import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.IrreducibleCovers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.RankinSelbergDefinitions

namespace Hecke
variable {K : Type} [Field K] [NumberField K]

theorem wa (ξ : IdeleClassGroup (𝓞 K) K →ₜ* Circle) {e : Pl K → ℂ} (h : ∀ᶠ v in cofinite, ∀ ϖ : (v.adicCompletion K)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) →
    e v = ξ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ)) : IsWeaklyAutomorphic (ch e) := by
  let η : (Ad K)ˣ →* ℂ := Circle.coeHom.comp (ξ.toMonoidHom.comp (QuotientGroup.mk' _))
  have a : IsChar η := ⟨continuous_subtype_val.comp (ξ.continuous.comp QuotientGroup.continuous_mk), fun z => Circle.norm_coe _, fun x => by
    exact (congrArg (Circle.coeHom.comp ξ.toMonoidHom) ((QuotientGroup.eq_one_iff (N := IdeleGroup.principalSubgroup (𝓞 K) K) _).2 ⟨x, rfl⟩)).trans (map_one _)⟩
  obtain ⟨c, s⟩ := ideleClassCharacterIsCuspForm_holds K η a
  obtain ⟨S, -, cu⟩ := exists_par_cus_of_eventually_sat (f := ⟨1, one_pos, _, c⟩) (c := ch e) (h.mono fun v h => by
    obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility K 1 v).1
    have hϖ : Valued.v ϖ.val = WithZero.exp (-1 : ℤ) := hϖ
    refine ⟨s v _ fun t j ht => ?_, fun z hz => by rw [Multiset.mem_singleton.1 hz, h ϖ hϖ]; exact Circle.norm_coe _⟩
    have := h (t * ϖ ^ (1 - j)) (by
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, ht, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      congr 1; simp; ring)
    rw [h ϖ hϖ, map_mul, map_zpow, map_mul, map_zpow, Circle.coe_inj] at this
    rw [det_jFin, h ϖ hϖ, ← Circle.coe_zpow]
    show ((ξ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v t) : Circle) : ℂ) = _
    rw [eq_mul_inv_of_mul_eq this.symm]
    congr 1; group; rfl)
  exact cu.wa

theorem central (f : Form K) : ∃ χ : IdeleClassGroup (𝓞 K) K →ₜ* Circle, ∀ v a, Sat v f.φ a → charAt v χ = a.prod := by
  obtain ⟨η, a, -, b⟩ := (adelic_analysis_character_statement K).1 f
  let χ₀ : (Ad K)ˣ →* Circle :=
    { toFun := fun z => ⟨η z, by simpa [Submonoid.unitSphere] using a.abs z⟩
      map_one' := Circle.ext (map_one η)
      map_mul' := fun x y => Circle.ext (map_mul η x y) }
  have hc : Continuous χ₀ := a.cont.subtype_mk _
  let χ : IdeleClassGroup (𝓞 K) K →ₜ* Circle :=
    ⟨QuotientGroup.lift _ χ₀ (by rintro _ ⟨x, rfl⟩; exact Circle.ext (a.triv x)), (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 hc⟩
  refine ⟨χ, fun v c s => ?_⟩
  have hv : ∀ ϖ : (v.adicCompletion K)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → (χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ) : ℂ) = c.prod := fun ϖ hϖ => by
    rw [← zpow_one c.prod, ← (b v c s).1 ϖ 1 hϖ, det_jFin]; rfl
  obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility K 1 v).1
  have ex : ∃ z : ℂ, ∀ ϖ : (v.adicCompletion K)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → (χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ) : ℂ) = z := ⟨_, hv⟩
  rw [charAt, dite_eq_left ex, ← ex.choose_spec ϖ hϖ, hv ϖ hϖ]

theorem form (mb : St_member) {γ : Sys K} (w : IsWeaklyAutomorphic γ) (r : RankOne γ) : ∃ f : Form K, ∀ᶠ v in cofinite, Sat v f.φ (γ v) := by
  obtain ⟨Y, hY⟩ := (Descent.was K).toI γ w
  obtain ⟨l, hl, -⟩ := (exact_transfers_aux_one K).2.2.1 Y γ hY
  exact (mb K γ l ((Descent.was K).tm γ w) r hl).imp fun _ => And.left
end Hecke

theorem s_hecke : St_hecke := by
  intro mb L _ _ Θ hE K _ _ γ r
  have := (numberFieldPlaces_residueCard_holds K).2.1
  refine ⟨fun ⟨Z, N, Λ, d, ρ, h⟩ => ?_, fun w => ?_⟩
  · obtain rfl : d = 1 := by
      obtain ⟨v, ⟨⟨u, hu⟩, e⟩, c⟩ := ((Λ.eventually_exists.and h).and r).exists
      rw [← uni_card (ρ u), e u hu, c]
    obtain ⟨ψ, hψ⟩ := Link.ST.Two.exists_hecke Λ hE _ (Automorphic.isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun _ => rfl⟩)
    obtain ⟨ξ, hξ⟩ := (SteinbergRankThree.Full.Cases.isCharacter_iff (χ := fun v => ψ.χ v.asIdeal)).2 ⟨ψ, .of_forall fun _ => rfl⟩
    refine (Descent.was K).congr _ _ (Hecke.wa ξ hξ) ?_
    filter_upwards [Λ.eventually_exists, h, r, hψ] with v ⟨u, hu⟩ e c k
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 c
    rw [ch, ← k u hu, hz]
    show {(ρ u).val.trace} = _
    rw [trace_eq_sum_roots_charpoly, e u hu, hz, Multiset.sum_singleton]
  · obtain ⟨f, hf⟩ := Hecke.form mb w r
    obtain ⟨χ, hχ⟩ := Hecke.central f
    refine (hE.character Θ (α := fun v => {charAt v χ}) ⟨χ, rfl⟩).congr ((hf.and r).mono fun v ⟨s, c⟩ => ?_)
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 c
    rw [hχ v _ s, hz, Multiset.prod_singleton]

end GeneralLinearForms.GoodFieldModel
