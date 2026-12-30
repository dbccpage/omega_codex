import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.HeckeCharacterFactors

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)
open GeneralLinearForms.WeilForms (IC Unram heckeCharacterSystem s_hecke)
open GeneralLinearForms.WeilForms.Hecke (eta up exists_eta characterAt_iff unram_ae prime_eq)
open GaussianFoundations.Ideles (primeClass atFin fin pnorm)
open QuaternionForms.Local.Fields (deg_mul deg_inv deg_zpow)

namespace LocalArtinMap₄
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {R : Family}

theorem pnorm_zpow (h : PlaceOf t v) (j : ℤ) : (pnorm v : ℝ) ^ j = ((p : ℕ) : ℝ) ^ (primeDegreeK v * j) := by
  rw [_root_.zpow_mul, zpow_natCast, show pnorm v = _ from Twisted.DecompositionGroups₂.norm_eq h, Nat.cast_pow]

variable (L : Laws R) (h : PlaceOf t v) {Φ : (IC K →ₜ* Circle) →* (CompletionLanglandsSubgroup t →ₜ* Circle)} (hΦ : ∀ χ g, (Φ χ g : ℂ) = R t (system (eta χ)) g)
include L h hΦ

theorem exists_point (g : CompletionLanglandsSubgroup t) : ∃ x : (kv v)ˣ, ‖x.val‖ = ((p : ℕ) : ℝ) ^ (-WeilGroup.deg g.1.1) ∧ ∀ χ, loc v χ x = Φ χ g := by
  have pos (g : CompletionLanglandsSubgroup t) (j : ℕ) (d : WeilGroup.deg g.1.1 = primeDegreeK v * j) : ∃ x : (kv v)ˣ, ‖x.val‖ = ((p : ℕ) : ℝ) ^ (-WeilGroup.deg g.1.1) ∧ ∀ χ, loc v χ x = Φ χ g := by
    have : CompactSpace (units v) := isCompact_iff_compactSpace.1 isCompact_units
    have := disconnected (v := v)
    obtain ⟨x, hx⟩ := dual (A := units v) (MonoidHom.mk' (fun χ => (loc v χ).comp ⟨(units v).subtype, continuous_subtype_val⟩) fun _ _ => rfl)
      (MonoidHom.mk' (fun χ => Φ χ g / loc v χ (unif v ^ (j : ℤ))) fun χ ψ => by rw [map_mul, map_mul]; exact mul_div_mul_comm ..) fun χ u => div_eq_one.2 (Circle.ext (by
        rw [hΦ, (unr_iff L h).1 (fun x hx => u ⟨x, hx⟩) _ g.2 j d, zpow_natCast, map_pow, loc_unif]
        simp [FunctorialLifts₂.ps, heckeCharacterSystem, ch]))
    exact ⟨x * unif v ^ (j : ℤ), by rw [Units.val_mul, norm_mul, x.2, norm_unif, pnorm_zpow h, d, one_mul, mul_neg], fun χ => by rw [map_mul]; exact eq_div_iff_mul_eq'.1 (hx χ)⟩
  obtain ⟨k, d⟩ := ((lawsAt L t).deg v h).1 g g.2
  obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact pos g j d
  · have i : WeilGroup.deg g⁻¹.1.1 = -WeilGroup.deg g.1.1 := deg_inv
    obtain ⟨x, n, hx⟩ := pos g⁻¹ j (by rw [i, d, mul_neg, neg_neg])
    exact ⟨x⁻¹, by rw [Units.val_inv_eq_inv_val, norm_inv, n, i, neg_neg, _root_.zpow_neg], fun χ => by rw [map_inv, hx, map_inv, inv_inv]⟩

theorem exists_map : ∃ b : CompletionLanglandsSubgroup t →ₜ* (kv v)ˣ, (∀ g, ‖(b g).val‖ = ((p : ℕ) : ℝ) ^ (-WeilGroup.deg g.1.1)) ∧ (∀ g χ, loc v χ (b g) = Φ χ g) ∧ Function.Surjective b := by
  choose b n e using exists_point L h hΦ
  let B : CompletionLanglandsSubgroup t →* (kv v)ˣ := .mk' b fun g k => separate fun χ => by rw [map_mul, e, e, e, map_mul]
  let I := (WeilForms.Loc.dg t).ker
  have u (g : I) : b g ∈ units v := (n g).trans (by rw [show WeilGroup.deg g.1.1.1 = 0 from g.2]; simp)
  have : CompactSpace (units v) := isCompact_iff_compactSpace.1 isCompact_units
  have c₀ : Continuous fun g : I => (⟨b g, u g⟩ : units v) := continuous_of_isClosed_graph (by
    convert isClosed_iInter fun χ => isClosed_eq (f := fun z : I × units v => Φ χ z.1) (g := fun z => loc v χ z.2) (by fun_prop) (by fun_prop)
    refine Set.ext fun z => .trans ⟨fun a χ => ?_, fun a => Subtype.ext (separate fun χ => (e _ χ).trans (a χ))⟩ Set.mem_iInter.symm
    exact (e _ χ).symm.trans (congrArg (fun x : units v => loc v χ x) a))
  have o : IsOpen (I : Set (CompletionLanglandsSubgroup t)) := QuaternionForms.Local.Fields.isOpen_inertia.preimage (f := fun g : CompletionLanglandsSubgroup t => g.1.1) (by fun_prop)
  have c : Continuous B := continuous_of_continuousAt_one B (((continuousOn_iff_continuous_domRestrict (f := b)).2 (continuous_subtype_val.comp c₀)).continuousAt (o.mem_nhds I.one_mem))
  refine ⟨⟨B, c⟩, n, e, fun x => ?_⟩
  obtain ⟨g₁, m₁, d₁⟩ := ((lawsAt L t).deg v h).2
  lift g₁ to CompletionLanglandsSubgroup t using m₁
  have pw (j : ℤ) : WeilGroup.deg (g₁ ^ j).1.1 = primeDegreeK v * j := deg_zpow.trans (by rw [d₁, mul_comm])
  have cI : IsCompact (I : Set (CompletionLanglandsSubgroup t)) :=
    (Subgroup.isClosed_of_isOpen _ (Uniq.isOpen_embeddingStabilizer t)).isClosedEmbedding_subtypeVal.isCompact_preimage (QuaternionForms.Local.Fields.isCompact_inertia.prod isCompact_univ) |> cast
      (congrArg _ (Set.ext fun g => and_iff_left trivial))
  obtain ⟨j, hj⟩ := exists_zpow x
  let i : (kv v)ˣ →* IC K := (QuotientGroup.mk' _).comp (atFin v)
  obtain ⟨g, -, hg⟩ : i (x / B (g₁ ^ j)) ∈ I.map (i.comp B) := by
    refine WeilForms.CharacterSeparation₂.mem s_hecke (cI.image ((SteinbergRankThree.isClosedEmbedding_atFin v).continuous.comp c)).isClosed fun χ a => (unr_iff L h).2 {(Φ χ g₁ : ℂ)} (fun g hg k d => ?_) _ ?_
    · lift g to CompletionLanglandsSubgroup t using hg
      have := (e _ χ).symm.trans (a _ ⟨g / g₁ ^ (k : ℤ), (MonoidHom.div_mem_ker_iff _).2 (Multiplicative.toAdd.injective (d.trans (pw k).symm)), rfl⟩)
      rw [map_div, div_eq_one] at this
      simp [← hΦ, this, FunctorialLifts₂.ps]
    · rw [Units.val_div_eq_div_val, norm_div, div_mem_units.1 hj, pnorm_zpow h, mul_neg, ← pw, ← n]
      exact div_self (norm_ne_zero_iff.2 (Units.ne_zero _))
  exact ⟨g * g₁ ^ j, (B.map_mul ..).trans (eq_div_iff_mul_eq'.1 ((SteinbergRankThree.isClosedEmbedding_atFin v).injective hg))⟩

end LocalArtinMap₄
open LocalArtinMap₄

theorem s_artin (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_artin K := fun R p t v L h => by
  refine ⟨?_, fun χ c => have ⟨ψ, e⟩ := exists_eta c; e ▸ lr_eq L h ψ⟩
  obtain ⟨Φ, hΦ⟩ := exists_param L t
  obtain ⟨b, n, e, s⟩ := exists_map L h hΦ
  have := disconnected (v := v)
  have : PreconnectedSpace GaussianFoundations.Lie.S3 := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by simp [Quaternion.rank_eq_four]) _ _)
  have k (w : Weil t) (c) : b ⟨(w.1, c), w.2⟩ = b ⟨(w.1, 1), w.2⟩ := TotallyDisconnectedSpace.eq_of_continuous (fun c => b ⟨(w.1, c), w.2⟩) (by fun_prop) _ _
  refine ⟨b.comp ⟨.mk' (fun w => ⟨(w.1, 1), w.2⟩) fun _ _ => Subtype.ext (Prod.ext rfl (mul_one _).symm), by fun_prop⟩, fun χ w c u => ?_, fun x => ?_, fun w => n _⟩
  · obtain ⟨χ, rfl⟩ := exists_eta u
    refine (hΦ χ ⟨(w.1, c), w.2⟩).symm.trans ?_
    rw [cu_eta_eq_loc, ← e, k]; rfl
  · obtain ⟨g, rfl⟩ := s x
    exact ⟨⟨g.1.1, g.2⟩, (k ⟨g.1.1, g.2⟩ _).symm⟩

end GeneralLinearForms.Deligne
