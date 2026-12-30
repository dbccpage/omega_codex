import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.LevelsAndExponents
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.UnramifiedPrincipalSeries
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.LargeConductor
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HighlyRamifiedCharacters
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.ParahoricOrders
section
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass dm_class_eq_card)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl)
open LocalHarmonicAnalysis.GeometricLemma (nx)
namespace CongruenceSubgroupTwists
section det
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ) {n : Type} [Fintype n] [DecidableEq n]
theorem det_cong {g : Matrix n n F} {e : Γ} (e1 : e ≤ 1) (h : ∀ i j, w ((g - 1) i j) ≤ e) : w (g.det - 1) ≤ e := by
  have hx : ∀ i j, w (g i j) ≤ 1 := fun i j => by
    have : g i j = (g - 1) i j + (1 : Matrix n n F) i j := by simp
    rw [this]
    refine (w.map_add _ _).trans (max_le ((h i j).trans e1) ?_)
    by_cases k : i = j <;> simp [Matrix.one_apply, k]
  let J : Ideal w.valuationSubring :=
    { carrier := {a | w (a : F) ≤ e}
      add_mem' := fun {a b} ha hb => (w.map_add _ _).trans (max_le ha hb)
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        show w ((c : F) * a) ≤ e
        rw [map_mul]; exact (mul_le_of_le_one_left' c.2).trans ha }
  have m : (Ideal.Quotient.mk J).mapMatrix (TameTaylorWilesSystems.ParahoricHeckeTheory.lft g hx) = 1 := by
    ext i j
    have : (TameTaylorWilesSystems.ParahoricHeckeTheory.lft g hx i j - (1 : Matrix n n w.valuationSubring) i j) ∈ J := by
      show w (((TameTaylorWilesSystems.ParahoricHeckeTheory.lft g hx i j - (1 : Matrix n n w.valuationSubring) i j : w.valuationSubring)) : F) ≤ e
      have := h i j
      by_cases k : i = j
      · subst k; simpa [TameTaylorWilesSystems.ParahoricHeckeTheory.lft, Matrix.one_apply] using this
      · simpa [TameTaylorWilesSystems.ParahoricHeckeTheory.lft, Matrix.one_apply, k] using this
    have q := Ideal.Quotient.eq.2 this
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [q]
    by_cases k : i = j
    · subst k; simp
    · simp [Matrix.one_apply, k]
  have d : Ideal.Quotient.mk J (TameTaylorWilesSystems.ParahoricHeckeTheory.lft g hx).det = 1 := by
    rw [RingHom.map_det, m, Matrix.det_one]
  have : (TameTaylorWilesSystems.ParahoricHeckeTheory.lft g hx).det - 1 ∈ J := Ideal.Quotient.eq.1 (d.trans (map_one _).symm)
  have t : w (((TameTaylorWilesSystems.ParahoricHeckeTheory.lft g hx).det - 1 : w.valuationSubring) : F) ≤ e := this
  simpa [TameTaylorWilesSystems.ParahoricHeckeTheory.det_integralLift] using t
end det
variable {x : Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} {l l' : ℕ} {a b : Cl x} {χ : Chr x} {ψ : AddChar x.K Circle}
theorem lvl_K' {g : GLv (Fin n) x.v} (h : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) (l + 1)) (i j) :
    Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ)) := by
  have := h.1 i j
  refine (LocalCoefficients.Loc.k _ _).1 (this.trans_eq ?_)
  rw [← LocalHarmonicAnalysis.MirabolicRankinSelberg.qn]; rfl
theorem hasFixedVector_mono (h : HasCongruenceFixedVector ρ l) (k : l ≤ l') : HasCongruenceFixedVector ρ l' := by
  obtain ⟨y, y0, e⟩ := h
  exact ⟨y, y0, fun g hg => e g fun i j => (hg i j).trans (WithZero.exp_le_exp.2 (by omega))⟩
theorem fixC_mono (h : ClassHasCongruenceFixedVector a l) (k : l ≤ l') : ClassHasCongruenceFixedVector a l' :=
  let ⟨n, ρ, g, e, f⟩ := h; ⟨n, ρ, g, e, hasFixedVector_mono f k⟩
theorem hasFixedVector_dual (h : HasCongruenceFixedVector ρ l) : HasCongruenceFixedVector (AutomorphicRepresentationsGL.Red.du ρ) l := by
  obtain ⟨y, y0, e⟩ := h
  refine ⟨y, y0, fun g hg => e (AutomorphicRepresentationsGL.Red.it g) fun i j => ?_⟩
  have m := inv_mem (BaseChangeAndInduction.S1.lvl_K hg)
  have := lvl_K' m j i
  by_cases k : i = j
  · subst k; simpa [Matrix.sub_apply, AutomorphicRepresentationsGL.Red.invTranspose_val] using this
  · simpa [Matrix.sub_apply, AutomorphicRepresentationsGL.Red.invTranspose_val, Matrix.one_apply, k, Ne.symm k] using this
theorem class_hasFixedVector_contragredient (h : ClassHasCongruenceFixedVector a l) : ClassHasCongruenceFixedVector (mirrorClass a) l :=
  let ⟨n, ρ, g, e, f⟩ := h; ⟨n, AutomorphicRepresentationsGL.Red.du ρ, AutomorphicRepresentationsGL.Red.good_dual₂ g, by rw [← e, mirrorClass_cl], hasFixedVector_dual f⟩
theorem hasFixedVector_twist (c : Continuous χ) (hχ : cond x χ ≤ l + 1) (h : HasCongruenceFixedVector ρ l) :
    HasCongruenceFixedVector (twC ρ (χ.comp Matrix.GeneralLinearGroup.det)) l := by
  obtain ⟨y, y0, e⟩ := h
  refine ⟨y, y0, fun g hg => ?_⟩
  have d : Valued.v (g.val.det - 1) ≤ WithZero.exp (-(l + 1 : ℤ)) :=
    det_cong _ ((WithZero.exp_le_exp.2 (by omega : -(l + 1 : ℤ) ≤ 0)).trans_eq WithZero.exp_zero) hg
  have lt : Valued.v (g.val.det - 1) < 1 := d.trans_lt ((WithZero.exp_lt_exp.2 (by omega : -(l + 1 : ℤ) < 0)).trans_eq WithZero.exp_zero)
  have u : Valued.v g.val.det = 1 := by
    have := Valuation.map_one_add_of_lt (v := Valued.v) lt
    simpa using this
  have t : χ (Matrix.GeneralLinearGroup.det g) = 1 :=
    (ClassFieldsTheory.H.tr_iff c).2 hχ _ u (by simpa using d)
  show ((χ.comp Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ) • ρ.π g y = y
  simp [t, e g hg]
theorem fixC_tw (c : Continuous χ) (hχ : cond x χ ≤ l + 1) (h : ClassHasCongruenceFixedVector a l) : ClassHasCongruenceFixedVector (tw χ a) l :=
  let ⟨n, ρ, g, e, f⟩ := h; ⟨n, _, AutomorphicRepresentationsGL.ZelevinskyClassification.good_charTwist g c, by rw [← e, tw_cl], hasFixedVector_twist c hχ f⟩
theorem lvl_fix (h : Lvl ρ ψ l) : HasCongruenceFixedVector ρ l :=
  let ⟨Λ, y, _, e, k⟩ := h; ⟨y, fun z => e (by simp [z]), k⟩
theorem class_hasFixedVector_character (G : GoodPsi x ψ) (c : Continuous χ) : ClassHasCongruenceFixedVector (ch χ) (cond x χ) :=
  ⟨1, LocalCoefficients.chr x χ, good_chr c, rfl, lvl_fix (ψ := ψ) (BaseChangeAndInduction.S1.lvl_one (good_chr c) G
    (by rw [LocalCoefficients.Loc.ch1_eq (good_chr c) (LocalCoefficients.Loc.sc_of AutomorphicRepresentationsGL.Lc.RIso.refl)]))⟩
end CongruenceSubgroupTwists
end CyclicBaseChange.L
end
end
section
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass dm_class_eq_card)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl)
namespace CongruenceSubgroupTwists
variable {x : Pt} {n : ℕ} {l l' : ℕ} {a b : Cl x} {χ : Chr x} {ψ : AddChar x.K Circle} {g g' : ℂ → ℂ} {f f' : ℤ}
theorem hasGammaExponent_unique (ob : GammaExponentBasicProperties) (h : HasGammaExponent x g f) (h' : HasGammaExponent x g f') : f = f' := (ob x g g f f').1 h h'
theorem hasGammaExponent_mul (ob : GammaExponentBasicProperties) (h : HasGammaExponent x g f) (h' : HasGammaExponent x g' f') : HasGammaExponent x (fun s => g s * g' s) (f + f') :=
  (ob x g g' f f').2.1 h h'
theorem hasGammaExponent_congr (ob : GammaExponentBasicProperties) (e : MeromorphicEq g g') (h : HasGammaExponent x g f) : HasGammaExponent x g' f := (ob x g g' f f).2.2.1 e h
theorem hasGammaExponent_const_mul (ob : GammaExponentBasicProperties) {c : ℂ} (c0 : c ≠ 0) (h : HasGammaExponent x g f) : HasGammaExponent x (fun s => c * g s) f :=
  (ob x g g f f).2.2.2.1 c c0 h
theorem hasGammaExponent_comp_add (ob : GammaExponentBasicProperties) (z : ℂ) (h : HasGammaExponent x g f) : HasGammaExponent x (fun s => g (s + z)) f := (ob x g g f f).2.2.2.2.1 z h
theorem hasGammaExponent_of_mono (ob : GammaExponentBasicProperties) (h : Mono x g f) : HasGammaExponent x g f := (ob x g g f f).2.2.2.2.2.1 h
theorem hasGammaExponent_one (ob : GammaExponentBasicProperties) : HasGammaExponent x (fun _ => 1) 0 := (ob x (fun _ => 1) (fun _ => 1) 0 0).2.2.2.2.2.2
theorem gammaMultiset_singleton : multisetGammaFactor {a} {b} ψ = gam a b ψ := funext fun s => by simp [multisetGammaFactor]
theorem hasGammaExponent_trivial_character (g1 : GammaFactorDependsOnSupports) (G : GoodPsi x ψ) : HasGammaExponent x (multisetGammaFactor {ch 1} {ch 1} ψ) (nPsi x ψ + 1) := by
  have c1 : Continuous (1 : Chr x) := continuous_const
  have gg := good_chr c1
  have w1 := BaseChangeAndInduction.S1.generic_of_rank_one₂ gg G.1 G.2
  obtain ⟨P, Pd, ε, L⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.exists_LE one_pos one_pos (LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_good G.1 G.2 gg w1) (LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_good G.1 G.2 gg w1)
  have e := g1 x _ _ (LocalCoefficients.chr x 1) (LocalCoefficients.chr x 1) ψ one_pos one_pos G gg gg w1 w1
  have t := (LocalCoefficients.tate11 x 1 1 _ _ ψ c1 c1 AutomorphicRepresentationsGL.Lc.RIso.refl AutomorphicRepresentationsGL.Lc.RIso.refl G).2 _ _ _ L
  have cd : cond x (1 : Chr x) = 0 := Nat.le_zero.1 (ClassFieldsTheory.H.cond_le fun u _ _ => rfl)
  have m1 : (1 * 1 : x.Kˣ →* ℂˣ) = 1 := MonoidHom.ext fun a => mul_one _
  have i1 : (1 : x.Kˣ →* ℂˣ)⁻¹ = 1 := MonoidHom.ext fun a => inv_one
  rw [m1, i1] at t
  simp only [LocalCoefficients.Loc.linv c1, LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 c1 G, LocalCoefficients.Loc.al, cd, if_true, Nat.cast_zero,
    zero_add, MonoidHom.one_apply, Units.val_one, one_mul] at t
  generalize tate x 1 ψ _ = T at t
  have q0 : (SymplecticTransfer.qv x.v : ℂ) ≠ 0 := BaseChangeAndInduction.GammaStabilityLargeConductor.q0
  have E : ∀ s, multisetGammaFactor {ch 1} {ch 1} ψ s = T * ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) ^ nPsi x ψ * (1 - (SymplecticTransfer.qv x.v : ℂ) ^ (-s)) /
      (1 - (SymplecticTransfer.qv x.v : ℂ) ^ (-(1 - s))) := fun s => by
    rw [gammaMultiset_singleton]
    show gam (cl (LocalCoefficients.chr x 1)) (cl (LocalCoefficients.chr x 1)) ψ s = _
    rw [e.2.1, e.1 _ _ _ L s, (t s).2.2, (t s).1, (t (1 - s)).2.1]
  have T0 : T ≠ 0 := fun T0 => by
    have m : IsMeromorphicNowhereLocallyZero (multisetGammaFactor {ch 1} {ch 1} ψ) := meromorphic_gamM_of_cuspidal G (BaseChangeAndInduction.GammaStabilityLargeConductor.allCuspidal_singleton BaseChangeAndInduction.GammaStabilityLargeConductor.cu1) (BaseChangeAndInduction.GammaStabilityLargeConductor.allCuspidal_singleton BaseChangeAndInduction.GammaStabilityLargeConductor.cu1)
    obtain ⟨s, hs⟩ := (isMeromorphicNowhereLocallyZero_iff.1 m 0).2.exists
    exact hs (by rw [E, T0]; simp)
  refine ⟨{0}, -T * (SymplecticTransfer.qv x.v : ℂ), mul_ne_zero (neg_ne_zero.2 T0) q0, MeromorphicEq.of_eq fun s => ?_⟩
  rw [E, rat, Multiset.map_singleton, Multiset.prod_singleton, BaseChangeAndInduction.S1.cpow_neg_mul_eq_residueCardPow_zpow]
  have X0 : (SymplecticTransfer.qv x.v : ℂ) ^ (-s) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, q0]
  have e1 : (SymplecticTransfer.qv x.v : ℂ) ^ (-(1 - s)) = ((SymplecticTransfer.qv x.v : ℂ) * (SymplecticTransfer.qv x.v : ℂ) ^ (-s))⁻¹ := by
    rw [Complex.cpow_neg, show (1 - s) = 1 + -s by ring, Complex.cpow_add _ _ q0, Complex.cpow_one]
  have e2 : (SymplecticTransfer.qv x.v : ℂ) ^ ((0 : ℂ) - s) = (SymplecticTransfer.qv x.v : ℂ) ^ (-s) := by rw [zero_sub]
  have e3 : (SymplecticTransfer.qv x.v : ℂ) ^ ((0 : ℂ) - s + 1) = (SymplecticTransfer.qv x.v : ℂ) * (SymplecticTransfer.qv x.v : ℂ) ^ (-s) := by
    rw [zero_sub, Complex.cpow_add _ _ q0, Complex.cpow_one, mul_comm]
  rw [e1, e2, e3, show LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs x.v s = (SymplecticTransfer.qv x.v : ℂ) ^ (-s) from rfl, zpow_add_one₀ X0]
  generalize (SymplecticTransfer.qv x.v : ℂ) ^ (-s) = X at X0
  generalize X ^ nPsi x ψ = Z
  generalize (SymplecticTransfer.qv x.v : ℂ) = q at q0
  by_cases h : q * X = 1
  · simp [h]
  · have a2 : 1 - q * X ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have a1 : 1 - (q * X)⁻¹ ≠ 0 := fun e => h (by
      have := sub_eq_zero.1 e
      exact (inv_eq_one.1 this.symm))
    have hq : q * X ≠ 0 := mul_ne_zero q0 X0
    have e4 : 1 - (q * X)⁻¹ = -(1 - q * X) * (q * X)⁻¹ := by field_simp; ring
    rw [e4]
    obtain ⟨D, hD⟩ : ∃ D, D = 1 - q * X := ⟨_, rfl⟩
    rw [← hD] at a2 ⊢
    field_simp
theorem cond_nu (z : ℂ) : WeilDeligneTheory.cond x (nu x z) = 0 := by
  have h := WeilDeligneTheory.E.conductor_mul_normQuasicharacter (x := x) 1 z
  have e : (1 * WeilDeligneTheory.E.om x z : x.Kˣ →* ℂˣ) = WeilDeligneTheory.E.om x z := MonoidHom.ext fun a => one_mul _
  rw [e] at h
  show WeilDeligneTheory.cond x (WeilDeligneTheory.E.om x z) = 0
  rw [h]
  exact Nat.sInf_eq_zero.2 (Or.inl fun u _ _ => rfl)
theorem localCharacter_mul_one (χ : Chr x) : χ * 1 = χ := MonoidHom.ext fun _ => mul_one _
theorem unE (h : GammaStabilityLargeConductor.IsUnramifiedCharacterClass₂ a) : ∃ z, a = ch (nu x z) := by
  obtain ⟨z, e⟩ := h.eq
  exact ⟨z, by rw [e, twist_charClass, localCharacter_mul_one]⟩
theorem gammaExponent_unramified (g1 : GammaFactorDependsOnSupports) (ob : GammaExponentBasicProperties) (G : GoodPsi x ψ) (z : ℂ) : HasGammaExponent x (multisetGammaFactor {ch (nu x z)} {ch 1} ψ) (nPsi x ψ + 1) := by
  have := multisetGamma_twist_absValuePow G z (S := {ch 1}) (T := {ch 1}) (GammaStabilityLargeConductor.allCuspidal_singleton GammaStabilityLargeConductor.cu1) (GammaStabilityLargeConductor.allCuspidal_singleton GammaStabilityLargeConductor.cu1)
  rw [Multiset.map_singleton, twist_charClass, localCharacter_mul_one] at this
  rw [this]
  exact hasGammaExponent_comp_add ob z (hasGammaExponent_trivial_character g1 G)
theorem exists_monomial_gamma_of_not_unramified (D : DivLoc) (G : GoodPsi x ψ) (ca : Cu a) (h : ¬ GammaStabilityLargeConductor.IsUnramifiedCharacterClass₂ a) : ∃ f, Mono x (multisetGammaFactor {a} {ch 1} ψ) f :=
  (D x ψ {a} {ch 1} G (GammaStabilityLargeConductor.allCuspidal_singleton ca) (GammaStabilityLargeConductor.allCuspidal_singleton GammaStabilityLargeConductor.cu1)).2.2.1 fun s => by
    rw [twistDualCount_singleton, if_neg]
    rw [GammaStabilityLargeConductor.dualClass_trivialChar₂]
    exact fun e => h ⟨s, e⟩
theorem c1 : Continuous (1 : Chr x) := continuous_const
theorem gamma_rep_eq_gamma_class (g1 : GammaFactorDependsOnSupports) (G : GoodPsi x ψ) {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (gd : ρ.Good) (gen : Generic ρ ψ) :
    rankinSelbergGammaFactor ρ (LocalCoefficients.chr x 1) ψ = gam (cl ρ) (ch 1) ψ :=
  ((g1 x _ _ ρ (LocalCoefficients.chr x 1) ψ n0 one_pos G gd (good_chr c1) gen (BaseChangeAndInduction.S1.generic_of_rank_one₂ (good_chr c1) G.1 G.2)).2.1).symm
theorem gammaExponent_lower_bound_and_level (g1 : GammaFactorDependsOnSupports) (D : DivLoc) (ob : GammaExponentBasicProperties) (hn : LevelBoundedByGammaExponent) (G : GoodPsi x ψ) (ca : Cu a) (c : Continuous χ)
    (h : HasGammaExponent x (multisetGammaFactor {tw χ a} {ch 1} ψ) f) :
    -((dm a * cψ ψ : ℕ) : ℤ) ≤ f ∧ ∀ l, cond x χ ≤ l → ClassHasCongruenceFixedVector a ((f + (dm a * cψ ψ : ℕ)).toNat + l) := by
  have cb : Cu (tw χ a) := ca.tw c
  have back : ∀ l', ClassHasCongruenceFixedVector (tw χ a) l' → ∀ l, cond x χ ≤ l → ClassHasCongruenceFixedVector a (l' + l) := fun l' h l k => by
    have := fixC_tw (χ := χ⁻¹) (l := l' + l) c.inv (by rw [ClassFieldsTheory.H.cond_inv]; omega) (fixC_mono h (by omega))
    rwa [tw_inv] at this
  by_cases u : GammaStabilityLargeConductor.IsUnramifiedCharacterClass₂ (tw χ a)
  · obtain ⟨z, e⟩ := unE u
    rw [e] at h
    have hf : f = nPsi x ψ + 1 := hasGammaExponent_unique ob h (gammaExponent_unramified g1 ob G z)
    have d : dm a = 1 := by rw [← rank_class_twist c, e, dim_charClass (nu_cont z)]
    rw [d]
    refine ⟨by simp only [cψ, one_mul]; omega, fun l k => back _ ?_ l k⟩
    rw [e]
    exact fixC_mono (class_hasFixedVector_character G (nu_cont z)) (by rw [cond_nu]; omega)
  · obtain ⟨f', m⟩ := exists_monomial_gamma_of_not_unramified D G cb u
    obtain rfl := hasGammaExponent_unique ob h (hasGammaExponent_of_mono ob m)
    obtain ⟨n, ρ, n0, gd, e⟩ := rep cb.pos
    have gen : Generic ρ ψ := (generic_class_iff_generic gd).1 (e ▸ LocalHarmonicAnalysis.LinkedSegments.Cu.gp G cb)
    have dn : dm a = n := by rw [← rank_class_twist c, ← e, dm_class_eq_card gd]; simp
    have m' : Mono x (rankinSelbergGammaFactor ρ (LocalCoefficients.chr x 1) ψ) f := by
      rw [gamma_rep_eq_gamma_class g1 G n0 gd gen, e, ← gammaMultiset_singleton]; exact m
    have := hn x ψ n ρ f G n0 gd gen m'
    rw [dn]
    exact ⟨this.1, fun l k => back _ ⟨n, ρ, gd, e, this.2⟩ l k⟩
theorem exLam (g1 : GammaFactorDependsOnSupports) (D : DivLoc) (G : GoodPsi x ψ) :
    ∃ χ : Chr x, Continuous χ ∧ cond x χ = 2 ∧ ∃ f, Mono x (multisetGammaFactor {ch χ} {ch 1} ψ) f ∧ f = 2 + nPsi x ψ := by
  obtain ⟨γ, hγ⟩ := ClassFieldsTheory.H.ex_val x (-(2 + nPsi x ψ))
  have od : WeilDeligneTheory.F.od γ = ((2 : ℕ) : ℤ) + nPsi x ψ := by
    have := hγ.symm.trans (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ γ)
    have := WithZero.exp_injective this
    push_cast; omega
  obtain ⟨α, c, cd, _⟩ := LocalLanglandsCorrespondence.cst.ex_gm G (m := 2) le_rfl od
  refine ⟨α, c, cd, ?_⟩
  have nn : ¬ GammaStabilityLargeConductor.IsUnramifiedCharacterClass₂ (ch α) := by
    rintro ⟨s, e⟩
    rw [twist_charClass] at e
    have e' : nu x s * α = 1 := charClass_injective e
    have e2 : α = (nu x s)⁻¹ := MonoidHom.ext fun u => eq_inv_of_mul_eq_one_right (DFunLike.congr_fun e' u)
    rw [e2, ClassFieldsTheory.H.cond_inv, cond_nu] at cd
    omega
  obtain ⟨f, m⟩ := exists_monomial_gamma_of_not_unramified D G (cuspidal_charClass c) nn
  refine ⟨f, m, ?_⟩
  have gd := good_chr c
  have gen := BaseChangeAndInduction.S1.generic_of_rank_one₂ gd G.1 G.2
  have m' : Mono x (rankinSelbergGammaFactor (LocalCoefficients.chr x α) (LocalCoefficients.chr x 1) ψ) f := by
    rw [gamma_rep_eq_gamma_class g1 G one_pos gd gen, ← gammaMultiset_singleton]; exact m
  have := BaseChangeAndInduction.S1.one g1 G gd m'
  rw [LocalCoefficients.Loc.ch1_eq gd (LocalCoefficients.Loc.sc_of AutomorphicRepresentationsGL.Lc.RIso.refl), cd] at this
  simpa using this
end CongruenceSubgroupTwists
theorem locC (g : GamF) (ob : GammaExponentBasicProperties) (hn : LevelBoundedByGammaExponent) : CuspidalClassCharacterExponents := fun x ψ G => by
  obtain ⟨g1, g2, D, _⟩ := g_all
  refine ⟨fun a χ f ca c h => CongruenceSubgroupTwists.gammaExponent_lower_bound_and_level g1 D ob hn G ca c h, ?_, fun a l l' h k => CongruenceSubgroupTwists.fixC_mono h k,
    fun a l _ h => CongruenceSubgroupTwists.class_hasFixedVector_contragredient h, fun a χ l _ c k h => CongruenceSubgroupTwists.fixC_tw c k h, fun χ c => CongruenceSubgroupTwists.class_hasFixedVector_character G c⟩
  obtain ⟨χ, c, cd, f₀, m, e⟩ := CongruenceSubgroupTwists.exLam g1 D G
  refine ⟨χ, c, cd, fun f h => ?_⟩
  obtain rfl := CongruenceSubgroupTwists.hasGammaExponent_unique ob h (CongruenceSubgroupTwists.hasGammaExponent_of_mono ob m)
  exact ⟨m, by simp only [cψ]; omega⟩
end CyclicBaseChange.L
end
end
section
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass dm_class_eq_card)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl)
namespace CongruenceSubgroupTwists
section
variable {x : Pt} {n : ℕ} {l l' : ℕ} {a b : Cl x} {χ : Chr x} {ψ : AddChar x.K Circle} {f f' : ℤ} {S T R : Multiset (Cl x)}
theorem exO (g : GamF) (G : GoodPsi x ψ) (hS : AllCuspidal S) (hT : AllCuspidal T) : ∃ f, HasGammaExponent x (multisetGammaFactor S T ψ) f :=
  let ⟨f, A, h, _⟩ := g x ψ S T G hS hT; ⟨f, A, h⟩
theorem gammaMultiset_zero_right : multisetGammaFactor S 0 ψ = fun _ => 1 := funext fun s => by simp [multisetGammaFactor]
theorem gammaMultiset_zero_left : multisetGammaFactor 0 T ψ = fun _ => 1 := funext fun s => by simp [multisetGammaFactor]
theorem rk_add : rk (S + T) = rk S + rk T := by simp [rk]
theorem rk_one : rk {a} = dm a := by simp [rk]
theorem rk_cons : rk (a ::ₘ S) = dm a + rk S := by simp [rk]
theorem ord_rep (ob : GammaExponentBasicProperties) (h : HasGammaExponent x (multisetGammaFactor S {b} ψ) f) (j : ℕ) :
    HasGammaExponent x (multisetGammaFactor S (Multiset.replicate j b) ψ) (j * f) := by
  induction j with
  | zero => simpa [gammaMultiset_zero_right] using hasGammaExponent_one ob
  | succ j ih =>
    rw [Multiset.replicate_succ, multisetGamma_cons_right]
    have := hasGammaExponent_mul ob h ih
    convert this using 1; push_cast; ring
theorem mv (G : GoodPsi x ψ) (c : Continuous χ) (hR : AllCuspidal R) : multisetGammaFactor R {ch χ} ψ = multisetGammaFactor (R.map (tw χ)) {ch 1} ψ := by
  rw [multisetGamma_map_twist_comm G c hR (GammaStabilityLargeConductor.allCuspidal_singleton GammaStabilityLargeConductor.cu1), Multiset.map_singleton, twist_charClass, localCharacter_mul_one]
theorem cψ_inv : cψ ψ⁻¹ = cψ ψ := by
  have : nPsi x ψ⁻¹ = nPsi x ψ := by
    unfold nPsi
    congr 1; ext n
    simp only [Set.mem_setOf_eq]
    refine forall_congr' fun y => imp_congr_right fun _ => ?_
    rw [AddChar.inv_apply']; exact inv_eq_one
  simp [cψ, this]
theorem oneF (g1 : GammaFactorDependsOnSupports) (G : GoodPsi x ψ) (c : Continuous χ) (m : Mono x (multisetGammaFactor {ch χ} {ch 1} ψ) f) :
    f = cond x χ + nPsi x ψ := by
  have gd := good_chr c
  have gen := BaseChangeAndInduction.S1.generic_of_rank_one₂ gd G.1 G.2
  have m' : Mono x (rankinSelbergGammaFactor (LocalCoefficients.chr x χ) (LocalCoefficients.chr x 1) ψ) f := by
    rw [gamma_rep_eq_gamma_class g1 G one_pos gd gen, ← gammaMultiset_singleton]; exact m
  have := BaseChangeAndInduction.S1.one g1 G gd m'
  rwa [LocalCoefficients.Loc.ch1_eq gd (LocalCoefficients.Loc.sc_of AutomorphicRepresentationsGL.Lc.RIso.refl)] at this
theorem lam (g : GamF) (lc : CuspidalClassCharacterExponents) (G : GoodPsi x ψ) : ∃ (μ : Chr x) (f : ℤ), Continuous μ ∧ cond x μ = 2 ∧
    Mono x (multisetGammaFactor {ch μ} {ch 1} ψ) f ∧ f ≤ 2 + cψ ψ := by
  obtain ⟨μ, c, cd, H⟩ := (lc x ψ G).2.1
  obtain ⟨f, h⟩ := exO g G (GammaStabilityLargeConductor.allCuspidal_singleton (cuspidal_charClass c)) (GammaStabilityLargeConductor.allCuspidal_singleton GammaStabilityLargeConductor.cu1)
  exact ⟨μ, f, c, cd, (H f h).1, (H f h).2⟩
theorem gammaExponent_twist_lower_bound (g : GamF) (lc : CuspidalClassCharacterExponents) (ob : GammaExponentBasicProperties) (G : GoodPsi x ψ) (c : Continuous χ) (R : Multiset (Cl x)) (hR : AllCuspidal R) :
    ∀ {f : ℤ}, HasGammaExponent x (multisetGammaFactor (R.map (tw χ)) {ch 1} ψ) f → -((rk R * cψ ψ : ℕ) : ℤ) ≤ f := by
  induction R using Multiset.induction_on with
  | empty =>
    intro f h
    have := hasGammaExponent_unique ob h (by simpa [gammaMultiset_zero_left] using hasGammaExponent_one ob)
    simp [this, rk]
  | cons a R ih =>
    intro f h
    have ca : Cu a := hR a (Multiset.mem_cons_self ..)
    have cR : AllCuspidal R := fun b hb => hR b (Multiset.mem_cons_of_mem hb)
    obtain ⟨f1, h1⟩ := exO g G (GammaStabilityLargeConductor.allCuspidal_singleton (ca.tw c)) (GammaStabilityLargeConductor.allCuspidal_singleton GammaStabilityLargeConductor.cu1)
    obtain ⟨f2, h2⟩ := exO g G (cR.tw c) (GammaStabilityLargeConductor.allCuspidal_singleton GammaStabilityLargeConductor.cu1)
    rw [Multiset.map_cons, multisetGamma_cons_left] at h
    obtain rfl := hasGammaExponent_unique ob h (hasGammaExponent_mul ob h1 h2)
    have p := ((lc x ψ G).1 a χ f1 ca c h1).1
    have q := ih cR h2
    rw [rk_cons, Nat.add_mul]
    push_cast at p q ⊢
    omega
theorem gammaExponent_replicate_lower_bound (g : GamF) (lc : CuspidalClassCharacterExponents) (ob : GammaExponentBasicProperties) (G : GoodPsi x ψ) (c : Continuous χ) (hR : AllCuspidal R) (j : ℕ)
    (h : HasGammaExponent x (multisetGammaFactor R (Multiset.replicate j (ch χ)) ψ) f) : -((j * (rk R * cψ ψ) : ℕ) : ℤ) ≤ f := by
  obtain ⟨f1, h1⟩ := exO g G hR (GammaStabilityLargeConductor.allCuspidal_singleton (cuspidal_charClass c))
  obtain rfl := hasGammaExponent_unique ob h (ord_rep ob h1 j)
  have p := gammaExponent_twist_lower_bound g lc ob G c R hR (by rw [← mv G c hR]; exact h1)
  push_cast at p ⊢
  nlinarith [(Nat.cast_nonneg j : (0 : ℤ) ≤ j)]
end
theorem lvl2 (la : WhittakerVectorOfBoundedLevel) (n : ℕ) : ∃ C : ℕ, ∀ (x : Pt) ψ (ρ : Rp (GLv (Fin n) x.v)) (l : ℕ), GoodPsi x ψ → ρ.Good →
    Generic ρ ψ → HasCongruenceFixedVector ρ l → Lvl ρ ψ (C * (l + cψ ψ + 1)) ∧ Lvl ρ ψ⁻¹ (C * (l + cψ ψ + 1)) := by
  obtain ⟨C, h⟩ := la n
  refine ⟨C, fun x ψ ρ l G gd gen fr => ⟨h x ψ ρ l G gd gen fr, ?_⟩⟩
  have := h x ψ⁻¹ ρ l ⟨LocalHarmonicAnalysis.MirabolicRankinSelberg.cont_inv G.1, inv_ne_one.2 G.2⟩ gd (AutomorphicRepresentationsGL.Ld.gen_inv' gen) fr
  rwa [cψ_inv] at this
theorem pad (la : WhittakerVectorOfBoundedLevel) (hn : LevelBoundedByGammaExponent) (n : ℕ) (n0 : 0 < n) : ∃ C : ℕ, ∀ (x : Pt) ψ (T : Multiset (Cl x)) (F : ℕ) (f : ℤ),
    GoodPsi x ψ → AllCuspidal T → rk T = n → Mono x (multisetGammaFactor T {ch 1} ψ) f → f ≤ F →
    ∃ ρ : Rp (GLv (Fin n) x.v), ρ.Good ∧ Generic ρ ψ ∧ supp (cl ρ) = T ∧ Lvl ρ ψ (C * (F + cψ ψ + 1)) ∧
      Lvl ρ ψ⁻¹ (C * (F + cψ ψ + 1)) := by
  obtain ⟨g1, g2, D, _⟩ := g_all
  obtain ⟨C, h⟩ := lvl2 la n
  refine ⟨C * (n + 1), fun x ψ T F f G cT rT m fF => ?_⟩
  obtain ⟨ρ, gd, gen, sp, _⟩ := GammaStabilityLargeConductor.ex_rep G cT rT n0
  have E := (g1 x _ _ ρ (LocalCoefficients.chr x 1) ψ n0 one_pos G gd (good_chr c1) gen (BaseChangeAndInduction.S1.generic_of_rank_one₂ (good_chr c1) G.1 G.2)).2.2
  have s1 : supp (cl (LocalCoefficients.chr x 1)) = {ch 1} := LocalHarmonicAnalysis.LinkedSegments.Cu.supp GammaStabilityLargeConductor.cu1
  rw [s1, sp] at E
  have m' : Mono x (rankinSelbergGammaFactor ρ (LocalCoefficients.chr x 1) ψ) f := let ⟨c, c0, e⟩ := m; ⟨c, c0, E.trans e⟩
  obtain ⟨lo, fr⟩ := hn x ψ n ρ f G n0 gd gen m'
  have fr' : HasCongruenceFixedVector ρ (F + n * cψ ψ) := hasFixedVector_mono fr (by push_cast at lo ⊢; omega)
  obtain ⟨p, q⟩ := h x ψ ρ _ G gd gen fr'
  have le : C * (F + n * cψ ψ + cψ ψ + 1) ≤ C * (n + 1) * (F + cψ ψ + 1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (n * F), Nat.zero_le n])
  exact ⟨ρ, gd, gen, sp, GammaStabilityLargeConductor.lvl_mono p le, GammaStabilityLargeConductor.lvl_mono q le⟩
end CongruenceSubgroupTwists
end CyclicBaseChange.L
end
end
section
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass dm_class_eq_card)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl)
namespace CongruenceSubgroupTwists
theorem gammaExponent_le_level_of_dim_one (g : GamF) (ob : GammaExponentBasicProperties) (la : WhittakerVectorOfBoundedLevel) : ∃ C : ℕ, ∀ (x : Pt) ψ (a : Cl x) (l : ℕ) (f : ℤ), GoodPsi x ψ → Cu a →
    dm a = 1 → ClassHasCongruenceFixedVector a l → HasGammaExponent x (multisetGammaFactor {a} {ch 1} ψ) f → f ≤ (C * (l + cψ ψ + 1) : ℕ) := by
  obtain ⟨g1, g2, D, _⟩ := g_all
  obtain ⟨C, h⟩ := la 1
  refine ⟨C + 2, fun x ψ a l f G ca da fa o => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = l + cψ ψ + 1 := ⟨_, rfl⟩
  rw [← hL, Nat.add_mul]
  have h00 : (0 : ℤ) ≤ (C : ℤ) * L := by positivity
  have nc : nPsi x ψ ≤ cψ ψ := by simp only [cψ]; omega
  obtain ⟨χ, c, rfl⟩ := exists_charClass_of_dim_eq_one da
  by_cases u : GammaStabilityLargeConductor.IsUnramifiedCharacterClass₂ (ch χ)
  · obtain ⟨z, e⟩ := unE u
    rw [e] at o
    have := hasGammaExponent_unique ob o (gammaExponent_unramified g1 ob G z)
    push_cast
    omega
  · obtain ⟨f', m⟩ := exists_monomial_gamma_of_not_unramified D G ca u
    obtain rfl := hasGammaExponent_unique ob o (hasGammaExponent_of_mono ob m)
    have e := oneF g1 G c m
    obtain ⟨n, ρ, gd, el, fr⟩ := fa
    obtain rfl : n = 1 := by
      have := dm_class_eq_card gd
      rw [el, dim_charClass c] at this
      simpa using this.symm
    have lv := h x ψ ρ l G gd (BaseChangeAndInduction.S1.generic_of_rank_one₂ gd G.1 G.2) fr
    have cc' := GammaStabilityLargeConductor.lvl_cc gd lv
    rw [el, centralChar_charClass c, ← hL] at cc'
    push_cast
    omega
theorem gammaExponent_le_level_of_dim_succ (g : GamF) (ob : GammaExponentBasicProperties) (la : WhittakerVectorOfBoundedLevel) (ll : GammaExponentBoundedByLevel) (hn : LevelBoundedByGammaExponent) (lc : CuspidalClassCharacterExponents) (m : ℕ) (m0 : 0 < m) :
    ∃ C : ℕ, ∀ (x : Pt) ψ (a : Cl x) (l : ℕ) (f : ℤ), GoodPsi x ψ → Cu a →
    dm a = m + 1 → ClassHasCongruenceFixedVector a l → HasGammaExponent x (multisetGammaFactor {a} {ch 1} ψ) f → f ≤ (C * (l + cψ ψ + 1) : ℕ) := by
  obtain ⟨g1, g2, D, _⟩ := g_all
  obtain ⟨C0, h0⟩ := lvl2 la (m + 1)
  obtain ⟨Cp, hp⟩ := pad la hn m m0
  obtain ⟨Cl, hl⟩ := ll m m0
  refine ⟨Cl * (2 * C0 + Cp * (2 * m + 1) + 1), fun x ψ a l f G ca da fa o => ?_⟩
  obtain ⟨μ, fμ, c, cd, mμ, bμ⟩ := lam g lc G
  have ca' : Cu (tw μ⁻¹ a) := ca.tw c.inv
  have fa' : ClassHasCongruenceFixedVector (tw μ⁻¹ a) (l + 1) :=
    fixC_tw c.inv (by rw [ClassFieldsTheory.H.cond_inv, cd]; omega) (fixC_mono fa (by omega))
  obtain ⟨n, ρ, gd, e, fr⟩ := fa'
  obtain rfl : n = m + 1 := by
    have := dm_class_eq_card gd
    rw [e, rank_class_twist c.inv, da] at this
    simpa using this.symm
  have gen : Generic ρ ψ := (generic_class_iff_generic gd).1 (e ▸ LocalHarmonicAnalysis.LinkedSegments.Cu.gp G ca')
  have L1 := (h0 x ψ ρ (l + 1) G gd gen fr).1
  have cT : AllCuspidal (Multiset.replicate m (ch μ)) := GammaStabilityLargeConductor.cuspidal_replicate (cuspidal_charClass c) m
  have mT := GammaStabilityLargeConductor.mono_rep mμ m
  have fF : (m : ℤ) * fμ ≤ ((m * (2 + cψ ψ) : ℕ) : ℤ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left bμ (Nat.cast_nonneg m)
  obtain ⟨ρ', gd', gen', sp, _, L2⟩ := hp x ψ _ _ _ G cT (GammaStabilityLargeConductor.rkR (dim_charClass c) m) mT fF
  have E := (g1 x _ _ ρ ρ' ψ m.succ_pos m0 G gd gd' gen gen').2.2
  rw [e, sp, LocalHarmonicAnalysis.LinkedSegments.Cu.supp ca'] at E
  have mvv : multisetGammaFactor {tw μ⁻¹ a} (Multiset.replicate m (ch μ)) ψ = multisetGammaFactor {a} (Multiset.replicate m (ch 1)) ψ := by
    have := multisetGamma_map_twist_comm G c (S := {tw μ⁻¹ a}) (T := Multiset.replicate m (ch 1)) (GammaStabilityLargeConductor.allCuspidal_singleton ca') (GammaStabilityLargeConductor.cuspidal_replicate GammaStabilityLargeConductor.cu1 m)
    rw [Multiset.map_singleton, tw_inv', Multiset.map_replicate, twist_charClass, localCharacter_mul_one] at this
    exact this.symm
  have O : HasGammaExponent x (multisetGammaFactor {tw μ⁻¹ a} (Multiset.replicate m (ch μ)) ψ) (m * f) := by
    rw [mvv]; exact ord_rep ob o m
  have b := hl x ψ ρ ρ' _ _ G gd gd' (GammaStabilityLargeConductor.lvl_mono L1 (Nat.le_add_right _ (Cp * (m * (2 + cψ ψ) + cψ ψ + 1))))
    (GammaStabilityLargeConductor.lvl_mono L2 (Nat.le_add_left _ (C0 * (l + 1 + cψ ψ + 1)))) (hasGammaExponent_congr ob E.symm O)
  obtain ⟨c', hc⟩ : ∃ c', c' = cψ ψ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = l + c' + 1 := ⟨_, rfl⟩
  rw [← hc] at b
  rw [← hc, ← hL]
  have b1 : l + 1 + c' + 1 ≤ 2 * L := by omega
  have b2 : m * (2 + c') + c' + 1 ≤ (2 * m + 1) * L := by
    have : 2 + c' ≤ 2 * L := by omega
    have : c' + 1 ≤ L := by omega
    nlinarith
  have b3 : C0 * (l + 1 + c' + 1) + Cp * (m * (2 + c') + c' + 1) + c' + 1 ≤ (2 * C0 + Cp * (2 * m + 1) + 1) * L := by
    have p := Nat.mul_le_mul_left C0 b1
    have q := Nat.mul_le_mul_left Cp b2
    have r : c' + 1 ≤ L := by omega
    calc _ ≤ C0 * (2 * L) + Cp * ((2 * m + 1) * L) + L := by omega
      _ = _ := by ring
  have b4 := Nat.mul_le_mul_left Cl b3
  rw [← Nat.mul_assoc] at b4
  have b5 : (m : ℤ) * f ≤ ((Cl * (2 * C0 + Cp * (2 * m + 1) + 1) * L : ℕ) : ℤ) := b.trans (by exact_mod_cast b4)
  by_cases p : f ≤ 0
  · exact p.trans (Nat.cast_nonneg _)
  · have : f ≤ m * f := by
      have : (1 : ℤ) ≤ m := by exact_mod_cast m0
      nlinarith
    exact this.trans b5
theorem bd1 (g : GamF) (ob : GammaExponentBasicProperties) (la : WhittakerVectorOfBoundedLevel) (ll : GammaExponentBoundedByLevel) (hn : LevelBoundedByGammaExponent) (lc : CuspidalClassCharacterExponents) (d : ℕ) :
    ∃ C : ℕ, ∀ (x : Pt) ψ (a : Cl x) (l : ℕ) (f : ℤ), GoodPsi x ψ → Cu a →
    dm a = d → ClassHasCongruenceFixedVector a l → HasGammaExponent x (multisetGammaFactor {a} {ch 1} ψ) f → f ≤ (C * (l + cψ ψ + 1) : ℕ) := by
  obtain _ | _ | m := d
  · exact ⟨0, fun x ψ a l f G ca da => absurd ca.pos (by omega)⟩
  · exact gammaExponent_le_level_of_dim_one g ob la
  · exact gammaExponent_le_level_of_dim_succ g ob la ll hn lc (m + 1) m.succ_pos
end CongruenceSubgroupTwists
end CyclicBaseChange.L
end
end
section
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass dm_class_eq_card)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl)
namespace CongruenceSubgroupTwists
section
variable {x : Pt} {a b : Cl x} {ψ : AddChar x.K Circle} {f : ℤ}
theorem mvZ (G : GoodPsi x ψ) (ca : Cu a) (z : ℂ) : multisetGammaFactor {a} {ch (nu x z)} ψ = fun s => multisetGammaFactor {a} {ch 1} ψ (s + z) := by
  rw [mv G (nu_cont z) (GammaStabilityLargeConductor.allCuspidal_singleton ca)]
  exact multisetGamma_twist_absValuePow G z (GammaStabilityLargeConductor.allCuspidal_singleton ca) (GammaStabilityLargeConductor.allCuspidal_singleton GammaStabilityLargeConductor.cu1)
theorem hasGammaExponent_gamM_ch_one_of_un (g : GamF) (ob : GammaExponentBasicProperties) (G : GoodPsi x ψ) (ca : Cu a) (u : GammaStabilityLargeConductor.IsUnramifiedCharacterClass₂ b) (o : HasGammaExponent x (multisetGammaFactor {a} {b} ψ) f) :
    HasGammaExponent x (multisetGammaFactor {a} {ch 1} ψ) f := by
  obtain ⟨z, rfl⟩ := unE u
  obtain ⟨f', h'⟩ := exO g G (GammaStabilityLargeConductor.allCuspidal_singleton ca) (GammaStabilityLargeConductor.allCuspidal_singleton GammaStabilityLargeConductor.cu1)
  rw [mvZ G ca z] at o
  obtain rfl := hasGammaExponent_unique ob o (hasGammaExponent_comp_add ob z h')
  exact h'
theorem ar1 {A i c L : ℕ} (h : 2 + c ≤ 2 * L) (h' : c + 1 ≤ L) : A * L + i * (2 + c) + c + 1 ≤ (A + 2 * i + 1) * L := by
  have := Nat.mul_le_mul_left i h
  calc _ ≤ A * L + i * (2 * L) + L := by omega
    _ = _ := by ring
theorem ar2 {A Cl K Y L U V : ℕ} (h1 : U ≤ Cl * (K * L)) (h2 : V ≤ Y * L) : U + V ≤ (A + Cl * K + Y) * L := by
  have : (A + Cl * K + Y) * L = A * L + Cl * (K * L) + Y * L := by ring
  rw [this]
  generalize Cl * (K * L) = p at *
  generalize Y * L = q at *
  generalize A * L = r at *
  omega
theorem ar3 {f f1 f2 : ℤ} {P Q R : ℕ} (b : f + f1 + f2 ≤ P) (l1 : -(Q : ℤ) ≤ f1) (l2 : -(R : ℤ) ≤ f2) :
    f ≤ ((P + (Q + R) : ℕ) : ℤ) := by push_cast; linarith
theorem ar4 {p q p' q' c L : ℕ} (a1 : p ≤ p') (a2 : q ≤ q') (t : c + 1 ≤ L) : p + q + c + 1 ≤ p' + q' + L := by omega
end
theorem bd2 (g : GamF) (ob : GammaExponentBasicProperties) (la : WhittakerVectorOfBoundedLevel) (ll : GammaExponentBoundedByLevel) (hn : LevelBoundedByGammaExponent) (lc : CuspidalClassCharacterExponents) (d e : ℕ) (d0 : 0 < d) (e0 : 0 < e) :
    ∃ C : ℕ, ∀ (x : Pt) ψ (a b : Cl x) (l : ℕ) (f : ℤ), GoodPsi x ψ → Cu a → Cu b → dm a = d → dm b = e →
    ClassHasCongruenceFixedVector a l → ClassHasCongruenceFixedVector b l → HasGammaExponent x (multisetGammaFactor {a} {b} ψ) f → f ≤ (C * (l + cψ ψ + 1) : ℕ) := by
  obtain ⟨g1, g2, D, _⟩ := g_all
  obtain ⟨Ca, ha⟩ := bd1 g ob la ll hn lc d
  obtain ⟨Cb, hb⟩ := bd1 g ob la ll hn lc e
  obtain ⟨CA, pA⟩ := pad la hn (d + e + 1) (by omega)
  obtain ⟨CB, pB⟩ := pad la hn (d + e) (by omega)
  obtain ⟨Cl, hl⟩ := ll (d + e) (by omega)
  refine ⟨Ca + Cb + Cl * (CA * (Ca + 2 * (e + 1) + 1) + CB * (Cb + 2 * d + 1) + 1) + (d * d + (e + 1) * (d + e)),
    fun x ψ a b l f G ca cb da db fa fb o => ?_⟩
  obtain ⟨c', hc⟩ : ∃ c', c' = cψ ψ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = l + c' + 1 := ⟨_, rfl⟩
  rw [← hc, ← hL]
  by_cases ub : GammaStabilityLargeConductor.IsUnramifiedCharacterClass₂ b
  · have := ha x ψ a l f G ca da fa (hasGammaExponent_gamM_ch_one_of_un g ob G ca ub o)
    rw [← hc, ← hL] at this
    exact this.trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (by omega)))
  by_cases ua : GammaStabilityLargeConductor.IsUnramifiedCharacterClass₂ a
  · rw [multisetGamma_comm G (GammaStabilityLargeConductor.allCuspidal_singleton ca) (GammaStabilityLargeConductor.allCuspidal_singleton cb)] at o
    have := hb x ψ b l f G cb db fb (hasGammaExponent_gamM_ch_one_of_un g ob G cb ua o)
    rw [← hc, ← hL] at this
    exact this.trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨μ, fμ, c, cd, mμ, bμ⟩ := lam g lc G
  obtain ⟨fa', ma⟩ := exists_monomial_gamma_of_not_unramified D G ca ua
  obtain ⟨fb', mb⟩ := exists_monomial_gamma_of_not_unramified D G cb ub
  have ba := ha x ψ a l _ G ca da fa (hasGammaExponent_of_mono ob ma)
  have bb := hb x ψ b l _ G cb db fb (hasGammaExponent_of_mono ob mb)
  rw [← hc, ← hL] at ba bb
  rw [← hc] at bμ
  have cA : AllCuspidal ({a} + Multiset.replicate (e + 1) (ch μ)) := AllCuspidal.add (GammaStabilityLargeConductor.allCuspidal_singleton ca) (GammaStabilityLargeConductor.cuspidal_replicate (cuspidal_charClass c) _)
  have cB : AllCuspidal ({b} + Multiset.replicate d (ch μ)) := AllCuspidal.add (GammaStabilityLargeConductor.allCuspidal_singleton cb) (GammaStabilityLargeConductor.cuspidal_replicate (cuspidal_charClass c) _)
  have rA : rk ({a} + Multiset.replicate (e + 1) (ch μ)) = d + e + 1 := by
    rw [rk_add, rk_one, GammaStabilityLargeConductor.rkR (dim_charClass c), da]; omega
  have rB : rk ({b} + Multiset.replicate d (ch μ)) = d + e := by
    rw [rk_add, rk_one, GammaStabilityLargeConductor.rkR (dim_charClass c), db]; omega
  have mA : Mono x (multisetGammaFactor ({a} + Multiset.replicate (e + 1) (ch μ)) {ch 1} ψ) (fa' + ((e + 1 : ℕ) : ℤ) * fμ) := by
    rw [multisetGamma_add_left]; exact GammaStabilityLargeConductor.mono_mul ma (GammaStabilityLargeConductor.mono_rep mμ _)
  have mB : Mono x (multisetGammaFactor ({b} + Multiset.replicate d (ch μ)) {ch 1} ψ) (fb' + (d : ℤ) * fμ) := by
    rw [multisetGamma_add_left]; exact GammaStabilityLargeConductor.mono_mul mb (GammaStabilityLargeConductor.mono_rep mμ _)
  have FA : fa' + ((e + 1 : ℕ) : ℤ) * fμ ≤ ((Ca * L + (e + 1) * (2 + c') : ℕ) : ℤ) := by
    have := mul_le_mul_of_nonneg_left bμ (Nat.cast_nonneg (α := ℤ) (e + 1))
    have w : ((Ca * L + (e + 1) * (2 + c') : ℕ) : ℤ) = ((Ca * L : ℕ) : ℤ) + ((e + 1 : ℕ) : ℤ) * (2 + (c' : ℤ)) := by push_cast; ring
    rw [w]; exact add_le_add ba this
  have FB : fb' + (d : ℤ) * fμ ≤ ((Cb * L + d * (2 + c') : ℕ) : ℤ) := by
    have := mul_le_mul_of_nonneg_left bμ (Nat.cast_nonneg (α := ℤ) d)
    have w : ((Cb * L + d * (2 + c') : ℕ) : ℤ) = ((Cb * L : ℕ) : ℤ) + (d : ℤ) * (2 + (c' : ℤ)) := by push_cast; ring
    rw [w]; exact add_le_add bb this
  obtain ⟨ρ, gd, gen, sp, L1, _⟩ := pA x ψ _ _ _ G cA rA mA FA
  obtain ⟨ρ', gd', gen', sp', _, L2⟩ := pB x ψ _ _ _ G cB rB mB FB
  have E := (g1 x _ _ ρ ρ' ψ (by omega) (by omega) G gd gd' gen gen').2.2
  rw [sp, sp'] at E
  obtain ⟨f1, h1⟩ := exO (ψ := ψ) g G (GammaStabilityLargeConductor.allCuspidal_singleton ca) (GammaStabilityLargeConductor.cuspidal_replicate (cuspidal_charClass c) d)
  obtain ⟨f2, h2⟩ := exO (ψ := ψ) g G cB (GammaStabilityLargeConductor.cuspidal_replicate (cuspidal_charClass c) (e + 1))
  have O : HasGammaExponent x (multisetGammaFactor ({a} + Multiset.replicate (e + 1) (ch μ)) ({b} + Multiset.replicate d (ch μ)) ψ) (f + f1 + f2) := by
    rw [multisetGamma_add_left, multisetGamma_comm G (GammaStabilityLargeConductor.cuspidal_replicate (cuspidal_charClass c) (e + 1)) cB]
    exact hasGammaExponent_mul ob (by rw [multisetGamma_add_right]; exact hasGammaExponent_mul ob o h1) h2
  rw [← hc] at L1 L2
  have b := hl x ψ ρ ρ' _ _ G gd gd' (GammaStabilityLargeConductor.lvl_mono L1 (Nat.le_add_right _ (CB * (Cb * L + d * (2 + c') + c' + 1))))
    (GammaStabilityLargeConductor.lvl_mono L2 (Nat.le_add_left _ (CA * (Ca * L + (e + 1) * (2 + c') + c' + 1)))) (hasGammaExponent_congr ob E.symm O)
  have l1 := gammaExponent_replicate_lower_bound g lc ob G c (GammaStabilityLargeConductor.allCuspidal_singleton ca) d h1
  have l2 := gammaExponent_replicate_lower_bound g lc ob G c cB (e + 1) h2
  rw [rk_one, da, ← hc] at l1
  rw [rB, ← hc] at l2
  rw [← hc] at b
  have t : 2 + c' ≤ 2 * L := by omega
  have t' : c' + 1 ≤ L := by omega
  have a1 := Nat.mul_le_mul_left CA (ar1 (A := Ca) (i := e + 1) t t')
  have a2 := Nat.mul_le_mul_left CB (ar1 (A := Cb) (i := d) t t')
  have a3 : CA * (Ca * L + (e + 1) * (2 + c') + c' + 1) + CB * (Cb * L + d * (2 + c') + c' + 1) + c' + 1 ≤
      (CA * (Ca + 2 * (e + 1) + 1) + CB * (Cb + 2 * d + 1) + 1) * L :=
    calc _ ≤ CA * ((Ca + 2 * (e + 1) + 1) * L) + CB * ((Cb + 2 * d + 1) * L) + L := ar4 a1 a2 t'
      _ = _ := by ring
  have a4 := Nat.mul_le_mul_left Cl a3
  have a5 : d * (d * c') + (e + 1) * ((d + e) * c') ≤ (d * d + (e + 1) * (d + e)) * L :=
    calc _ = (d * d + (e + 1) * (d + e)) * c' := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  exact (ar3 b l1 l2).trans (Nat.cast_le.2 (ar2 (A := Ca + Cb) a4 a5))
theorem pair (g : GamF) (ob : GammaExponentBasicProperties) (la : WhittakerVectorOfBoundedLevel) (ll : GammaExponentBoundedByLevel) (hn : LevelBoundedByGammaExponent) (lc : CuspidalClassCharacterExponents) (N : ℕ) :
    ∃ C : ℕ, ∀ (x : Pt) ψ (a b : Cl x) (l : ℕ) (f : ℤ), GoodPsi x ψ → Cu a → Cu b → dm a ≤ N → dm b ≤ N →
    ClassHasCongruenceFixedVector a l → ClassHasCongruenceFixedVector b l → HasGammaExponent x (multisetGammaFactor {a} {b} ψ) f → f ≤ (C * (l + cψ ψ + 1) : ℕ) := by
  have h : ∀ d e, ∃ C : ℕ, ∀ (x : Pt) ψ (a b : Cl x) (l : ℕ) (f : ℤ), GoodPsi x ψ → Cu a → Cu b → dm a = d → dm b = e →
      ClassHasCongruenceFixedVector a l → ClassHasCongruenceFixedVector b l → HasGammaExponent x (multisetGammaFactor {a} {b} ψ) f → f ≤ (C * (l + cψ ψ + 1) : ℕ) := fun d e => by
    by_cases d0 : 0 < d
    · by_cases e0 : 0 < e
      · exact bd2 g ob la ll hn lc d e d0 e0
      · exact ⟨0, fun x ψ a b l f G ca cb da db => absurd cb.pos (by omega)⟩
    · exact ⟨0, fun x ψ a b l f G ca cb da db => absurd ca.pos (by omega)⟩
  choose C hC using h
  refine ⟨∑ d ∈ Finset.range (N + 1), ∑ e ∈ Finset.range (N + 1), C d e, fun x ψ a b l f G ca cb da db fa fb o => ?_⟩
  refine (hC _ _ x ψ a b l f G ca cb rfl rfl fa fb o).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_))
  exact (Finset.single_le_sum (f := fun e => C (dm a) e) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun d => ∑ e ∈ Finset.range (N + 1), C d e) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega)))
section
variable {x : Pt} {a b : Cl x} {ψ : AddChar x.K Circle} {f : ℤ} {S T : Multiset (Cl x)}
theorem row (g : GamF) (ob : GammaExponentBasicProperties) (G : GoodPsi x ψ) (ca : Cu a) {Dn : ℕ} (T : Multiset (Cl x)) (cT : AllCuspidal T)
    (h : ∀ b ∈ T, ∀ f, HasGammaExponent x (multisetGammaFactor {a} {b} ψ) f → f ≤ Dn) : ∀ {f}, HasGammaExponent x (multisetGammaFactor {a} T ψ) f → f ≤ (T.card * Dn : ℕ) := by
  induction T using Multiset.induction_on with
  | empty =>
    intro f o
    have := hasGammaExponent_unique ob o (by simpa [gammaMultiset_zero_right] using hasGammaExponent_one ob)
    simp [this]
  | cons b T ih =>
    intro f o
    have cb : Cu b := cT b (Multiset.mem_cons_self ..)
    have cT' : AllCuspidal T := fun c hc => cT c (Multiset.mem_cons_of_mem hc)
    obtain ⟨f1, h1⟩ := exO (ψ := ψ) g G (GammaStabilityLargeConductor.allCuspidal_singleton ca) (GammaStabilityLargeConductor.allCuspidal_singleton cb)
    obtain ⟨f2, h2⟩ := exO (ψ := ψ) g G (GammaStabilityLargeConductor.allCuspidal_singleton ca) cT'
    rw [multisetGamma_cons_right] at o
    obtain rfl := hasGammaExponent_unique ob o (hasGammaExponent_mul ob h1 h2)
    have p := h b (Multiset.mem_cons_self ..) _ h1
    have q := ih cT' (fun c hc => h c (Multiset.mem_cons_of_mem hc)) h2
    rw [Multiset.card_cons, Nat.add_mul, one_mul]
    push_cast at q ⊢
    linarith
theorem gammaExponent_le_card_mul (g : GamF) (ob : GammaExponentBasicProperties) (G : GoodPsi x ψ) {Dn : ℕ} (S : Multiset (Cl x)) (cS : AllCuspidal S) (cT : AllCuspidal T)
    (h : ∀ a ∈ S, ∀ b ∈ T, ∀ f, HasGammaExponent x (multisetGammaFactor {a} {b} ψ) f → f ≤ Dn) :
    ∀ {f}, HasGammaExponent x (multisetGammaFactor S T ψ) f → f ≤ (S.card * (T.card * Dn) : ℕ) := by
  induction S using Multiset.induction_on with
  | empty =>
    intro f o
    have := hasGammaExponent_unique ob o (by simpa [gammaMultiset_zero_left] using hasGammaExponent_one ob)
    simp [this]
  | cons a S ih =>
    intro f o
    have ca : Cu a := cS a (Multiset.mem_cons_self ..)
    have cS' : AllCuspidal S := fun c hc => cS c (Multiset.mem_cons_of_mem hc)
    obtain ⟨f1, h1⟩ := exO (ψ := ψ) g G (GammaStabilityLargeConductor.allCuspidal_singleton ca) cT
    obtain ⟨f2, h2⟩ := exO (ψ := ψ) g G cS' cT
    rw [multisetGamma_cons_left] at o
    obtain rfl := hasGammaExponent_unique ob o (hasGammaExponent_mul ob h1 h2)
    have p := row g ob G ca T cT (h a (Multiset.mem_cons_self ..)) h1
    have q := ih cS' (fun c hc => h c (Multiset.mem_cons_of_mem hc)) h2
    rw [Multiset.card_cons, Nat.add_mul, one_mul]
    push_cast at p q ⊢
    linarith
theorem card_le (c : AllCuspidal S) : S.card ≤ rk S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have := (c a (Multiset.mem_cons_self ..)).pos
    have := ih fun b hb => c b (Multiset.mem_cons_of_mem hb)
    rw [rk_cons, Multiset.card_cons]; omega
theorem dim_le_rank_of_mem (h : a ∈ S) : dm a ≤ rk S := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem h
  rw [rk_cons]; omega
end
end CongruenceSubgroupTwists
theorem locP (g : GamF) (ob : GammaExponentBasicProperties) (la : WhittakerVectorOfBoundedLevel) (ll : GammaExponentBoundedByLevel) (hn : LevelBoundedByGammaExponent) (lc : CuspidalClassCharacterExponents) : CuspidalPairExponentBound := fun N => by
  obtain ⟨D, hD⟩ := CongruenceSubgroupTwists.pair g ob la ll hn lc N
  refine ⟨N * (N * D), fun x ψ S T l f G cS cT rS rT zS zT o => ?_⟩
  have b := CongruenceSubgroupTwists.gammaExponent_le_card_mul (Dn := D * (l + cψ ψ + 1)) g ob G S cS cT (fun a ha b hb f' h =>
    hD x ψ a b l f' G (cS a ha) (cT b hb) ((CongruenceSubgroupTwists.dim_le_rank_of_mem ha).trans rS) ((CongruenceSubgroupTwists.dim_le_rank_of_mem hb).trans rT) (zS a ha) (zT b hb) h) o
  refine b.trans (Nat.cast_le.2 ?_)
  have p := (CongruenceSubgroupTwists.card_le cS).trans rS
  have q := (CongruenceSubgroupTwists.card_le cT).trans rT
  calc _ ≤ N * (N * (D * (l + cψ ψ + 1))) := Nat.mul_le_mul p (Nat.mul_le_mul_right _ q)
    _ = _ := by ring
end CyclicBaseChange.L
end
end
section
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass dm_class_eq_card)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl)
namespace CongruenceSubgroupTwists
theorem size_bound_of_gammaExponent_le {x : Pt} {ψ : AddChar x.K Circle} (g : GamF) (lc : CuspidalClassCharacterExponents) (ob : GammaExponentBasicProperties) (G : GoodPsi x ψ) {μ : Chr x}
    (c : Continuous μ) (cd : cond x μ = 2) {U : Multiset (Cl x)} (cU : AllCuspidal U) {N Q : ℕ} (rU : rk U ≤ N) {F : ℤ}
    (o : HasGammaExponent x (multisetGammaFactor (U.map (tw μ)) {ch 1} ψ) F) (b : F ≤ Q) : AllHaveCongruenceFixedVector U (Q + 2 * (N * cψ ψ) + 2) := fun a ha => by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ha
  have ca := cU a ha
  have cR : AllCuspidal R := fun b hb => cU b (Multiset.mem_cons_of_mem hb)
  obtain ⟨f1, h1⟩ := exO (ψ := ψ) g G (GammaStabilityLargeConductor.allCuspidal_singleton (ca.tw c)) (GammaStabilityLargeConductor.allCuspidal_singleton GammaStabilityLargeConductor.cu1)
  obtain ⟨f2, h2⟩ := exO (ψ := ψ) g G (cR.tw c) (GammaStabilityLargeConductor.allCuspidal_singleton GammaStabilityLargeConductor.cu1)
  rw [Multiset.map_cons, multisetGamma_cons_left] at o
  obtain rfl := hasGammaExponent_unique ob o (hasGammaExponent_mul ob h1 h2)
  have q := gammaExponent_twist_lower_bound g lc ob G c R cR h2
  obtain ⟨p, r⟩ := (lc x ψ G).1 a μ f1 ca c h1
  refine fixC_mono (r 2 cd.le) ?_
  rw [rk_cons] at rU
  have d1 : dm a * cψ ψ ≤ N * cψ ψ := Nat.mul_le_mul_right _ (by omega)
  have d2 : rk R * cψ ψ ≤ N * cψ ψ := Nat.mul_le_mul_right _ (by omega)
  generalize dm a * cψ ψ = A at *
  generalize rk R * cψ ψ = B at *
  generalize N * cψ ψ = E at *
  omega
theorem pos_le {M Q : ℕ} {F : ℤ} (m0 : 0 < M) (h : (M : ℤ) * F ≤ Q) : F ≤ Q := by
  by_cases p : F ≤ 0
  · exact p.trans (Nat.cast_nonneg _)
  · have : (1 : ℤ) ≤ M := by exact_mod_cast m0
    have : F ≤ M * F := by nlinarith
    exact this.trans h
end CongruenceSubgroupTwists
theorem locS (g : GamF) (ob : GammaExponentBasicProperties) (la : WhittakerVectorOfBoundedLevel) (ll : GammaExponentBoundedByLevel) (hn : LevelBoundedByGammaExponent) (lc : CuspidalClassCharacterExponents) : GenericFixedVectorLevelBound := fun n n0 => by
  obtain ⟨g1, g2, D, _⟩ := g_all
  obtain _ | _ | m := n
  · omega
  · refine ⟨1, fun x ψ ρ l G gd gen fr a ha => ?_⟩
    have d1 : dm (cl ρ) = 1 := by rw [dm_class_eq_card gd]; simp
    rw [LocalHarmonicAnalysis.LinkedSegments.Cu.supp (cuspidal_of_rank_eq_one d1), Multiset.mem_singleton] at ha
    subst ha
    exact ⟨_, ρ, gd, rfl, CongruenceSubgroupTwists.hasFixedVector_mono fr (by omega)⟩
  obtain ⟨M, hM⟩ : ∃ M, M = m + 1 := ⟨_, rfl⟩
  have M0 : 0 < M := by omega
  rw [show m + 1 + 1 = M + 1 by omega]
  obtain ⟨C0, h0⟩ := CongruenceSubgroupTwists.lvl2 la (M + 1)
  obtain ⟨Cp, hp⟩ := CongruenceSubgroupTwists.pad la hn M M0
  obtain ⟨Cl, hl⟩ := ll M M0
  refine ⟨Cl * (C0 + Cp * (2 * M + 1) + 1) + 2 * (M + 1) + 2, fun x ψ ρ l G gd gen fr a ha => ?_⟩
  obtain ⟨μ, fμ, c, cd, mμ, bμ⟩ := CongruenceSubgroupTwists.lam g lc G
  have L1 := (h0 x ψ ρ l G gd gen fr).1
  have cT : AllCuspidal (Multiset.replicate M (ch μ)) := GammaStabilityLargeConductor.cuspidal_replicate (cuspidal_charClass c) M
  have mT := GammaStabilityLargeConductor.mono_rep mμ M
  have fF : (M : ℤ) * fμ ≤ ((M * (2 + cψ ψ) : ℕ) : ℤ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left bμ (Nat.cast_nonneg M)
  obtain ⟨ρ', gd', gen', sp, _, L2⟩ := hp x ψ _ _ _ G cT (GammaStabilityLargeConductor.rkR (dim_charClass c) M) mT fF
  have E := (g1 x _ _ ρ ρ' ψ M.succ_pos M0 G gd gd' gen gen').2.2
  rw [sp] at E
  have dp : 0 < dm (cl ρ) := by rw [dm_class_eq_card gd]; simp
  have cU : AllCuspidal (supp (cl ρ)) := allCuspidal_support dp
  have rU : rk (supp (cl ρ)) ≤ M + 1 := by rw [rk_supp dp, dm_class_eq_card gd]; simp
  obtain ⟨F, o⟩ := CongruenceSubgroupTwists.exO (ψ := ψ) g G (cU.tw c) (GammaStabilityLargeConductor.allCuspidal_singleton GammaStabilityLargeConductor.cu1)
  have O := CongruenceSubgroupTwists.ord_rep ob (show HasGammaExponent x (multisetGammaFactor (supp (cl ρ)) {ch μ} ψ) F by rw [CongruenceSubgroupTwists.mv G c cU]; exact o) M
  have b := hl x ψ ρ ρ' _ _ G gd gd' (GammaStabilityLargeConductor.lvl_mono L1 (Nat.le_add_right _ (Cp * (M * (2 + cψ ψ) + cψ ψ + 1))))
    (GammaStabilityLargeConductor.lvl_mono L2 (Nat.le_add_left _ (C0 * (l + cψ ψ + 1)))) (CongruenceSubgroupTwists.hasGammaExponent_congr ob E.symm O)
  have sz := CongruenceSubgroupTwists.size_bound_of_gammaExponent_le g lc ob G c cd cU rU o (CongruenceSubgroupTwists.pos_le M0 b) a ha
  refine CongruenceSubgroupTwists.fixC_mono sz ?_
  obtain ⟨c', hc⟩ : ∃ c', c' = cψ ψ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = l + c' + 1 := ⟨_, rfl⟩
  rw [← hc, ← hL]
  have t : c' + 1 ≤ L := by omega
  have b2 : M * (2 + c') + c' + 1 ≤ (2 * M + 1) * L := by
    have : 2 + c' ≤ 2 * L := by omega
    nlinarith
  have b3 : C0 * L + Cp * (M * (2 + c') + c' + 1) + c' + 1 ≤ (C0 + Cp * (2 * M + 1) + 1) * L :=
    calc _ ≤ C0 * L + Cp * ((2 * M + 1) * L) + L := CongruenceSubgroupTwists.ar4 le_rfl (Nat.mul_le_mul_left Cp b2) t
      _ = _ := by ring
  have b4 := Nat.mul_le_mul_left Cl b3
  have b5 : 2 * ((M + 1) * c') + 2 ≤ (2 * (M + 1) + 2) * L := by nlinarith
  calc _ ≤ Cl * ((C0 + Cp * (2 * M + 1) + 1) * L) + (2 * (M + 1) + 2) * L := by
        rw [Nat.add_assoc]; exact Nat.add_le_add b4 b5
    _ = _ := by ring
theorem locX (g : GamF) (ob : GammaExponentBasicProperties) (la : WhittakerVectorOfBoundedLevel) (ll : GammaExponentBoundedByLevel) (hn : LevelBoundedByGammaExponent) (lc : CuspidalClassCharacterExponents) : CuspidalTripleLevelBound := fun N => by
  obtain ⟨Cp, hP⟩ := locP g ob la ll hn lc N
  refine ⟨2 * Cp + 2 * N + 2, fun x ψ S T U l c G cS cT cU rS rT rU zS zT c0 H a ha => ?_⟩
  obtain ⟨μ, fμ, k, cd, mμ, bμ⟩ := CongruenceSubgroupTwists.lam g lc G
  obtain ⟨F, o⟩ := CongruenceSubgroupTwists.exO (ψ := ψ) g G (cS.tw k) cT
  have o' : HasGammaExponent x (multisetGammaFactor (U.map (tw μ)) {ch 1} ψ) F := CongruenceSubgroupTwists.hasGammaExponent_congr ob (H μ k).symm (CongruenceSubgroupTwists.hasGammaExponent_const_mul ob c0 o)
  have zS' : AllHaveCongruenceFixedVector (S.map (tw μ)) (l + 1) := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact CongruenceSubgroupTwists.fixC_tw k (by omega) (CongruenceSubgroupTwists.fixC_mono (zS b hb) (by omega))
  have zT' : AllHaveCongruenceFixedVector T (l + 1) := fun a ha => CongruenceSubgroupTwists.fixC_mono (zT a ha) (by omega)
  have b := hP x ψ _ T (l + 1) F G (cS.tw k) cT (by rw [rk_tw k]; exact rS) rT zS' zT' o
  refine CongruenceSubgroupTwists.fixC_mono (CongruenceSubgroupTwists.size_bound_of_gammaExponent_le g lc ob G k cd cU rU o' b a ha) ?_
  obtain ⟨c', hc⟩ : ∃ c', c' = cψ ψ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = l + c' + 1 := ⟨_, rfl⟩
  rw [← hc, ← hL, show l + 1 + c' + 1 = L + 1 by omega]
  have t : 1 ≤ L := by omega
  have t' : c' ≤ L := by omega
  have p : Cp * (L + 1) ≤ 2 * Cp * L := by nlinarith
  have q : 2 * (N * c') ≤ 2 * N * L := by nlinarith
  calc _ ≤ 2 * Cp * L + 2 * N * L + 2 * L := by omega
    _ = _ := by ring
end CyclicBaseChange.L
end
end
