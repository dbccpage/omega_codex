import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.SplitPlaceEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.PrincipalSeriesQuadraticStep
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Contragredient
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SupercuspidalGlobalisation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Filter WeilDeligneTheory.F WeilDeligneTheory.A DefiniteUnitaryGroup
open CharactersWithLocalConditions (Zb)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open AutomorphyLiftingStatement (conjPlace AdConj cPl_cPl)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitaryTraceComparison.CMClassFieldTheory
namespace HilbertGaloisRepresentation.InertPlaceNorms
section gen
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  (C : AdConj L)
theorem fix_iff (hd : Module.finrank F L = 2) {v : AdelicSymplecticBasics.Pl F} {w : AdelicSymplecticBasics.Pl L} (hw : conjPlace L w = w)
    (ov : PlaceLiesOverAlong₂ (algebraMap F L) v w) {f : Fv F v →+* Fv L w} (hf : Ex (algebraMap F L) f) (b : Fv L w) :
    cw C hw b = b ↔ b ∈ f.range := by
  constructor
  · intro h
    have e : C.c (singleTerm₂ w b) = singleTerm₂ w b := by
      refine FiniteAdeleRing.ext _ fun u => ?_
      by_cases hu : u = w
      · subst hu
        rw [c_apply C hw, singleAdele_apply_self, h]
      · have : conjPlace L u ≠ w := fun e => hu (by rw [← hw, ← e, cPl_cPl])
        rw [c_apply C (cPl_cPl u), singleAdele_apply_of_ne this, map_zero, singleAdele_apply_of_ne hu]
    obtain ⟨a, ha⟩ := (QuaternionJacquetLanglands.IdelicHilbertNinety.c_fix (F := F) C hd _).1 e
    refine ⟨a v, ?_⟩
    have := Ph_apply_place hf ov a
    rw [ha, singleAdele_apply_self] at this
    exact this.symm
  · rintro ⟨a, rfl⟩
    have e2 : Ex (starRingEnd L) (cw C hw) := ⟨continuous_localConj _ _, cw_algebraMap_eq_algebraMap_star _ _⟩
    have e3 := e2.comp hf
    rw [show (starRingEnd L).comp (algebraMap F L) = algebraMap F L from RingHom.ext QuaternionJacquetLanglands.AdelicConjugation₂.star_alg] at e3
    exact RingHom.congr_fun (e3.uniq hf) a
theorem exists_local_conj_ne_self {w : AdelicSymplecticBasics.Pl L} (hw : conjPlace L w = w) : ∃ b, cw C hw b ≠ b := by
  obtain ⟨s, s0, hs⟩ := QuaternionJacquetLanglands.IdelicHilbertNinety.ex_s (L := L)
  refine ⟨algebraMap L _ s, fun e => ?_⟩
  rw [cw_algebraMap_eq_algebraMap_star, hs, map_neg] at e
  have h2 : (2 : Fv L w) * algebraMap L _ s = 0 := by linear_combination -e
  have i : Function.Injective (algebraMap L (Fv L w)) := (algebraMap L (Fv L w)).injective
  rcases mul_eq_zero.1 h2 with h | h
  · exact two_ne_zero h
  · exact s0 (i (by rw [h, map_zero]))
end gen
section pt
variable (d : HilbertGaloisRepresentation.A.CMQuaternionData) {P : Ideal Zb} (hP : P.IsMaximal)
abbrev y : WeilDeligneTheory.Pt := PolarisedDeformation.pt d.F P hP
theorem plc_lies_over_y : PlaceLiesOverAlong₂ (algebraMap d.F d.K) (y d hP).v (d.placeUnder₈ P hP) := by
  show Ideal.comap _ (Ideal.comap _ P) = Ideal.comap _ P
  rw [Ideal.comap_comap]
  rfl
theorem v_eq {v : AdelicSymplecticBasics.Pl d.F} (h : PlaceLiesOverAlong₂ (algebraMap d.F d.K) v (d.placeUnder₈ P hP)) : v = (y d hP).v :=
  (placeUnder_eq_of_liesOver₂ h).symm.trans (placeUnder_eq_of_liesOver₂ (plc_lies_over_y d hP))
theorem le_y : (y d hP).IsLocalExtension (d.x P hP) := ⟨d.le, rfl⟩
variable {d hP}
def τ (hw : conjPlace d.K (d.placeUnder₈ P hP) = d.placeUnder₈ P hP) : (d.x P hP).K ≃+* (d.x P hP).K :=
  RingEquiv.ofRingHom (cw d.C hw) (cw d.C hw) (RingHom.ext fun a => localConj_localConj₂ d.C hw hw a)
    (RingHom.ext fun a => localConj_localConj₂ d.C hw hw a)
theorem τ_apply (hw : conjPlace d.K (d.placeUnder₈ P hP) = d.placeUnder₈ P hP) (a) : τ hw a = cw d.C hw a := rfl
theorem cyc (hw : conjPlace d.K (d.placeUnder₈ P hP) = d.placeUnder₈ P hP) {f : (y d hP).K →+* (d.x P hP).K}
    (hf : Ex (algebraMap d.F d.K) f) : AutomorphicRepresentationsGL.ShintaniLocalBaseChange.Cyc (y d hP) (d.x P hP) f (τ hw) :=
  ⟨le_y d hP, ⟨hf.1, fun a b e => by
    have : algebraMap d.F d.K a = b := Subtype.ext e
    rw [← this]; exact hf.2 a⟩, fix_iff (F := d.F) d.C d.two hw (plc_lies_over_y d hP) hf⟩
theorem order_τ (hw : conjPlace d.K (d.placeUnder₈ P hP) = d.placeUnder₈ P hP) : orderOf (τ hw) = 2 := by
  refine orderOf_eq_prime (RingEquiv.ext fun a => localConj_localConj₂ d.C hw hw a) fun e => ?_
  obtain ⟨b, hb⟩ := exists_local_conj_ne_self d.C hw
  exact hb (by rw [← τ_apply, e]; rfl)
theorem map_local_norm_eq_mul_conj (hw : conjPlace d.K (d.placeUnder₈ P hP) = d.placeUnder₈ P hP) {f : (y d hP).K →+* (d.x P hP).K}
    (hf : Ex (algebraMap d.F d.K) f) (z : (d.x P hP).Kˣ) :
    f (LocalCoefficients.BaseChangeRankOne.nmP (y d hP) (d.x P hP) d.le z) = (z : (d.x P hP).K) * τ hw z := by
  have := (LocalCoefficients.BaseChangeRankOne.nmP_invariant_and_eq_prod_of_cyclic (cyc hw hf) z).2
  rw [order_τ] at this
  simpa [Finset.prod_range_succ] using this
theorem idele_mul_conj_eq_baseChange_norm (hw : conjPlace d.K (d.placeUnder₈ P hP) = d.placeUnder₈ P hP) (z : (d.x P hP).Kˣ) :
    (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (d.placeUnder₈ P hP) z).2 * d.C.u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (d.placeUnder₈ P hP) z).2 =
      QuaternionJacquetLanglands.bcI d.F d.K (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (y d hP).v (LocalCoefficients.BaseChangeRankOne.nmP (y d hP) (d.x P hP) d.le z)).2 := by
  obtain ⟨f, hf⟩ := (plc_lies_over_y d hP).ex
  rw [QuaternionJacquetLanglands.UnitaryRestriction.adConj_unit_jI hw z]
  refine Units.ext (FiniteAdeleRing.ext _ fun u => ?_)
  by_cases hu : u = d.placeUnder₈ P hP
  · subst hu
    rw [QuaternionJacquetLanglands.UnitaryRestriction.ideleBaseChange_localIdele_apply_of_over hf (plc_lies_over_y d hP)]
    refine Eq.trans ?_ (map_local_norm_eq_mul_conj hw hf z).symm
    exact congrArg₂ (fun a b : Fv d.K (d.placeUnder₈ P hP) => a * b) (QuaternionJacquetLanglands.UnitaryRestriction.localIdele_apply_self (d.placeUnder₈ P hP) z) (QuaternionJacquetLanglands.UnitaryRestriction.localIdele_apply_self (d.placeUnder₈ P hP) (QuaternionJacquetLanglands.UnitaryRestriction.cwU d.C hw z))
  · have n : und (algebraMap d.F d.K) u ≠ (y d hP).v := fun e => by
      have o : PlaceLiesOverAlong₂ (algebraMap d.F d.K) (y d hP).v u := e ▸ liesOver_placeBelow₂ _ u
      rcases QuaternionJacquetLanglands.UnitaryRestriction.place_over_eq_or_eq_conj d.two (plc_lies_over_y d hP) o with h | h
      · exact hu h
      · exact hu (h.trans hw)
    rw [QuaternionJacquetLanglands.UnitaryRestriction.ideleBaseChange_localIdele_apply_of_not_over n]
    exact (congrArg₂ (fun a b : Fv d.K u => a * b) (QuaternionJacquetLanglands.UnitaryRestriction.localIdele_apply_of_ne (w := d.placeUnder₈ P hP) hu z) (QuaternionJacquetLanglands.UnitaryRestriction.localIdele_apply_of_ne hu (QuaternionJacquetLanglands.UnitaryRestriction.cwU d.C hw z))).trans (one_mul 1)
end pt
end HilbertGaloisRepresentation.InertPlaceNorms
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Filter
open CharactersWithLocalConditions (Zb)
open WeilDeligneTheory (Pt ptV)
open AutomorphicRepresentationsGL (twC IsIsomorphicRep Cusp)
open BaseChangeAndInduction (Chr nu tw ch)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm)
namespace HilbertGaloisRepresentation.InertPlaceNorms
theorem decomp {x : Pt} {μ : Chr x} (c : Continuous μ) : ∃ (μ₀ : Chr x) (t : ℂ), Continuous μ₀ ∧
    (∃ n, 0 < n ∧ ∀ a, μ₀ a ^ n = 1) ∧ μ = μ₀ * nu x t := by
  obtain ⟨n, n0, z, hz⟩ := AutomorphicTensorProduct.unr_pow_ex c
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  have e : (μ * (nu x (z / n))⁻¹) ^ n = 1 := AutomorphicTensorProduct.mul_inv_pow_eq_one_of_pow_eq (a := μ) (b := nu x (z / n)) (n := n) (by
    rw [AutomorphicTensorProduct.nu_npow, mul_div_cancel₀ _ hn]; exact hz)
  refine ⟨μ * (nu x (z / n))⁻¹, z / n, AutomorphicTensorProduct.cont_mul c (by rw [AutomorphicTensorProduct.nu_inv]; exact BaseChangeAndInduction.nu_cont _), ⟨n, n0, fun a => ?_⟩,
    MonoidHom.ext fun a => by simp⟩
  have := congrArg (fun f : Chr x => f a) e
  simpa using this
theorem twist_iso_twist_of_iso {H : Type} [Group H] {ρ ρ' : Rp H} (c : H →* ℂˣ) : IsIsomorphicRep ρ ρ' → IsIsomorphicRep (twC ρ c) (twC ρ' c) :=
  fun ⟨e, he⟩ => ⟨e, fun g y => by
    show e ((c g : ℂ) • ρ.π g y) = (c g : ℂ) • ρ'.π g (e y)
    rw [map_smul, he]⟩
theorem sph_unr {x : Pt} {ρ : Rp (GLv (Fin 2) x.v)} {μ₀ : Chr x} {t : ℂ}
    (h : (twC ρ ((μ₀ * nu x t).comp Matrix.GeneralLinearGroup.det)).Sph) :
    (twC ρ (μ₀.comp Matrix.GeneralLinearGroup.det)).Sph := by
  obtain ⟨y, y0, hy⟩ := h
  refine ⟨y, y0, fun k hk => ?_⟩
  have e : nu x t (Matrix.GeneralLinearGroup.det k) = 1 := HilbertGaloisRepresentation.HilbertFormLemmas.nu_unit x t _ (SymplecticTransfer.norm_det_integralGLSubgroup hk)
  have := hy k hk
  simpa [twC, e] using this
variable (d : HilbertGaloisRepresentation.A.CMQuaternionData) {P : Ideal Zb} (hP : P.IsMaximal)
theorem sup_of (I : AutomorphicTensorProduct.In) {π : Cusp d.F (Fin 2)} (u : π.Unitary) {v : AutomorphicTensorProduct.Pl d.F} {μ₀ : Chr (ptV d.F v)}
    (c : Continuous μ₀) (hn : ∃ n, 0 < n ∧ ∀ a, μ₀ a ^ n = 1)
    (hs : (twC (π.loc v) (μ₀.comp Matrix.GeneralLinearGroup.det)).Sph) :
    ∃ z₀ z₁ : ℂ, |z₀.re| < 1 / 2 ∧ |z₁.re| < 1 / 2 ∧ supp (AutomorphicTensorProduct.localComponentClass π v) = {ch (μ₀⁻¹ * nu _ z₀), ch (μ₀⁻¹ * nu _ z₁)} := by
  obtain ⟨n, n0, hn⟩ := hn
  obtain ⟨η, f, e, -⟩ := BaseChangeAndInduction.SupportCharacterSeparation.exists_heckeChar_loc_eq_of_finiteOrder {v} (Finset.mem_singleton_self v) c n0 hn
  have G := I.glob d.F 2 π v two_pos
  have h1 : AutomorphicTensorProduct.localComponentClass (π.tw η) v = tw μ₀ (AutomorphicTensorProduct.localComponentClass π v) := by
    have := (G.2.2.2.2.2.2.2.1 η).1
    rwa [show BaseChangeAndInduction.lch η v = μ₀ from e] at this
  have h2 : AutomorphicTensorProduct.localComponentClass (π.tw η) v = cl (x := ptV d.F v) (twC (π.loc v) (μ₀.comp Matrix.GeneralLinearGroup.det)) :=
    h1.trans (BaseChangeAndInduction.tw_cl μ₀ _)
  obtain ⟨o, ho⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 h2.symm
  have s1 : ((π.tw η).loc v).Sph := AutomorphicRepresentationsGL.Red.sph_iso (x := ptV d.F v) ho ((AutomorphicRepresentationsGL.Red.sph_reidx (x := ptV d.F v) o).2 hs)
  have u1 : (π.tw η).Unitary := (G.2.2.2.2.2.2.2.1 η).2 (AutomorphicTensorProduct.Ar.unitary_hecke_of_finite_order f) u
  have ex := AutomorphicTensorProduct.TensorLocalData.sph_exp I (AutomorphicTensorProduct.cf (π.tw η) two_pos) v s1 u1
  have c2 : (supp (AutomorphicTensorProduct.localComponentClass (π.tw η) v)).card = 2 := by
    have := BaseChangeAndInduction.sat_card I.glob (π.tw η) two_pos s1
    rw [(AutomorphicTensorProduct.TensorLocalData.sph_data I (AutomorphicTensorProduct.cf (π.tw η) two_pos) v s1).2, Multiset.card_map] at this
    exact this
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 c2
  obtain ⟨z₀, rfl, r₀⟩ := ex a (by show a ∈ supp (AutomorphicTensorProduct.localComponentClass (π.tw η) v); rw [hab]; simp)
  obtain ⟨z₁, rfl, r₁⟩ := ex b (by show b ∈ supp (AutomorphicTensorProduct.localComponentClass (π.tw η) v); rw [hab]; simp)
  refine ⟨z₀, z₁, r₀, r₁, ?_⟩
  have ci : Continuous (μ₀⁻¹ : Chr (ptV d.F v)) := (continuous_inv.comp c).congr fun a => (MonoidHom.inv_apply μ₀ a).symm
  have h3 : AutomorphicTensorProduct.localComponentClass π v = tw μ₀⁻¹ (AutomorphicTensorProduct.localComponentClass (π.tw η) v) := by
    have i1 : (μ₀⁻¹ * μ₀ : Chr (ptV d.F v)) = 1 := MonoidHom.ext fun a => by simp
    rw [h1, BaseChangeAndInduction.tw_tw, i1, BaseChangeAndInduction.tw_one]
  have p2 : 0 < dm (AutomorphicTensorProduct.localComponentClass (π.tw η) v) := by
    rw [(I.glob d.F 2 (π.tw η) v two_pos).2.2.2.1]; exact two_pos
  rw [h3, BaseChangeAndInduction.supp_tw ci p2, hab]
  simp [BaseChangeAndInduction.twist_charClass]
end HilbertGaloisRepresentation.InertPlaceNorms
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Filter
open CharactersWithLocalConditions (Zb)
open AutomorphyLiftingStatement (conjPlace)
open WeilDeligneTheory (Pt ptV chQ restrictConjCharacter)
open AutomorphicRepresentationsGL (twC IsIsomorphicRep Cusp Hecke)
open BaseChangeAndInduction (Chr nu tw ch)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm)
open UnitarySimilitudeShimura.FromSplitPrimes (Small completionNorm)
namespace HilbertGaloisRepresentation.InertPlaceNorms
theorem nu_re (x : Pt) (z : ℂ) (a : x.Kˣ) : ‖(nu x z a : ℂ)‖ = ‖(nu x (z.re : ℂ) a : ℂ)‖ := by
  have e : nu x z = nu x (z.re : ℂ) * nu x (z.im * Complex.I) := by
    rw [← BaseChangeAndInduction.nu_add, Complex.re_add_im]
  have q0 : 0 < x.q := Nat.pos_of_ne_zero fun h => BaseChangeAndInduction.QuadraticCharacterInduction.qc_ne x (by rw [← BaseChangeAndInduction.SupportCharacterSeparation.qc, h]; simp)
  rw [e, MonoidHom.mul_apply, Units.val_mul, norm_mul, AutomorphicTensorProduct.nu_unit x q0 (z := z.im * Complex.I) (by simp), mul_one]
theorem norm_one_of_pow {c : ℂˣ} {n : ℕ} (n0 : 0 < n) (h : c ^ n = 1) : ‖(c : ℂ)‖ = 1 := by
  have : ‖(c : ℂ)‖ ^ n = 1 := by rw [← norm_pow, ← Units.val_pow_eq_pow_val, h]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0.ne').1 this
variable {d : HilbertGaloisRepresentation.A.CMQuaternionData} {P : Ideal Zb} {hP : P.IsMaximal}
abbrev lw (χ : Hecke d.K) (P : Ideal Zb) (hP : P.IsMaximal) : Chr (d.x P hP) := χ.loc (d.placeUnder₈ P hP)
theorem term {χ : Hecke d.K} (fo : IsOfFinOrder χ.χ) {μ₀ : Chr (y d hP)} {s : ℂ}
    (hn : ∃ n, 0 < n ∧ ∀ a, μ₀ a ^ n = 1)
    (hχ : ∀ u : (d.x P hP).Kˣ, Valued.v u.val = 1 → χ.loc (d.placeUnder₈ P hP) u = (μ₀ * nu (y d hP) s : Chr (y d hP)) (completionNorm d.le hP u))
    {z : ℂ} (hz : |z.re| < 1 / 2) : ∃ z' : ℂ, |z'.re| < 1 / 2 ∧
      ((μ₀⁻¹ * nu _ z).comp (completionNorm d.le hP)) * lw χ P hP = nu (d.x P hP) z' := by
  obtain ⟨n, n0, hn⟩ := hn
  have sm : Small (y d hP) (μ₀⁻¹ * nu _ z) := ⟨z.re, hz, fun a => by
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      norm_one_of_pow n0 (hn a), inv_one, one_mul, nu_re]⟩
  obtain ⟨t, ht, hb⟩ := UnitarySimilitudeShimura.FromSplitPrimes.small_up d.le hP sm
  obtain ⟨m, m0, hm⟩ := isOfFinOrder_iff_pow_eq_one.1 fo
  have nχ : ∀ a, ‖(χ.loc (d.placeUnder₈ P hP) a : ℂ)‖ = 1 := fun a => norm_one_of_pow m0 (by
    rw [AutomorphicRepresentationsGL.Hecke.loc_apply, ← MonoidHom.pow_apply, hm]; rfl)
  have hb' : ∀ a, ‖((((μ₀⁻¹ * nu _ z).comp (completionNorm d.le hP)) * lw χ P hP :
      Chr (d.x P hP)) a : ℂ)‖ = ‖(nu (d.x P hP) t a : ℂ)‖ := fun a => by
    rw [MonoidHom.mul_apply, Units.val_mul, norm_mul]
    exact (congrArg (‖_‖ * ·) (nχ a)).trans ((mul_one _).trans (hb a))
  have hu : ∀ u ∈ WeilDeligneTheory.F.CompletionUnits (d.x P hP).v, (((μ₀⁻¹ * nu _ z).comp (completionNorm d.le hP)) * lw χ P hP :
      Chr (d.x P hP)) u = 1 := fun u hu => by
    have n1 := fun c : ℂ => DFunLike.congr_fun (BaseChangeAndInduction.SupportCharacterSeparation.absValuePow_comp_localNorm (UnitarySimilitudeShimura.FromSplitPrimes.placeBelow_le_placeBelow d.le hP) c) u
    have u1 := fun c : ℂ => BaseChangeAndInduction.QuadraticCharacterInduction.nu_unit (x := d.x P hP) c hu
    have hv : Valued.v u.val = 1 := by rw [WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂, WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hu]; simp
    have a1 : ∀ c, nu (y d hP) c (completionNorm d.le hP u) = 1 := fun c => (n1 c).trans (u1 c)
    show (μ₀⁻¹ * nu _ z : Chr (y d hP)) (completionNorm d.le hP u) * χ.loc (d.placeUnder₈ P hP) u = 1
    rw [hχ u hv]
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, a1]
    simp
  obtain ⟨z', e1, e2⟩ := UnitarySimilitudeShimura.FromSplitPrimes.unr_small hu hb'
  exact ⟨z', e2 ▸ ht, e1⟩
theorem inert_place_local_dictionary_of_reciprocity : AutomorphicTensorProduct.In → AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → LocalLanglandsCorrespondence.RecS → LocalLanglandsCorrespondence.ReciprocityTransport → QuaternionJacquetLanglands.QuaternionFixedVectorGlobalization → QuaternionJacquetLanglands.RestrictionToUnitaryGroup → HilbertGaloisRepresentation.A.InT := by
  intro I Z S _ hD hU d σ χ π P hP T hw hI
  obtain ⟨v, ρ, μ, ov, hl, cμ, sph, hχ⟩ := hI
  obtain rfl := v_eq d hP ov
  obtain ⟨μ₀, s, c₀, hn, rfl⟩ := decomp (x := ptV d.F (y d hP).v) cμ
  have B := (hD d.F d.Q σ T.cst).2.1 _ ρ hl
  have ι : IsIsomorphicRep ρ (π.loc _) := ((B.2.2.2.1 (π.loc _)).1 (T.jl.2 _)).2
  have s2 := AutomorphicRepresentationsGL.Red.sph_iso (x := ptV d.F (y d hP).v) (twist_iso_twist_of_iso _ ι) (sph_unr (x := ptV d.F (y d hP).v) sph)
  obtain ⟨z₀, z₁, r₀, r₁, hs⟩ := sup_of d I T.jl.1.1 c₀ hn s2
  have fo : IsOfFinOrder χ.χ := (hU d.F d.K d.C d.Q (fun _ => rfl) d.two σ χ T.cst T.pair).2.2.2.2.2.2.2.1
  have en : ∀ c, nu (ptV d.F (y d hP).v) c = nu (y d hP) c := UnitarySimilitudeShimura.FromSplitPrimes.normPowCharacter_placeBelow_eq hP
  let μ₁ : Chr (y d hP) := μ₀
  have hχ' : ∀ u : (d.x P hP).Kˣ, Valued.v u.val = 1 →
      χ.loc (d.placeUnder₈ P hP) u = (μ₁ * nu (y d hP) s : Chr (y d hP)) (completionNorm d.le hP u) := fun u h => by
    have := hχ u _ h (idele_mul_conj_eq_baseChange_norm hw u)
    rw [en] at this
    exact this
  obtain ⟨a₀, t₀, e₀⟩ := term (μ₀ := μ₁) fo hn hχ' r₀
  obtain ⟨a₁, t₁, e₁⟩ := term (μ₀ := μ₁) fo hn hχ' r₁
  obtain ⟨sy, hsy⟩ := Z (y d hP)
  have W : LocalLanglandsCorrespondence.wI (y d hP) {AutomorphicTensorProduct.cf π two_pos} = chQ (y d hP) (μ₁⁻¹ * nu _ z₀) + chQ (y d hP) (μ₁⁻¹ * nu _ z₁) := by
    have e : AutomorphicTensorProduct.isobaricSupport {AutomorphicTensorProduct.cf π two_pos} (y d hP).v = supp (AutomorphicTensorProduct.localComponentClass π _) := by simp [AutomorphicTensorProduct.isobaricSupport]
    have cc : ∀ z, Continuous (μ₁⁻¹ * nu _ z : Chr (y d hP)) := fun z =>
      AutomorphicTensorProduct.cont_mul ((continuous_inv.comp c₀).congr fun a => (MonoidHom.inv_apply μ₀ a).symm) (BaseChangeAndInduction.nu_cont z)
    rw [LocalLanglandsCorrespondence.bct.isobaricChar_eq_sum_map_support Z I.glob S, e, hs, en, en]
    show (Multiset.map (LocalLanglandsCorrespondence.wc (y d hP)) {ch (μ₁⁻¹ * nu (y d hP) z₀), ch (μ₁⁻¹ * nu (y d hP) z₁)}).sum = _
    simp [LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hsy (cc _)]
  refine ⟨![a₀, a₁], fun a => ?_, ?_⟩
  · fin_cases a
    · exact t₀
    · exact t₁
  · show restrictConjCharacter _ 1 (LocalLanglandsCorrespondence.wI (y d hP) _) * chQ (d.x P hP) (lw χ P hP) = _
    rw [W, LocalLanglandsCorrespondence.tg.restrictChar_add, LocalLanglandsCorrespondence.ga.restrict_reciprocityChar_eq_comp_norm (le_y d hP) _ d.le, LocalLanglandsCorrespondence.ga.restrict_reciprocityChar_eq_comp_norm (le_y d hP) _ d.le, add_mul, Fin.sum_univ_two,
      ← LocalLanglandsCorrespondence.ga.reciprocityChar_mul, ← LocalLanglandsCorrespondence.ga.reciprocityChar_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← e₀, ← e₁]
end HilbertGaloisRepresentation.InertPlaceNorms
namespace HilbertGaloisRepresentation.A
theorem inT : AutomorphicTensorProduct.In → AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → LocalLanglandsCorrespondence.RecS → LocalLanglandsCorrespondence.ReciprocityTransport → QuaternionJacquetLanglands.QuaternionFixedVectorGlobalization → QuaternionJacquetLanglands.RestrictionToUnitaryGroup → InT := HilbertGaloisRepresentation.InertPlaceNorms.inert_place_local_dictionary_of_reciprocity
end HilbertGaloisRepresentation.A
end
