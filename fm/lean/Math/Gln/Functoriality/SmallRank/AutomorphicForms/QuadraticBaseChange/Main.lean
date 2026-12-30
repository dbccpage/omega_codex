import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.TwistingCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.TwistedDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.EulerProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplitExactness
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.UnramifiedSupports
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicExtensionCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.Niceness
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.NonSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.HeckeMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.ArchimedeanPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.InfinitelyManySplitPlaces
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.GlobalFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.GammaContinuity
section
set_option linter.unusedSectionVars false
namespace BaseChangeAndInduction.ThetaCharacterExistence
theorem b6_all [Fact AutomorphicRepresentationsGL.CharCusp] (hG : Glob) (hE : LocalExponentBounds) :
    BaseChangeAndInduction.QuadraticBaseChangeDatum.ThetaEx ∧ BaseChangeAndInduction.QuadraticBaseChangeDatum.ArchCen ∧ BaseChangeAndInduction.QuadraticBaseChangeDatum.ArchCentralComponents ∧ BaseChangeAndInduction.QuadraticBaseChangeDatum.TwistedDatumWellFormed :=
  ⟨thetaEx, archCen, archCentralComponents_holds, datOK_of_glob_of_expF hG hE⟩
end BaseChangeAndInduction.ThetaCharacterExistence
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.HeckeEulerConvergence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]

theorem irreducible_generic_unramifiedChar (v : AutomorphicTensorProduct.Pl k) (z : ℂ) : LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric (ψv v) (LocalCoefficients.chr (ptV k v) (nu (ptV k v) z)) := by
  have g : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
  have kc : Continuous (nu (ptV k v) z) := nu_cont z
  have d0 : 0 < dm (ch (nu (ptV k v) z)) := by rw [dim_charClass kc]; exact one_pos
  exact G.irreducibleGeneric_of_generic_class d0 (LocalHarmonicAnalysis.LinkedSegments.Cu.gp g (cuspidal_charClass kc))

theorem one_nu (v : AutomorphicTensorProduct.Pl k) (z : ℂ) : LocalCoefficients.BaseChangeRankOne.One (v := v) (LocalCoefficients.chr (ptV k v) (nu (ptV k v) z)) (nu (ptV k v) z) :=
  LocalCoefficients.BaseChangeRankOne.one_chr _

theorem hecke_nu (v : AutomorphicTensorProduct.Pl k) (z : ℂ) : HeckeM (K := k) (v := v) (n := 1) (LocalCoefficients.chr (ptV k v) (nu (ptV k v) z))
    (fun _ : Fin 1 => (SymplecticTransfer.qv v : ℂ) ^ (-z)) := by
  have nu1 : ((nu (ptV k v) z) (SymplecticTransfer.unif v) : ℂ) = ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z) := BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif (x := ptV k v) z
  exact ((one_nu v z).hecke (nu_cont z) (fun _ : Fin 1 => (SymplecticTransfer.qv v : ℂ) ^ (-z))).2 ⟨BaseChangeAndInduction.TwistActionPoleCount.absValuePow_unramified v z, nu1.symm⟩

theorem le_nu (v : AutomorphicTensorProduct.Pl k) (z z' : ℂ) {P Pd : ℂ[X]} {ε : ℂ → ℂ}
    (h : BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (ch (nu (ptV k v) z)) (ch (nu (ptV k v) z')) P Pd ε) :
    AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (LocalCoefficients.chr (ptV k v) (nu (ptV k v) z)) (LocalCoefficients.chr (ptV k v) (nu (ptV k v) z')) (ψv v) P Pd ε :=
  G.IsClassRankinSelbergData.any (good_chr (nu_cont z)) (good_chr (nu_cont z')) h

theorem eps_nu (v : AutomorphicTensorProduct.Pl k) (z z' : ℂ) {P Pd : ℂ[X]} {ε : ℂ → ℂ} (hu : SymplecticTransfer.Unram v (ψv v))
    (h : BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (ch (nu (ptV k v) z)) (ch (nu (ptV k v) z')) P Pd ε) : ε = 1 := by
  have g : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
  exact (RankinSelbergTheory.le_unr (n := 1) (m := 1) one_pos one_pos (good_chr (nu_cont z)) (good_chr (nu_cont z')) (hecke_nu v z) (hecke_nu v z')
    g.1 g.2 (irreducible_generic_unramifiedChar v z).2.2 (irreducible_generic_unramifiedChar v z').2.2 (le_nu v z z' h)).2.2 hu

theorem epsUnr : QuadraticBaseChangeDatum.EpsUnr := fun k _ => by
  filter_upwards [RankinSelbergTheory.psi_unr k] with v hv z z' P Pd ε h
  exact eps_nu v z z' hv h

theorem rankinSelbergEulerProduct_holds (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) : QuadraticBaseChangeDatum.RankinSelbergEulerProduct := by
  intro k _ n m ρ π hn hm u u' hD
  have key : ∀ v : AutomorphicTensorProduct.Pl k, ∃ Q : ℂ[X] × ℂ[X] × (ℂ → ℂ), AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ρ.loc v) (π.loc v) (ψv v) Q.1 Q.2.1 Q.2.2 := fun v => by
    obtain ⟨c, c1⟩ := CuspFormLocalComponents₂.psi_good v
    obtain ⟨P, Pd, ε, L⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_LE _ _ (ψv v) hn hm (CuspFormLocalComponents₂.loc_good ρ v) (CuspFormLocalComponents₂.loc_good π v) c c1
      (CuspFormLocalComponents₂.loc_gen hS ρ v hn) (CuspFormLocalComponents₂.loc_gen hS π v hm)
    exact ⟨(P, Pd, ε), L⟩
  choose Q hQ using key
  have J : RankinSelbergTheory.AreFiniteLocalFactors ρ π (fun v => (Q v).1) (fun v => (Q v).2.1) (fun v => (Q v).2.2) := hQ
  obtain ⟨f, df, pf, -, hf⟩ := CuspFormLocalComponents₂.ent_core hS hP hE hN hn hm u u' J hD
  obtain ⟨fd, dfd, pfd, -, hfd⟩ := CuspFormLocalComponents₂.exists_entire_hasProd_dual_lPolynomial hS hP hE hN hn hm u u' J hD
  have gd : ∀ v : AutomorphicTensorProduct.Pl k, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass ρ v) (localComponentClass π v) (Q v).1 (Q v).2.1 (Q v).2.2 := fun v =>
    ⟨_, _, _, _, ⟨hn, CuspFormLocalComponents₂.loc_good ρ v, CuspFormLocalComponents₂.loc_gen hS ρ v hn⟩, ⟨hm, CuspFormLocalComponents₂.loc_good π v, CuspFormLocalComponents₂.loc_gen hS π v hm⟩, rfl, rfl, hQ v⟩
  refine ⟨f, fd, df, pf, dfd, pfd, fun s hs => ⟨?_, ?_⟩⟩
  · convert hf s hs using 2 with v
    rw [AutomorphicTensorProduct.lp_eq (CuspFormLocalComponents₂.psi_good v) (gd v)]; rfl
  · convert hfd s hs using 2 with v
    rw [AutomorphicTensorProduct.lp_dual (CuspFormLocalComponents₂.psi_good v) (gd v)]; rfl
end BaseChangeAndInduction.HeckeEulerConvergence
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.HeckeEulerConvergence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]

theorem mult_inv {ι : Type} {x : ι → ℂ} {b : ι → ℝ} (hb : Summable b) (h : ∀ i, ‖x i‖ ≤ b i) (h2 : ∀ i, ‖x i‖ ≤ 1 / 2) :
    Multipliable fun i => (1 - x i)⁻¹ := by
  have key : ∀ i, ‖(1 - x i)⁻¹ - 1‖ ≤ 2 * b i := fun i => by
    have n1 : 1 / 2 ≤ ‖1 - x i‖ := by
      have := norm_sub_norm_le 1 (x i)
      have := h2 i
      simp only [norm_one] at *
      linarith
    have n0 : 1 - x i ≠ 0 := fun e => by rw [e, norm_zero] at n1; norm_num at n1
    have e : (1 - x i)⁻¹ - 1 = x i * (1 - x i)⁻¹ := by field_simp; ring
    rw [e, norm_mul, norm_inv]
    have : ‖1 - x i‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    nlinarith [norm_nonneg (x i), h i, norm_nonneg (1 - x i), inv_nonneg.2 (norm_nonneg (1 - x i))]
  have := multipliable_one_add_of_summable ((hb.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) key)
  simpa using this

theorem mult_ae {ι : Type} {f g : ι → ℂ} (hg : Multipliable g) (h0 : ∀ i, g i ≠ 0) (e : ∀ᶠ i in cofinite, f i = g i) :
    Multipliable f := by
  have hh : Multipliable fun i => f i / g i := by
    refine multipliable_of_hasFiniteMulSupport ((eventually_cofinite.1 e).subset fun i hi hne => hi ?_)
    simp [hne, div_self (h0 i)]
  have := hg.mul hh
  refine this.congr fun i => ?_
  field_simp [h0 i]

theorem mult_core {S : Finset (AutomorphicTensorProduct.Pl k)} {n : ℕ} {f : {v // v ∉ S} → ℂ} {σ : ℝ} (hσ : 1 < σ)
    (H : ∀ᶠ w : {v // v ∉ S} in cofinite, ∃ X : Fin n → ℂ, (∀ i, ‖X i‖ ≤ SymplecticTransfer.qv w.1 ^ (-σ)) ∧ f w = ∏ i, (1 - X i)⁻¹) :
    Multipliable f := by
  have ex : ∀ w : {v // v ∉ S}, ∃ X : Fin n → ℂ, (∀ i, ‖X i‖ ≤ SymplecticTransfer.qv w.1 ^ (-σ)) ∧
      ((∃ X : Fin n → ℂ, (∀ i, ‖X i‖ ≤ SymplecticTransfer.qv w.1 ^ (-σ)) ∧ f w = ∏ i, (1 - X i)⁻¹) → f w = ∏ i, (1 - X i)⁻¹) := fun w => by
    by_cases c : ∃ X : Fin n → ℂ, (∀ i, ‖X i‖ ≤ SymplecticTransfer.qv w.1 ^ (-σ)) ∧ f w = ∏ i, (1 - X i)⁻¹
    · obtain ⟨X, h1, h2⟩ := id c
      exact ⟨X, h1, fun _ => h2⟩
    · exact ⟨0, fun i => by simpa using (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ _) _).le, fun h => (c h).elim⟩
  choose X hX hL using ex
  have q2 : ∀ w : AutomorphicTensorProduct.Pl k, SymplecticTransfer.qv w ^ (-σ) ≤ 1 / 2 := fun w => by
    have h2 : (2 : ℝ) ≤ SymplecticTransfer.qv w := SymplecticTransfer.two_le_residueCard₃ w
    have a : SymplecticTransfer.qv w ^ (-σ) ≤ SymplecticTransfer.qv w ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    refine a.trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ two_pos h2
  have sm : Summable fun w : {v // v ∉ S} => SymplecticTransfer.qv w.1 ^ (-σ) := (SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := k) hσ).subtype _
  have m : Multipliable fun w => ∏ i, (1 - X w i)⁻¹ :=
    multipliable_prod fun i _ => mult_inv sm (fun w => hX w i) fun w => (hX w i).trans (q2 w.1)
  refine mult_ae m (fun w => Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero fun e => ?_) (H.mono fun w c => hL w c)
  have h := (hX w i).trans (q2 w.1)
  rw [← sub_eq_zero.1 e, norm_one] at h
  norm_num at h

theorem ex_fin' {M : Multiset ℂ} {n : ℕ} (h : M.card = n) : ∃ y : Fin n → ℂ, M = Finset.univ.val.map y := by
  subst h
  induction M using Quot.ind with | _ l => exact ⟨l.get, ((Fin.univ_val_map _).trans (congrArg _ l.ofFn_get)).symm⟩

theorem inv_prod_eq_prod_fin_one_sub {M : Multiset ℂ} {n : ℕ} {B : ℝ} (hc : M.card = n) (h : ∀ y ∈ M, ∃ x : ℂ, ‖x‖ ≤ B ∧ y = 1 - x) :
    ∃ X : Fin n → ℂ, (∀ i, ‖X i‖ ≤ B) ∧ M.prod⁻¹ = ∏ i, (1 - X i)⁻¹ := by
  have e : (M.map fun y => 1 - y).map (fun x => 1 - x) = M := by
    rw [Multiset.map_map]; simp
  obtain ⟨X, hX⟩ := ex_fin' (M := M.map fun y => 1 - y) (n := n) (by simpa using hc)
  refine ⟨X, fun i => ?_, ?_⟩
  · have : X i ∈ M.map fun y => 1 - y := by rw [hX]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    obtain ⟨y, hy, e2⟩ := Multiset.mem_map.1 this
    obtain ⟨x, h1, e3⟩ := h y hy
    rw [← e2, e3]
    simpa using h1
  · rw [← e, hX, Multiset.map_map, ← Finset.prod_eq_multiset_prod, ← Finset.prod_inv_distrib]
    rfl

theorem rk_one_of {x : Pt} {D : Multiset (Cl x)} (h : ∀ a ∈ D, dm a = 1) : rk D = D.card := by
  unfold rk
  rw [Multiset.map_congr rfl h, Multiset.map_const', Multiset.sum_replicate]; simp

theorem mult_side {S : Finset (AutomorphicTensorProduct.Pl k)} {n : ℕ} (φ : CD S n) (g : ∀ v : AutomorphicTensorProduct.Pl k, Cl (ptV k v) → ℂ) {b σ : ℝ} (hσ : 1 < σ)
    (hb : ∀ᶠ v in cofinite, ∀ a ∈ φ.D v, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu (ptV k v) z))
    (hg : ∀ᶠ v in cofinite, ∀ z : ℂ, |z.re| ≤ b → ∃ x : ℂ, ‖x‖ ≤ SymplecticTransfer.qv v ^ (-σ) ∧ g v (ch (nu (ptV k v) z)) = 1 - x) :
    Multipliable fun v : {v // v ∉ S} => ((φ.D v.1).map (g v.1)).prod⁻¹ := by
  have H := hb.and hg
  have H' := (Subtype.val_injective (p := fun v => v ∉ S)).tendsto_cofinite.eventually H
  refine mult_core (n := n) hσ (H'.mono fun w c => ?_)
  obtain ⟨h1, h2⟩ := c
  have dm1 : ∀ a ∈ φ.D w.1, dm a = 1 := fun a ha => by
    obtain ⟨z, -, rfl⟩ := h1 a ha
    exact dim_charClass (nu_cont z)
  have card : (φ.D w.1).card = n := by rw [← rk_one_of dm1]; exact (φ.gen w.1 w.2).2
  refine inv_prod_eq_prod_fin_one_sub (by simpa using card) fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨z, hz, rfl⟩ := h1 a ha
  exact h2 z hz

theorem lp_nu (v : AutomorphicTensorProduct.Pl k) (t z s : ℂ) : evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (ch (nu (ptV k v) t)) (ch (nu (ptV k v) z))) s =
    1 - (SymplecticTransfer.qv v : ℂ) ^ (-(t + z)) * (SymplecticTransfer.qv v : ℂ) ^ (-s) := by
  have g : GoodPsi (ptV k v) (ψv v) := CuspFormLocalComponents₂.psi_good v
  have c : Cu (ch (nu (ptV k v) t)) := cuspidal_charClass (nu_cont t)
  have c' : Cu (ch (nu (ptV k v) z)) := cuspidal_charClass (nu_cont z)
  obtain ⟨Pd, ε, d⟩ := AutomorphicTensorProduct.lp_spec g c.pos c'.pos (c.gp g) (c'.gp g)
  have e := (QuadraticCharacterInduction.gammaData_characters_eq_lPolynomial g (nu_cont t) (nu_cont z) d).1
  rw [e, ← nu_add, QuadraticCharacterInduction.lc_unr ⟨_, rfl⟩, QuadraticCharacterInduction.nu_unif]
  simp [evq]
  exact Or.inl rfl

theorem norm_cpow_mul_cpow_le (v : AutomorphicTensorProduct.Pl k) {t z s : ℂ} {b : ℝ} (ht : t.re = 0) (hz : |z.re| ≤ b) :
    ‖(SymplecticTransfer.qv v : ℂ) ^ (-(t + z)) * (SymplecticTransfer.qv v : ℂ) ^ (-s)‖ ≤ SymplecticTransfer.qv v ^ (-(s.re - b)) := by
  have q0 : 0 < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
  have q1 : 1 ≤ SymplecticTransfer.qv v := by have := SymplecticTransfer.two_le_residueCard₃ v; linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.norm_cpow_eq_rpow_re_of_pos q0, ← Real.rpow_add q0]
  refine Real.rpow_le_rpow_of_exponent_le q1 ?_
  have := (abs_le.1 hz).1
  simp only [neg_re, add_re, ht]
  linarith

theorem eventually_lch_eq_nu_of_UH {μ : Hecke k} (hμ : UH μ) : ∀ᶠ v in cofinite, ∃ t : ℂ, t.re = 0 ∧ lch μ v = nu (ptV k v) t := by
  filter_upwards [BaseChangeAndInduction.eta_unr_ae μ] with v hv
  obtain ⟨t, ht⟩ := ThetaCharacterExistence.unr_of_hecke hv
  exact ⟨t, ThetaCharacterExistence.re_of_unit fun u => by rw [← ht]; exact norm_localCharacter_eq_one hμ v u, ht⟩

theorem datumEulerProductConverges_holds : QuadraticBaseChangeDatum.DatumEulerProductConverges := by
  intro k _ S n φ μ b hμ hb s hs
  have hσ : 1 < s.re - b := by linarith
  refine ⟨mult_side φ (fun v a => evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (ch (lch μ v)) a) s) hσ hb ?_,
    mult_side φ (fun v a => evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (mirrorClass (ch (lch μ v))) (mirrorClass a)) s) hσ hb ?_⟩
  · filter_upwards [eventually_lch_eq_nu_of_UH hμ] with v ⟨t, ht, e⟩ z hz
    refine ⟨_, norm_cpow_mul_cpow_le v ht hz, ?_⟩
    simp only [e]
    exact lp_nu v t z s
  · filter_upwards [eventually_lch_eq_nu_of_UH hμ] with v ⟨t, ht, e⟩ z hz
    refine ⟨_, norm_cpow_mul_cpow_le v (t := -t) (z := -z) (by simp [ht]) (by simpa using hz), ?_⟩
    simp only [e, classDual_character, ← nu_neg]
    exact lp_nu v (-t) (-z) s
end BaseChangeAndInduction.HeckeEulerConvergence
end
end
section
namespace BaseChangeAndInduction
theorem epsUnr : QuadraticBaseChangeDatum.EpsUnr := HeckeEulerConvergence.epsUnr
theorem rankinSelbergEulerProduct_of_analytic (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) : QuadraticBaseChangeDatum.RankinSelbergEulerProduct := HeckeEulerConvergence.rankinSelbergEulerProduct_holds hS hP hE hN
theorem datumEulerProductConverges_proof : QuadraticBaseChangeDatum.DatumEulerProductConverges := HeckeEulerConvergence.datumEulerProductConverges_holds
end BaseChangeAndInduction
end
section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
theorem bc2 (hC : CPS2) (hPS : PSC) (hT : TateG) (hAI : AI2) (hM : Mul22) (hL : GammaComparisonOverExtensions) (hP1 : P1) (hW : WeakLiftFormalProperties)
    (hG : Glob) (hE : LocalExponentBounds) (hS : UnitaryIsobaricStrongMultiplicityOne) (hU : WeakLiftUnitarity) (hP : AutomorphicTensorProduct.Places) (hFE : RankinSelbergTheory.GlobalFunctionalEquation₂) (hEnt : RankinSelbergTheory.Ent) (hPart : RankinSelbergTheory.Part)
    (hSha : RankinSelbergTheory.Sha) (hNZ : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) : BC2 :=
  haveI : Fact AutomorphicRepresentationsGL.CharCusp := ⟨AutomorphicRepresentationsGL.charCusp⟩
  QuadraticBaseChangeDatum.quadraticBaseChange_of_liftFromSplitPlace hG hS QuadraticBaseChangeDatum.splitInf (QuadraticBaseChangeDatum.core_of hC hPS hG hE hU (fun _ _ _ _ _ _ _ _ _ a b => isSplitCompletionIso_unique b a) splFd
    ThetaCharacterExistence.thetaEx ThetaCharacterExistence.archCen ThetaCharacterExistence.archCentralComponents_holds (ThetaCharacterExistence.datOK_of_glob_of_expF hG hE)
    (QuadraticBaseChangeDatum.baseChangeDatumNice_of_local_factors hAI hP1 hW hG hE hP hFE (g1I hL hG) (rankinSelbergEulerProduct_of_analytic hSha hPart hEnt hNZ) datumEulerProductConverges_proof epsUnr (datum_archimedean_niceness hM hT hFE)
      (QuadraticBaseChangeDatum.nonsplit_local_factors hG hE) (qOut hG) (inducedPairNoPole_holds hG hP) gamCont))
theorem maassBC (hB : BC2) (hA : Arch2) (hN : WeakLiftNonSplitProperties) (hP1 : P1) (hG : Glob) (hE : LocalExponentBounds) (hW : WeakLiftFormalProperties) (hP : AutomorphicTensorProduct.Places)
    (hF : AutomorphicTensorProduct.SplitF) : MaassBC :=
  QuadraticBaseChangeDatum.maassBC_of hB hA hN hP1 hG hE hW hP hF splitImaginaryQuadraticTowerExists_holds (heckeT hG)
end BaseChangeAndInduction
end
