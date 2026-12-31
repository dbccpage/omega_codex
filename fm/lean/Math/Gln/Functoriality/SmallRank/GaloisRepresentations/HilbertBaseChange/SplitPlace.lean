import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.WeilGroupTrace
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfGlobalField
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeilCharactersSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.IsometricExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Filter CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace HilbertGaloisRepresentation.A.At
variable (d : CMQuaternionData) {P : Ideal Zb} (hP : P.IsMaximal)
abbrev y : Pt := PolarisedDeformation.pt d.F P hP
theorem le_y : (y d hP).IsLocalExtension (d.x P hP) := ⟨d.le, rfl⟩
theorem v_eq {v : Pl d.F} (h : WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap d.F d.K) v (d.placeUnder₈ P hP)) : v = (y d hP).v := by
  apply HeightOneSpectrum.ext
  rw [← h]
  show Ideal.comap _ (Ideal.comap _ P) = Ideal.comap _ P
  rw [Ideal.comap_comap]
  rfl
variable {d hP}
structure Spl (χ : Hecke d.K) (π : Cusp d.F (Fin 2)) (τ : Rp (GLv (Fin 2) (d.placeUnder₈ P hP)))
    (e : (y d hP).K ≃+* (d.x P hP).K) : Prop where
  tp : Ld.IsNormPreservingLocalIso e
  hD : (y d hP).D = (d.x P hP).D
  ex : (y d hP).IsExt (d.x P hP) e.toRingHom
  cl : cl (x := d.x P hP) τ = tw (χ.loc (d.placeUnder₈ P hP)) (pull e.symm.toRingHom (AutomorphicTensorProduct.localComponentClass π (y d hP).v))
  good : τ.Good
theorem spl (GD : QuaternionJacquetLanglands.QuaternionFixedVectorGlobalization) {σ χ π} (h : d.Tr σ χ π) {τ} (hτ : QuaternionJacquetLanglands.IsSplitPlaceComponent d.F σ χ (d.placeUnder₈ P hP) τ) :
    ∃ e, Spl χ π τ e := by
  obtain ⟨v, e, ρ, hex, hl, rfl⟩ := hτ
  obtain rfl := v_eq d hP (BaseChangeAndInduction.liesOver_of_completion_extends hex)
  have l := le_y d hP
  let e' : (y d hP).K ≃+* (d.x P hP).K := e
  have hex' : F.Ex (WeilDeligneTheory.F.inc l.1) e'.toRingHom := hex
  have hD : (y d hP).D = (d.x P hP).D := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.d_eq l hex'
  have ex : (y d hP).IsExt (d.x P hP) e'.toRingHom := (WeilDeligneTheory.F.isExt_iff l.1).2 hex'
  have tp : Ld.IsNormPreservingLocalIso e' := by
    have := LocalLanglandsCorrespondence.tr.tp l hD ex
    have q : LocalLanglandsCorrespondence.tr.eqv l hD ex = e' := RingEquiv.ext fun _ => rfl
    rwa [q] at this
  have G := GD d.F d.Q σ h.cst
  have hπ : QuaternionJacquetLanglands.Loc σ _ (π.loc (y d hP).v) := h.jl.2 _
  have r : IsIsomorphicRep (π.loc (y d hP).v) ρ := (((G.2.1 _ _ hπ).2.2.2.1 ρ).1 hl).2
  have c1 : cl ρ = AutomorphicTensorProduct.localComponentClass π (y d hP).v := (LocalHarmonicAnalysis.LinkedSegments.cl_eq_of_rIso hπ.1 r).symm
  refine ⟨e', tp, hD, ex, ?_, ?_⟩
  · have a := tw_cl (x := d.x P hP) (χ.loc (d.placeUnder₈ P hP)) (pR e'.symm.toRingHom ρ)
    have b := pull_cl (x := y d hP) (y := d.x P hP) e'.symm.toRingHom ρ
    exact a.symm.trans (congrArg (tw _) (b.symm.trans (congrArg _ c1)))
  · exact AutomorphicRepresentationsGL.ZelevinskyClassification.good_charTwist ((good_pull_iff tp.symm).2 hl.1) (AutomorphicRepresentationsGL.Hecke.loc_cont χ _)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem tg (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (RS : LocalLanglandsCorrespondence.RecS) (RT : LocalLanglandsCorrespondence.ReciprocityTransport) {χ : Hecke d.K} {π τ e} (s : Spl χ π τ e) :
    d.TwistedLanglandsCharacter π χ P hP = ((supp (cl (x := d.x P hP) τ)).map (LocalLanglandsCorrespondence.wc (d.x P hP))).sum := by
  have gl := I.glob
  have dm2 : dm (AutomorphicTensorProduct.localComponentClass π (y d hP).v) = 2 := (gl d.F 2 π _ two_pos).2.2.2.1
  have hχ : Continuous (χ.loc (d.placeUnder₈ P hP)) := AutomorphicRepresentationsGL.Hecke.loc_cont χ _
  have e1 : supp (cl (x := d.x P hP) τ) = ((supp (AutomorphicTensorProduct.localComponentClass π (y d hP).v)).map (pull e.symm.toRingHom)).map
      (tw (χ.loc (d.placeUnder₈ P hP))) := by
    have p0 : 0 < dm (AutomorphicTensorProduct.localComponentClass π (y d hP).v) := by rw [dm2]; exact two_pos
    have p1 : 0 < dm (pull e.symm.toRingHom (AutomorphicTensorProduct.localComponentClass π (y d hP).v)) := by rw [rank_pull_class s.tp.symm]; exact p0
    rw [s.cl, supp_tw hχ p1, supp_pull s.tp.symm p0]
    rfl
  obtain ⟨sch, hs⟩ := Z (d.x P hP)
  have e2 : ∀ c ∈ supp (AutomorphicTensorProduct.localComponentClass π (y d hP).v), LocalLanglandsCorrespondence.wc (d.x P hP) (tw (χ.loc (d.placeUnder₈ P hP)) (pull e.symm.toRingHom c)) =
      LocalLanglandsCorrespondence.wc (y d hP) c * chQ (d.x P hP) (χ.loc (d.placeUnder₈ P hP)) := fun c hc => by
    have cu := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by rw [dm2]; exact two_pos) c hc
    have cu' := cuspidal_pull_class s.tp.symm cu
    rw [LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_twist Z hs cu' hχ, ← (RT Z).1 _ _ _ (le_y d hP) s.hD s.ex _ cu', pull_symm']
  have e3 : d.TwistedLanglandsCharacter π χ P hP = LocalLanglandsCorrespondence.wI (y d hP) {AutomorphicTensorProduct.cf π two_pos} * chQ (d.x P hP) (χ.loc (d.placeUnder₈ P hP)) := by
    funext g
    simp only [CMQuaternionData.TwistedLanglandsCharacter, Pi.mul_apply]
    by_cases hg : g ∈ (d.x P hP).W
    · rw [restrictConjCharacter_of_mem hg]; simp
    · simp [chQ, subgroupExtendByZero_of_not_mem _ hg]
  have e4 : AutomorphicTensorProduct.isobaricSupport {AutomorphicTensorProduct.cf π two_pos} (y d hP).v = supp (AutomorphicTensorProduct.localComponentClass π (y d hP).v) := by simp [AutomorphicTensorProduct.isobaricSupport]
  rw [e3, LocalLanglandsCorrespondence.rect.isobaricChar_eq_sum_isobaricSupport Z gl RS, e4, e1, Multiset.map_map, Multiset.map_map, ← Multiset.sum_map_mul_right]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun c hc => (e2 c hc).symm)
theorem fin_chi (UR : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) {σ : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 d.F → ℂ)} {χ : Hecke d.K} (c : QuaternionJacquetLanglands.Const d.Q.Γ σ) (p : QuaternionJacquetLanglands.Pair σ χ) : IsOfFinOrder χ.χ :=
  (UR d.F d.K d.C d.Q (fun _ => rfl) d.two σ χ c p).2.2.2.2.2.2.2.1
theorem cUU {x y : Pt} (e : y.K ≃+* x.K) (χ : Chr x) : cU e.symm (cU e χ) = χ := MonoidHom.ext fun u => by
  show χ (Units.map _ (Units.map _ u)) = χ u
  exact congrArg χ (Units.ext (e.apply_symm_apply _))
theorem continuous_cU {x y : Pt} {e : y.K ≃+* x.K} (h : Ld.IsNormPreservingLocalIso e) {χ : Chr x} (hχ : Continuous χ) : Continuous (cU e χ) :=
  hχ.comp (Units.continuous_iff.2 ⟨h.cont.comp Units.continuous_val, h.cont.comp Units.continuous_coe_inv⟩)
theorem tw_ex (I : AutomorphicTensorProduct.In) (UR : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) {σ χ π τ e} (h : d.Tr σ χ π) (s : Spl χ π τ e) :
    ∃ π' : Cusp d.F (Fin 2), π'.Unitary ∧ cl (x := d.x P hP) τ = pull e.symm.toRingHom (AutomorphicTensorProduct.localComponentClass π' (y d hP).v) := by
  have hχ : Continuous (χ.loc (d.placeUnder₈ P hP)) := AutomorphicRepresentationsGL.Hecke.loc_cont χ _
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (fin_chi UR h.cst h.pair)
  let ξ₀ : Chr (y d hP) := cU e (χ.loc (d.placeUnder₈ P hP))
  have c0 : Continuous ξ₀ := continuous_cU s.tp hχ
  have f1 : ∀ b, χ.χ b ^ n = 1 := fun b => by
    have := DFunLike.congr_fun hn b
    simpa using this
  have f0 : ∀ a, ξ₀ a ^ n = 1 := fun a => by
    show (χ.loc (d.placeUnder₈ P hP) _) ^ n = 1
    rw [AutomorphicRepresentationsGL.Hecke.loc_apply]
    exact f1 _
  let ξ : ∀ v : AutomorphicTensorProduct.Pl d.F, Chr (ptV d.F v) := Function.update (fun _ => 1) (y d hP).v ξ₀
  have x0 : ξ (y d hP).v = ξ₀ := Function.update_self _ _ _
  have x1 : ∀ v, v ≠ (y d hP).v → ξ v = 1 := fun v hv => Function.update_of_ne hv _ _
  obtain ⟨μ, fμ, hμ⟩ := AutomorphicTensorProduct.TensorLocalData.glob_S {(y d hP).v} ξ (fun v => by
      rcases eq_or_ne v (y d hP).v with rfl | hv
      · exact (congrArg (fun f : Chr (y d hP) => Continuous f) x0).mpr c0
      · rw [x1 v hv]; exact (continuous_const : Continuous fun _ : (ptV d.F v).Kˣ => (1 : ℂˣ))) (fun v => by
      rcases eq_or_ne v (y d hP).v with rfl | hv
      · exact ⟨n, n0, fun a => (congrArg (fun f : Chr (y d hP) => f a ^ n = 1) x0).mpr (f0 a)⟩
      · exact ⟨1, one_pos, fun a => by rw [x1 v hv]; simp⟩)
  have e1 : lch μ (y d hP).v = ξ₀ := (hμ _ (Finset.mem_singleton_self _)).trans x0
  have G := (I.glob d.F 2 π (y d hP).v two_pos).2.2.2.2.2.2.2.1 μ
  refine ⟨π.tw μ, G.2 (SupportCharacterSeparation.isUnitaryHeckeCharacter_of_finiteOrder fμ) h.jl.1.1, ?_⟩
  have c2 : cU (x := y d hP) (y := d.x P hP) e.symm ξ₀ = χ.loc (d.placeUnder₈ P hP) := cUU e _
  have t := tw_pull (x := y d hP) (y := d.x P hP) (c := e.symm) ξ₀ (AutomorphicTensorProduct.localComponentClass π (y d hP).v)
  rw [c2] at t
  rw [s.cl, G.1, e1]
  exact t.symm
end HilbertGaloisRepresentation.A.At
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Filter CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace HilbertGaloisRepresentation.A.At
variable {d : CMQuaternionData} {P : Ideal Zb} {hP : P.IsMaximal} {τ : Rp (GLv (Fin 2) (d.placeUnder₈ P hP))}
  {e : (y d hP).K ≃+* (d.x P hP).K} {π' : Cusp d.F (Fin 2)}
abbrev cv (hP : P.IsMaximal) (π' : Cusp d.F (Fin 2)) : Cl (y d hP) := cl (x := y d hP) (π'.loc (y d hP).v)
abbrev Tr' (τ : Rp (GLv (Fin 2) (d.placeUnder₈ P hP))) (e : (y d hP).K ≃+* (d.x P hP).K) (π' : Cusp d.F (Fin 2)) : Prop :=
  cl (x := d.x P hP) τ = pull e.symm.toRingHom (cv hP π')
theorem dm_cv_pos (gl : Glob) (π' : Cusp d.F (Fin 2)) : 0 < dm (cv hP π') := by
  have : dm (cv hP π') = 2 := (gl d.F 2 π' (y d hP).v two_pos).2.2.2.1
  rw [this]; exact two_pos
theorem sup_eq (gl : Glob) (tp : Ld.IsNormPreservingLocalIso e) (M : Tr' τ e π') :
    supp (cl (x := d.x P hP) τ) = (supp (cv hP π')).map (pull e.symm.toRingHom) :=
  (congrArg supp M).trans (supp_pull (x := y d hP) (y := d.x P hP) (c := e.symm) tp.symm
    (a := cv hP π') (dm_cv_pos gl π'))
theorem sup_back (gl : Glob) (tp : Ld.IsNormPreservingLocalIso e) (M : Tr' τ e π') {ξ : Fin 2 → Chr (d.x P hP)}
    (hs : supp (cl (x := d.x P hP) τ) = Finset.univ.val.map fun a => BaseChangeAndInduction.ch (ξ a)) :
    supp (cv hP π') = Finset.univ.val.map fun a => BaseChangeAndInduction.ch (cU e (ξ a)) := by
  have h := congrArg (Multiset.map (pull e.toRingHom)) ((sup_eq gl tp M).symm.trans hs)
  rw [Multiset.map_map, Multiset.map_map] at h
  refine ((Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun a _ => (pull_symm' e a).symm)).trans
    (h.trans (Multiset.map_congr rfl fun a _ => pull_character_class (c := e) (ξ a)))
theorem iso (gl : Glob) (tp : Ld.IsNormPreservingLocalIso e) (g : τ.Good) (M : Tr' τ e π') :
    IsIsomorphicRep (Ld.pull e.symm (π'.loc (y d hP).v)) τ :=
  LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ (x := d.x P hP) ((good_pull_iff tp.symm).2 (gl d.F 2 π' _ two_pos).1) g
    ((pull_cl (x := y d hP) (y := d.x P hP) e.symm.toRingHom (π'.loc (y d hP).v)).symm.trans M.symm)
theorem sph_of (gl : Glob) (tp : Ld.IsNormPreservingLocalIso e) (g : τ.Good) (M : Tr' τ e π') (s : (π'.loc (y d hP).v).Sph) : τ.Sph :=
  RamanujanSelberg.CompletionIsometryTransport.sph_iso (iso gl tp g M) (RamanujanSelberg.CompletionIsometryTransport.sph_pull tp.symm s)
theorem sph_to (gl : Glob) (tp : Ld.IsNormPreservingLocalIso e) (g : τ.Good) (M : Tr' τ e π') (s : τ.Sph) : (π'.loc (y d hP).v).Sph :=
  RamanujanSelberg.CompletionIsometryTransport.sph_iso (RamanujanSelberg.CompletionIsometryTransport.pp (c := e.symm) _)
    (RamanujanSelberg.CompletionIsometryTransport.sph_pull tp (RamanujanSelberg.CompletionIsometryTransport.sph_iso (AutomorphicRepresentationsGL.ZelevinskyClassification.sy (iso gl tp g M)) s))
theorem nu_y (z : ℂ) : nu (ptV d.F (y d hP).v) z = nu (y d hP) z := UnitarySimilitudeShimura.FromSplitPrimes.normPowCharacter_placeBelow_eq hP z
theorem sup_y {Z : Multiset ℂ}
    (h : supp (AutomorphicTensorProduct.localComponentClass π' (y d hP).v) = Z.map fun z => BaseChangeAndInduction.ch (nu (ptV d.F (y d hP).v) z)) :
    supp (cv hP π') = Z.map fun z => BaseChangeAndInduction.ch (nu (y d hP) z) := by
  simp only [nu_y] at h
  exact h
theorem y_sup {Z : Multiset ℂ} (h : supp (cv hP π') = Z.map fun z => BaseChangeAndInduction.ch (nu (y d hP) z)) :
    supp (AutomorphicTensorProduct.localComponentClass π' (y d hP).v) = Z.map fun z => BaseChangeAndInduction.ch (nu (ptV d.F (y d hP).v) z) := by
  simp only [nu_y]
  exact h
theorem small_tr (I : AutomorphicTensorProduct.In) (tp : Ld.IsNormPreservingLocalIso e) (M : Tr' τ e π') (un : π'.Unitary) {ξ : Fin 2 → Chr (d.x P hP)}
    (hc : ∀ a, Continuous (ξ a)) (hs : supp (cl (x := d.x P hP) τ) = Finset.univ.val.map fun a => BaseChangeAndInduction.ch (ξ a))
    (hun : ∀ a b, ξ a ≠ ξ b * nu _ 1) (a : Fin 2) : UnitarySimilitudeShimura.FromSplitPrimes.Small _ (ξ a) := by
  have hs' := sup_back I.glob tp M hs
  have hun' : ∀ a b, cU e (ξ a) ≠ cU e (ξ b) * nu (y d hP) 1 := fun a b h => hun a b (by
    have t := congrArg (cU (x := y d hP) (y := d.x P hP) e.symm) h
    have t2 : cU (x := y d hP) (y := d.x P hP) e.symm (cU e (ξ b) * nu (y d hP) 1) =
        cU e.symm (cU e (ξ b)) * cU e.symm (nu (y d hP) 1) := rfl
    rw [t2, cUU, cUU, nu_pull tp.symm] at t
    exact t)
  obtain ⟨t, ht, hb⟩ := UnitarySimilitudeShimura.FromSplitPrimes.small_of_cuspidal_support I two_pos un hP (ξ := fun a => cU e (ξ a)) (fun a => continuous_cU tp (hc a)) hs' hun' a
  refine ⟨t, ht, fun u => ?_⟩
  have h1 := hb (Units.map e.symm.toRingHom.toMonoidHom u)
  have h2 : cU e (ξ a) (Units.map e.symm.toRingHom.toMonoidHom u) = ξ a u :=
    congrArg (ξ a) (Units.ext (e.apply_symm_apply _))
  have h3 := DFunLike.congr_fun (nu_pull (x := y d hP) (y := d.x P hP) (c := e.symm) tp.symm (t : ℂ)) u
  have h4 : (nu (y d hP) (t : ℂ)) (Units.map e.symm.toRingHom.toMonoidHom u) = nu (d.x P hP) (t : ℂ) u := h3
  simp only [h2] at h1
  rw [h1, h4]
theorem sph_z (I : AutomorphicTensorProduct.In) (tp : Ld.IsNormPreservingLocalIso e) (g : τ.Good) (M : Tr' τ e π') {z : Fin 2 → ℂ}
    (hs : supp (cl (x := d.x P hP) τ) = Finset.univ.val.map fun a => BaseChangeAndInduction.ch (nu (d.x P hP) (z a)))
    (hb : ∀ a, |(z a).re| < 1 / 2) : τ.Sph := by
  have gl := I.glob
  have h1 := sup_back gl tp M hs
  simp only [nu_pull tp] at h1
  have h2 : supp (cv hP π') = (Finset.univ.val.map z).map fun w => BaseChangeAndInduction.ch (nu (y d hP) w) :=
    h1.trans (Multiset.map_map _ _ _).symm
  refine sph_of gl tp g M ((gl d.F 2 π' _ two_pos).2.2.2.2.2.2.2.2.2.2.1 _ (y_sup h2) fun a ha b hb' => ?_).1
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hb'
  have := hb i
  have := hb j
  rw [Complex.sub_re, abs_lt]
  rw [abs_lt] at *
  constructor <;> linarith
theorem abs_lt_half_of_sq_lt {q r : ℝ} (h : 1 < q) (a : (q ^ (-r)) ^ 2 < q) (b : ((q ^ (-r))⁻¹) ^ 2 < q) : |r| < 1 / 2 := by
  have c0 : 0 < q := by linarith
  have e1 : (q ^ (-r)) ^ 2 = q ^ (-2 * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul c0.le]; congr 1; push_cast; ring
  have e2 : ((q ^ (-r))⁻¹) ^ 2 = q ^ (2 * r) := by
    rw [← Real.rpow_neg c0.le, ← Real.rpow_natCast, ← Real.rpow_mul c0.le]; congr 1; push_cast; ring
  rw [e1] at a
  rw [e2] at b
  have a' := (Real.rpow_lt_rpow_left_iff h).1 (a.trans_eq (Real.rpow_one q).symm)
  have b' := (Real.rpow_lt_rpow_left_iff h).1 (b.trans_eq (Real.rpow_one q).symm)
  rw [abs_lt]; constructor <;> linarith
theorem map_nu (tp : Ld.IsNormPreservingLocalIso e) (Z : Multiset ℂ) : (Z.map fun z => BaseChangeAndInduction.ch (nu (y d hP) z)).map (pull e.symm.toRingHom) =
    Z.map fun z => BaseChangeAndInduction.ch (nu (d.x P hP) z) := by
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  show pull e.symm.toRingHom (BaseChangeAndInduction.ch (nu (y d hP) z)) = _
  rw [pull_character_class (c := e.symm), nu_pull tp.symm]
theorem mf2 {α : Type} (f : Fin 2 → α) : Finset.univ.val.map f = {f 0, f 1} := rfl
theorem sph_ex (I : AutomorphicTensorProduct.In) (tp : Ld.IsNormPreservingLocalIso e) (g : τ.Good) (M : Tr' τ e π') (un : π'.Unitary) (S : τ.Sph) :
    ∃ z : Fin 2 → ℂ, supp (cl (x := d.x P hP) τ) = Finset.univ.val.map (fun a => BaseChangeAndInduction.ch (nu (d.x P hP) (z a))) ∧
      ∀ a, |(z a).re| < 1 / 2 := by
  have gl := I.glob
  have S' := sph_to gl tp g M S
  obtain ⟨Z, e1, e2⟩ := SupportCharacterSeparation.sat_ex gl π' two_pos S'
  have c : Z.card = 2 := by
    have := sat_card gl π' two_pos S'
    rwa [e1, Multiset.card_map] at this
  have B := ((I.exp d.F 2 π' (y d hP).v two_pos un).1 S').1
  have bd : ∀ z ∈ Z, |z.re| < 1 / 2 := fun z hz => by
    obtain ⟨b1, b2⟩ := B _ (e1 ▸ Multiset.mem_map_of_mem (fun z => (SymplecticTransfer.qv (y d hP).v : ℂ) ^ (-z)) hz)
    rw [norm_inv] at b2
    rw [AutomorphicTensorProduct.norm_q] at b1 b2
    exact abs_lt_half_of_sq_lt (SymplecticTransfer.one_lt_residueCard₇ _) (by simpa using b1) (by simpa using b2)
  obtain ⟨z0, z1, rfl⟩ := Multiset.card_eq_two.1 c
  refine ⟨![z0, z1], ?_, fun a => bd _ ?_⟩
  · refine (sup_eq gl tp M).trans ?_
    rw [sup_y e2, map_nu tp]
    rfl
  · fin_cases a <;> simp
theorem sat_z (I : AutomorphicTensorProduct.In) (tp : Ld.IsNormPreservingLocalIso e) (g : τ.Good) (M : Tr' τ e π') (S : τ.Sph) {z : Fin 2 → ℂ}
    (hs : supp (cl (x := d.x P hP) τ) = Finset.univ.val.map fun a => BaseChangeAndInduction.ch (nu (d.x P hP) (z a))) :
    AutomorphicTensorProduct.sat τ = Finset.univ.val.map fun a => ((GaloisComparison.qq d.K P : ℕ) : ℂ) ^ (-z a) := by
  have gl := I.glob
  have S' := sph_to gl tp g M S
  obtain ⟨⟨α, ha, sa⟩, Z, e1, e2⟩ := (gl d.F 2 π' (y d hP).v two_pos).2.2.2.2.2.2.2.2.2.1 S'
  have hτ : HeckeM τ α := RamanujanSelberg.CompletionIsometryTransport.heckeEigenvalues_of_iso (iso gl tp g M) (RamanujanSelberg.CompletionIsometryTransport.heckeEigenvalues_pullback tp.symm ha)
  have st : AutomorphicTensorProduct.sat τ = ms α := by
    have ex : ∃ t, ∃ α, HeckeM τ α ∧ t = ms α := ⟨_, α, hτ, rfl⟩
    obtain ⟨β, hβ, e⟩ := Classical.epsilon_spec ex
    have := RankinSelbergTheory.GammaVerticalStrips.satakeMultiset_twist_absDet hβ g.1 hτ g.1 (LinearEquiv.refl ℂ _) 0 fun g y => by simp
    exact e.trans (by simpa using this)
  have h1 := sup_back gl tp M hs
  simp only [nu_pull tp] at h1
  have h2 : supp (cv hP π') = (Finset.univ.val.map z).map fun w => BaseChangeAndInduction.ch (nu (y d hP) w) :=
    h1.trans (Multiset.map_map _ _ _).symm
  have q := map_cpow_neg_eq_of_map_unramified_eq (e2.symm.trans (y_sup h2))
  have hq : ((SymplecticTransfer.qv (y d hP).v : ℝ) : ℂ) = ((GaloisComparison.qq d.K P : ℕ) : ℂ) := by
    have h' : GaloisComparison.qq d.K P = Ideal.absNorm (d.placeUnder₈ P hP).asIdeal := BaseChangeAndInduction.q_pt (d.x P hP)
    rw [tp.q, h']
    simp [SymplecticTransfer.qv]
    rfl
  rw [st, ← sa, e1, q, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => by simp only [Function.comp]; rw [hq]
end HilbertGaloisRepresentation.A.At
namespace HilbertGaloisRepresentation.A
open At
set_option backward.isDefEq.respectTransparency false in
theorem splitPlaceLocalDictionary_holds (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (RS : LocalLanglandsCorrespondence.RecS) (RT : LocalLanglandsCorrespondence.ReciprocityTransport) (GD : QuaternionJacquetLanglands.QuaternionFixedVectorGlobalization) (UR : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) : SplitPlaceLocalDictionary := by
  intro d σ χ π P hP τ h _ hτ
  obtain ⟨e, s⟩ := spl GD h hτ
  obtain ⟨π', un, M0⟩ := tw_ex I UR h s
  have M : Tr' τ e π' := M0
  have T := tg I Z RS RT s
  obtain ⟨sch, hs⟩ := Z (d.x P hP)
  have p : 0 < dm (cl (x := d.x P hP) τ) := by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card s.good]; simp
  refine ⟨T, fun ξ hc => ⟨⟨fun e1 => ?_, fun e1 => ?_⟩, fun e1 hun a => small_tr I s.tp M un hc e1 hun a⟩,
    fun z e1 hb => sph_z I s.tp s.good M e1 hb, fun S => ?_, fun z S e1 => sat_z I s.tp s.good M S e1⟩
  · rw [T, e1, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs (hc a))
  · refine CMBaseChange.weilCharacter_injective LocalLanglandsCorrespondence.galA Z (fun a m => LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp p a m) (fun a m => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
      exact cuspidal_charClass (hc i)
    · refine T.symm.trans (e1.trans ?_)
      show _ = (Multiset.map _ (Multiset.map _ _)).sum
      rw [Multiset.map_map]
      exact (congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs (hc a))).symm
  · obtain ⟨z, a, b⟩ := sph_ex I s.tp s.good M un S
    exact ⟨z, a, b⟩
theorem aeS (GD : QuaternionJacquetLanglands.QuaternionFixedVectorGlobalization) (UR : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) : AeS := by
  intro d σ χ c p
  have G := GD d.F d.Q σ c
  obtain ⟨ρ0, h0, h1⟩ := G.1
  have a1 : ∀ᶠ w : Pl d.K in cofinite, (ρ0 (AutomorphicTensorProduct.und d.le w)).Sph := BaseChangeAndInduction.eventually_placeUnder h1
  have a2 : ∀ᶠ w : Pl d.K in cofinite, χ.Unr w := BaseChangeAndInduction.eta_unr_ae χ
  filter_upwards [a1, a2] with w s1 s2 τ hτ
  obtain ⟨v, e, ρ, hex, hl, rfl⟩ := hτ
  obtain rfl : AutomorphicTensorProduct.und d.le w = v := BaseChangeAndInduction.placeUnder_eq_of_splE hex
  have l := BaseChangeAndInduction.pointUnder_le d.le w
  let e' : (BaseChangeAndInduction.ptU d.le w).K ≃+* (ptV d.K w).K := e
  have hex' : F.Ex (WeilDeligneTheory.F.inc l.1) e'.toRingHom := hex
  have hD := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.d_eq l hex'
  have tp : Ld.IsNormPreservingLocalIso e' := BaseChangeAndInduction.of_splE (f := WeilDeligneTheory.F.inc l.1) hex' (LocalLanglandsCorrespondence.tr.residueCard_eq_of_decomposition_eq₂ l hD)
  obtain ⟨y0, n0, fx⟩ := RamanujanSelberg.CompletionIsometryTransport.sph_pull tp.symm
    (RamanujanSelberg.CompletionIsometryTransport.sph_iso (((G.2.1 _ _ (h0 _)).2.2.2.1 ρ).1 hl).2 s1)
  refine ⟨y0, n0, fun k hk => ?_⟩
  have u : χ.loc w (Matrix.GeneralLinearGroup.det k) = 1 := s2 _ (SymplecticTransfer.norm_det_integralGLSubgroup hk)
  show ((χ.loc w (Matrix.GeneralLinearGroup.det k) : ℂˣ) : ℂ) • _ = y0
  rw [u, Units.val_one, one_smul]
  exact fx k hk
end HilbertGaloisRepresentation.A
end
end
