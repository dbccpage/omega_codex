import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.ParameterWeights
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.UnramifiedPrincipalSeries
import Gln.Functoriality.SmallRank.LFunctions.ExteriorSquare.GlobalIntegral
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.ArtinOverTowers
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A.UnitaryCuspFormDual
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {n : ℕ}
theorem cc_unit {π : Cusp k (Fin n)} {ω : Hecke k} (h : π.IsCC ω) (u : π.Unitary) : ω.cusp.Unitary := by
  obtain ⟨s, s0, hs⟩ := u
  obtain ⟨φ, p, g, q⟩ := π.exists_ne
  have := (h φ p _ g).symm.trans (hs φ p 1 g)
  refine Hecke.unitary_of ω ?_
  rw [mul_left_injective₀ q this, Complex.norm_exp]; simp [s0]
theorem sph_cc (G : BaseChangeAndInduction.Glob) {π : Cusp k (Fin n)} (hn : 0 < n) {ω : Hecke k} (h : π.IsCC ω) (v : AutomorphicTensorProduct.Pl k) (s : (π.loc v).Sph) :
    (ω.cusp.loc v).Sph ∧ sat (ω.cusp.loc v) = {(sat (π.loc v)).prod} := by
  obtain ⟨t, a, b⟩ := BaseChangeAndInduction.LocalBaseChange₃.cc_sph G (cf π hn) v s
  have L := (LocalCoefficients.locF_holds k n π v).2.2.2.2.2.1 _ h
  have e := (BaseChangeAndInduction.cc_cl (x := ptV k v) (LocalCoefficients.locF_holds k n π v).1.1 L).symm
  have e' : BaseChangeAndInduction.lch ω v = BaseChangeAndInduction.nu _ t := e.trans a
  obtain ⟨s', e2⟩ := BaseChangeAndInduction.QuadraticCharacterInduction.sat_hecke G ω v e'
  exact ⟨s', e2.trans (by rw [b])⟩
theorem sat_char (G : BaseChangeAndInduction.Glob) (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) (s : (χ.cusp.loc v).Sph) :
    sat (χ.cusp.loc v) = {(BaseChangeAndInduction.lch χ v (SymplecticTransfer.unif v) : ℂ)} := by
  obtain ⟨t, a, -⟩ := BaseChangeAndInduction.LocalBaseChange₃.cc_sph G (cf χ.cusp one_pos) v s
  have L := (LocalCoefficients.locF_holds k 1 χ.cusp v).2.2.2.2.2.1 _ χ.isChar.isCentralCharacter_of_isChar
  have e := (BaseChangeAndInduction.cc_cl (x := ptV k v) (LocalCoefficients.locF_holds k 1 χ.cusp v).1.1 L).symm
  have e' : BaseChangeAndInduction.lch χ v = BaseChangeAndInduction.nu _ t := e.trans a
  rw [(BaseChangeAndInduction.QuadraticCharacterInduction.sat_hecke G χ v e').2, e']
  exact congrArg _ (BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif (x := ptV k v) t).symm
theorem exp_eq {a b : ℂ} (h : ∀ t : ℝ, Complex.exp (t * a) = Complex.exp (t * b)) : a = b := by
  have d : ∀ c : ℂ, HasDerivAt (fun t : ℝ => Complex.exp (t * c)) c 0 := fun c => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const c).cexp
  exact (d a).unique ((funext h : (fun t : ℝ => Complex.exp (t * a)) = _) ▸ d b)
theorem holomorphicExponents_dual (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    pz (restrictRealParameterToComplex (SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) φ)) = (pz (restrictRealParameterToComplex φ)).map (-·) := by
  induction φ using Multiset.induction_on with
  | empty => simp [pz, restrictRealParameterToComplex, SymmetricPowerDeduction.Loc.dualP]
  | cons a φ ih =>
    have e : ∀ ψ : Multiset (SymmetricPowerDeduction.RI × ℝ), ∀ b, pz (restrictRealParameterToComplex (b ::ₘ ψ)) = pz (restrictRealParameterToComplex {b}) + pz (restrictRealParameterToComplex ψ) := fun ψ b => by
      simp [pz, restrictRealParameterToComplex, Multiset.cons_bind]
    have d : SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) (a ::ₘ φ) = (WeilDeligneTheory.locR.dual a.1, -a.2) ::ₘ SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) φ := by
      simp [SymmetricPowerDeduction.Loc.dualP]
    rw [d, e, e _ a, ih, Multiset.map_add]
    congr 1
    obtain ⟨⟨c, t⟩ | ⟨c, t⟩, x⟩ := a
    · simp [pz, restrictRealParameterToComplex, WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dual]; ring
    · simp only [pz, restrictRealParameterToComplex, WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dual]
      simp [Multiset.insert_eq_cons]
      have h1 : ∀ a b a' b' : ℂ, a = b' → b = a' → a ::ₘ ({b} : Multiset ℂ) = a' ::ₘ {b'} := fun a b a' b' h h' => by
        subst h h'; exact Multiset.pair_comm _ _
      exact h1 _ _ _ _ (by ring) (by ring)
theorem inf_dual (π : Cusp k (Fin n)) (τ : k →+* ℂ) : π.dual.inf τ = (π.inf τ).map (-·) := by
  simp only [Cusp.inf]
  split_ifs with hr hc
  · rw [((LocalCoefficients.locInf k n π).1 _).2.1]; exact holomorphicExponents_dual _
  · rw [((LocalCoefficients.locInf k n π).2 _).2.1]
    simp only [pz, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by push_cast; ring
  · rw [((LocalCoefficients.locInf k n π).2 _).2.1]
    simp only [antiholomorphicExponents, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by push_cast; ring
theorem holomorphicExponents_sum (φ : Multiset (ℤ × ℂ)) : (pz φ).sum = (φ.map (·.2)).sum + (((φ.map (·.1)).sum : ℤ) : ℂ) / 2 := by
  induction φ using Multiset.induction_on with
  | empty => simp [pz]
  | cons a φ ih => simp only [pz, Multiset.map_cons, Multiset.sum_cons] at ih ⊢; rw [ih]; push_cast; ring
theorem antiholomorphicExponents_sum (φ : Multiset (ℤ × ℂ)) : (antiholomorphicExponents φ).sum = (φ.map (·.2)).sum - (((φ.map (·.1)).sum : ℤ) : ℂ) / 2 := by
  induction φ using Multiset.induction_on with
  | empty => simp [antiholomorphicExponents]
  | cons a φ ih => simp only [antiholomorphicExponents, Multiset.map_cons, Multiset.sum_cons] at ih ⊢; rw [ih]; push_cast; ring
theorem inf_cc {π : Cusp k (Fin n)} {ω : Hecke k} (h : π.IsCC ω) (τ : k →+* ℂ) : ω.cusp.inf τ = {(π.inf τ).sum} := by
  have co : ∀ w : CP k, ω.cusp.parC w = {(((π.parC w).map (·.1)).sum, ((π.parC w).map (·.2)).sum)} := fun w =>
    ω.complexParam_cusp_eq LocalCoefficients.locInf w _ _ fun z => by
      rw [← ((LocalCoefficients.locInf k n π).2 w).2.2.2 ω h z, ← AutomorphicRepresentationsGL.hecke_det_complexInclusion]
  simp only [Cusp.inf]
  split_ifs with hr hc
  · obtain ⟨e, t, x, hx⟩ := AutomorphicRepresentationsGL.char_real _ (ω.re_cont ⟨_, hr⟩)
    have P := LocalCoefficients.Det.parR_pos ((Units.coeHom ℂ).comp (ω.re ⟨_, hr⟩)) (fun φ m z g => by
      rw [AutomorphicRepresentationsGL.Loc.jR_scalar_eq_scA_detA, AutomorphicRepresentationsGL.Loc.mul_adelicScalar_comm, h φ m]
      rw [LocalCoefficients.Det.dR1]; rfl) ((((LocalCoefficients.locInf k n π).1 ⟨_, hr⟩).1 _).2 rfl)
    rw [ω.parR_cusp LocalCoefficients.locInf _ e t x hx]
    have : ((x : ℂ) + t * Complex.I) = (pz (restrictRealParameterToComplex (π.parR ⟨_, hr⟩))).sum := exp_eq fun r => by
      rw [← P r]
      show _ = (ω.re _ _ : ℂ)
      rw [hx, chR, sign_pos (by simpa using Real.exp_pos r), Units.val_mk0, abs_of_pos (Real.exp_pos r),
        Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp]
      simp
    simp [pz, restrictRealParameterToComplex, this]
  · rw [co, holomorphicExponents_sum]; simp [pz]
  · rw [co, antiholomorphicExponents_sum]; simp [antiholomorphicExponents]
theorem inf_one (τ : k →+* ℂ) : (Hecke.one k).cusp.inf τ = {0} := by
  have co : ∀ w : CP k, (Hecke.one k).cusp.parC w = {(0, 0)} := fun w =>
    (Hecke.one k).complexParam_cusp_eq LocalCoefficients.locInf w _ _ fun z => by simp [chC, Hecke.co, Hecke.one]
  simp only [Cusp.inf]
  split_ifs with hr hc
  · rw [AutomorphicRepresentationsGL.parR_one LocalCoefficients.locInf]; simp [pz, restrictRealParameterToComplex]
  · rw [co]; simp [pz]
  · rw [co]; simp [antiholomorphicExponents]
end CyclicBaseChange.A.UnitaryCuspFormDual
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open UnitaryCuspFormDual
theorem dual_cusp_form_properties : Dua := by
  intro k _
  have G : BaseChangeAndInduction.Glob := AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds
  have E : BaseChangeAndInduction.LocalExponentBounds := AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨n, π⟩, hn, u⟩
    have hn' : 0 < n := hn
    refine ⟨⟨⟨n, π.dual⟩, hn, RankinSelbergTheory.EqualRankIntegral.dual_unit u⟩, rfl, fun v => ⟨⟨fun s => ?_, fun s => (BaseChangeAndInduction.UnitarityOfLifts.sat_dual G E π hn u v s).1⟩,
      fun s => (BaseChangeAndInduction.UnitarityOfLifts.sat_dual G E π hn u v s).2⟩, fun τ => inf_dual π τ⟩
    have := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual G E π.dual hn (RankinSelbergTheory.EqualRankIntegral.dual_unit u) v s).1
    rwa [π.dual_dual] at this
  · rintro ⟨⟨n, π⟩, hn, u⟩
    obtain ⟨ω, c⟩ := π.exists_cc
    exact ⟨⟨⟨1, ω.cusp⟩, one_pos, cc_unit c u⟩, rfl, fun v s => sph_cc G hn c v s, fun τ => inf_cc c τ⟩
  · exact ⟨fun v => AutomorphicTensorProduct.one_sat G v, fun τ => inf_one τ, rfl⟩
  · rintro ⟨⟨n, π⟩, hn, u⟩ h
    obtain rfl : n = 1 := h
    obtain ⟨χ, c⟩ := π.exists_cc
    obtain rfl : π = χ.cusp := Subtype.ext c.isChar
    refine ⟨χ, χ.unitary_iff.1 u, ?_⟩
    filter_upwards [(G k 1 χ.cusp (Classical.arbitrary _) one_pos).2.2.2.2.2.2.2.2.2.2.2.2] with v s
    exact sat_char G χ v s
  · rintro ⟨⟨n, π⟩, hn, u⟩ χ hχ
    have T := (G k n π (Classical.arbitrary _) hn).2.2.2.2.2.2.2.1 χ
    refine ⟨⟨⟨n, π.tw χ⟩, hn, T.2 hχ u⟩, rfl, ?_⟩
    filter_upwards [(G k n π (Classical.arbitrary _) hn).2.2.2.2.2.2.2.2.2.2.2.2,
      (G k n (π.tw χ) (Classical.arbitrary _) hn).2.2.2.2.2.2.2.2.2.2.2.2] with v s s'
    refine (BaseChangeAndInduction.SupportCharacterSeparation.sat_tw G π hn χ s s').trans (Multiset.map_congr rfl fun a _ => mul_comm _ _)
end CyclicBaseChange.A
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
namespace TraceIntegralityDifferent
variable {k : Fld} [NumberField k]
theorem isobaricSupport_singleton (a : CF k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport {a} v = supp (localComponentClass a.f v) := by simp [isobaricSupport]
theorem fixC_mono' (lc : CuspidalClassCharacterExponents) {x : Pt} {ψ} (g : GoodPsi x ψ) {a : Cl x} {l l' : ℕ} (h : ClassHasCongruenceFixedVector a l) (e : l ≤ l') : ClassHasCongruenceFixedVector a l' :=
  (lc x ψ g).2.2.1 a l l' h e
theorem sz_mono (lc : CuspidalClassCharacterExponents) {x : Pt} {ψ} (g : GoodPsi x ψ) {S : Multiset (Cl x)} {l l' : ℕ} (h : AllHaveCongruenceFixedVector S l) (e : l ≤ l') : AllHaveCongruenceFixedVector S l' :=
  fun a m => fixC_mono' lc g (h a m) e
theorem good_psi (I : AutomorphicTensorProduct.In) (a : CF k) (v : AutomorphicTensorProduct.Pl k) : GoodPsi (ptV k v) (ψv v) := (I.glob k a.rk a.f v a.2).2.2.1
theorem hasControlledRamification_mono₂ (I : AutomorphicTensorProduct.In) (lc : CuspidalClassCharacterExponents) {S : Finset (AutomorphicTensorProduct.Pl k)} {l l' : AutomorphicTensorProduct.Pl k → ℕ} {μ μ' : (k →+* ℂ) → ℝ} {π : CF k}
    (h1 : ∀ v, l v ≤ l' v) (h2 : ∀ τ, μ τ ≤ μ' τ) (h : HasControlledRamification S l μ π) : HasControlledRamification S l' μ' π :=
  ⟨h.1, h.2.1, fun v hv => sz_mono lc (good_psi I π v) (h.2.2.1 v hv) (h1 v),
    fun τ z hz => (h.2.2.2 τ z hz).trans (h2 τ)⟩
theorem hasControlledRamification_dual (I : AutomorphicTensorProduct.In) (lc : CuspidalClassCharacterExponents) {S : Finset (AutomorphicTensorProduct.Pl k)} {l : AutomorphicTensorProduct.Pl k → ℕ} {μ : (k →+* ℂ) → ℝ} {π : CF k}
    (h : HasControlledRamification S l μ π) : HasControlledRamification S l μ (du π) := by
  obtain ⟨u, s, z, m⟩ := h
  refine ⟨RankinSelbergTheory.EqualRankIntegral.dual_unit u, fun v hv => (AutomorphicTensorProduct.sat_dual I.glob I.exp π.2 u (s v hv)).1, fun v hv => ?_, fun τ y hy => ?_⟩
  · obtain ⟨-, -, gp, d, -, e, -⟩ := I.glob k π.rk π.f v π.2
    have hd : 0 < dm (localComponentClass π.f v) := by rw [d]; exact π.2
    have e2 : isobaricSupport {du π} v = (isobaricSupport {π} v).map mirrorClass := by
      rw [isobaricSupport_singleton, isobaricSupport_singleton]
      show supp (localComponentClass π.f.dual v) = _
      rw [e, support_classDual hd]
    rw [e2]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    have hb' : b ∈ supp (localComponentClass π.f v) := by rwa [isobaricSupport_singleton] at hb
    exact (lc _ _ gp).2.2.2.1 b (l v) (allCuspidal_support hd b hb') (z v hv b hb)
  · have e : (du π).f.inf τ = (π.f.inf τ).map (-·) := CyclicBaseChange.A.UnitaryCuspFormDual.inf_dual π.f τ
    rw [e] at hy
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hy
    simpa using m τ w hw
theorem hasControlledRamification_one (I : AutomorphicTensorProduct.In) (lc : CuspidalClassCharacterExponents) (S : Finset (AutomorphicTensorProduct.Pl k)) (l : AutomorphicTensorProduct.Pl k → ℕ) (μ : (k →+* ℂ) → ℝ) (h0 : ∀ τ, 0 ≤ μ τ) :
    HasControlledRamification S l μ (TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)) := by
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  refine ⟨(UC.one k).2.2, fun v _ => (AutomorphicTensorProduct.one_sat I.glob v).1, fun v _ => ?_, fun τ z hz => ?_⟩
  · have gp := good_psi I (TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)) v
    have e : isobaricSupport {TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)} v = {ch 1} := by
      rw [isobaricSupport_singleton]
      show supp (localComponentClass (Hecke.one k).cusp v) = _
      rw [localClass_hecke_one_eq_nu_zero, BaseChangeAndInduction.nu_zero]; exact (cuspidal_charClass continuous_const).supp
    rw [e]
    intro a ha
    obtain rfl := Multiset.mem_singleton.1 ha
    have c0 : cond (ptV k v) 1 = 0 := Nat.sInf_eq_zero.2 (Or.inl fun u _ _ => rfl)
    have := (lc _ _ gp).2.2.2.2.2 1 continuous_const
    rw [c0] at this
    exact fixC_mono' lc gp this (Nat.zero_le _)
  · have e : (TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)).f.inf τ = {0} := CyclicBaseChange.A.UnitaryCuspFormDual.inf_one τ
    rw [e] at hz
    obtain rfl := Multiset.mem_singleton.1 hz
    simpa using h0 τ
theorem sph_fix {π : CF k} {v : AutomorphicTensorProduct.Pl k} (s : (π.f.loc v).Sph) : HasCongruenceFixedVector (x := ptV k v) (π.f.loc v) 0 := by
  obtain ⟨y, y0, e⟩ := s
  exact ⟨y, y0, fun g hg => e g (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ (BaseChangeAndInduction.S1.lvl_K (k := 0) (by simpa using hg)))⟩
end TraceIntegralityDifferent
end CyclicBaseChange.L
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open TraceIntegralityDifferent
theorem rSF (I : AutomorphicTensorProduct.In) : RankinSelbergFunctionsExist := by
  intro k _ S a b ua ub sp hd
  refine ⟨fun v hv => pairParameter_dual_eq_tensor_inv I a b ub v (sp v hv).2, ?_⟩
  obtain ⟨α, h1⟩ := hecke_data I S a.2 a.f fun v hv => (sp v hv).1
  have sd : ∀ v ∉ S, (b.f.dual.loc v).Sph := fun v hv => (AutomorphicTensorProduct.sat_dual I.glob I.exp b.2 ub (sp v hv).2).1
  obtain ⟨β, h2⟩ := hecke_data I S b.2 b.f.dual sd
  have P := I.part k a.rk b.rk a.f b.f.dual S α β a.2 b.2 ua ub.dual h1 h2
  by_cases e : a = b
  · subst e
    simp only [if_true]
    obtain ⟨f, L, df, pf, hL, nz, e⟩ := P.2 0 ⟨rfl, by simp [RankinSelbergTheory.GammaVerticalStrips.tw_zero]⟩
    refine ⟨f, ⟨df, pf, fun s hs => ⟨L s, prod_of h1 h2 hL s hs, ?_⟩⟩, nz⟩
    rw [e s hs]
    simp
  · simp only [if_neg e]
    have nd := hd.resolve_left e
    obtain ⟨L, dL, pL, hL, nz⟩ := P.1 nd
    refine ⟨L, ⟨dL, pL, fun s hs => ⟨L s, prod_of h1 h2 hL s hs, by simp⟩⟩, nz⟩
theorem disc : Disc := by
  intro k _
  have hfin : {v : AutomorphicTensorProduct.Pl k | nPsi (ptV k v) (psi (ptV k v)) ≠ 0}.Finite := by
    have := psi'.ae k
    exact Filter.eventually_cofinite.1 this
  refine ⟨hfin.toFinset, fun v hv => ?_, fun v hv => ?_, ?_⟩
  · simpa using hv
  · have : nPsi (ptV k v) (psi (ptV k v)) ≠ 0 := by simpa using hv
    exact Int.natAbs_pos.2 this
  · set T := hfin.toFinset
    have d : ∏ v ∈ T, v.asIdeal ^ cψ (ψv v) ∣ differentIdeal ℤ (𝓞 k) := by
      refine Finset.prod_dvd_of_coprime (fun v _ w _ h => ?_) fun v _ => dvd_diff (ptV k v)
      have hm : IsCoprime v.asIdeal w.asIdeal := by
        have := v.isMaximal
        have := w.isMaximal
        exact Ideal.isCoprime_of_isMaximal fun e => h (HeightOneSpectrum.ext e)
      exact hm.pow
    have n0 : Ideal.absNorm (differentIdeal ℤ (𝓞 k)) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact differentIdeal_ne_bot
    have l := Nat.le_of_dvd (Nat.pos_of_ne_zero n0) (map_dvd Ideal.absNorm d)
    rw [NumberField.absNorm_differentIdeal (K := k) (𝒪 := 𝓞 k), map_prod] at l
    have l' : ((∏ v ∈ T, Ideal.absNorm (v.asIdeal ^ cψ (ψv v)) : ℕ) : ℝ) ≤ (((discr k).natAbs : ℕ) : ℝ) := by exact_mod_cast l
    have e2 : (((discr k).natAbs : ℕ) : ℝ) = |(discr k : ℝ)| := by
      rw [Nat.cast_natAbs]; simp
    rw [e2] at l'
    refine le_trans (le_of_eq ?_) l'
    push_cast
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_pow]
    simp [SymplecticTransfer.qv]
theorem conductorControlBasic_of (I : AutomorphicTensorProduct.In) (ls : GenericFixedVectorLevelBound) (lc : CuspidalClassCharacterExponents) : ConductorControlBasic := by
  intro n
  by_cases hn : 0 < n
  · obtain ⟨C, hC⟩ := ls n hn
    refine ⟨C, fun k _ S l μ π e h0 => ?_⟩
    refine ⟨fun u s f m => ⟨u, s, fun v hv => ?_, m⟩, hasControlledRamification_dual I lc, hasControlledRamification_one I lc S l μ h0,
      fun l' μ' a b h => hasControlledRamification_mono₂ I lc a b h, fun v _ s => sph_fix s⟩
    obtain ⟨⟨r, p⟩, hr⟩ := π
    obtain rfl : r = n := e
    obtain ⟨g, ge, gp, -⟩ := I.glob k r p v hr
    rw [isobaricSupport_singleton]
    exact hC _ _ _ _ gp g ge (f v hv)
  · refine ⟨0, fun k _ S l μ π e => ?_⟩
    exact absurd (e ▸ π.2) hn
end CyclicBaseChange.L
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.FormModelCorrespondence
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open ArtinSatoTate (sa)
theorem b1' (h : BumpFriedbergIntegral.B1) (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (χ : Hecke K) (hn : 0 < n)
    (u : π.Unitary) (hc : BumpFriedbergIntegral.IsUnitaryHeckeCharacter₃ χ) : ∃ (t : ℝ) (S₀ : Finset (Pl K)), ∀ S ⊇ S₀, ∀ α, Sat π S α → ∃ (f : ℂ → ℂ) (x₀ : ℝ),
      Differentiable ℂ f ∧ ∀ s : ℂ, x₀ < s.re → ∃ e,
      HasProd (fun v : {v // v ∉ S} => (BumpFriedbergIntegral.lam (α v) (BumpFriedbergIntegral.cL χ v (SymplecticTransfer.unif v.1) * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) e ∧
      f s = (if Even n then s - 1 - t * Complex.I else 1) * e := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    refine ⟨0, ∅, fun S _ α _ => ⟨fun _ => 1, 0, differentiable_const _, fun s _ => ⟨1, ?_, by simp⟩⟩⟩
    have e : ∀ i : Fin 1, Finset.Ioi i = ∅ := by decide
    convert hasProd_one using 2 with v
    simp [BumpFriedbergIntegral.lam, e]
  · exact h K n π χ h2 u hc
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ}
theorem exists_meromorphicOn_isLS {p p' : Cusp k (Fin n)} (n0 : 0 < n) (up : p.Unitary) (u' : p'.Unitary) {T α β} (a : Sat p T α) (b : Sat p' T β) :
    ∃ L : ℂ → ℂ, MeromorphicOn L Set.univ ∧ IsPartialRankinSelbergL T α β L := by
  have P := RankinSelbergTheory.Main.part k n n p p' T α β n0 n0 up u' a b
  by_cases h : ∀ t, ¬ Du p p' t
  · obtain ⟨L, d, -, l, -⟩ := P.1 h
    exact ⟨L, fun s _ => (d.analyticAt s).meromorphicAt, l⟩
  · simp only [not_forall, not_not] at h
    obtain ⟨t, ht⟩ := h
    obtain ⟨f, L, d, -, l, -, e⟩ := P.2 t ht
    refine ⟨fun s => f s / (s - 1 - t * Complex.I), fun s _ => ?_, fun s hs => ?_⟩
    · exact (d.analyticAt s).meromorphicAt.fun_div
        (AnalyticAt.meromorphicAt (by fun_prop))
    · have w : s - 1 - t * Complex.I ≠ 0 := fun c => by
        have := congrArg Complex.re c
        simp at this
        linarith
      have : f s / (s - 1 - t * Complex.I) = L s := by rw [e s hs]; field_simp
      simpa only [this] using l s hs
theorem core (B : BumpFriedbergIntegral.B1) (k : CharactersWithLocalConditions.Fld) [NumberField k] (π ω : UC k) (hω : ω.1.1 = 1) :
    ∃ T₀ : Finset (Pl k), ∀ T ⊇ T₀, ∃ (g L' : ℂ → ℂ) (x t : ℝ), 1 < x ∧ Differentiable ℂ g ∧ MeromorphicOn L' Set.univ ∧
      ∀ s : ℂ, x < s.re →
      HasProd (fun v : {v // v ∉ T} => (inverseEulerFactor (exteriorSquareProducts (sa π v)) ((sa ω v).sum * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹)
        (g s / if Even π.1.1 then s - 1 - t * Complex.I else 1) ∧
      HasProd (fun v : {v // v ∉ T} => (inverseEulerFactor (sym2 (sa π v)) ((sa ω v).sum * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (L' s) := by
  have D := CyclicBaseChange.A.dual_cusp_form_properties k
  have G : BaseChangeAndInduction.Glob := AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds
  obtain ⟨χ, hU, hχ⟩ := D.2.2.2.1 ω hω
  obtain ⟨π', hn, hπ'⟩ := D.2.2.2.2 π χ hU
  obtain ⟨⟨n, p⟩, n0, up⟩ := π
  obtain ⟨⟨n', p'⟩, n0', up'⟩ := π'
  obtain rfl : n = n' := hn.symm
  have hc : ∀ v, CyclicBaseChange.A.cx χ v = BumpFriedbergIntegral.cL χ v (SymplecticTransfer.unif v) := fun v => congrArg Units.val (BaseChangeAndInduction.localCharacter_apply χ v _)
  have hnorm : ∀ v, ‖CyclicBaseChange.A.cx χ v‖ = 1 := fun v => by rw [hc]; exact hU _
  obtain ⟨t, S₀, hB⟩ := b1' B k n p χ n0 up (fun x => hU x)
  have ae := hχ.and (hπ'.and (((G k n p (Classical.arbitrary _) n0).2.2.2.2.2.2.2.2.2.2.2.2).and
    ((G k n p' (Classical.arbitrary _) n0).2.2.2.2.2.2.2.2.2.2.2.2)))
  refine ⟨S₀ ∪ (Filter.eventually_cofinite.1 ae).toFinset, fun T hT => ?_⟩
  have good : ∀ v ∉ T, sa ω v = {CyclicBaseChange.A.cx χ v} ∧ AutomorphicTensorProduct.sat (p'.loc v) = (AutomorphicTensorProduct.sat (p.loc v)).map (CyclicBaseChange.A.cx χ v * ·) ∧
      (p.loc v).Sph ∧ (p'.loc v).Sph := fun v hv => by
    by_contra c
    exact hv (hT (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 c)))
  have ex : ∀ v, ∃ a b : Fin n → ℂ, v ∉ T → HeckeM (p.loc v) a ∧ AutomorphicTensorProduct.sat (p.loc v) = ms a ∧
      HeckeM (p'.loc v) b ∧ AutomorphicTensorProduct.sat (p'.loc v) = ms b := fun v => by
    by_cases hv : v ∈ T
    · exact ⟨0, 0, fun c => (c hv).elim⟩
    · obtain ⟨-, -, s, s'⟩ := good v hv
      obtain ⟨a, a1, a2⟩ := ((G k n p v n0).2.2.2.2.2.2.2.2.2.1 s).1
      obtain ⟨b, b1, b2⟩ := ((G k n p' v n0).2.2.2.2.2.2.2.2.2.1 s').1
      exact ⟨a, b, fun _ => ⟨a1, a2, b1, b2⟩⟩
  choose α β hαβ using ex
  have sα : Sat p T α := fun v hv => (hαβ v hv).1
  have sβ : Sat p' T β := fun v hv => (hαβ v hv).2.2.1
  obtain ⟨f, x₀, df, hf⟩ := hB T (fun v hv => hT (Finset.mem_union_left _ hv)) α sα
  obtain ⟨L, mL, lL⟩ := exists_meromorphicOn_isLS n0 up up' sα sβ
  have J := (RankinSelbergTheory.Main.js k n p T α n0 up sα).1
  let d : ℂ → ℂ := fun s => if Even n then s - 1 - t * Complex.I else 1
  have dd : Differentiable ℂ d := by
    by_cases h : Even n
    · simp only [d, h, if_true]; fun_prop
    · simp only [d, h, if_false]; fun_prop
  refine ⟨f, fun s => L s / (f s / d s), max x₀ 3, t, lt_max_of_lt_right (by norm_num), df, fun s _ =>
    (mL s trivial).fun_div ((df.analyticAt s).meromorphicAt.fun_div (dd.analyticAt s).meromorphicAt), fun s hs => ?_⟩
  have h3 : 3 < s.re := (le_max_right _ _).trans_lt hs
  have hx : x₀ < s.re := (le_max_left _ _).trans_lt hs
  have d0 : d s ≠ 0 := by
    by_cases h : Even n
    · simp only [d, h, if_true]
      intro c
      have := congrArg Complex.re c
      simp at this
      linarith
    · simp [d, h]
  obtain ⟨e₁, e₂, h1, H1, H2⟩ := hasProd_exteriorSquare_and_square_euler (fun v : {v // v ∉ T} => α v.1) (fun v => CyclicBaseChange.A.cx χ v.1) (fun v => SymplecticTransfer.qv v.1)
    (fun v => SymplecticTransfer.two_le_residueCard₃ v.1) (fun v => hnorm v.1) (fun v i => J v.1 v.2 i)
    ((SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := k) one_lt_two).subtype _) s h3
  obtain ⟨e, he, hfe⟩ := hf s hx
  have ee : e = e₁ := he.unique (by simpa only [hc] using H1)
  subst ee
  have fe : f s / d s = e := by
    show f s / d s = e
    rw [hfe]; show d s * e / d s = e
    field_simp
  have P := (H2.mul H1).mul H1
  have Q := lL s (by linarith)
  have fac : ∀ v : {v // v ∉ T}, (eul (α v.1) (β v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ =
      (∏ i, (1 - α v.1 i ^ 2 * (CyclicBaseChange.A.cx χ v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s))))⁻¹ * (BumpFriedbergIntegral.lam (α v.1) (CyclicBaseChange.A.cx χ v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ *
        (BumpFriedbergIntegral.lam (α v.1) (CyclicBaseChange.A.cx χ v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ := fun v => by
    obtain ⟨-, a2, -, b2⟩ := hαβ v.1 v.2
    obtain ⟨-, m, -, -⟩ := good v.1 v.2
    rw [a2, b2] at m
    rw [eul_tw _ _ _ _ m, eul_eq, inverseEulerFactor_symmetricSquareProducts, mul_inv, mul_inv]
  have LE : L s = e₂ * e * e := Q.unique (by simpa only [fac] using P)
  have se : ∀ v : {v // v ∉ T}, (sa ω v.1).sum = CyclicBaseChange.A.cx χ v.1 := fun v => by
    rw [(good v.1 v.2).1]; simp
  have sp : ∀ v : {v // v ∉ T}, sa ⟨⟨n, p⟩, n0, up⟩ v.1 = ms (α v.1) := fun v => (hαβ v.1 v.2).2.1
  constructor
  · have := fe
    simp only [d] at this
    rw [this]
    refine H1.congr_fun ?_
    intro v
    rw [se v, sp v, inverseEulerFactor_exteriorSquareProducts]
  · have : L s / (f s / d s) = e₂ * e := by rw [fe, LE]; field_simp
    change HasProd _ (L s / (f s / d s))
    rw [this]
    refine (H2.mul H1).congr_fun ?_
    intro v
    rw [se v, sp v, inverseEulerFactor_symmetricSquareProducts, mul_inv]
end CyclicBaseChange.FormModelCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SolubleArtinAutomorphy
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {F : Fld} [NumberField F] {n : ℕ}

theorem inf_n {M : Fld} [NumberField M] (j : ℕ) (φ : M →+* ℂ) :
    isobaricInfinitesimalCharacter (j • CMBaseChange.heckeCharIsobaric (Hecke.one M)) φ = Multiset.replicate j 0 := by
  induction j with
  | zero => simp [isobaricInfinitesimalCharacter]
  | succ j ih =>
    rw [succ_nsmul, Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]
    have e : isobaricInfinitesimalCharacter (CMBaseChange.heckeCharIsobaric (Hecke.one M)) φ = {0} := by
      simp only [isobaricInfinitesimalCharacter, CMBaseChange.heckeCharIsobaric, Multiset.singleton_bind]
      exact CyclicBaseChange.A.UnitaryCuspFormDual.inf_one φ
    rw [← ih, ← e]
    exact Multiset.add_bind _ _ _

theorem matchesAlmostEverywhere_nsmul_trivial (hA : MtA) {M : Fld} [NumberField M] {A : Isob M} {θ : G → ℂ} (m : MatchesAlmostEverywhere₂ A θ) (j : ℕ) :
    MatchesAlmostEverywhere₂ (j • CMBaseChange.heckeCharIsobaric (Hecke.one M)) (j • subgroupExtendByZero₃ fun g : Gal M => (((1 : Gal M →* ℂˣ) g : ℂˣ) : ℂ)) := by
  have o : MatchesAlmostEverywhere₂ (CMBaseChange.heckeCharIsobaric (Hecke.one M)) (subgroupExtendByZero₃ fun g : Gal M => (((1 : Gal M →* ℂˣ) g : ℂˣ) : ℂ)) :=
    ((hA M A A _ 0 m).2.2.2.2.2.2.2.2.1 1 (Hecke.one M) ClassFieldsTheory.D.hasFiniteLevel_one₂ (fun a => by
      rw [ClassFieldsTheory.D.hecke_one]; rfl)).2.1
  induction j with
  | zero => simpa using matchesAlmostEverywhere_zero₂
  | succ j ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (hA M _ _ _ _ ih).2.2.2.1 o

theorem infinitesimalChar_eq_replicate_zero_of_solvable (I : AutomorphicTensorProduct.In) (hBt : BCt) (hT : TwF) (hA : MtA) (hB : MtB) (ρ : Gal F →* Mat n ℂ) (A : Isob F) (fl : HasFiniteLevel₅ ρ)
    (m : MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ)) (ad : Adm F) (sol : Sol ρ) (φ : F →+* ℂ) : isobaricInfinitesimalCharacter A φ = Multiset.replicate n 0 := by
  obtain ⟨M, le, fd, e⟩ := ker_fld ρ fl
  have nM : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := fd }
  obtain ⟨k, tw⟩ := hT.2.1 F M inferInstance (sol_step le fd e sol)
  obtain ⟨A', -, hu, ex⟩ := hBt k F M le ad tw A
  obtain ⟨uA', -, hi⟩ := hu m.1
  have wbc : WBC le A A' :=
    ((BaseChangeAndInduction.ev_ov' (h := le)).2 ((AutomorphicTensorProduct.sph_ev I A).mono fun v s w hw => hw ▸ s)).mono fun w s => (ex w s).2
  have m' := ((hB F M le A A' (WeilDeligneTheory.ch ρ)).1 m uA').1 wbc
  have mn := (hA M _ 0 _ (WeilDeligneTheory.ch ρ) (matchesAlmostEverywhere_nsmul_trivial hA m' n)).1 fun g hg => by
    have gF : g ∈ Gal F := Gal_anti le hg
    have k1 : (⟨g, gF⟩ : Gal F) ∈ ρ.ker := by rw [← e]; exact hg
    have k2 : ρ ⟨g, gF⟩ = 1 := k1
    rw [show WeilDeligneTheory.ch ρ g = _ from e0 _ (⟨g, gF⟩ : Gal F), k2]
    simp only [Pi.smul_apply, show subgroupExtendByZero₃ (fun g : Gal M => (((1 : Gal M →* ℂˣ) g : ℂˣ) : ℂ)) g = _ from e0 _ (⟨g, hg⟩ : Gal M)]
    simp
  have eA : A' = n • CMBaseChange.heckeCharIsobaric (Hecke.one M) := (hA M A' _ _ 0 m').2.2.1 mn
  obtain ⟨φ', rfl⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb le φ
  rw [← hi, eA, inf_n]

theorem infinitesimalChar_zero (I : AutomorphicTensorProduct.In) (hBt : BCt) (hT : TwF) (hA : MtA) (hB : MtB) (hb : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hr : TotallyRealFunctoriality.ReRes) : ArtinInfinityTypeOfMatching := by
  intro F _ n ρ A fl m h φ
  rcases h with ⟨ad, sol⟩ | ⟨tr, r⟩
  · exact infinitesimalChar_eq_replicate_zero_of_solvable I hBt hT hA hB ρ A fl m ad sol φ
  obtain ⟨N, nN, kN, sN, cN⟩ := r
  obtain ⟨L₀, _, le, tL, gL, rfl⟩ := rad_fld tr ρ fl N kN cN
  obtain ⟨A', uA', wA⟩ := hb F L₀ le (.inl tr) (.inl tL) A m.1
  have m' := ((hB F L₀ le A A' (WeilDeligneTheory.ch ρ)).1 m uA').1 wA
  have fl' : HasFiniteLevel₅ (ρ.comp (inc le)) := by
    obtain ⟨L, fL, hL⟩ := fl
    exact ⟨L, fL, fun g hg => hL _ hg⟩
  have m2 : MatchesAlmostEverywhere₂ A' (WeilDeligneTheory.ch (ρ.comp (inc le))) := (hA L₀ A' A' _ _ m').1 fun g hg => by
    rw [show WeilDeligneTheory.ch (ρ.comp (inc le)) g = _ from e0 _ (⟨g, hg⟩ : Gal L₀),
      show WeilDeligneTheory.ch ρ g = _ from e0 _ (⟨g, Gal_anti le hg⟩ : Gal F)]
    rfl
  have ss : SolStep L₀ L₀ := ⟨le_rfl, inferInstance, by
    show ∃ _ : (RelativeGaloisSubgroup L₀ L₀).Normal, Group.IsSolvable (Gal L₀ ⧸ RelativeGaloisSubgroup L₀ L₀)
    rw [show RelativeGaloisSubgroup L₀ L₀ = ⊤ from Subgroup.subgroupOf_self _]
    have : Subsingleton (Gal L₀ ⧸ (⊤ : Subgroup (Gal L₀))) := QuotientGroup.subsingleton_quotient_top
    exact ⟨inferInstance, inferInstance⟩⟩
  have sol' : Sol (ρ.comp (inc le)) := sol_K le le_rfl ss ρ kN sN
  obtain ⟨φ', rfl⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb le φ
  have r1 : (InfinitePlace.mk (φ'.comp (incl le))).IsReal := IsTotallyReal.isReal _
  have r2 : (InfinitePlace.mk φ').IsReal := IsTotallyReal.isReal _
  have := tr
  have e := (hr F L₀ le A A' (.inl tL) m.1 uA' wA).1 ⟨_, r1⟩ ⟨_, r2⟩ (by
    show (InfinitePlace.mk φ').comap (incl le) = InfinitePlace.mk (φ'.comp (incl le))
    exact InfinitePlace.comap_mk _ _)
  rw [CyclicBaseChange.BaseChangeInfinitePlaces.infinitesimalChar_eq_of_isReal A _ r1, ← e, ← CyclicBaseChange.BaseChangeInfinitePlaces.infinitesimalChar_eq_of_isReal A' _ r2]
  exact infinitesimalChar_eq_replicate_zero_of_solvable I hBt hT hA hB _ A' fl' m2 ((hT.2.2.2.2.2.1 L₀).1 (.inl tL)) sol' φ'
end SolubleTowers.SolubleArtinAutomorphy
end
end
section
open NumberField Filter
noncomputable section
namespace SolubleTowers
theorem strongArtinTotallyComplex_of (hP : SolubleStepInductionAllDegrees) (hV : VAg) (hA : MtA) : StrongArtinTotallyComplex := SolubleArtinAutomorphy.strongArtinTotallyComplex_of_induction hP hV hA
theorem strongArtinTower_of (I : AutomorphicTensorProduct.In) (hC : StrongArtinTotallyComplex) (hQ : SplitImaginaryQuadraticExists₂) (hAC : CyclicInductionAndBaseChange) (hN : NonUnitaryIsobaricCyclicTransfer) (hCm : Cmp) (hT : TwF) (hA : MtA) (hB : MtB)
    (hU : ExU) (hE : MtE) (hG : Eig) (hR : ArtinReciprocityForCharacters) (hV : VAg) : StrongArtinTower := SolubleArtinAutomorphy.strongArtinTower_of_hypotheses I hC hQ hAC hN hCm hT hA hB hU hE hG hR hV
theorem strongArtinTotallyReal_of_weakInduction (hT : StrongArtinTower) (hBr : BrauerInductionGalois) (hw : TotallyRealFunctoriality.WeakInductionRealOrCM) (hB : MtB) (hV : VAg) (h1 : VirtualIrreducibleCuspidal) : StrongArtinSolubleTotallyReal :=
  SolubleArtinAutomorphy.strongArtinTotallyReal_of_tower hT hBr hw hB hV h1
theorem infinitesimalChar_zero_of_baseChange (I : AutomorphicTensorProduct.In) (hBt : BCt) (hT : TwF) (hA : MtA) (hB : MtB) (hb : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hr : TotallyRealFunctoriality.ReRes) : ArtinInfinityTypeOfMatching :=
  SolubleArtinAutomorphy.infinitesimalChar_zero I hBt hT hA hB hb hr
end SolubleTowers
end
end
