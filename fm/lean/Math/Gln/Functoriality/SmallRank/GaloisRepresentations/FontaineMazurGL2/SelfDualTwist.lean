import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Contragredient
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.DecompositionGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.SmoothRestriction
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalConverse
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.HeckeCharacterAction
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductBaseCase
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.FrobeniusApproximation
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual HasArithmeticProgressionWeights apM)
open AutomorphicTensorProduct (cf WBC und fd cv sat)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.ConjugateSelfDualTwist
theorem gl : BaseChangeAndInduction.Glob := BaseChangeAndInduction.CuspFormLocalComponents₂.glob' (RankinSelbergTheory.Main.all).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {F K : Fld} [NumberField F] [NumberField K]

theorem fd_of (d : HilbertGaloisRepresentation.A.CMQuaternionData) : PolarisedDeformation.Fd d.K :=
  (PolarisedDeformation.fd_iff d.K).2 ⟨⟨inferInstance, HilbertGaloisRepresentation.A.unramifiedCM_of_unramified d.unr⟩, ⟨d.E₀, d.base.iq, d.base.le, d.base.two⟩, d.base.rq⟩

theorem semisimple_of_offDiag_eq_zero {H : Subgroup G} {r : Rep 2 (Ql l)} (h : ∀ g ∈ H, (r g).val 0 1 = 0 ∧ (r g).val 1 0 = 0) :
    AutomorphicRepresentationsGL.IsSemisimpleOn₂ H r := fun V hV => by
  have key : ∀ i : Fin 2, ∀ g ∈ H, ∀ v ∈ LinearMap.ker (LinearMap.proj i : (Fin 2 → Ql l) →ₗ[Ql l] Ql l),
      (r g).val *ᵥ v ∈ LinearMap.ker (LinearMap.proj i : (Fin 2 → Ql l) →ₗ[Ql l] Ql l) := fun i g hg v hv => by
    have := h g hg
    fin_cases i <;> simp_all
  by_cases t : V = ⊤
  · exact ⟨⊥, fun g _ v hv => by simp_all, t ▸ isCompl_top_bot⟩
  by_cases b : V = ⊥
  · exact ⟨⊤, fun _ _ _ _ => trivial, b ▸ isCompl_bot_top⟩
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff V).1 b
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  refine ⟨_, key i, ?_⟩
  refine (Module.Dual.isCompl_ker_of_disjoint_of_ne_bot (fun z => ?_) (Submodule.disjoint_def.2 fun x xW xV => ?_) b).symm
  · exact hi (LinearMap.congr_fun z v)
  · by_contra x0
    have f1 : Module.finrank (Ql l) V = 1 := by
      have a1 := Submodule.finrank_lt t
      have a2 := Submodule.finrank_eq_zero.not.2 b
      simp only [Module.finrank_fin_fun] at a1
      omega
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨x, xV⟩ : V) (by simpa using x0)).1 f1 ⟨v, hv⟩
    have := congrFun (congrArg Subtype.val hc) i
    have xi : x i = 0 := xW
    exact hi (by simpa [xi] using this.symm)

theorem hp_eq (π : Cusp K (Fin 2)) (P hP) : AutomorphyLifting.E.hp π (AutomorphyLifting.E.hf 2) P hP = hs (GaloisComparison.qq K P) (sat (π.loc (pt K P hP).v)) := by
  have : (GaloisComparison.qq K P : ℂ) ^ (((AutomorphyLifting.E.hf 2 : ℤ) : ℂ) / 2) = ((√(GaloisComparison.qq K P : ℝ) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    norm_num
  simp only [AutomorphyLifting.E.hp, hs, this]

theorem frob_tw {R : Rep 2 (Ol l)} {θ : G → (Ol l)ˣ} {χ : Hecke K} {P : Ideal Zb} {hP : P.IsMaximal}
    (hθ : ∀ w : (pt K P hP).W, ι ((θ w : Ol l) : Ql l) = ((χ.loc (pt K P hP).v (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w))⁻¹ : ℂˣ))
    (u : χ.Unr (pt K P hP).v) {q : ℕ} {s : Multiset ℂ}
    (f : UnramifiedWithFrobeniusCharpoly ι K P R (hs q (s.map (· * (χ.loc (pt K P hP).v (SymplecticTransfer.unif _) : ℂ))))) :
    UnramifiedWithFrobeniusCharpoly ι K P (TensorProductLifting.tw R θ) (hs q s) := by
  have := hP
  have Rc := WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil
  refine ⟨fun g hg => gen_inj (Units.ext ?_), fun φ hφ => ?_⟩
  · have hW : g ∈ (pt K P hP).W := WeilDeligneTheory.localInertiaGroup_le_weilGroup hg
    have d0 : WeilDeligneTheory.deg K P g = 0 := (WeilDeligneTheory.deg_eq_zero hW).2 hg
    have n1 : ‖((WeilDeligneTheory.weilReciprocityMap (pt K P hP) ⟨g, hW⟩ : (pt K P hP).Kˣ) : (pt K P hP).K)‖ = 1 := by
      have := SymplecticTransfer.norm_of_val (pt K P hP).v ((Rc.val (pt K P hP) ⟨g, hW⟩).trans (congrArg _ d0))
      simpa using this
    have e := hθ ⟨g, hW⟩
    rw [u _ n1] at e
    have e' : ((θ g : Ol l) : Ql l) = 1 := ι.injective (by simpa using e)
    change (gen (TensorProductLifting.tw R θ) g).val = _
    rw [AutomorphicRepresentationsGL.gen_tw, e', one_smul, gen, f.1 g hg]
  · have hW : φ ∈ (pt K P hP).W := WeilDeligneTheory.mem_weilGroup_of_isFrob hφ
    let w₀ : (pt K P hP).W := ⟨φ, hW⟩
    have n0 : ‖((WeilDeligneTheory.weilReciprocityMap (pt K P hP) w₀ : (pt K P hP).Kˣ) : (pt K P hP).K)‖ = SymplecticTransfer.qv (pt K P hP).v ^ (1 : ℤ) :=
      SymplecticTransfer.norm_of_val (pt K P hP).v ((Rc.val _ w₀).trans (congrArg _ (WeilDeligneTheory.deg_frob hφ)))
    have n1 : ‖((WeilDeligneTheory.weilReciprocityMap (pt K P hP) w₀ * SymplecticTransfer.unif (pt K P hP).v : (pt K P hP).Kˣ) : (pt K P hP).K)‖ = 1 := by
      rw [Units.val_mul, norm_mul, n0, SymplecticTransfer.norm_unif, zpow_one, mul_inv_cancel₀ (SymplecticTransfer.residueCard_ne_zero₄ _)]
    have e1 := u _ n1
    have e := hθ w₀⁻¹
    set c := χ.loc (pt K P hP).v (SymplecticTransfer.unif _) with hc
    have e2 : χ.loc (pt K P hP).v (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w₀⁻¹) = c :=
      ((congrArg _ (map_inv _ _)).trans (map_inv _ _)).trans
        (eq_inv_of_mul_eq_one_right ((map_mul _ _ _).symm.trans e1)).symm
    rw [e2] at e
    have e' : ι ((θ φ⁻¹ : Ol l) : Ql l) = (c : ℂ)⁻¹ := by simpa using e
    set z : ℂ := ((√q : ℝ) : ℂ)
    have p1 : ∀ t : Multiset ℂ, hs q t = AutomorphicRepresentationsGL.polyOf (t.map (z * ·)) := fun t => by
      simp only [hs, AutomorphicRepresentationsGL.polyOf, Multiset.map_map, Function.comp_def, z]
    have t1 := PolarisedDeformation.ka.trace_pow_eq_sum_of_charpoly ι.toRingHom ((f.2 φ hφ).trans (p1 _))
    have a := Matrix.charpoly_map (gen (TensorProductLifting.tw R θ) φ⁻¹).val ι.toRingHom
    have t2 := PolarisedDeformation.ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a.symm.trans (AutomorphicRepresentationsGL.charpoly_eq_polyOf_roots _))
    rw [← a, AutomorphicRepresentationsGL.charpoly_eq_polyOf_roots ((gen (TensorProductLifting.tw R θ) φ⁻¹).val.map _), p1]
    refine congrArg _ (AutomorphicRepresentationsGL.psum_inj fun k => ?_)
    rw [← t2, AutomorphicRepresentationsGL.gen_tw, _root_.smul_pow, Matrix.trace_smul, smul_eq_mul, map_mul, t1, map_pow, ← Multiset.sum_map_mul_left]
    simp only [Multiset.map_map, Function.comp_def]
    refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    rw [← mul_pow, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e']
    have := c.ne_zero
    congr 1
    field_simp

variable [IsCMField K]
theorem eventually_cofinite_conjPlace₃ {p : AutomorphicTensorProduct.Pl K → Prop} (h : ∀ᶠ v in cofinite, p v) : ∀ᶠ v in cofinite, p (cv v) :=
  (Function.LeftInverse.injective AutomorphicTensorProduct.conjPlace_conjPlace₂).tendsto_cofinite.eventually h

theorem conjugateSelfDual_twist (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) [tr : IsTotallyReal F] (h : F ≤ K) {π : Cusp F (Fin 2)} {σ : Cusp K (Fin 2)} {ω : Hecke F}
    {χ : Hecke K} (hω : π.IsCC ω) (W : WBC h {cf π two_pos} {cf σ two_pos}) (u : (σ.tw χ).Unitary)
    (e : ∀ᶠ w in cofinite, χ.loc w (SymplecticTransfer.unif w) * χ.loc (cv w) (SymplecticTransfer.unif (cv w)) *
      ω.loc (und h w) (SymplecticTransfer.unif (und h w)) ^ fd h w = 1) : IsUnitaryConjSelfDual (σ.tw χ) := by
  refine ⟨u, inferInstance, ?_⟩
  set τ := σ.tw χ with hτ
  set c := (IsCMField.complexConj K).toRingEquiv with hc
  have := smo K {cf (τ.cj c) two_pos} {cf τ.dual two_pos} (by simpa [AutomorphicTensorProduct.Unit] using AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u c)
    (by simpa [AutomorphicTensorProduct.Unit] using u.dual) ?_
  · exact eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 this))).2
  have W' : ∀ᶠ w in cofinite, sat (σ.loc w) = (sat (π.loc (und h w))).map (· ^ fd h w) := by
    simpa [WBC, AutomorphicTensorProduct.satI] using W
  have s := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae σ
  have s' := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae τ
  filter_upwards [W', eventually_cofinite_conjPlace₃ W', s, eventually_cofinite_conjPlace₃ s, s', eventually_cofinite_conjPlace₃ s', BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (τ.cj c), BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae τ.dual, e,
    BaseChangeAndInduction.eventually_placeUnder (h := h) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)] with w w1 w2 s1 s2 s3 s4 s5 s6 e s7
  have hi := ((gl K 2 τ (cv w) two_pos).2.2.2.2.2.2.2.2.1 c).1
  have cc : AutomorphicTensorProduct.below c.toRingHom (cv w) = w := AutomorphicTensorProduct.conjPlace_conjPlace₂ w
  rw [cc] at hi
  obtain ⟨i, hi⟩ := hi
  have f : fd h (cv w) = fd h w := by
    have q : Ideal.absNorm (cv w).asIdeal = Ideal.absNorm w.asIdeal := Nat.cast_injective (R := ℝ) (AutomorphicTensorProduct.qv_conjPlace_eq w)
    rw [fd, fd, SolubleTowers.Tc.placeBelow_conjPlace₂ h tr, q]
  rw [f, SolubleTowers.Tc.placeBelow_conjPlace₂ h tr] at w2
  simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
  change sat ((τ.cj c).loc w) = sat (τ.dual.loc w)
  rw [BaseChangeAndInduction.satake_conj_of_isSplitCompletionIso gl τ two_pos hi s4 s5, BaseChangeAndInduction.sat_dual gl τ two_pos s3 s6, BaseChangeAndInduction.SupportCharacterSeparation.sat_tw gl σ two_pos χ s2 s4,
    BaseChangeAndInduction.SupportCharacterSeparation.sat_tw gl σ two_pos χ s1 s3, w1, w2]
  have p := PolarisedDeformation.kj.prod_sat gl π two_pos hω s7
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 (BaseChangeAndInduction.sat_card gl π two_pos s7)
  rw [hab] at p ⊢
  have e' := congrArg Units.val e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, ← p, Units.val_one, Multiset.insert_eq_cons, Multiset.prod_cons,
    Multiset.prod_singleton, mul_pow] at e'
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  rw [← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons, Multiset.pair_comm]
  congr 1
  · exact eq_inv_of_mul_eq_one_left (by rw [← e']; ring)
  · exact congrArg _ (eq_inv_of_mul_eq_one_left (by rw [← e']; ring))

theorem regularAlgebraic_of_odd {π : Cusp K (Fin 2)} {u : ℕ} (hu : Odd u) (h : HasArithmeticProgressionWeights π u) : π.IsRegularAlgebraic := by
  obtain ⟨m, rfl⟩ := hu
  refine ⟨fun _ i => m * (1 - 2 * (i : ℤ)), fun τ => ⟨fun a b hab => ?_,
    (h τ).trans (PolarisedDeformation.kb.univ_map_eq _ _ fun i => ?_).symm⟩⟩
  · have : (a : ℤ) ≤ b := by exact_mod_cast hab
    dsimp only; nlinarith [Int.natCast_nonneg m]
  · simp only [AutomorphicRepresentationsGL.rhoB]; push_cast; ring
end TotallyRealModularity.ConjugateSelfDualTwist
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual HasArithmeticProgressionWeights apM)
open AutomorphicTensorProduct (cf WBC und fd cv sat)
noncomputable section
namespace TotallyRealModularity.ConjugateSelfDualTwist
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K]
theorem rep_chi (ga : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (ι : Ql l ≃+* ℂ) (fK : PolarisedDeformation.Fd K) {σ : Cusp K (Fin 2)} {u : ℕ} (hu : Odd u) (us : σ.Unitary)
    (ap : HasArithmeticProgressionWeights σ u) {χ : Hecke K} (h1 : ∀ x, χ.χ (x, 1) = 1) (cs : (σ.tw χ).Unitary → IsUnitaryConjSelfDual (σ.tw χ)) :
    ∃ r : Rep 2 (Ol l), AutomorphyLifting.E.IsAttachedHalfExponent σ ι (AutomorphyLifting.E.hf 2) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) ∧ ∀ P hP, (l : Zb) ∉ P →
      χ.Unr (pt K P hP).v → (σ.loc (pt K P hP).v).Sph → UnramifiedWithFrobeniusCharpoly ι K P r (AutomorphyLifting.E.hp σ (AutomorphyLifting.E.hf 2) P hP) := by
  have fo := QuaternionJacquetLanglands.UnitaryRestriction.fin_ord χ h1
  have uh : BaseChangeAndInduction.UH χ := fun a => by
    obtain ⟨m, m0, hm⟩ := isOfFinOrder_iff_pow_eq_one.1 fo
    have := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (DFunLike.congr_fun hm a)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) m0.ne').1 (by simpa using this)
  have ap' : HasArithmeticProgressionWeights (σ.tw χ) u := fun φ => (DworkFamily.BrauerSubgroupMaps.inf_tw σ χ (fun w g =>
    (congrArg (fun y => χ.χ ((AutomorphicRepresentationsGL.adelicDet (AutomorphicRepresentationsGL.jC w g)).1, y)) (map_one Matrix.GeneralLinearGroup.det)).trans (h1 _)) φ).trans (ap φ)
  obtain ⟨⟨R, aR, sR⟩, cm⟩ := ga l 2 K ι (σ.tw χ) two_pos fK (cs (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary σ χ uh us)) (regularAlgebraic_of_odd hu ap')
  obtain ⟨θ, hθ, -, hθ2⟩ := HilbertGaloisRepresentation.HilbertFormLemmas.th_ex ι χ fo
  have key : ∀ P hP, (l : Zb) ∉ P → χ.Unr (pt K P hP).v → (σ.loc (pt K P hP).v).Sph →
      UnramifiedWithFrobeniusCharpoly ι K P (TensorProductLifting.tw R θ) (AutomorphyLifting.E.hp σ (AutomorphyLifting.E.hf 2) P hP) := fun P hP nl ur s => by
    have s' := SolubleTowers.S1.sph_tw χ ur s
    have f := ((cm R aR sR).2 P hP nl).1 ⟨hP, s'⟩
    rw [hp_eq, BaseChangeAndInduction.SupportCharacterSeparation.sat_tw gl σ two_pos χ s s'] at f
    rw [hp_eq]
    exact frob_tw (hθ2 P hP) ur f
  refine ⟨_, ⟨AutomorphicRepresentationsGL.rep_tw aR.1 hθ, ?_⟩, HilbertGaloisRepresentation.HilbertFormLemmas.semi_tw θ sR, key⟩
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae (k := K) inferInstance ((LocalCoefficients.BaseChangeRankOne.unr_ae χ).and (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae σ))
  refine ⟨insert l B, fun P hP o => ?_⟩
  have a := hB P hP (fun p hp => o p (Finset.mem_insert_of_mem hp)) hP
  exact ⟨⟨hP, a.2⟩, key P hP (o l (Finset.mem_insert_self _ _) Fact.out) a.1 a.2⟩
end TotallyRealModularity.ConjugateSelfDualTwist
namespace TotallyRealModularity.G
open TotallyRealModularity.ConjugateSelfDualTwist
theorem locUOf : LocUOf := by
  intro ga cx ib bc tw smo u F _ _ d π l _ ι hu hF ⟨uπ, ap, ω, hω, ω1⟩
  have h : F ≤ d.K := hF.trans d.le
  obtain ⟨A, uA, rk, W, ex⟩ := bc F d.K h π uπ
  have qq : ∀ P hP, loc F P ≤ Gal d.K → Sph π P → hs (GaloisComparison.qq d.K P) (sI A P hP) = hp2 π P hP := fun P hP hD s => by
    have q : GaloisComparison.qq d.K P = GaloisComparison.qq F P := (UnitarySimilitudeShimura.FromSplitPrimes.frob_iff h hP hD).1
    rw [(ex P hP s hD).2, q]
    rfl
  have iA : ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = apM 2 u := fun φ => by
    rw [ib F d.K h {cf π two_pos} A (.inl inferInstance) (.inr inferInstance) (by simpa [AutomorphicTensorProduct.Unit] using uπ) uA W φ]
    simpa [BaseChangeAndInduction.isobaricInfinitesimalCharacter] using ap _
  rcases tw l u d.K ι A hu uA rk iA with ⟨σ, rfl⟩ | ⟨r, ir, dg, fr⟩
  swap
  · refine ⟨r, ir, semisimple_of_offDiag_eq_zero fun g hg => ?_, fun P hP nl hD s => qq P hP hD s ▸ fr P hP nl (ex P hP s hD).1⟩
    simp [gen, dg g hg]
  have us : σ.Unitary := by simpa [AutomorphicTensorProduct.Unit] using uA
  have aσ : HasArithmeticProgressionWeights σ u := fun φ => by simpa [BaseChangeAndInduction.isobaricInfinitesimalCharacter] using iA φ
  have loc1 : ∀ P hP, loc F P ≤ Gal d.K → ∃ r : Rep 2 (Ol l), AutomorphyLifting.E.IsAttachedHalfExponent σ ι (AutomorphyLifting.E.hf 2) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧
      ((l : Zb) ∉ P → Sph π P → UnramifiedWithFrobeniusCharpoly ι d.K P r (hp2 π P hP)) := fun P hP hD => by
    obtain ⟨χ, h1, e, ur⟩ := cx F d h ω P hP hF ω1 hD
    obtain ⟨r, a, s, f⟩ := rep_chi ga ι (fd_of d) hu us aσ h1 fun t => conjugateSelfDual_twist smo h hω W t e
    refine ⟨r, a, s, fun nl sp => ?_⟩
    have := f P hP nl ur ((ex P hP sp hD).1 _ (Multiset.mem_singleton_self _))
    rw [← qq P hP hD sp]
    simpa only [hp_eq, sI, AutomorphicTensorProduct.satI, Multiset.singleton_bind] using this
  by_cases e : ∃ P : Ideal Zb, P.IsMaximal ∧ loc F P ≤ Gal d.K
  · obtain ⟨P₀, hP₀, hD₀⟩ := e
    obtain ⟨r, a, s, -⟩ := loc1 P₀ hP₀ hD₀
    refine ⟨r, a.1, s, fun P hP nl hD sp => ?_⟩
    obtain ⟨r', a', s', f⟩ := loc1 P hP hD
    exact UnitarySimilitudeShimura.FromSplitPrimes.frobeniusPolynomial_of_iso_of_decomposition_le le_rfl hP inf_le_right (AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev PolarisedDeformation.ka.cheb 2 l d.K ι _ _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre a'.1)
      (AutomorphicRepresentationsGL.isRep_genericFibre a.1) s' s (AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.1 a').2.2 (AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.1 a).2.2) (f nl sp)
  · exact ⟨fun _ => 1, ⟨fun _ _ _ _ => (mul_one _).symm, continuousOn_const⟩, semisimple_of_offDiag_eq_zero fun g _ => by simp [gen],
      fun P hP _ hD _ => (e ⟨P, hP, hD⟩).elim⟩
open HilbertGaloisRepresentation in
theorem galUOf : GalUOf := by
  intro pg fk lk u F _ _ π l _ ι hu hw
  have hl : l.Prime := Fact.out
  let I := {B : Finset ℕ // ∀ p ∈ B, p.Prime}
  choose d hFd hGd hfd _ hS using fun i : I => fk F l i.1 hl i.2
  choose r ir ss fr using fun i => lk u F (d i) π l ι hu (hFd i) hw
  let D : Set G := {φ | ∃ P, ∃ hP : P.IsMaximal, (l : Zb) ∉ P ∧ (π.loc (PolarisedDeformation.pt F P hP).v).Sph ∧ IsFrob F P φ}
  obtain ⟨B₀, hB₀, hlB, hbad⟩ := bad_primes π l hl
  have dense : (Gal F : Set G) ⊆ closure (Subgroup.closure D : Set G) := fun g hg => by
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    obtain ⟨P, hP, M, hoff, -, -, φ, hφt, hφ, -⟩ := cheb_near F le_rfl hg ht B₀ hB₀
    exact ⟨φ, hφt, Subgroup.subset_closure ⟨P, hP, hoff l hlB, hbad P hP hoff, hφ⟩⟩
  have fin : ∀ s : Finset G, (s : Set G) ⊆ D → ∃ i, (s : Set G) ⊆ Gal (d i).K := fun s hs => by
    have h : ∀ φ : s, ∃ p : ℕ, p.Prime ∧ ∃ P, ∃ _ : P.IsMaximal, (p : Zb) ∈ P ∧ IsFrob F P (φ : G) := fun φ => by
      obtain ⟨P, hP, -, -, h⟩ := hs φ.2
      obtain ⟨p, h1, h2⟩ := CharactersWithLocalConditions.exists_prime_under P
      exact ⟨p, h1, P, hP, h2, h⟩
    choose f f1 f2 using h
    refine ⟨⟨Finset.univ.image f, fun p hp => ?_⟩, fun φ hφ => ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp; exact f1 x
    · obtain ⟨P, hP, h1, h2⟩ := f2 ⟨φ, hφ⟩
      exact hS _ P hP ⟨f ⟨φ, hφ⟩, Finset.mem_image_of_mem f (Finset.mem_univ _), h1⟩ ⟨frob_Dec h2, h2.1⟩
  have tr : ∀ i j, ∀ g ∈ Gal (d i).K ⊓ Gal (d j).K, (r i g).val.trace = (r j g).val.trace := by
    intro i j g ⟨gi, gj⟩
    apply UnitarySimilitudeShimura.FromSplitPrimes.trace_eq_of_map_trace_eq
    by_contra ne
    have c1 : ContinuousOn (fun g => (gen (r i) g).val.trace) (Gal (d i).K) :=
      continuous_id.matrix_trace.comp_continuousOn (ir i).2
    have c2 : ContinuousOn (fun g => (gen (r j) g).val.trace) (Gal (d j).K) :=
      continuous_id.matrix_trace.comp_continuousOn (ir j).2
    have t := ((c1 g gi).continuousAt ((isOpen_Gal _).mem_nhds gi)).ne_iff_eventually_ne
      ((c2 g gj).continuousAt ((isOpen_Gal _).mem_nhds gj)) |>.1 ne
    have t' := (continuous_inv.tendsto g⁻¹).eventually (by simpa using t)
    have hFi : F ≤ (d i).K := (hGd i).1
    obtain ⟨P, hP, M, hoff, hle, hI, φ, hφt, hφ, hφg⟩ := cheb_near ((d i).K ⊔ (d j).K)
      (hFi.trans le_sup_left) (inv_mem (Gal_anti hFi gi)) t' B₀ hB₀
    have key : ∀ m, g ∈ Gal (d m).K → (d m).K ≤ M → Dec P ⊓ Gal F ≤ Gal (d m).K ∧ IsFrob (d m).K P φ := fun m gm hm => by
      have e := Gal_anti hm hφg
      rw [inv_inv] at e
      have a : φ ∈ Gal (d m).K := by simpa using mul_mem (inv_mem gm) e
      have s := dec_le (hGd m).1 hφ a (hI.trans (Gal_anti hm))
      exact ⟨s, ((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff (hGd m).1 hP s).2 φ).2 hφ⟩
    obtain ⟨s1, p1⟩ := key i gi (le_sup_left.trans hle)
    obtain ⟨s2, p2⟩ := key j gj (le_sup_right.trans hle)
    have f1 := fr i P hP (hoff l hlB) s1 ⟨hP, hbad P hP hoff⟩
    have f2 := fr j P hP (hoff l hlB) s2 ⟨hP, hbad P hP hoff⟩
    have e := Polynomial.map_injective _ ι.toRingHom.injective ((f1.2 φ p1).trans (f2.2 φ p2).symm)
    apply hφt
    simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, e]
  obtain ⟨R, iR, sR, hR⟩ := pg l 2 F I (fun i => (d i).K) r D (fun i => ⟨hfd i, hGd i, ir i, ss i⟩)
    (fun φ ⟨_, _, _, _, h⟩ => h.1) dense fin tr
  refine ⟨R, iR, sR, fun P hP hlP hs => ?_⟩
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  let i : I := ⟨{p}, by simpa using hp⟩
  have sp := hS i P hP ⟨p, by simp [i], hpP⟩
  exact UnitarySimilitudeShimura.FromSplitPrimes.frobeniusPolynomial_of_iso_of_decomposition_le (hGd i).1 hP sp (iso_symm (hR i)) (fr i P hP hlP sp hs)
end TotallyRealModularity.G
end
end
