import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerTransfers
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Halving
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.TwistIndependence
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.ParameterWeights
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open RamanujanSelberg.RamificationInertiaTransport (oi)
namespace BaseChangeFibres₂
section
variable {k k' : Fld} [NumberField k] [NumberField k'] [Algebra k k'] {d : ℕ} {t : G} {τ : k' ≃+* k'} {η : Hecke k}

theorem chr_pow {x : Pt} (f : Chr x) (n : ℕ) (u : x.Kˣ) (m : ℕ) (h : ((f u : ℂˣ) : ℂ) ^ m = 1) :
    (((f ^ (n : ℤ)) u : ℂˣ) : ℂ) ^ m = 1 := by
  have hz : (f ^ (n : ℤ)) u = f u ^ n := by
    show f u ^ (n : ℤ) = _
    rw [zpow_natCast]
  rw [hz, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, h, one_pow]

theorem sat_cusp (I : AutomorphicTensorProduct.In) (χ : Hecke k) : ∀ᶠ v in cofinite, (χ.cusp.loc v).Sph ∧
    AutomorphicTensorProduct.sat (χ.cusp.loc v) = {(lch χ v (SymplecticTransfer.unif v) : ℂ)} := by
  have e := TotallyRealFunctoriality.eventually_satake_twist I.glob χ ({cf (Hecke.one k).cusp one_pos} : Isob k)
  filter_upwards [e, BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (cf χ.cusp one_pos : CF k)] with v a b
  refine ⟨b, ?_⟩
  have o := (one_sat I.glob (k := k) v).2
  have e1 : twI χ ({cf (Hecke.one k).cusp one_pos} : Isob k) = {cf χ.cusp one_pos} := by
    simp only [twI, Multiset.map_singleton]
    congr 1
    exact Subtype.ext (by show (⟨1, _⟩ : Σ n : ℕ, Cusp k (Fin n)) = _; rw [show ((cf (Hecke.one k).cusp one_pos : CF k).f) = (Hecke.one k).cusp from rfl, Hecke.one_tw])
  rw [e1] at a
  simp only [satI, Multiset.singleton_bind] at a
  have o' : AutomorphicTensorProduct.sat ((cf (Hecke.one k).cusp one_pos : CF k).f.loc v) = {1} := o
  rw [o'] at a
  simpa using a


theorem model (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (hAC : CyclicInductionAndBaseChange) (hP : PlaceDictionary₃) (hi : RamanujanSelberg.Inc k k') (ha : Adm k) (C : CycExt k k' d t τ η)
    (hd : d.Prime) (p p' : UC k) (r : UC k') (h1 : E1.BU p r) (h2 : E1.BU p' r) :
    ∃ (x : UC k) (c : AutomorphicTensorProduct.Pl k → ℂ), x.1.1 = 1 ∧ (∀ᶠ v in cofinite, RamanujanSelberg.sph x v ∧ RamanujanSelberg.sat x v = {c v}) ∧
      (∀ᶠ v in cofinite, RamanujanSelberg.sat p' v = (RamanujanSelberg.sat p v).map (c v * ·)) ∧
      ∀ᶠ w : AutomorphicTensorProduct.Pl k' in cofinite, c (w.under (𝓞 k)) ^ w.asIdeal.inertiaDeg (𝓞 k) = 1 := by
  obtain ⟨-, -, -, -, -, -, f5⟩ := hAC k k' d t τ η C hd ha
  obtain ⟨p1, -, -, -, -⟩ := hP k k' C.le hi
  obtain ⟨j, hj⟩ := f5 _ _ _ (E1.unit_one p) (E1.unit_one p') (E1.unit_one r)
    ((E1.baseChange_iff_weakBaseChange T C.le p1).1 h1) ((E1.baseChange_iff_weakBaseChange T C.le p1).1 h2)
  refine ⟨⟨⟨1, (η.pow j).cusp⟩, one_pos, BaseChangeAndInduction.Ar.unitary_cyclicChar_pow C hd j⟩, fun v => (lch (η.pow j) v (SymplecticTransfer.unif v) : ℂ), rfl,
    sat_cusp I (η.pow j), ?_, ?_⟩
  · filter_upwards [TotallyRealFunctoriality.eventually_satake_twist I.glob (η.pow j) {TotallyRealFunctoriality.ofUnitaryCusp p}] with v e
    rw [← hj, E1.satake_singleton_ofUnitaryCusp₂, E1.satake_singleton_ofUnitaryCusp₂] at e
    rw [e]
    exact Multiset.map_congr rfl fun z _ => mul_comm _ _
  · have o : ∀ {l : Fld} [NumberField l] (v : AutomorphicTensorProduct.Pl l), satI ({TotallyRealFunctoriality.ofUnitaryCusp (UC.one l)} : Isob l) v = {1} := fun v => by
      rw [E1.satake_singleton_ofUnitaryCusp₂]; exact (one_sat I.glob v).2
    have w0 : WBC C.le {TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)} {TotallyRealFunctoriality.ofUnitaryCusp (UC.one k')} := Eventually.of_forall fun w => by
      rw [o, o]; simp
    have q := ((I.p1 k k' d t τ η C hd _ _ _ _ (E1.unit_one (UC.one k)) (E1.unit_one (UC.one k))
      (E1.unit_one (UC.one k')) (E1.unit_one (UC.one k'))).1 w0).2.1
    filter_upwards [q, E1.ev_under (E := k') (TotallyRealFunctoriality.eventually_satake_twist I.glob η {TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)})] with w a b
    rw [(p1 w).1, (p1 w).2, b, o, o] at a
    simp only [Multiset.map_singleton, one_mul] at a
    have e := Multiset.singleton_inj.1 a
    rw [BaseChangeAndInduction.localCharacter_zpow]
    exact chr_pow _ j _ _ e.symm
end
end BaseChangeFibres₂
end SolubleTowers
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open RamanujanSelberg
open RamanujanSelberg.RamificationInertiaTransport (oi)
namespace BaseChangeFibres₂
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem ex_over (v : Pl F) : ∃ w : Pl E, w.under (𝓞 F) = v := by
  obtain ⟨Q, hm, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have hne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  refine ⟨⟨Q, hm.isPrime, hne⟩, HeightOneSpectrum.ext ?_⟩
  exact hl.over.symm

theorem unr_of {f : Form F} {g : Form E} (h : IsWeakBaseChange f g) : IsAlmostEverywhereUnramifiedForm f := by
  filter_upwards [E1.ev_over h] with v a
  obtain ⟨w, hw⟩ := ex_over (E := E) v
  obtain ⟨b, hb, -⟩ := a w hw
  exact ⟨b, hw ▸ hb⟩
end
section
variable {f k F K : Type} [Field f] [NumberField f] [Field k] [NumberField k] [Field F] [NumberField F] [Field K]
  [NumberField K] [Algebra f k] [Algebra F K] (s : f ≃+* F) (σ : k ≃+* K)
  (hc : ∀ x, σ (algebraMap f k x) = algebraMap F K (s x))
include hc
theorem tr (T : AutomorphicTransferInputs) (hM : ∀ (p p' : UC f) (r : UC k), E1.BU p r → E1.BU p' r →
    ∃ (x : UC f) (c : Pl f → ℂ), x.1.1 = 1 ∧ (∀ᶠ v in cofinite, sph x v ∧ sat x v = {c v}) ∧
      (∀ᶠ v in cofinite, sat p' v = (sat p v).map (c v * ·)) ∧
      ∀ᶠ w : Pl k in cofinite, c (w.under (𝓞 f)) ^ w.asIdeal.inertiaDeg (𝓞 f) = 1) : Fibres F K := by
  intro a a' g hb hb'
  obtain ⟨plF, hF, fwF, bwF⟩ := RamificationInertiaTransport.tr2 T.tr s
  obtain ⟨plK, hK, fwK, bwK⟩ := RamificationInertiaTransport.tr2 T.tr σ
  have hc' : ∀ x, σ.symm (algebraMap F K x) = algebraMap f k (s.symm x) := fun x => by
    apply σ.injective
    rw [hc, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hF' := E1.asIdeal_place_symm_eq_comap s plF hF
  have hK' := E1.asIdeal_place_symm_eq_comap σ plK hK
  have hu := RamificationInertiaTransport.under_placeTransport s σ hc plF plK hF hK
  have hfd : ∀ w : Pl K, (plK w).asIdeal.inertiaDeg (𝓞 f) = w.asIdeal.inertiaDeg (𝓞 F) := fun w => by
    rw [hK]; exact RamificationInertiaTransport.f_eq s σ hc w
  obtain ⟨π, hd⟩ := E1.dn_ex T a
  obtain ⟨π', hd'⟩ := E1.dn_ex T a'
  obtain ⟨ρ, hr⟩ := E1.dn_ex T g
  obtain ⟨p, dp⟩ := fwF π
  obtain ⟨p', dp'⟩ := fwF π'
  obtain ⟨r, dr⟩ := fwK ρ
  have rp : E1.MatchedPlacesParameters plF π p := ⟨dp.hsph, dp.hsat⟩
  have rp' : E1.MatchedPlacesParameters plF π' p' := ⟨dp'.hsph, dp'.hsat⟩
  have rr : E1.MatchedPlacesParameters plK ρ r := ⟨dr.hsph, dr.hsat⟩
  have b1 := E1.baseChange_of_matchedPlacesParameters s.symm σ.symm hc' plF.symm plK.symm hF' hK' rp.symm rr.symm (E1.baseChange_of_isWeakBaseChange hd hr hb)
  have b2 := E1.baseChange_of_matchedPlacesParameters s.symm σ.symm hc' plF.symm plK.symm hF' hK' rp'.symm rr.symm (E1.baseChange_of_isWeakBaseChange hd' hr hb')
  obtain ⟨x, c, hn, hx, hm, hf⟩ := hM p p' r b1 b2
  obtain ⟨pl2, h2, bw⟩ := T.tr F f s.symm
  have hinv : ∀ v : Pl F, pl2 (plF v) = v := fun v => by
    apply HeightOneSpectrum.ext
    ext y
    rw [h2, hF, Ideal.mem_comap]
    have e : (oi s : 𝓞 f →+* 𝓞 F) (RingOfIntegers.mapRingHom (s.symm : F →+* f) y) = y :=
      RingOfIntegers.ext (by simp [oi])
    rw [e]
  obtain ⟨x', hn', -, hx'⟩ := bw x
  obtain ⟨χ, hχ, hs, -⟩ := T.up F x'
  have e1 : ∀ᶠ v : Pl F in cofinite, sph x' v ∧ sat x' v = {c (plF v)} := by
    refine (plF.injective.tendsto_cofinite.eventually hx).mono fun v q => ?_
    have h3 := hx' (plF v)
    rw [hinv] at h3
    exact ⟨h3.1.2 q.1, by rw [h3.2.1 q.1, q.2]⟩
  have e2 := plK.injective.tendsto_cofinite.eventually hf
  refine ⟨χ, hχ.trans (hn'.trans hn), ?_, ?_⟩
  · filter_upwards [E1.ev_under (E := K) e1, e2] with w q1 q2
    rw [hu, hfd] at q2
    exact ⟨_, q1.2 ▸ hs _ q1.1, q2⟩
  · filter_upwards [E1.formParametersMatchAE_of_unramified_ae hd (unr_of hb), E1.formParametersMatchAE_of_unramified_ae hd' (unr_of hb'), e1,
      plF.injective.tendsto_cofinite.eventually hm, E1.sph_ae T π, E1.sph_ae T π'] with v g1 g2 q1 q3 s1 s2
    refine ⟨_, c (plF v), g1, q1.2 ▸ hs _ q1.1, ?_⟩
    have e : (sat π v).map (c (plF v) * ·) = sat π' v := by rw [← rp.2 v s1, ← q3, rp'.2 v s2]
    rw [e]
    exact g2
end
end BaseChangeFibres₂
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
theorem fib (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (m : ModelsInAlgClosure) (hP : PlaceDictionary₃) (hC : CyclicInductionAndBaseChange) : ∀ (K K' : Type) [Field K] [NumberField K] [Field K']
    [NumberField K'] [Algebra K K'], Admissible K → IsGalois K K' → (Module.finrank K K').Prime → Fibres K K' := by
  intro K K' _ _ _ _ _ ha hG hp
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -, hAd, -, hCy⟩ := m K K'
  obtain ⟨t, τ, η, C⟩ := hCy hG hp
  exact BaseChangeFibres₂.tr s σ hc T fun p p' r h1 h2 => BaseChangeFibres₂.model T I hC hP hi (hAd ha) C hp p p' r h1 h2
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.SelfTwistTempered
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem pow_of_ker {Γ : Type} [Group Γ] (ψ χ : Γ →* ℂˣ) {m : ℕ} (hm : 0 < m) (hψ : ∀ g, ψ g ^ m = 1)
    (hk : ∀ g, ψ g = 1 → χ g = 1) : ∃ j : ℕ, χ = ψ ^ j := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have fin : Finite ψ.range := by
    have : (ψ.range : Set ℂˣ) ⊆ (rootsOfUnity m ℂ : Subgroup ℂˣ) := by
      rintro _ ⟨g, rfl⟩
      exact (mem_rootsOfUnity _ _).2 (hψ g)
    exact Set.finite_coe_iff.2 ((Set.finite_coe_iff.1 (inferInstanceAs (Finite (rootsOfUnity m ℂ)))).subset this)
  haveI : IsCyclic ψ.range := isCyclic_of_subgroup_isDomain
    ((Units.coeHom ℂ).comp ψ.range.subtype) (Units.val_injective.comp Subtype.val_injective)
  obtain ⟨⟨_, g₀, rfl⟩, hg⟩ := IsCyclic.exists_generator (α := ψ.range)
  have o0 : 0 < orderOf (ψ g₀) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hψ g₀⟩)
  haveI : NeZero (orderOf (ψ g₀)) := ⟨o0.ne'⟩
  have pr : IsPrimitiveRoot ((ψ g₀ : ℂˣ) : ℂ) (orderOf (ψ g₀)) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf _)
  have c1 : ((χ g₀ : ℂˣ) : ℂ) ^ orderOf (ψ g₀) = 1 := by
    have : χ (g₀ ^ orderOf (ψ g₀)) = 1 := hk _ (by rw [map_pow, pow_orderOf_eq_one])
    rw [map_pow] at this
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  obtain ⟨j, -, hj⟩ := pr.eq_pow_of_pow_eq_one c1
  have hj' : χ g₀ = ψ g₀ ^ j := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hj.symm)
  refine ⟨j, MonoidHom.ext fun g => ?_⟩
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨ψ g, g, rfl⟩)
  have hi' : ψ g₀ ^ i = ψ g := congrArg Subtype.val hi
  have e : χ g = χ g₀ ^ i := by
    have : χ (g * (g₀ ^ i)⁻¹) = 1 := hk _ (by rw [map_mul, map_inv, map_zpow, hi', mul_inv_cancel])
    rw [map_mul, map_inv, map_zpow, mul_inv_eq_one] at this
    exact this
  rw [MonoidHom.pow_apply, e, hj', ← hi', ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
theorem exists_pow_eq_one_of_finiteLevel {k : Fld} [NumberField k] {ψ : Gal k →* ℂˣ} (fl : SolubleTowers.HasFiniteLevel₅ ψ) : ∃ m : ℕ, 0 < m ∧ ∀ g, ψ g ^ m = 1 := by
  obtain ⟨N, fN, hN⟩ := fl
  have := finiteIndex_gal_of_finiteDimensional N
  have : ((Gal N).subgroupOf (Gal k)).FiniteIndex := inferInstance
  have f2 : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf (Gal k)) fun g hg => hN g hg
  exact ⟨ψ.ker.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g => by
    rw [← map_pow]; exact Subgroup.pow_index_mem ψ.ker g⟩
theorem exStep (T : SolubleTowers.TwF) {k : Fld} [NumberField k] {ψ : Gal k →* ℂˣ} {χ : Hecke k} (fl : SolubleTowers.HasFiniteLevel₅ ψ) (a : IsArt ψ χ)
    (ne : ∃ g, ψ g ≠ 1) : ∃ (k₁ : Fld) (_ : NumberField k₁) (d : ℕ) (s : G) (σ : k₁ ≃+* k₁) (η : Hecke k) (j : ℕ),
      d.Prime ∧ CycExt k k₁ d s σ η ∧ η = χ.pow (j : ℤ) := by
  obtain ⟨K, st, hK⟩ := T.2.2.2.2.1 k ψ fl
  obtain ⟨n, tw⟩ := T.2.1 k K inferInstance st
  have fK : FiniteDimensional ℚ K := (T.1 n k K tw).2.1 inferInstance
  haveI : NumberField K := { to_finiteDimensional := fK }
  have hne : k ≠ K := by
    rintro rfl
    obtain ⟨g, hg⟩ := ne
    exact hg ((hK g).1 g.2)
  obtain ⟨k₁, _, d, s, σ, η, hd, C, hs1, -⟩ := T.2.2.1 k K st hne
  obtain ⟨χ₁, hk, ha⟩ := C.eta
  obtain ⟨m, hm, ho⟩ := exists_pow_eq_one_of_finiteLevel fl
  obtain ⟨j, rfl⟩ := pow_of_ker ψ χ₁ hm ho fun g hg => (hk g).2 (Gal_anti hs1.1 ((hK g).2 hg))
  obtain ⟨N, fN, hN⟩ := fl
  refine ⟨k₁, inferInstance, d, s, σ, η, j, hd, C, Hecke.ext' fun x => ?_⟩
  have := PotentialAutomorphyCyclicTowers.isArtinCharacter_zpow fN hN a (j : ℤ) x
  have e : ψ ^ (j : ℤ) = ψ ^ j := MonoidHom.ext fun g => by simp
  rw [e] at this
  rw [ha x, this]
theorem fix_pow {k : Fld} [NumberField k] (χ : Hecke k) (a : CF k) (h : twI χ {a} = {a}) (j : ℕ) :
    twI (χ.pow (j : ℤ)) {a} = {a} := by
  have h1 : TwistActionPoleCount.HeckePowerTwist χ 1 a = a := by
    have : cf (a.f.tw χ) a.2 = a := by simpa [twI] using h
    have e : TwistActionPoleCount.HeckePowerTwist χ 1 a = cf (a.f.tw χ) a.2 := by
      show cf (a.f.tw (χ.pow ((1 : ℕ) : ℤ))) a.2 = _
      rw [TwistActionPoleCount.pow_one']
    rw [e, this]
  have : TwistActionPoleCount.HeckePowerTwist χ j a = a := by
    induction j with
    | zero => exact TwistActionPoleCount.Tt_zero χ a
    | succ j ih => rw [TwistActionPoleCount.Tt_add, ih, h1]
  have e : twI (χ.pow (j : ℤ)) {a} = {TwistActionPoleCount.HeckePowerTwist χ j a} := by simp [twI, TwistActionPoleCount.HeckePowerTwist]
  rw [e, this]
end CyclicBaseChange.SelfTwistTempered
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.SelfTwistTempered
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem twFix (I : In) {k : Fld} [NumberField k] (χ : Hecke k) (a : CF k)
    (h : ∀ᶠ v in cofinite, (satI {a} v).map (A.cx χ v * ·) = satI {a} v) : twI χ {a} = {a} :=
  strongMultiplicityOneNonunitary_holds I k _ _ (by
    filter_upwards [TotallyRealFunctoriality.eventually_satake_twist I.glob χ {a}, h] with v e f
    rw [e]
    conv_rhs => rw [← f]
    exact Multiset.map_congr rfl fun z _ => mul_comm _ _)
theorem pow_one_of (I : In) {k : Fld} [NumberField k] (χ : Hecke k) {n : ℕ} (h : ∀ᶠ v in cofinite, A.cx χ v ^ n = 1) :
    χ.pow (n : ℤ) = Hecke.one k := by
  have e : ({cf (χ.pow (n : ℤ)).cusp one_pos} : Isob k) = {cf (Hecke.one k).cusp one_pos} := strongMultiplicityOneNonunitary_holds I k _ _ (by
    filter_upwards [SolubleTowers.BaseChangeFibres₂.sat_cusp I (χ.pow (n : ℤ)), h] with v a c
    simp only [satI, Multiset.singleton_bind]
    rw [a.2, (one_sat I.glob v).2]
    congr 1
    have l := DFunLike.congr_fun (localCharacter_npow χ n v) (SymplecticTransfer.unif v)
    have l2 : (lch χ v ^ n) (SymplecticTransfer.unif v) = lch χ v (SymplecticTransfer.unif v) ^ n := MonoidHom.pow_apply (lch χ v) n (SymplecticTransfer.unif v)
    rw [l, l2, Units.val_pow_eq_pow_val]
    exact c)
  have e2 := Multiset.singleton_inj.1 e
  refine Hecke.hecke_cusp_injective ?_
  exact eq_of_heq (Sigma.mk.inj_iff.1 (Subtype.mk.inj e2)).2
theorem norm_of {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} {s : Multiset ℂ}
    {t : AutomorphicTensorProduct.Pl k' → Multiset ℂ}
    (W : eulerPolynomial₂ s = ∏ᶠ w ∈ {w | und h w = v}, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (t w)))
    (T : ∀ w ∈ ov h v, ∀ β ∈ t w, ‖β‖ = 1) {α : ℂ} (hα : α ∈ s) (α0 : α ≠ 0) : ‖α‖ = 1 := by
  have e0 : (eulerPolynomial₂ s).eval α⁻¹ = 0 := by
    rw [SupportCharacterSeparation.ev_eul]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨α, hα, by field_simp; simp⟩)
  have ov' : (∏ᶠ w ∈ {w | und h w = v}, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (t w))) =
      ∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (t w)) := by
    rw [← finprod_mem_coe_finset]
    refine finprod_congr fun w => ?_
    rw [Finset.mem_coe, BaseChangeAndInduction.mem_placesOver₆]
    rfl
  rw [W, ov', Polynomial.eval_prod, Finset.prod_eq_zero_iff] at e0
  obtain ⟨w, hw, ew⟩ := e0
  rw [Polynomial.expand_eval, SupportCharacterSeparation.ev_eul] at ew
  obtain ⟨β, hβ, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ew)
  have nb := T w hw β hβ
  have e1 : β * α⁻¹ ^ fd h w = 1 := by linear_combination -e
  have n1 : ‖β * α⁻¹ ^ fd h w‖ = 1 := by rw [e1]; simp
  rw [norm_mul, nb, one_mul, norm_pow, norm_inv, inv_pow] at n1
  have n2 : ‖α‖ ^ fd h w = 1 := by simpa using n1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (BaseChangeAndInduction.fd_pos h w).ne').1 n2
theorem core (I : In) (T : SolubleTowers.TwF) (AC : SolubleTowers.CyclicInductionAndBaseChange) (art : SolubleTowers.ArtinReciprocityForCharacters) (D : A.Dua) (pk : A.PlK)
    (bT : ∀ (k : Fld) [NumberField k] (π : UC k), TotallyRealAndCMFunctoriality.Tempered π → RamanujanSelberg.TpR π)
    (t4 : ∀ (K : Fld) [NumberField K], SolubleTowers.Adm K → ∀ π : UC K, CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π)
    (h : ∀ (K : Fld) [NumberField K], SolubleTowers.Adm K → ∀ π : UC K, π.1.1 ≤ 6 → TotallyRealAndCMFunctoriality.Tempered π)
    {k : Fld} [NumberField k] (ad : SolubleTowers.Adm k) (x y : UC k) (hx : x.1.1 ≤ 12) (hy : y.1.1 = 1)
    (tw : ∀ᶠ u in cofinite, ∃ c, ArtinSatoTate.sa y u = {c} ∧ (ArtinSatoTate.sa x u).map (c * ·) = ArtinSatoTate.sa x u)
    (nt : ¬ ∀ᶠ u in cofinite, ArtinSatoTate.sa y u = {1}) : TotallyRealAndCMFunctoriality.Tempered x := by
  obtain ⟨-, -, -, d4, -⟩ := D k
  obtain ⟨χ, uχ, hχ⟩ := d4 y hy
  have sI : ∀ v, satI {TotallyRealFunctoriality.ofUnitaryCusp x} v = ArtinSatoTate.sa x v := fun v => Multiset.singleton_bind _ _
  have hc : ∀ᶠ v in cofinite, (ArtinSatoTate.sa x v).map (A.cx χ v * ·) = ArtinSatoTate.sa x v := by
    filter_upwards [tw, hχ] with v ⟨c, e, f⟩ g
    rw [g] at e
    rw [Multiset.singleton_inj.1 e]
    exact f
  have fx : twI χ {TotallyRealFunctoriality.ofUnitaryCusp x} = {TotallyRealFunctoriality.ofUnitaryCusp x} := twFix I χ _ (hc.mono fun v e => by rw [sI]; exact e)
  have ord : ∀ᶠ v in cofinite, A.cx χ v ^ x.1.1 = 1 := by
    filter_upwards [hc, ArtinSatoTate.Wt.sa_card I.glob x] with v e ⟨c, nz⟩
    have e1 := congrArg Multiset.prod e
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', c] at e1
    exact mul_right_cancel₀ (Multiset.prod_ne_zero fun m => nz 0 m rfl) (e1.trans (one_mul _).symm)
  have fo : IsOfFinOrder χ.χ := by
    have p := pow_one_of I χ ord
    have e : χ.χ ^ ((x.1.1 : ℕ) : ℤ) = χ.χ ^ x.1.1 := MonoidHom.ext fun g => by simp
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨x.1.1, x.2.1, by rw [← e]; exact congrArg Hecke.χ p⟩
  obtain ⟨ψ, fl, ar⟩ := (art k).2.1 χ fo
  have ne : ∃ g, ψ g ≠ 1 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    have e1 : ψ = 1 := MonoidHom.ext hn
    have χ1 : χ = Hecke.one k := Hecke.ext' fun z => by
      rw [ar z, e1, ClassFieldsTheory.D.hecke_one]
      rfl
    apply nt
    filter_upwards [hχ, SolubleTowers.BaseChangeFibres₂.sat_cusp I (Hecke.one k)] with v e f
    have o := (one_sat I.glob v).2
    rw [f.2] at o
    rw [e, χ1]
    exact o
  obtain ⟨k₁, _, d, s, σ, η, j, hd, C, rfl⟩ := exStep T fl ar ne
  have ft := fix_pow χ _ fx j
  obtain ⟨AI, BC, Fm⟩ := AC k k₁ d s σ _ C hd ad
  have ua : AutomorphicTensorProduct.Unit {TotallyRealFunctoriality.ofUnitaryCusp x} := fun π m => by rw [Multiset.mem_singleton.1 m]; exact x.2.2
  obtain ⟨A', uA', wA', -⟩ := BC (TotallyRealFunctoriality.ofUnitaryCusp x) x.2.2
  obtain ⟨b, ub, -, -, wb⟩ := (Fm.1 _ A' ua uA' wA').2 ft
  have ub' : b.f.Unitary := ub b (Multiset.mem_singleton_self _)
  have rk : x.1.1 = b.rk * d := by
    rw [← relfinrank_cyc C hd]
    exact CyclicBaseChange₃.rank_of_isWeakInduction I.wops C.le b _ wb
  have bl : b.rk ≤ 6 := by
    have h2 := hd.two_le
    nlinarith
  let bu : UC k₁ := ⟨b.1, b.2, ub'⟩
  have ad₁ : SolubleTowers.Adm k₁ := (T.1 1 k k₁ (SolubleTowers.PrimeCyclicTowerLe.step 0 k k k₁ d s σ _ C (SolubleTowers.PrimeCyclicTowerLe.refl 0 k) hd)).2.2.2.2.2 inferInstance ad
  have Tb := bT k₁ bu (h k₁ ad₁ bu bl)
  obtain ⟨ev, fb⟩ := (pk k₁).2.2 bu
  have tb : ∀ᶠ w in cofinite, ∀ β ∈ satI {b} w, ‖β‖ = 1 := by
    filter_upwards [ev] with w sw β hβ
    have e1 : satI {b} w = ArtinSatoTate.sa bu w := Multiset.singleton_bind _ _
    rw [e1, (fb w sw).1] at hβ
    exact (Tb.1 w sw).2 β hβ
  refine t4 k ad x ?_
  filter_upwards [sph_ev I {TotallyRealFunctoriality.ofUnitaryCusp x}, BaseChangeAndInduction.eventually_iff_forall_placesOver.1 tb, wb, ArtinSatoTate.Wt.sa_card I.glob x] with v sv t W ⟨_, nz⟩
  refine ⟨sv, fun α hα => norm_of C.le W t hα (nz α (sI v ▸ hα))⟩
end CyclicBaseChange.SelfTwistTempered
end
end
