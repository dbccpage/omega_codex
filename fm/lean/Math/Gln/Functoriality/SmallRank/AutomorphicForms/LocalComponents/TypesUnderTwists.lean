import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.LocalSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.QuasiCharacterParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Conjugates
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc cN)
open WeilDeligneTheory (ptV chQ)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.kb3
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

lemma mem_weilGroup_point_of_mem_inertia (P : Ideal Zb) (hP : P.IsMaximal) {x : G} (hx : x ∈ Ine P ⊓ Gal K) : x ∈ (pt K P hP).W :=
  (WeilDeligneTheory.weil.le (pt K P hP)).1 hx
lemma galoisChar_compNorm_eq_of_mem_inertia (h : K ≤ K') {P : Ideal Zb} (hP : P.IsMaximal) (μ : BaseChangeAndInduction.Chr (ptV K (pt K P hP).v)) {x : G}
    (hx : x ∈ Ine P ⊓ Gal K') : chQ (pt K' P hP) (cN h (pt K' P hP).v μ) x = chQ (pt K P hP) μ x := by
  have h1 := mem_weilGroup_point_of_mem_inertia P hP hx
  have h2 := mem_weilGroup_point_of_mem_inertia (K := K) P hP (inf_le_inf_left _ (Gal_anti h) hx)
  rw [DefiniteUnitaryGroup.weilCharacter_apply (x := pt K' P hP) _ ⟨x, h1⟩, DefiniteUnitaryGroup.weilCharacter_apply (x := pt K P hP) _ ⟨x, h2⟩]
  refine congrArg (fun z => ((μ z : ℂˣ) : ℂ)) (Units.ext ?_)
  exact (LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm (x := pt K P hP) (y := pt K' P hP) ⟨h, rfl⟩ _).trans
    (LocalCoefficients.Loc.WeilGroupRankOne.rc.norm (pt K P hP) (pt K' P hP) ⟨h, rfl⟩ ⟨x, h2⟩ ⟨x, h1⟩ rfl).symm

theorem nu_unit {π π' : Cusp K (Fin n)} (S : da.Sp) (hn : 0 < n) (u : π.Unitary) (u' : π'.Unitary) {v : AutomorphicTensorProduct.Pl K} {z : ℂ}
    (e : localComponentClass π v = tw (nu _ z) (localComponentClass π' v)) (a : (ptV K v).Kˣ) : ‖(nu (ptV K v) z a : ℂ)‖ = 1 := by
  have d := (S.glob K n π v hn).2.2.2.1
  have d' := (S.glob K n π' v hn).2.2.2.1
  have c1 := AutomorphicTensorProduct.cc_unit u v a
  have c2 := AutomorphicTensorProduct.cc_unit u' v a
  rw [e, BaseChangeAndInduction.cc_tw (BaseChangeAndInduction.nu_cont z) (by rw [d']; exact hn), d'] at c1
  simp only [d', ← e, d] at c1 c2
  simp only [mul_zero, Real.rpow_zero] at c1 c2
  rw [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, norm_mul, c2, mul_one, Units.val_pow_eq_pow_val, norm_pow] at c1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 c1

theorem unitary_singleton_of_unitary {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) : AutomorphicTensorProduct.Unit {cf π hn} :=
  fun _ m => Multiset.mem_singleton.1 m ▸ u

def IsobaricPrincipalSeriesAtPoint (A : Isob K) (P : Ideal Zb) (hP : P.IsMaximal) (X : Multiset (G → ℂ)) : Prop :=
  ∃ Y : Multiset (BaseChangeAndInduction.Chr (ptV K (pt K P hP).v)), isobaricSupport A (pt K P hP).v = Y.map ch ∧
    (∀ χ ∈ Y, Continuous χ ∧ ∃ z : ℂ, |z.re| < 1 / 2 ∧ ∀ a, ‖(χ a : ℂ)‖ = ‖(nu _ z a : ℂ)‖) ∧
    Multiset.Rel (fun χ ξ => ∀ g ∈ Ine P ⊓ Gal K, chQ (pt K P hP) χ g = ξ g) Y X

theorem unlinkedIsobaric_of_principalSeriesAtPoint {A : Isob K} {P : Ideal Zb} {hP : P.IsMaximal} {X : Multiset (G → ℂ)} (h : IsobaricPrincipalSeriesAtPoint A P hP X) : IsUnlinkedPrincipalSeriesIsobaric A P X := by
  obtain ⟨Y, a, b, c⟩ := h
  exact ⟨hP, Y, a, fun χ m => ⟨(b χ m).1, let ⟨z, r, e⟩ := (b χ m).2; ⟨z, r, fun x => by rw [kb.nu_eq]; exact e x⟩⟩, c⟩

theorem exists_principalSeriesAtPoint_of_unlinked {A : Isob K} {P : Ideal Zb} {X : Multiset (G → ℂ)} (h : IsUnlinkedPrincipalSeriesIsobaric A P X) : ∃ hP, IsobaricPrincipalSeriesAtPoint A P hP X := by
  obtain ⟨hP, Y, a, b, c⟩ := h
  exact ⟨hP, Y, a, fun χ m => ⟨(b χ m).1, let ⟨z, r, e⟩ := (b χ m).2; ⟨z, r, fun x => by rw [← kb.nu_eq]; exact e x⟩⟩, c⟩

theorem psv_unramified_twist {A A₀ : Isob K'} {P : Ideal Zb} {hP : P.IsMaximal} {X : Multiset (G → ℂ)} (h : IsobaricPrincipalSeriesAtPoint A₀ P hP X)
    {μ : BaseChangeAndInduction.Chr (ptV K' (pt K' P hP).v)} (cμ : Continuous μ) (hu : ∀ a, ‖(μ a : ℂ)‖ = 1)
    (hi : ∀ g ∈ Ine P ⊓ Gal K', chQ (pt K' P hP) μ g = 1) (e : isobaricSupport A (pt K' P hP).v = (isobaricSupport A₀ (pt K' P hP).v).map (tw μ)) :
    IsobaricPrincipalSeriesAtPoint A P hP X := by
  obtain ⟨Y, y1, y2, y3⟩ := h
  refine ⟨Y.map (μ * ·), ?_, ?_, ?_⟩
  · rw [e, y1, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun χ m => BaseChangeAndInduction.twist_charClass _ _
  · intro χ m
    obtain ⟨χ₀, m₀, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨c₀, z₀, r₀, n₀⟩ := y2 χ₀ m₀
    refine ⟨(cμ.mul c₀ :), z₀, r₀, fun a => ?_⟩
    rw [← n₀ a, MonoidHom.mul_apply, Units.val_mul, norm_mul, hu, one_mul]
  · rw [Multiset.rel_map_left]
    refine y3.mono fun χ m ξ _ r g hg => ?_
    refine (congrFun (LocalCoefficients.Loc.chQ_mul (x := pt K' P hP) (χ := μ) (χ' := χ)) g).trans ?_
    rw [Pi.mul_apply, hi g hg, one_mul, r g hg]

theorem typeUnramifiedTwist_of_locBC2 (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) : kb.TypeUnramifiedTwist := by
  rintro n K _ π π' P hn hK u u' ⟨hP, z, e⟩ ε ϑ ⟨tm, cop, ord, K', _, h, hn', A', t, i, uA', b, psi⟩
  obtain ⟨A, uA, b2⟩ := da.exists_weakBaseChange_of_fieldTower S t h {cf π hn} (unitary_singleton_of_unitary hn u)
  obtain ⟨hP2, psv⟩ := exists_principalSeriesAtPoint_of_unlinked (show IsUnlinkedPrincipalSeriesIsobaric A' P _ from psi)
  obtain rfl := Subsingleton.elim hP hP2
  obtain ⟨F, f⟩ := kb2.exists_localBaseChange_tower S B2 t h (pt K' P hP).v _ (ka.under_place_point h P hP)
  have ek : localComponentClass π (pt K P hP).v = tw (nu _ z) (localComponentClass π' (pt K P hP).v) := (kb.classAtPrime_eq_localComponentClass π P hP).symm.trans
    (e.trans (by rw [kb.classAtPrime_eq_localComponentClass, kb.nu_eq]; rfl))
  have nz := nu_unit S hn u u' ek
  set ν : BaseChangeAndInduction.Chr (ptV K (pt K P hP).v) := nu _ z with hν
  have cν : Continuous ν := BaseChangeAndInduction.nu_cont z
  have d' : 0 < dm (localComponentClass π' (pt K P hP).v) := by rw [(S.glob K n π' _ hn).2.2.2.1]; exact hn
  refine ⟨tm, cop, ord, K', inferInstance, h, hn, A, t, i, uA, b2, unlinkedIsobaric_of_principalSeriesAtPoint (psv_unramified_twist psv (μ := cN h (pt K' P hP).v ν)
    (BaseChangeAndInduction.continuous_compNorm (ka.under_place_point h P hP) cν) (fun a => nz _) (fun g hg => ?_) ?_)⟩
  · rw [galoisChar_compNorm_eq_of_mem_inertia h hP ν hg, hν, ← kb.nu_eq]
    exact kb.chQ_nu_inertia_eq_one _ z g (inf_le_inf_left _ (Gal_anti h) hg)
  · have s1 := f.sup _ _ (unitary_singleton_of_unitary hn u) uA b2
    have s2 := f.sup _ _ (unitary_singleton_of_unitary hn' u') uA' b
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at s1 s2
    rw [s1, s2]
    show (supp (localComponentClass π (pt K P hP).v)).bind F = ((supp (localComponentClass π' (pt K P hP).v)).bind F).map _
    rw [ek, BaseChangeAndInduction.supp_tw cν d', Multiset.bind_map,
      Multiset.bind_congr (g := fun c => (F c).map (tw (cN h (pt K' P hP).v ν)))
        fun c m => f.tw c (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp d' c m) ν cν, ← Multiset.map_bind]

end PolarisedDeformation.kb3
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc cN cU)
open WeilDeligneTheory (ptV chQ)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.kb3
variable {K K' : Fld} {n : ℕ} {P : Ideal Zb}

theorem commutator_mem_inertia_of_mem_decomposition {k : Fld} (fk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {a b : G} (ha : a ∈ loc k P) (hb : b ∈ loc k P) :
    a * b * a⁻¹ * b⁻¹ ∈ Ine P := by
  have := hP
  have := CharactersWithLocalConditions.nf k
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have key : ∀ g ∈ loc k P, ∀ x : Zb, ∃ m : ℕ, g • x - x ^ m ∈ P := fun g hg x => by
    have ix : IsIntegral ℚ (x : Qb) := (x.2.tower_top : IsIntegral ℚ (x : Qb))
    have fN : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(x : Qb)}) := IntermediateField.adjoin.finiteDimensional ix
    obtain ⟨c, σ, u, hσ, hu, uN, e⟩ := (LocalLiftingRing.unr k P φ fk hP hφ).1 _ fN g hg
    have ux : u • x = x := Subtype.ext (mem_Gal_adjoin.1 uN)
    refine ⟨GaloisComparison.qq k P ^ c, ?_⟩
    rw [e, mul_smul, mul_smul, ux]
    have h1 : σ • (φ ^ c • x) - φ ^ c • x ∈ P := (Subgroup.mem_inf.1 hσ).1 _
    have := P.add_mem h1 (ke.frob_pow hφ c x)
    simpa using this
  have dec : ∀ g ∈ loc k P, ∀ u v : Zb, u - v ∈ P → g • u - g • v ∈ P := fun g hg u v h => by
    rw [← smul_sub]
    have : g • P = P := (Subgroup.mem_inf.1 hg).1
    rw [← this]
    exact Ideal.smul_mem_pointwise_smul _ _ _ h
  intro y
  set x : Zb := a⁻¹ • b⁻¹ • y with hx
  obtain ⟨m, hm⟩ := key a ha x
  obtain ⟨l, hl⟩ := key b hb x
  have E : ∀ g ∈ loc k P, ∀ c d : ℕ, g • x - x ^ c ∈ P →
      Ideal.Quotient.mk P (g • x ^ d) = Ideal.Quotient.mk P x ^ (c * d) := fun g _ c d h => by
    rw [smul_pow', map_pow, Ideal.Quotient.eq.2 h, map_pow, ← pow_mul]
  have e1 : Ideal.Quotient.mk P (a • b • x) = Ideal.Quotient.mk P x ^ (m * l) := by
    rw [Ideal.Quotient.eq.2 (dec a ha _ _ hl), E a ha m l hm]
  have e2 : Ideal.Quotient.mk P (b • a • x) = Ideal.Quotient.mk P x ^ (l * m) := by
    rw [Ideal.Quotient.eq.2 (dec b hb _ _ hm), E b hb l m hl]
  have e0 : (a * b * a⁻¹ * b⁻¹) • y = a • b • x := by simp [hx, mul_smul]
  have e3 : b • a • x = y := by simp [hx]
  show (a * b * a⁻¹ * b⁻¹) • y - y ∈ P
  rw [e0, ← Ideal.Quotient.eq, e1, ← e3, e2, mul_comm]

theorem exists_normal_tower_inertia_le (hFl : PolarisedDeformation.K.Fl) (hK : Fd K) [NumberField K'] (t : FieldTower₃ K K') (hP : P.IsMaximal) (i : Ine P ⊓ Gal K ≤ Gal K') :
    ∃ L, FieldTower₃ K L ∧ da.Nor (kp K) L ∧ (∀ g ∈ Gal (kp K), Ine (g • P) ⊓ Gal K ≤ Gal L) ∧ loc L P ≤ Gal K' := by
  have fk := hK.1.tr.1
  have nK := gal_maximalRealSubfield_normalizes hK.1
  obtain ⟨K₂, t₂, f₂, -, -, H⟩ := hFl.1 K (kp K) {P} (fun _ => K') hK fk
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ ⟨by simpa using hP, by simp⟩ (fun Q hQ => by
      obtain rfl := Finset.mem_singleton.1 hQ
      refine ⟨inferInstance, fun g hg h hh => ?_⟩
      obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hh
      obtain ⟨h3, h4⟩ := Subgroup.mem_inf.1 h1
      have c := commutator_mem_inertia_of_mem_decomposition fk hP hg (Subgroup.mem_inf.2 ⟨h3, Gal_anti hK.1.le h4⟩)
      have c2 : g * h * g⁻¹ * h⁻¹ ∈ Gal K := mul_mem (nK g (Subgroup.mem_inf.1 hg).2 h h4) (inv_mem h4)
      simpa using mul_mem (i (Subgroup.mem_inf.2 ⟨c, c2⟩)) h2)
  have H' := H P (by simp)
  have := f₂.1.fd
  refine ⟨clo K K₂, tower_clo hK t₂, nor_kp_clo hK, fun g hg x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨x1, x2⟩ := Subgroup.mem_inf.1 hx
    refine mem_gal_clo_of_forall_cF x2 fun a ha => mem_gal_conjugateField_iff.2 ?_
    have hb : a⁻¹ * g ∈ Gal (kp K) := mul_mem (inv_mem ha) hg
    have hz : g⁻¹ * x * g ∈ loc K P ⊓ Gal K' := by
      have : g⁻¹ * x * g ∈ Ine P ⊓ Gal K := Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.1 x1, by
        simpa using nK _ (inv_mem hg) _ x2⟩
      exact Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Ine_le_Dec P (Subgroup.mem_inf.1 this).1, (Subgroup.mem_inf.1 this).2⟩, i this⟩
    have := ((H' _ hb).2 _).2 hz
    have := (Subgroup.mem_inf.1 this).2
    simpa [mul_assoc] using this
  · obtain ⟨x1, x2⟩ := Subgroup.mem_inf.1 hx
    have hh : 1 * x * 1⁻¹ ∈ loc K₂ ((1 : G) • P) := by
      rw [one_smul, one_mul, inv_one, mul_one]
      exact Subgroup.mem_inf.2 ⟨x1, Gal_anti le_clo_right x2⟩
    exact (Subgroup.mem_inf.1 (((H' 1 (one_mem _)).2 x).1 hh)).2

variable [NumberField K] [NumberField K']
variable {X : Multiset (G → ℂ)}

theorem psv_baseChange (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (t : FieldTower₃ K K') (h : K ≤ K') {hP : P.IsMaximal} {A : Isob K} {A' : Isob K'}
    (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (b : WBC h A A') (ps : IsobaricPrincipalSeriesAtPoint A P hP X) : IsobaricPrincipalSeriesAtPoint A' P hP X := by
  obtain ⟨Y, y1, y2, y3⟩ := ps
  obtain ⟨F, f⟩ := kb2.exists_localBaseChange_tower S B2 t h (pt K' P hP).v _ (ka.under_place_point h P hP)
  refine ⟨Y.map (cN h (pt K' P hP).v), ?_, fun χ m => ?_, ?_⟩
  · rw [f.sup A A' u u' b, y1, Multiset.bind_map, Multiset.map_map,
      Multiset.bind_congr (g := fun χ => {ch (cN h (pt K' P hP).v χ)}) fun χ m => f.ch χ (y2 χ m).1, Multiset.bind_singleton]
    rfl
  · obtain ⟨χ₀, m₀, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨c₀, z₀, r₀, n₀⟩ := y2 χ₀ m₀
    refine ⟨BaseChangeAndInduction.continuous_compNorm (ka.under_place_point h P hP) c₀, z₀, r₀, fun a => ?_⟩
    rw [← AutomorphicTensorProduct.nu_comp_norm h _ _ (ka.under_place_point h P hP)]
    exact n₀ _
  · rw [Multiset.rel_map_left]
    exact y3.mono fun χ _ ξ _ r g hg => (galoisChar_compNorm_eq_of_mem_inertia h hP χ hg).trans (r g (inf_le_inf_left _ (Gal_anti h) hg))

theorem psv_descent_of_loc_le_gal (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (t : FieldTower₃ K K') (h : K ≤ K') {hP : P.IsMaximal} {A : Isob K} {A' : Isob K'}
    (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (b : WBC h A A') (l : loc K P ≤ Gal K') (ps : IsobaricPrincipalSeriesAtPoint A' P hP X) : IsobaricPrincipalSeriesAtPoint A P hP X := by
  obtain ⟨Y, y1, y2, y3⟩ := ps
  obtain ⟨e, te, fe⟩ := da.support_baseChange_tower_of_split S t h P hP l
  obtain ⟨F, f⟩ := kb2.exists_localBaseChange_tower S B2 t h (pt K' P hP).v _ (ka.under_place_point h P hP)
  have q := fe A A' u u' b
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Y.map (cU e) := ⟨_, rfl⟩
  have cZ : ∀ χ ∈ Z, Continuous χ := fun χ m => by
    obtain ⟨χ₀, m₀, rfl⟩ := Multiset.mem_map.1 (hZ ▸ m)
    exact (y2 χ₀ m₀).1.comp (Continuous.units_map _ te.cont)
  have e1 : isobaricSupport A (pt K P hP).v = Z.map ch := by
    have := congrArg (Multiset.map (pull e.toRingHom)) (q.symm.trans y1)
    rw [Multiset.map_map, Multiset.map_map] at this
    have e3 : Y.map (ch ∘ cU e) = Y.map (pull e.toRingHom ∘ ch) :=
      Multiset.map_congr rfl fun c _ => (BaseChangeAndInduction.pull_character_class (c := e) c).symm
    rw [hZ, Multiset.map_map, e3]
    refine Eq.trans ?_ this
    conv_lhs => rw [← Multiset.map_id (isobaricSupport A _)]
    refine Multiset.map_congr rfl fun c _ => ?_
    simp only [Function.comp, id, BaseChangeAndInduction.pull_pull]
    rw [show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from RingHom.ext fun a => by simp, BaseChangeAndInduction.pull_id]
  have e2 : Y = Z.map (cN h (pt K' P hP).v) := by
    have := f.sup A A' u u' b
    rw [y1, e1, Multiset.bind_map, Multiset.bind_congr (g := fun χ => {ch (cN h (pt K' P hP).v χ)}) fun χ m => f.ch χ (cZ χ m),
      Multiset.bind_singleton] at this
    refine Multiset.map_injective BaseChangeAndInduction.charClass_injective ?_
    rw [Multiset.map_map]
    exact this
  refine ⟨Z, e1, fun χ m => ?_, ?_⟩
  · obtain ⟨χ₀, m₀, rfl⟩ := Multiset.mem_map.1 (hZ ▸ m)
    obtain ⟨c₀, z₀, r₀, n₀⟩ := y2 χ₀ m₀
    refine ⟨cZ _ m, z₀, r₀, fun a => ?_⟩
    rw [← BaseChangeAndInduction.nu_pull te z₀]
    exact n₀ _
  · rw [e2, Multiset.rel_map_left] at y3
    refine y3.mono fun χ _ ξ _ r g hg => ?_
    have hg' : g ∈ Ine P ⊓ Gal K' := Subgroup.mem_inf.2 ⟨hg.1, l (Subgroup.mem_inf.2 ⟨Ine_le_Dec P hg.1, hg.2⟩)⟩
    exact (galoisChar_compNorm_eq_of_mem_inertia h hP χ hg').symm.trans (r g hg')

theorem isPotentiallyPrincipalSeries_L (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hFl : PolarisedDeformation.K.Fl) (hK : Fd K) {π : Cusp K (Fin n)} (u : π.Unitary) (h : IsPotentiallyPrincipalSeries π P X) :
    ∃ (L : Fld) (_ : NumberField L) (hL : K ≤ L) (hn : 0 < n) (hP : P.IsMaximal) (A : Isob L), FieldTower₃ K L ∧ da.Nor (kp K) L ∧
      (∀ g ∈ Gal (kp K), Ine (g • P) ⊓ Gal K ≤ Gal L) ∧ AutomorphicTensorProduct.Unit A ∧ WBC hL {cf π hn} A ∧ IsobaricPrincipalSeriesAtPoint A P hP X := by
  obtain ⟨K', _, h', hn, A', t, i, uA', b, psi⟩ := h
  obtain ⟨hP, psv⟩ := exists_principalSeriesAtPoint_of_unlinked psi
  obtain ⟨L, tL, nL, iL, lL⟩ := exists_normal_tower_inertia_le hFl hK t hP i
  have fL := (ke.fieldTower_isUnramifiedCMField_and_le tL hK)
  have := da.nf fL.1
  obtain ⟨A, uA, bA⟩ := da.exists_weakBaseChange_of_fieldTower S tL fL.2 {cf π hn} (unitary_singleton_of_unitary hn u)
  have t₁ : FieldTower₃ L (L ⊔ K') := ke.fieldTower_sup_of_towers hK t tL
  have t₂ : FieldTower₃ K' (L ⊔ K') := by
    rw [sup_comm]
    exact ke.fieldTower_sup_of_towers hK tL t
  have f₄ := ke.fieldTower_isUnramifiedCMField_and_le t₁ fL.1
  have := da.nf f₄.1
  have h₂ : K' ≤ L ⊔ K' := le_sup_right
  obtain ⟨A₄, u₄, b₄⟩ := da.exists_weakBaseChange_of_fieldTower S t₁ f₄.2 A uA
  obtain ⟨A₅, u₅, b₅⟩ := da.exists_weakBaseChange_of_fieldTower S t₂ h₂ A' uA'
  obtain rfl := da.weakBaseChange_unique₃ S u₄ u₅ (da.weakBaseChange_trans S bA b₄) (da.weakBaseChange_trans S b b₅)
  refine ⟨L, inferInstance, fL.2, hn, hP, A, tL, nL, iL, uA, bA, psv_descent_of_loc_le_gal S B2 t₁ f₄.2 uA u₄ b₄ (fun x hx => ?_)
    (psv_baseChange S B2 t₂ h₂ uA' u₄ b₅ psv)⟩
  exact mem_Gal_sup.2 ⟨(Subgroup.mem_inf.1 hx).2, lL hx⟩

end PolarisedDeformation.kb3
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc cN cU)
open WeilDeligneTheory (ptV chQ)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.kb3
variable {K L a : Fld} [NumberField K] [NumberField L] {n : ℕ} {P : Ideal Zb}

theorem frob_e (S : da.Sp) (N : da.Nor a L) {g : G} (hg : g ∈ loc a P) (hP : P.IsMaximal) :
    ∃ e : (ptV L (pt L P hP).v).K ≃+* (ptV L (pt L P hP).v).K, AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧
      (∀ X : Isob L, isobaricSupport (cjI (da.rs L g) X) (pt L P hP).v = (isobaricSupport X (pt L P hP).v).map (pull e.toRingHom)) ∧
      ∀ (χ : BaseChangeAndInduction.Chr (ptV L (pt L P hP).v)), ∀ y ∈ Ine P ⊓ Gal L,
        chQ (pt L P hP) (cU e χ) y = chQ (pt L P hP) χ (g * y * g⁻¹) := by
  have g2 := (Subgroup.mem_inf.1 hg).2
  have e0 : g • P = P := (Subgroup.mem_inf.1 hg).1
  have k : ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), Q = g • P →
      AutomorphicTensorProduct.below (da.rs L g).toRingHom (pt L Q hQ).v = (pt L P hP).v := by
    rintro _ hQ rfl
    exact da.below_restrictAut_smul_place N g2 P hP hQ
  have := k P hP e0.symm
  obtain ⟨e, he, te, -, f⟩ := da.isobaricConj_local_support S _ this
  have T : WeilDeligneTheory.A.Tp (pt L P hP) (pt L P hP) g (da.rs L g) e := ⟨da.coe_rs_apply N g2, e0.symm, he⟩
  refine ⟨e, te, fun X => (f X).1, fun χ y hy => ?_⟩
  have T' := ClassFieldsTheory.X.transport_symm₂ T
  have := congrFun (ClassFieldsTheory.X.weilCharacter_transport ClassFieldsTheory.classFieldTheory_of_reciprocity T' χ) y
  rw [WeilDeligneTheory.restrictConjCharacter_of_mem (mem_weilGroup_point_of_mem_inertia P hP hy)] at this
  have h2 : cU e χ = χ.comp (WeilDeligneTheory.A.un e.toRingHom) := MonoidHom.ext fun b => congrArg χ (Units.ext rfl)
  rw [h2]
  simpa [mul_assoc] using this.symm
lemma orb_inj {e q n : ℕ} (cop : e.Coprime q) (ord : orderOf (q : ZMod e) = n) {u : ℂˣ} (hu : orderOf u = e) {i j j' : ℕ}
    (hj : j < n) (hj' : j' < n) (h : u ^ q ^ (i + j) = u ^ q ^ (i + j')) : j = j' := by
  have m := (pow_eq_pow_iff_modEq).1 h
  rw [hu] at m
  have c : (q : ZMod e) ^ (i + j) = (q : ZMod e) ^ (i + j') := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 m
    push_cast at this
    exact this
  let w := ZMod.unitOfCoprime q cop.symm
  have wv : (w : ZMod e) = q := ZMod.coe_unitOfCoprime _ _
  have ow : orderOf w = n := by rw [← ord, ← wv, orderOf_units]
  have c' : w ^ (i + j) = w ^ (i + j') := Units.ext (by push_cast; rw [wv]; exact c)
  have m2 := (pow_eq_pow_iff_modEq).1 c'
  rw [ow] at m2
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' i m2) hj hj'

theorem full_rank (S : da.Sp) (hGl : BaseChangeAndInduction.SupercuspidalGlobalisation) (hK : Fd K) {hL : K ≤ L} (tL : FieldTower₃ K L) (nL : da.Nor (kp K) L)
    {hP : P.IsMaximal} (iL : Ine P ⊓ Gal K ≤ Gal L) {ε : ℕ} {ϑ : G → ℂˣ} (tm : Tm K P ε ϑ) (cop : ε.Coprime (GaloisComparison.qq K P))
    (ord : orderOf (GaloisComparison.qq K P : ZMod ε) = n) {Y : Multiset (BaseChangeAndInduction.Chr (ptV L (pt L P hP).v))} (cY : ∀ χ ∈ Y, Continuous χ)
    (y3 : Multiset.Rel (fun χ ξ => ∀ g ∈ Ine P ⊓ Gal L, chQ (pt L P hP) χ g = ξ g) Y (charPowerOrbit n (GaloisComparison.qq K P) ϑ))
    {F : Cl (ptV K (pt K P hP).v) → Multiset (Cl (ptV L (pt L P hP).v))} (f : kb2.IsLocalBaseChangeMap₂ hL (pt K P hP).v (pt L P hP).v F)
    {a : Cl (ptV K (pt K P hP).v)} (ca : Cu a) (memF : ∀ b ∈ F a, ∃ χ ∈ Y, b = ch χ) : n ≤ dm a := by
  obtain ⟨cmK, -⟩ := PolarisedDeformation.fd_cm K hK
  have := hP
  obtain ⟨Φ, z, uΦ, eΦ⟩ := hGl K _ a ca
  obtain ⟨B, uB, bB⟩ := da.exists_weakBaseChange_of_fieldTower S tL hL {Φ} (fun x m => by rw [Multiset.mem_singleton.1 m]; exact uΦ)
  have cν : Continuous (nu (ptV K (pt K P hP).v) z) := BaseChangeAndInduction.nu_cont z
  have hν' := AutomorphicTensorProduct.nu_comp_norm hL _ _ (ka.under_place_point hL P hP) z
  have T : isobaricSupport B (pt L P hP).v = (F a).map (tw (nu _ z)) := by
    have := f.sup _ _ (fun x m => by rw [Multiset.mem_singleton.1 m]; exact uΦ) uB bB
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅, eΦ, (ca.tw cν).supp, Multiset.singleton_bind, f.tw a ca _ cν, hν'] at this
    exact this
  obtain ⟨φ, hφ⟩ := exists_frob K P
  have φl : φ ∈ loc (kp K) P := ⟨frob_Dec hφ, Gal_anti hK.1.le hφ.1⟩
  obtain ⟨e, te, fe, fχ⟩ := frob_e S nL φl hP
  have cjB : cjI (da.rs L φ) B = B := by
    have := ((S.wops K L hL {Φ} {Φ} B B).2 bB).2.2.2.2.1 1 (da.rs L φ) fun x => Subtype.ext
      ((da.coe_rs_apply nL φl.2 _).trans (mem_Gal.1 hφ.1 _ x.2))
    rw [da.isobaricConj_one] at this
    exact da.weakBaseChange_unique₃ S (da.unitary_isobaricConj _ uB) uB this bB
  have stab : (isobaricSupport B (pt L P hP).v).map (pull e.toRingHom) = isobaricSupport B (pt L P hP).v := by rw [← fe B, cjB]
  have step : ∀ χ ∈ Y, ch χ ∈ F a → cU e χ ∈ Y ∧ ch (cU e χ) ∈ F a := fun χ m hb => by
    have t1 : tw (nu _ z) (ch χ) ∈ isobaricSupport B (pt L P hP).v := T ▸ Multiset.mem_map_of_mem _ hb
    have t2 := Multiset.mem_map_of_mem (pull e.toRingHom) t1
    rw [stab, BaseChangeAndInduction.tw_pull, BaseChangeAndInduction.pull_character_class, BaseChangeAndInduction.nu_pull te, T] at t2
    obtain ⟨b, hb', eb⟩ := Multiset.mem_map.1 t2
    obtain ⟨χ₁, m₁, rfl⟩ := memF b hb'
    rw [BaseChangeAndInduction.twist_charClass, BaseChangeAndInduction.twist_charClass] at eb
    obtain rfl := mul_left_cancel (BaseChangeAndInduction.charClass_injective eb)
    exact ⟨m₁, hb'⟩
  have ne : F a ≠ 0 := fun e0 => by
    have := f.rk a ca
    rw [e0] at this
    simp only [BaseChangeAndInduction.rk, Multiset.map_zero, Multiset.sum_zero] at this
    exact ca.pos.ne this
  obtain ⟨b₀, hb₀⟩ := Multiset.exists_mem_of_ne_zero ne
  obtain ⟨χ₀, m₀, rfl⟩ := memF b₀ hb₀
  obtain ⟨ξ, hξ, r₀⟩ := Multiset.exists_mem_of_rel_of_mem y3 m₀
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hξ
  have hI : ∀ x ∈ Ine P ⊓ Gal K, x ∈ Ine P ⊓ Gal L := fun x hx => Subgroup.mem_inf.2 ⟨hx.1, iL hx⟩
  have chain : ∀ j, ∃ χ ∈ Y, ch χ ∈ F a ∧ ∀ x ∈ Ine P ⊓ Gal K,
      chQ (pt L P hP) χ x = ((ϑ x ^ GaloisComparison.qq K P ^ (i + j) : ℂˣ) : ℂ) := fun j => by
    induction j with
    | zero => exact ⟨χ₀, m₀, hb₀, fun x hx => r₀ x (hI x hx)⟩
    | succ j ih =>
      obtain ⟨χ, m, hb, r⟩ := ih
      obtain ⟨s1, s2⟩ := step χ m hb
      refine ⟨_, s1, s2, fun x hx => ?_⟩
      obtain ⟨c, hϑ⟩ := ha.frob_rel hK.1.fd hP tm cop hφ hx
      rw [fχ χ x (hI x hx), r _ c, hϑ, ← pow_mul, ← pow_succ', ← add_assoc]
  choose χf h1 h2 h3 using chain
  obtain ⟨x₀, hx₀, o⟩ := tm.2.2.2
  have card : Multiset.card (F a) = dm a := by
    rw [← f.rk a ca, BaseChangeAndInduction.rk, Multiset.map_congr rfl (g := fun _ => 1) fun b hb => ?_]
    · simp
    · obtain ⟨χ, m, rfl⟩ := memF b hb
      exact BaseChangeAndInduction.dim_charClass (cY χ m)
  rw [← card]
  refine le_trans ?_ (Multiset.toFinset_card_le (F a))
  have := Finset.card_le_card_of_injOn (s := Finset.range n) (t := (F a).toFinset) (fun j => ch (χf j))
    (fun j _ => Multiset.mem_toFinset.2 (h2 j)) fun j hj j' hj' e1 => ?_
  · simpa using this
  have e2 := BaseChangeAndInduction.charClass_injective e1
  have e3 := (h3 j x₀ hx₀).symm.trans ((congrArg (fun c => chQ (pt L P hP) c x₀) e2).trans (h3 j' x₀ hx₀))
  exact orb_inj cop ord o (Finset.mem_range.1 hj) (Finset.mem_range.1 hj') (Units.ext e3)

theorem typeImpliesSupercuspidal_of_globalisation (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hFl : PolarisedDeformation.K.Fl) (hGl : BaseChangeAndInduction.SupercuspidalGlobalisation) : kb.TypeImpliesSupercuspidal := by
  rintro n K _ π P hn hK u ε ϑ ⟨tm, cop, ord, pot⟩
  obtain ⟨L, _, hL, hn', hP, A, tL, nL, iL, uA, bA, Y, y1, y2, y3⟩ := isPotentiallyPrincipalSeries_L S B2 hFl hK u pot
  obtain ⟨F, f⟩ := kb2.exists_localBaseChange_tower S B2 tL hL (pt L P hP).v _ (ka.under_place_point hL P hP)
  have dπ : dm (localComponentClass π (pt K P hP).v) = n := (S.glob K n π _ hn).2.2.2.1
  have d0 : 0 < dm (localComponentClass π (pt K P hP).v) := by rw [dπ]; exact hn
  have sup : (supp (localComponentClass π (pt K P hP).v)).bind F = Y.map ch := by
    have := f.sup _ _ (unitary_singleton_of_unitary hn' u) uA bA
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at this
    exact this.symm.trans y1
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (LocalHarmonicAnalysis.DescendingProductExponents.supp_ne d0)
  have ca : Cu a := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp d0 a ha
  have memF : ∀ b ∈ F a, ∃ χ ∈ Y, b = ch χ := fun b hb => by
    have : b ∈ Y.map ch := sup ▸ Multiset.mem_bind.2 ⟨a, ha, hb⟩
    obtain ⟨χ, m, e⟩ := Multiset.mem_map.1 this
    exact ⟨χ, m, e.symm⟩
  have key := full_rank S hGl hK tL nL (by simpa using iL 1 (one_mem _)) tm cop ord (fun χ m => (y2 χ m).1) y3 f ca memF
  obtain ⟨S₁, e₁⟩ := Multiset.exists_cons_of_mem ha
  have h1 : BaseChangeAndInduction.rk (supp (localComponentClass π (pt K P hP).v)) = n := (BaseChangeAndInduction.rk_supp d0).trans dπ
  rw [e₁, BaseChangeAndInduction.rk, Multiset.map_cons, Multiset.sum_cons] at h1
  have h2 : (S₁.map dm).sum = 0 := by omega
  have h3 : S₁ = 0 := Multiset.eq_zero_of_forall_notMem fun c m => by
    have := Multiset.sum_eq_zero_iff.1 h2 (dm c) (Multiset.mem_map_of_mem _ m)
    have cc : Cu c := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp d0 c (e₁ ▸ Multiset.mem_cons_of_mem m)
    exact cc.pos.ne' this
  subst h3
  have := LocalHarmonicAnalysis.DescendingProductExponents.supp_one d0 e₁
  exact ⟨hP, by rw [kb.classAtPrime_eq_localComponentClass, this]; exact ca⟩

end PolarisedDeformation.kb3
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc cN cU)
open WeilDeligneTheory (ptV chQ)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.kb3
variable {K L : Fld} [NumberField L] {n : ℕ} {P : Ideal Zb} {X : Multiset (G → ℂ)}

theorem psv_dualI {hP : P.IsMaximal} {A : Isob L} (ps : IsobaricPrincipalSeriesAtPoint A P hP X) :
    IsobaricPrincipalSeriesAtPoint (AutomorphicTensorProduct.dualI A) P hP (X.map fun ξ y => (ξ y)⁻¹) := by
  obtain ⟨Y, y1, y2, y3⟩ := ps
  refine ⟨Y.map (·⁻¹), ?_, fun χ m => ?_, ?_⟩
  · rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_isobaricDual, y1, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun χ _ => BaseChangeAndInduction.classDual_character χ
  · obtain ⟨χ₀, m₀, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨c₀, z₀, r₀, n₀⟩ := y2 χ₀ m₀
    refine ⟨(c₀.inv :), -z₀, by simpa using r₀, fun a => ?_⟩
    rw [BaseChangeAndInduction.nu_neg]
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv]
    rw [n₀]
  · rw [Multiset.rel_map_left, Multiset.rel_map_right]
    refine y3.mono fun χ _ ξ _ r g hg => ?_
    have hW := mem_weilGroup_point_of_mem_inertia P hP hg
    show chQ (pt L P hP) χ⁻¹ g = (ξ g)⁻¹
    rw [← r g hg, DefiniteUnitaryGroup.weilCharacter_apply (x := pt L P hP) _ ⟨g, hW⟩, DefiniteUnitaryGroup.weilCharacter_apply (x := pt L P hP) _ ⟨g, hW⟩]
    simp

theorem psv_conj_of_support_pull {a : Fld} (N : da.Nor a L) {g : G} (hg : g ∈ Gal a) {hP : P.IsMaximal} {hQ : (g • P).IsMaximal}
    {e : (ptV L (pt L P hP).v).K ≃+* (ptV L (pt L (g • P) hQ).v).K} (te : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e)
    (T : WeilDeligneTheory.A.Tp (pt L P hP) (pt L (g • P) hQ) g (da.rs L g) e) {B C : Isob L}
    (hs : isobaricSupport C (pt L P hP).v = (isobaricSupport B (pt L (g • P) hQ).v).map (pull e.toRingHom)) (ps : IsobaricPrincipalSeriesAtPoint C P hP X) :
    IsobaricPrincipalSeriesAtPoint B (g • P) hQ (X.map fun ξ y => ξ (g⁻¹ * y * g)) := by
  obtain ⟨Y, y1, y2, y3⟩ := ps
  have q : isobaricSupport B (pt L (g • P) hQ).v = Y.map (ch ∘ cU e.symm) := by
    have := congrArg (Multiset.map (pull e.symm.toRingHom)) (hs.symm.trans y1)
    rw [Multiset.map_map, Multiset.map_map] at this
    refine Eq.trans ?_ (this.trans (Multiset.map_congr rfl fun c _ => BaseChangeAndInduction.pull_character_class (c := e.symm) c))
    conv_lhs => rw [← Multiset.map_id (isobaricSupport B _)]
    refine Multiset.map_congr rfl fun c _ => ?_
    simp only [Function.comp, id, BaseChangeAndInduction.pull_pull]
    rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from RingHom.ext fun a => by simp, BaseChangeAndInduction.pull_id]
  refine ⟨Y.map (cU e.symm), by rw [q, Multiset.map_map], fun χ m => ?_, ?_⟩
  · obtain ⟨χ₀, m₀, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨c₀, z₀, r₀, n₀⟩ := y2 χ₀ m₀
    refine ⟨c₀.comp (Continuous.units_map _ te.symm.cont), z₀, r₀, fun a => ?_⟩
    rw [← BaseChangeAndInduction.nu_pull te.symm z₀]
    exact n₀ _
  · rw [Multiset.rel_map_left, Multiset.rel_map_right]
    refine y3.mono fun χ _ ξ _ r y hy => ?_
    have hc : g⁻¹ * y * g ∈ Ine P ⊓ Gal L := Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.1 hy.1, by
      simpa using N _ (inv_mem hg) _ (Subgroup.mem_inf.1 hy).2⟩
    have := congrFun (ClassFieldsTheory.X.weilCharacter_transport ClassFieldsTheory.classFieldTheory_of_reciprocity T χ) y
    rw [WeilDeligneTheory.restrictConjCharacter_of_mem (mem_weilGroup_point_of_mem_inertia (g • P) hQ hy)] at this
    exact this.symm.trans (r _ hc)

theorem tameType_smul_conj_zpow (hK : Fd K) {g : G} (hg : g ∈ Gal (kp K)) {ε : ℕ} {ϑ : G → ℂˣ} (T : Tm K P ε ϑ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    Tm K (g • P) ε fun x => ϑ (g⁻¹ * x * g) ^ s := by
  have nK := gal_maximalRealSubfield_normalizes hK.1
  have c : ∀ y ∈ Ine (g • P) ⊓ Gal K, g⁻¹ * y * g ∈ Ine P ⊓ Gal K := fun y hy => Subgroup.mem_inf.2
    ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.1 hy.1, by simpa using nK _ (inv_mem hg) _ (Subgroup.mem_inf.1 hy).2⟩
  obtain ⟨hom, ⟨N, fN, hN⟩, hpow, x₀, hx₀, o⟩ := T
  have := fN
  refine ⟨fun a ha b hb => ?_, ⟨cF g N, IntermediateField.finiteDimensional_map _, fun y hy hn => ?_⟩, fun y hy => ?_,
    g * x₀ * g⁻¹, Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.2 (by simpa [mul_assoc] using hx₀.1), ?_⟩, ?_⟩
  · have e : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by group
    simp only [e]
    rw [hom _ (c a ha) _ (c b hb), mul_zpow]
  · simp only
    rw [hN _ (c y hy) (mem_gal_conjugateField_iff.1 hn), one_zpow]
  · simp only
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hpow _ (c y hy), one_zpow]
  · simpa using nK _ hg _ (Subgroup.mem_inf.1 hx₀).2
  · have e : g⁻¹ * (g * x₀ * g⁻¹) * g = x₀ := by group
    simp only [e]
    rcases hs with rfl | rfl
    · simpa using o
    · simpa using o

lemma orbitChars_comp_zpow_one (n q : ℕ) (ϑ : G → ℂˣ) (c : G → G) :
    charPowerOrbit n q (fun x => ϑ (c x) ^ (1 : ℤ)) = (charPowerOrbit n q ϑ).map fun ξ y => ξ (c y) := by
  simp only [charPowerOrbit, Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ => funext fun y => by simp
lemma orbitChars_comp_zpow_neg_one (n q : ℕ) (ϑ : G → ℂˣ) (c : G → G) :
    charPowerOrbit n q (fun x => ϑ (c x) ^ (-1 : ℤ)) = ((charPowerOrbit n q ϑ).map fun ξ y => (ξ y)⁻¹).map fun ξ y => ξ (c y) := by
  simp only [charPowerOrbit, Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ => funext fun y => by simp

lemma act_conj [NumberField K] [IsCMField K] (hK : Fd K) {g : G} (hg : g ∈ Gal (kp K)) (gK : g ∉ Gal K) (a : K) :
    g a = (IsCMField.complexConj K a : K) := by
  obtain ⟨c, hc⟩ := ke.conj_ex
  have c1 : c⁻¹ * g ∈ Gal K := hK.1.two _ (inv_mem (kb.conj_mem hc)) g hg
    (fun e => hK.1.cx c hc (by simpa using inv_mem e)) gK
  have c2 : g a = c a := by
    have := mem_Gal.1 c1 _ a.2
    simpa [AlgEquiv.mul_apply] using congrArg c this
  obtain ⟨φ, hφ⟩ := hc
  rw [c2]
  apply φ.injective
  rw [hφ]
  exact (IsCMField.complexEmbedding_complexConj K (φ.comp (algebraMap K Qb)) a).symm

theorem typeConjugatePrime_of_locBC2 (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hFl : PolarisedDeformation.K.Fl) : kb.TypeConjugatePrime := by
  rintro n K _ π P hn hK u g hg conjSelfDual₂ ε ϑ ⟨tm, cop, ord, pot⟩
  obtain ⟨L, _, hL, hn', hP, A, tL, nL, iL, uA, bA, ps⟩ := isPotentiallyPrincipalSeries_L S B2 hFl hK u pot
  have hQ := WeilDeligneTheory.smul_max hP g
  have N : da.Nor (kp K) K := gal_maximalRealSubfield_normalizes hK.1
  have qe : GaloisComparison.qq K (g • P) = GaloisComparison.qq K P := (N.tr hg).qq P
  obtain ⟨e, he, te, -, f⟩ := da.isobaricConj_local_support S _ (da.below_restrictAut_smul_place nL hg P hP hQ)
  have T : WeilDeligneTheory.A.Tp (pt L P hP) (pt L (g • P) hQ) g (da.rs L g) e := ⟨da.coe_rs_apply nL hg, rfl, he⟩
  have W := (S.wops K L hL {cf π hn'} {cf π hn'} A A).2 bA
  by_cases gK : g ∈ Gal K
  · simp only [if_pos gK]
    have cj : cjI (da.rs L g) A = A := by
      have := W.2.2.2.2.1 1 (da.rs L g) fun x => Subtype.ext ((da.coe_rs_apply nL hg _).trans (mem_Gal.1 gK _ x.2))
      rw [da.isobaricConj_one] at this
      exact da.weakBaseChange_unique₃ S (da.unitary_isobaricConj _ uA) uA this bA
    refine ⟨tameType_smul_conj_zpow hK hg tm 1 (Or.inl rfl), qe.symm ▸ cop, qe.symm ▸ ord, L, inferInstance, hL, hn', A, tL, iL g hg, uA, bA,
      unlinkedIsobaric_of_principalSeriesAtPoint (hP := hQ) ?_⟩
    rw [qe, orbitChars_comp_zpow_one]
    exact psv_conj_of_support_pull nL hg te T (by rw [← (f A).1, cj]) ps
  · simp only [if_neg gK]
    obtain ⟨-, cmK, ecj⟩ := conjSelfDual₂
    have c1 : cjI (da.rs L g) A = AutomorphicTensorProduct.dualI A := by
      have w1 := W.2.2.2.2.1 (IsCMField.complexConj K).toRingEquiv (da.rs L g) fun x => Subtype.ext
        ((da.coe_rs_apply nL hg _).trans (act_conj hK hg gK x))
      have e1 : cjI (IsCMField.complexConj K).toRingEquiv {cf π hn'} = AutomorphicTensorProduct.dualI {cf π hn'} := by
        simp [cjI, AutomorphicTensorProduct.dualI, ecj]
      rw [e1] at w1
      exact da.weakBaseChange_unique₃ S (da.unitary_isobaricConj _ uA) (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual uA) w1 W.2.2.1
    refine ⟨tameType_smul_conj_zpow hK hg tm (-1) (Or.inr rfl), qe.symm ▸ cop, qe.symm ▸ ord, L, inferInstance, hL, hn', A, tL, iL g hg, uA, bA,
      unlinkedIsobaric_of_principalSeriesAtPoint (hP := hQ) ?_⟩
    rw [qe, orbitChars_comp_zpow_neg_one]
    exact psv_conj_of_support_pull nL hg te T (B := A) (C := AutomorphicTensorProduct.dualI A) (by rw [← c1]; exact (f A).1) (psv_dualI ps)

end PolarisedDeformation.kb3
end
end
section
open scoped Classical Pointwise
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp Fixes)

theorem K.lo' (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hTS : kb.TypeImpliesSupercuspidal) (hTU : kb.TypeUnramifiedTwist) (hTC : kb.TypeConjugatePrime) : K.Lo := by
  intro n K _ π P hn fd hu
  refine ⟨?_, fun u hu0 ho h => kb.regular_algebraic_of_arith_progression π hu0 ho h, PolarisedDeformation.ka.sph_AE π, kb.sph_iff hG hE hn hu, kb.iwa_of_sph₂,
    fun s b h => kb.iwa_of_parF h, fun d h => ⟨kb.hasIwahoriFixedVector_of_hook h, fun d' h0 h1 => kb.hasHookParahoricFixedVector_of_le h h0 h1⟩,
    fun X h => ⟨kb.isPotentiallyPrincipalSeries_of_unlinked hn hu h, kb.card_eq_of_isUnlinkedPrincipalSeries hG hn h, fun X' h' => kb.isUnlinkedPrincipalSeries_of_rel h h', kb.exists_field_trivialising_principalSeries h⟩,
    fun e ϑ h => hTS n K π P hn fd hu e ϑ h,
    fun π' hu' h => ⟨kb.isUnramifiedTwistAt_symm h, fun h' => kb.isSupercuspidalAt_of_isUnramifiedTwistAt h h', fun e ϑ ht => hTU n K π π' P hn fd hu hu' h e ϑ ht⟩,
    fun g hg conjSelfDual₂ => ⟨kb.split_smul_of_mem_gal_maximalReal fd hg, kb.spherical_smul hG hn conjSelfDual₂ hg hE, kb.isSupercuspidalAt_smul hG hn conjSelfDual₂ hg, kb.iwa_smul hG hn conjSelfDual₂ hg,
      fun d h => kb.hookFixed_smul hG hn conjSelfDual₂ hg h, fun X h => kb.exists_psu_smul hG hn conjSelfDual₂ hg h,
      fun s b h _ => kb.parahoricFixed_smul₂ hG hn conjSelfDual₂ hg h, fun e ϑ h => hTC n K π P hn fd hu g hg conjSelfDual₂ e ϑ h⟩⟩
  exact and_congr_right fun _ => kb.weight_zero_iff_arith_progression_one π

theorem K.lo (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hFl : K.Fl) (hGl : BaseChangeAndInduction.SupercuspidalGlobalisation) : K.Lo :=
  K.lo' hG hE (kb3.typeImpliesSupercuspidal_of_globalisation S B2 hFl hGl) (kb3.typeUnramifiedTwist_of_locBC2 S B2) (kb3.typeConjugatePrime_of_locBC2 S B2 hFl)

end PolarisedDeformation
end
end
