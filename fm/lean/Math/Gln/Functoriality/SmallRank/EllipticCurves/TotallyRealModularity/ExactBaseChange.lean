import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedRestriction
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.TemperedParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionForm
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeilCharactersSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SpectralIdentityClassForm
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.Bx
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp UC incl restrictRealParameterToComplex)
open AutomorphicTensorProduct (cf satI SphI WBC und fd)
open PolarisedDeformation (pt Sph)
variable {k K : Fld} [NumberField k] [NumberField K]
def toI (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K) : AutomorphicTensorProduct.Isob K := S.map fun p => TotallyRealFunctoriality.ofUnitaryCusp p.1
theorem unitary_toI₂ (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K) : AutomorphicTensorProduct.Unit (toI S) := fun c hc => by
  obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hc
  exact p.1.2.2
theorem spherical_and_satake_toI {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K} (u : TotallyRealAndCMFunctoriality.Unitary S) {w : AutomorphicTensorProduct.Pl K} {a : Multiset ℂ} (h : RamanujanSelberg.HasIsobaricSatake S w a) :
    SphI (toI S) w ∧ satI (toI S) w = a := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hc
    exact h.1 p hp
  · rw [h.2, satI, toI, Multiset.bind_map]
    refine Multiset.bind_congr fun p hp => ?_
    have e : p.2 = 0 := u p hp
    simp only [e, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
    rfl
theorem satI_singleton₂ {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl K) : satI {cf π hn} v = AutomorphicTensorProduct.sat (π.loc v) :=
  Multiset.singleton_bind _ _
theorem card_coI_eq_rank (A : AutomorphicTensorProduct.Isob K) (w : AutomorphicRepresentationsGL.CP K) : Multiset.card (TotallyRealFunctoriality.coI A w) = AutomorphicTensorProduct.rank A := by
  rw [TotallyRealFunctoriality.coI, Multiset.card_bind, AutomorphicTensorProduct.rank]
  refine congrArg _ (Multiset.map_congr rfl fun c _ => ?_)
  obtain ⟨a, -, e, -⟩ := (((LocalHarmonicAnalysis.locAll.2.1 K c.rk c.f).2 w).1 _).2 rfl
  show Multiset.card (c.f.parC w) = c.rk
  rw [e]; simp
theorem recS_co_eq_coI_toI {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K} (u : TotallyRealAndCMFunctoriality.Unitary S) (w : AutomorphicRepresentationsGL.CP K) : (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).co w = TotallyRealFunctoriality.coI (toI S) w := by
  show S.bind _ = (S.map _).bind _
  rw [Multiset.bind_map]
  refine Multiset.bind_congr fun p hp => ?_
  have e : p.2 = 0 := u p hp
  simp only [e, Complex.ofReal_zero, add_zero, Prod.mk.eta, Multiset.map_id']
  rfl
theorem res_key (h : k ≤ K) (π : UC k) {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K} (u : TotallyRealAndCMFunctoriality.Unitary S) (hR : TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.isobaricLocalParameters S))
    (w : AutomorphicTensorProduct.Pl K) (s : (π.1.2.loc (und h w)).Sph) :
    SphI (toI S) w ∧ satI (toI S) w = (AutomorphicTensorProduct.sat (π.1.2.loc (und h w))).map (· ^ fd h w) := by
  letI := (incl h).toAlgebra
  have hi : RamanujanSelberg.Inc k K := fun _ => rfl
  have e : w.under (𝓞 k) = und h w := HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl)
  have hw : RamanujanSelberg.sph π (w.under (𝓞 k)) := e ▸ s
  obtain ⟨P1, -, -⟩ := RamanujanSelberg.parS RamanujanSelberg.parU K S
  obtain ⟨o, r⟩ := RamanujanSelberg.unramifiedParameterRestriction_holds k K h hi w
  obtain ⟨r1, r2⟩ := r _ ((RamanujanSelberg.parU k π _).1.1 hw)
  have e' := hR.1 _ w o
  have t := P1 w (e' ▸ r1)
  rw [e', r2, (RamanujanSelberg.parU k π _).2 hw, e, ← BaseChangeAndInduction.Q.fd_eq h w] at t
  exact spherical_and_satake_toI u t
theorem res_wt : restrictRealParameterToComplex {((.inr (1, 0), 0) : SymmetricPowerDeduction.RI × ℝ)} = {(1, 0), (-1, 0)} := by
  simp [restrictRealParameterToComplex]
theorem bcX (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) : BcX := by
  intro k K _ _ _ _ h π hw
  let u : UC k := ⟨⟨2, π⟩, two_pos, hw.1⟩
  obtain ⟨S, uS, hR⟩ := C.isobaricBaseChangeCM k K h ‹_› u
  have T : TotallyRealAndCMFunctoriality.Tempered u := C.c3a k u (by show 2 ≤ 5; omega)
  have key := res_key h u uS hR
  have ae : ∀ᶠ w in cofinite, (π.loc (und h w)).Sph := BaseChangeAndInduction.eventually_placeUnder (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  have co : ∀ w, TotallyRealFunctoriality.coI (toI S) w = {(1, 0), (-1, 0)} := fun w => by
    let v : AutomorphicRepresentationsGL.RP k := ⟨w.1.comap (incl h), IsTotallyReal.isReal _⟩
    have t := hR.2.2 v w rfl
    rw [recS_co_eq_coI_toI uS] at t
    refine t.trans ?_
    show restrictRealParameterToComplex (π.parR v) = _
    rw [hw.2 v, res_wt]
  refine ⟨toI S, unitary_toI₂ S, ?_, ?_, ?_, co, ?_⟩
  · obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
    have c := card_coI_eq_rank (toI S) ⟨w, IsTotallyComplex.isComplex w⟩
    rw [co] at c
    simpa using c.symm
  · refine ae.mono fun w s => ⟨(key w s).1, fun α hα => ?_⟩
    rw [(key w s).2] at hα
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hα
    rw [norm_pow, ((RamanujanSelberg.TemperedSatakeParameter.tempered_parameter_iff_of_spherical H u _ s).1 (T.1 _)).2 β hβ, one_pow]
  · exact ae.mono fun w s => (key w s).2.trans (by rw [satI_singleton₂])
  · rintro P hP ⟨hP', s⟩ hl
    have e : und h (pt K P hP).v = (pt k P hP).v := CMBaseChange.und_eq_of_under_eq h P _ _ rfl rfl
    have f : fd h (pt K P hP).v = 1 := CMBaseChange.inertiaDeg_eq_one_of_decomposition_le h P hP _ rfl hl
    have t := key (pt K P hP).v (e ▸ s)
    refine ⟨t.1, ?_⟩
    rw [sI, t.2, e, f]
    simp
    rfl
end TotallyRealModularity.Bx
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.Bx
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp UC incl restrictRealParameterToComplex)
open AutomorphicTensorProduct (cf satI SphI WBC IsWeakAutomorphicInduction und fd eulerPolynomial₂)
open PolarisedDeformation (pt Sph)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem card_res (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Multiset.card φ ≤ Multiset.card (restrictRealParameterToComplex φ) := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have e : restrictRealParameterToComplex (a ::ₘ t) = restrictRealParameterToComplex {a} + restrictRealParameterToComplex t := by simp [restrictRealParameterToComplex]
    have : 1 ≤ Multiset.card (restrictRealParameterToComplex {a}) := by
      obtain ⟨c | c, x⟩ := a <;> simp [restrictRealParameterToComplex]
    rw [e, Multiset.card_add, Multiset.card_cons]
    omega
theorem res_inv {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : restrictRealParameterToComplex φ = {(1, 0), (-1, 0)}) : φ = {(.inr (1, 0), 0)} := by
  rcases Multiset.empty_or_exists_mem φ with rfl | ⟨a, ha⟩
  · simp [restrictRealParameterToComplex] at h
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  have e : restrictRealParameterToComplex (a ::ₘ t) = restrictRealParameterToComplex {a} + restrictRealParameterToComplex t := by simp [restrictRealParameterToComplex]
  obtain ⟨c | c, x⟩ := a
  · exfalso
    have m : ((0 : ℤ), (x : ℂ) + c.2 * Complex.I) ∈ restrictRealParameterToComplex (((.inl c, x) : SymmetricPowerDeduction.RI × ℝ) ::ₘ t) := by
      rw [e]; simp [restrictRealParameterToComplex]
    rw [h] at m
    simp at m
  · have m : (((c.1 : ℕ) : ℤ), (x : ℂ) + c.2 * Complex.I) ∈ restrictRealParameterToComplex (((.inr c, x) : SymmetricPowerDeduction.RI × ℝ) ::ₘ t) := by
      rw [e]; simp [restrictRealParameterToComplex]
    rw [h] at m
    have p : (0 : ℤ) < ((c.1 : ℕ) : ℤ) := by exact_mod_cast c.1.pos
    have m' : ((c.1 : ℕ) : ℤ) = 1 ∧ (x : ℂ) + c.2 * Complex.I = 0 := by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Prod.mk.injEq] at m
      rcases m with m | m
      · exact m
      · omega
    have c2 : Multiset.card (restrictRealParameterToComplex (((.inr c, x) : SymmetricPowerDeduction.RI × ℝ) ::ₘ t)) = 2 + Multiset.card (restrictRealParameterToComplex t) := by
      rw [e, Multiset.card_add]; simp [restrictRealParameterToComplex]
    rw [h] at c2
    have c3 : Multiset.card (restrictRealParameterToComplex t) = 0 := by simpa using c2.symm
    have t0 : t = 0 := Multiset.card_eq_zero.1 (Nat.le_zero.1 (c3 ▸ card_res t))
    have hx : x = 0 := by simpa using congrArg Complex.re m'.2
    have ht : c.2 = 0 := by simpa using congrArg Complex.im m'.2
    have h1 : c.1 = 1 := PNat.coe_eq_one_iff.1 (by exact_mod_cast m'.1)
    subst t0
    obtain ⟨c1, c2'⟩ := c
    simp only at h1 ht
    subst h1 ht hx
    rfl
theorem eul_sum {ι : Type} (s : Finset ι) (F : ι → Multiset ℂ) : eulerPolynomial₂ (∑ i ∈ s, F i) = ∏ i ∈ s, eulerPolynomial₂ (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    simp [eulerPolynomial₂, Multiset.map_add, Multiset.prod_add]
theorem eul_root (s : Multiset ℂ) (f : ℕ) (hf : 0 < f) : eulerPolynomial₂ (s.bind (nthRoots f)) = expand ℂ f (eulerPolynomial₂ s) := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a t ih =>
    have e := RamanujanSelberg.CuspFormClausesFromReps.eul f hf a
    simp only [pow_one] at e
    have e2 : eulerPolynomial₂ (a ::ₘ t) = (1 - C a * X) * eulerPolynomial₂ t := by simp [eulerPolynomial₂]
    have e3 : eulerPolynomial₂ (nthRoots f a + t.bind (nthRoots f)) = eulerPolynomial₂ (nthRoots f a) * eulerPolynomial₂ (t.bind (nthRoots f)) := by
      simp [eulerPolynomial₂, Multiset.map_add, Multiset.prod_add]
    rw [Multiset.cons_bind, e3, ih, e2, map_mul]
    congr 1
    rw [eulerPolynomial₂, e]
    simp
theorem weakInduction_of_satake_eq (h : k ≤ K) (π : UC K) {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k} (u : TotallyRealAndCMFunctoriality.Unitary S)
    (H : letI := (incl h).toAlgebra; ∀ v : RamanujanSelberg.Pl k, (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 k) = v →
      w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ RamanujanSelberg.sph π w) →
      RamanujanSelberg.HasIsobaricSatake S v (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 k) = v}, (RamanujanSelberg.sat π w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 k))))) :
    IsWeakAutomorphicInduction h {TotallyRealFunctoriality.ofUnitaryCusp π} (toI S) := by
  letI := (incl h).toAlgebra
  have e : ∀ w : AutomorphicTensorProduct.Pl K, w.under (𝓞 k) = und h w := fun w => HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl)
  filter_upwards [CMBaseChange.eventually_unramifiedIn h, (BaseChangeAndInduction.ev_ov' (h := h)).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π.1.2)] with v hu hs
  have hv : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ RamanujanSelberg.sph π w := fun w hw => by
    have o : und h w = v := (e w).symm.trans hw
    exact ⟨(BaseChangeAndInduction.Q.ramification_inertia_unramified_place h v).1 hu w.asIdeal ⟨w.isPrime, RamanujanSelberg.CuspFormClausesFromReps.lo.1 hw⟩, hs w o⟩
  have t := (spherical_and_satake_toI u (H v hv)).2
  have s1 : {w : RamanujanSelberg.Pl K | w.under (𝓞 k) = v} = ↑(BaseChangeAndInduction.ov h v) := Set.ext fun w => by
    rw [Finset.mem_coe, BaseChangeAndInduction.mem_placesOver₆, Set.mem_ofPred_eq, e]
  have s2 : {w | und h w = v} = (↑(BaseChangeAndInduction.ov h v) : Set (RamanujanSelberg.Pl K)) := Set.ext fun w => by
    rw [Finset.mem_coe, BaseChangeAndInduction.mem_placesOver₆, Set.mem_ofPred_eq]
  refine Eq.trans ?_ (show ∏ᶠ w ∈ ({w | und h w = v} : Set (RamanujanSelberg.Pl K)), expand ℂ (fd h w) (eulerPolynomial₂ (satI {TotallyRealFunctoriality.ofUnitaryCusp π} w)) = _ from rfl)
  rw [t, s1, s2, finsum_mem_coe_finset, finprod_mem_coe_finset, eul_sum]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [eul_root _ _ (Ideal.inertiaDeg_pos _ _), BaseChangeAndInduction.Q.fd_eq h w]
  exact congrArg (fun s => expand ℂ _ (eulerPolynomial₂ s)) (Multiset.singleton_bind _ _).symm
theorem exa (G : BaseChangeAndInduction.Glob) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (M : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (f : CyclicBaseChange.BcF) : ExactnessAtSplitPlacesAndInfinity := by
  intro F K _ _ _ _ g π A c uπ uA wA hc wB hπ
  have r : c.rk = 2 := by
    have := (f F K g.1).1 _ _ wB
    simpa [AutomorphicTensorProduct.rank] using this.symm
  obtain ⟨⟨n, ρ⟩, hn⟩ := c
  obtain rfl : n = 2 := r
  have uρ : ρ.Unitary := uA _ hc
  let u : UC F := ⟨⟨2, ρ⟩, two_pos, uρ⟩
  let uK : UC K := ⟨⟨2, π⟩, two_pos, uπ⟩
  obtain ⟨S', uS', hR⟩ := C.isobaricBaseChangeCM F K g.1 ‹_› u
  have key := res_key g.1 u uS' hR
  have e1 : toI S' = {cf π two_pos} := M K _ _ (unitary_toI₂ S') (fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uπ) (by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := g.1) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ), wB] with w s b
    refine (key w s).2.trans (Eq.trans ?_ b.symm)
    rw [satI_singleton₂])
  letI := (incl g.1).toAlgebra
  obtain ⟨S, uS, h1, -⟩ := RamanujanSelberg.b1 RamanujanSelberg.parU RamanujanSelberg.parS RamanujanSelberg.unramifiedParameterInduction_holds F K (fun _ => rfl) (.inr ‹_›) C uK
  have e2 : A = toI S := M F _ _ uA (unitary_toI₂ S) (by
    filter_upwards [wA, weakInduction_of_satake_eq g.1 uK uS h1, BaseChangeAndInduction.ae_card G A, BaseChangeAndInduction.ae_card G (toI S)] with v e e' c c'
    exact BaseChangeAndInduction.eq_of_eulerPoly_eq c.2 c'.2 (e.trans e'.symm))
  obtain ⟨p, hp, ep⟩ : ∃ p ∈ S, TotallyRealFunctoriality.ofUnitaryCusp p.1 = ⟨⟨2, ρ⟩, hn⟩ := by
    rw [e2] at hc
    obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 hc
    exact ⟨p, hp, e⟩
  have ep' : p.1 = u := by
    have e0 : (TotallyRealFunctoriality.ofUnitaryCusp p.1).1 = (⟨2, ρ⟩ : Σ n : ℕ, Cusp F (Fin n)) := congrArg Subtype.val ep
    exact Subtype.ext e0
  refine ⟨ρ, rfl, ⟨uρ, fun v => ?_⟩, fun P hP hx => ?_⟩
  · have sj : Function.Surjective (fun w : InfinitePlace K => w.comap (algebraMap F K)) := InfinitePlace.comap_surjective
    obtain ⟨w, hw⟩ := sj v.1
    have t := hR.2.2 v ⟨w, IsTotallyComplex.isComplex w⟩ hw
    rw [recS_co_eq_coI_toI uS', e1] at t
    have t' : π.parC ⟨w, IsTotallyComplex.isComplex w⟩ = restrictRealParameterToComplex (ρ.parR v) := (Multiset.singleton_bind _ _).symm.trans t
    rw [hπ] at t'
    exact res_inv t'.symm
  · have hl : AutomorphyLiftingStatement.loc F P ≤ Gal K := by simpa using (hx 1 (Gal F).one_mem).1
    obtain ⟨v, hvP, hv⟩ : ∃ v : AutomorphicTensorProduct.Pl F, P.under (𝓞 F) = v.asIdeal ∧ v = (pt F P hP).v := ⟨_, rfl, rfl⟩
    have sp : AutomorphicTensorProduct.SplitIn g.1 v := (CMBaseChange.splitIn_iff_decomposition_inf_le g g.1 P hP _ hvP).2 hl
    have hs : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v →
        w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ RamanujanSelberg.sph uK w := fun w hw => by
      refine ⟨(mul_eq_one.1 ((BaseChangeAndInduction.Q.split_ramificationIdx_inertiaDeg g.1 _).1 sp w.asIdeal ⟨w.isPrime, RamanujanSelberg.CuspFormClausesFromReps.lo.1 hw⟩)).1, ?_⟩
      have o : und g.1 w = v := (HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ g.1 w _).1 rfl)).symm.trans hw
      have ov : (WeilDeligneTheory.ptV K w).P.under (𝓞 K) = w.asIdeal := (WeilDeligneTheory.ptV K w).ov
      obtain ⟨P', hP', eK, eF⟩ : ∃ P' : Ideal Zb, P'.IsMaximal ∧ P'.under (𝓞 K) = w.asIdeal ∧ P'.under (𝓞 F) = v.asIdeal :=
        ⟨(WeilDeligneTheory.ptV K w).P, (WeilDeligneTheory.ptV K w).max, ov, (AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := g.1) ov).trans (by rw [o])⟩
      haveI := hP
      haveI := hP'
      obtain ⟨s, hs, rfl⟩ := trans_primes F P P' (hvP.trans eF.symm)
      obtain ⟨q, t⟩ := (hx s hs).2
      have : (pt K (s • P) q).v = w := HeightOneSpectrum.ext eK
      exact this ▸ t
    have sv : (ρ.loc v).Sph := by
      have := (h1 _ hs).1 p hp
      rw [ep'] at this
      exact this
    subst hv
    have eu : und g.1 (pt K P hP).v = (pt F P hP).v := CMBaseChange.und_eq_of_under_eq g.1 P _ _ rfl rfl
    have fd1 : fd g.1 (pt K P hP).v = 1 := CMBaseChange.inertiaDeg_eq_one_of_decomposition_le g.1 P hP _ rfl hl
    have t := (key (pt K P hP).v (eu.symm ▸ sv)).2
    rw [e1, eu, fd1] at t
    have t3 := (satI_singleton₂ π two_pos _).symm.trans t
    refine ⟨⟨hP, sv⟩, ?_⟩
    simpa using t3.symm
end TotallyRealModularity.Bx
end
end
section
noncomputable section
namespace TotallyRealModularity
theorem exactBaseChangeOfInputs_holds : ExactBaseChangeOfInputs := Bx.bcX ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal⟩
theorem exaOf : ExaOfMultiplicityOne := fun C M f => Bx.exa (AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh).glob C M f
end TotallyRealModularity
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace QuaternionJacquetLanglands
namespace WeakBaseChangeTransfer
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (Cusp UC)
variable {F K : Fld} [NumberField F] [NumberField K]
theorem recS_singleton (u : UC K) : TotallyRealAndCMFunctoriality.isobaricLocalParameters {(u, 0)} = TotallyRealAndCMFunctoriality.cuspidalLocalParameters u := by
  simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters]
theorem wI_singleton (x : WeilDeligneTheory.Pt) (c : AutomorphicTensorProduct.CF x.k) : LocalLanglandsCorrespondence.wI x {c} = WeilDeligneTheory.chP x (c.f.par x) := by
  unfold LocalLanglandsCorrespondence.wI LocalLanglandsCorrespondence.parI; rw [Multiset.singleton_bind]
theorem wI_ptV_singleton {k : Fld} [NumberField k] (w : AutomorphicTensorProduct.Pl k) (c : AutomorphicTensorProduct.CF k) :
    LocalLanglandsCorrespondence.wI (WeilDeligneTheory.ptV k w) {c} = WeilDeligneTheory.chP (WeilDeligneTheory.ptV k w) (c.f.par (WeilDeligneTheory.ptV k w)) := wI_singleton (WeilDeligneTheory.ptV k w) c
theorem bcw {h : F ≤ K} (π : UC F) (π' : UC K) (hR : TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π')) (v : AutomorphicTensorProduct.Pl F) (w : AutomorphicTensorProduct.Pl K)
    (m : w ∈ BaseChangeAndInduction.ov h v) : LocalLanglandsCorrespondence.CharacterInduction.BCw {TotallyRealFunctoriality.ofUnitaryCusp π} {TotallyRealFunctoriality.ofUnitaryCusp π'} v w := by
  have o := LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator m
  have e := hR.1 v w (LocalLanglandsCorrespondence.CharacterInduction.ovF.2 m)
  unfold LocalLanglandsCorrespondence.CharacterInduction.BCw LocalLanglandsCorrespondence.CharacterInduction.wV
  exact (wI_ptV_singleton w (TotallyRealFunctoriality.ofUnitaryCusp π')).trans ((congrArg _ e).trans ((LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over o _).trans (congrArg _ (wI_ptV_singleton v (TotallyRealFunctoriality.ofUnitaryCusp π)).symm)))
end WeakBaseChangeTransfer
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (Cusp UC)
theorem baseChange_totallyReal_of_inputs (gl : BaseChangeAndInduction.Glob) (H : LocalLanglandsCorrespondence.CharacterInduction.Hy) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (tb : CyclicBaseChange.ExactCuspidalBaseChange) : WeightTwoTotallyRealBaseChangeCuspidal := by
  intro F K _ _ _ _ h π hπ
  obtain ⟨τ⟩ : Nonempty (F →+* ℂ) := ⟨(Classical.arbitrary (InfinitePlace F)).embedding⟩
  have hi : ∃ φ, ∃ z ∈ (⟨⟨2, π⟩, two_pos, hπ.1⟩ : UC F).1.2.inf φ, z.re ≠ 0 :=
    ⟨τ, 1 / 2, by rw [(TotallyRealModularity.CentralCharacterSatake.weightTwo_iff_infinitesimalCharacter π hπ.1).1 hπ τ]; simp, by norm_num⟩
  obtain ⟨⟨⟨n, π'⟩, hn0, hu⟩, hn, hW, hR⟩ := tb F K h ⟨⟨2, π⟩, two_pos, hπ.1⟩ Nat.prime_two hi
  obtain rfl : n = 2 := hn
  have hπ' : IsWeightTwo π' := ⟨hu, fun w => (hR.2.1 ⟨w.1.comap (AutomorphicRepresentationsGL.incl h), IsTotallyReal.isReal _⟩ w rfl).trans (hπ.2 _)⟩
  refine ⟨π', hπ', hR, hW, fun w s => ?_, fun v w e he => ?_⟩
  · have k := TotallyRealModularity.Bx.res_key h (uc π hπ.1) (S := {(uc π' hπ'.1, 0)})
      (fun p hp => by rw [Multiset.mem_singleton.1 hp]) (by rw [WeakBaseChangeTransfer.recS_singleton]; exact hR) w s
    have e1 : TotallyRealModularity.Bx.toI {(uc π' hπ'.1, (0 : ℝ))} = {AutomorphicTensorProduct.cf π' two_pos} := Multiset.map_singleton _ _
    rw [e1] at k
    refine ⟨k.1 _ (Multiset.mem_singleton_self _), ?_⟩
    rw [← TotallyRealModularity.Bx.satI_singleton₂ π' two_pos w]
    exact k.2
  · have ex : BaseChangeAndInduction.IsExactAtSplitPlaces h {AutomorphicTensorProduct.cf π two_pos} {AutomorphicTensorProduct.cf π' two_pos} :=
      CMBaseChange.exact_baseChange_of_restriction H T (fun v w m => WeakBaseChangeTransfer.bcw (uc π hπ.1) (uc π' hπ'.1) hR v w m)
    exact BaseChangeAndInduction.InductionLocalClassLemmas.cl_eq_pull gl he (BaseChangeAndInduction.SupportCharacterSeparation.residueDegree_of_localIso he) π π' two_pos ex
end QuaternionJacquetLanglands
end
end
