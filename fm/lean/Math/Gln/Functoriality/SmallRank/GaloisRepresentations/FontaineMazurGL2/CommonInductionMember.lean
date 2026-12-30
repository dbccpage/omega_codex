import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.DegreeOnePlaces
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CentralCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.TemperedParameters
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (pt Sph)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI)
open CMBaseChange (IsTemperedAlmostEverywhere₃ Tp)
open TotallyRealModularity.PairingOfInductions (tr tr_inv ae_and ae_up ae_mono unit_s tempered_replicate sum_sI_replicate ipI_singleton_left₂ ipI_singleton_right gal_top relfinrank_sup_eq_of_disjoint)
noncomputable section
namespace TotallyRealModularity.CommonInductionMemberProof
open TotallyRealModularity.G
theorem sum_sI_eq_trace_of_isTemperedCuspidalWitness {F K : Fld} [NumberField F] [NumberField K] {s : Pl F → Multiset ℂ} {π : Cusp K (Fin 2)} (w : IsTemperedCuspidalWitness F s π) :
    AlmostAllDegreeOnePlaces K fun P hP => (sI ({cf π two_pos} : Isob K) P hP).sum = tr F s P :=
  ae_mono w.2.2 fun P hP _ m => by
    have e : sI ({cf π two_pos} : Isob K) P hP = AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) := by simp [sI, satI]
    rw [e, m.2, tr, dif_pos hP]
theorem pairing_ipI_eq_one_of_isWeakInduction (hA : TotallyRealFunctoriality.WeakInductionRealOrCM) (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hJ : CyclicBaseChange.Adj) (T : TrEq) (Tb : BaseChangeInductionTraces) {F K₁ K₂ : Fld} [NumberField F]
    [IsTotallyReal F] [NumberField K₁] [IsCMField K₁] [NumberField K₂] [IsCMField K₂] [NumberField (K₁ ⊔ K₂ : Fld)]
    [IsCMField (K₁ ⊔ K₂ : Fld)] {s : Pl F → Multiset ℂ} (g₁ : GalOver F K₁) (g₂ : GalOver F K₂) {π₁ : Cusp K₁ (Fin 2)}
    {π₂ : Cusp K₂ (Fin 2)} {π : Cusp (K₁ ⊔ K₂ : Fld) (Fin 2)} {A₁ A₂ : Isob F} (dj : LinearlyDisjointFromGalois F K₂ K₁) (w₁ : IsTemperedCuspidalWitness F s π₁)
    (w₂ : IsTemperedCuspidalWitness F s π₂) (w : IsTemperedCuspidalWitness F s π) (u₁ : AutomorphicTensorProduct.Unit A₁) (u₂ : AutomorphicTensorProduct.Unit A₂) (a₁ : IsWeakAutomorphicInduction g₁.1 {cf π₁ two_pos} A₁)
    (a₂ : IsWeakAutomorphicInduction g₂.1 {cf π₂ two_pos} A₂) : ipI A₁ A₂ = 1 := by
  have l₂ : K₂ ≤ K₁ ⊔ K₂ := le_sup_right
  have gK := gal_top g₁ g₂
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inl inferInstance
  have c2 : TotallyRealFunctoriality.IsTotallyRealOrCM₂ K₂ := Or.inr inferInstance
  have cK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ (K₁ ⊔ K₂ : Fld) := Or.inr inferInstance
  obtain ⟨B, uB, bB⟩ := hB F K₂ g₂.1 tF c2 A₁ u₁
  obtain ⟨C, uC, aC⟩ := hA K₂ _ l₂ c2 cK {cf π two_pos} (unit_s w.1)
  obtain ⟨D, uD, bD⟩ := hB K₂ _ l₂ c2 cK {cf π₂ two_pos} (unit_s w₂.1)
  obtain ⟨t1, -, s1⟩ := (Tb F K₁ g₁.1 A₁ {cf π₁ two_pos}).2 a₁
  have S1 := s1 g₁ (tr F s) (tr_inv s) (sum_sI_eq_trace_of_isTemperedCuspidalWitness w₁)
  obtain ⟨t2, -, s2⟩ := (Tb K₂ _ l₂ C {cf π two_pos}).2 aC
  have S2 := s2 gK (tr F s) (fun x hx => tr_inv s x (Gal_anti g₂.1 hx)) (sum_sI_eq_trace_of_isTemperedCuspidalWitness w)
  obtain ⟨t3, s3⟩ := (Tb F K₂ g₂.1 A₁ B).1 bB
  obtain ⟨t4, s4⟩ := (Tb K₂ _ l₂ {cf π₂ two_pos} D).1 bD
  have BC : B = C := T K₂ B C uB uC (t3 (t1 w₁.2.1)) (t2 w.2.1) <|
    ae_mono (ae_and (ae_and (ae_up g₂.1 S1) S2) s3) fun P hP hd e => by
      have iff : Dec P ≤ Gal (K₁ ⊔ K₂) ↔ Dec P ≤ Gal K₁ := by
        rw [Gal_sup]
        exact ⟨fun h => h.trans inf_le_left, fun h => le_inf h hd⟩
      rw [e.2, e.1.1, e.1.2, relfinrank_sup_eq_of_disjoint g₁ g₂.1 (dj), if_congr iff rfl rfl]
  have DE : D = {cf π two_pos} := T _ D _ uD (unit_s w.1) (t4 w₂.2.1) w.2.1 <|
    ae_mono (ae_and (ae_and s4 (sum_sI_eq_trace_of_isTemperedCuspidalWitness w)) (ae_up l₂ (sum_sI_eq_trace_of_isTemperedCuspidalWitness w₂))) fun P hP _ e => by
      rw [e.1.1, e.2, e.1.2]
  have j1 := hJ F K₂ g₂.1 A₁ A₂ B {cf π₂ two_pos} u₁ u₂ uB (unit_s w₂.1) bB a₂
  have j2 := hJ K₂ _ l₂ {cf π₂ two_pos} C D {cf π two_pos} (unit_s w₂.1) uC uD (unit_s w.1) bD aC
  rw [BaseChangeAndInduction.UnitarityOfLifts.isobaricInner_symm, j1, BC, BaseChangeAndInduction.UnitarityOfLifts.isobaricInner_symm, j2, DE, ipI_singleton_left₂]
  simp
theorem weakBaseChange_of_count_eq_one (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hJ : CyclicBaseChange.Adj) (hF : CyclicBaseChange.BcF) (T : TrEq) (Tb : BaseChangeInductionTraces) {F K : Fld} [NumberField F] [IsTotallyReal F]
    [NumberField K] [IsCMField K] {s : Pl F → Multiset ℂ} (g : GalOver F K) {π : Cusp K (Fin 2)} {A : Isob F} {c : CF F}
    (w : IsTemperedCuspidalWitness F s π) (uA : AutomorphicTensorProduct.Unit A) (wA : IsWeakAutomorphicInduction g.1 {cf π two_pos} A) (cnt : A.count c = 1) : WBC g.1 {c} {cf π two_pos} := by
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inl inferInstance
  have tK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ K := Or.inr inferInstance
  obtain ⟨tA, -, ht⟩ := (Tb F K g.1 A {cf π two_pos}).2 wA
  have tpA := tA w.2.1
  have hs := ht g (tr F s) (tr_inv s) (sum_sI_eq_trace_of_isTemperedCuspidalWitness w)
  have hc : c ∈ A := Multiset.count_pos.1 (by omega)
  obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hc
  have uc : AutomorphicTensorProduct.Unit {c} := fun x hx => uA x (by simp [Multiset.mem_singleton.1 hx])
  have uA' : AutomorphicTensorProduct.Unit A' := fun x hx => uA x (Multiset.mem_cons_of_mem hx)
  obtain ⟨D, uD, bD⟩ := hB F K g.1 tF tK {c} uc
  obtain ⟨D', uD', bD'⟩ := hB F K g.1 tF tK A' uA'
  have bS : WBC g.1 (c ::ₘ A') (D + D') := by
    simpa using (hF F K g.1).2.1 _ _ _ _ bD bD'
  have uS : AutomorphicTensorProduct.Unit (D + D') := fun x hx => (Multiset.mem_add.1 hx).elim (uD x) (uD' x)
  obtain ⟨tS, sS⟩ := (Tb F K g.1 _ _).1 bS
  have uR : AutomorphicTensorProduct.Unit (Multiset.replicate (F.relfinrank K) (cf π two_pos)) := fun x hx => by
    rw [Multiset.eq_of_mem_replicate hx]
    exact w.1
  have E : D + D' = Multiset.replicate (F.relfinrank K) (cf π two_pos) :=
    T K _ _ uS uR (tS tpA) (tempered_replicate _ w.2.1) <|
      ae_mono (ae_and (ae_and sS (ae_up g.1 hs)) (sum_sI_eq_trace_of_isTemperedCuspidalWitness w)) fun P hP hd e => by
        rw [e.1.1, e.1.2, if_pos hd, sum_sI_replicate, e.2]
  obtain ⟨m, -, rfl⟩ := Multiset.le_replicate_iff.1 (E ▸ Multiset.le_add_right D D')
  have j := hJ F K g.1 {c} _ _ {cf π two_pos} uc uA uD (unit_s w.1) bD wA
  rw [ipI_singleton_right, ipI_singleton_left₂, cnt, Multiset.count_replicate_self] at j
  subst j
  simpa using bD
theorem commonInductionMemberImplication_holds : CommonInductionMemberImplication := by
  intro hA hB hJ hF T Tb F K₁ K₂ K _ _ _ _ _ _ _ _ s g₁ g₂ π₁ π₂ π e dj w₁ w₂ w
  subst e
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inl inferInstance
  obtain ⟨A₁, u₁, a₁⟩ := hA F K₁ g₁.1 tF (Or.inr inferInstance) {cf π₁ two_pos} (unit_s w₁.1)
  obtain ⟨A₂, u₂, a₂⟩ := hA F K₂ g₂.1 tF (Or.inr inferInstance) {cf π₂ two_pos} (unit_s w₂.1)
  obtain ⟨c, e₁, e₂⟩ := TwoFieldGluing.exists_count_eq_one_of_ipI_eq_one (pairing_ipI_eq_one_of_isWeakInduction hA hB hJ T Tb g₁ g₂ dj w₁ w₂ w u₁ u₂ a₁ a₂)
  have m₁ : c ∈ A₁ := Multiset.count_pos.1 (by omega)
  have b₁ := weakBaseChange_of_count_eq_one hB hJ hF T Tb g₁ w₁ u₁ a₁ e₁
  have b₂ := weakBaseChange_of_count_eq_one hB hJ hF T Tb g₂ w₂ u₂ a₂ e₂
  have rk := (hF F K₁ g₁.1).1 _ _ b₁
  have n2 : 2 = c.rk := by simpa [AutomorphicTensorProduct.rank] using rk
  obtain ⟨⟨n, ρ⟩, hn⟩ := c
  change 2 = n at n2
  subst n2
  exact ⟨ρ, u₁ _ m₁, b₁, b₂⟩
end TotallyRealModularity.CommonInductionMemberProof
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.CommonInductionMemberProof
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)
open TotallyRealModularity.CentralCharacterSatake
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem loc_pow (π : Cusp K (Fin n)) {ω : Hecke K} (hω : π.IsCC ω) (v) (hs : (π.loc v).Sph) (r : ℕ)
    (hp : (RamanujanSelberg.satR π v).prod ^ r = 1) : ∀ x, ω.loc v x ^ r = 1 := by
  obtain ⟨-, -, hS, hM⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hS.1 hs
  have hc : IsLocalCentralCharacter (π.loc v) (ω.loc v) := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.2.2.2.1 ω hω
  have hpr : (ms α).prod ^ r = 1 := by rw [← hM α hα]; exact hp
  obtain ⟨y, y0, hy⟩ := hs
  have hu : ∀ u : (AdelicSymplecticBasics.Fv K v)ˣ, ‖u.val‖ = 1 → ω.loc v u = 1 := fun u h => Units.ext (smul_left_injective ℂ y0 (by
    have := hy _ (sc_k v u h)
    rw [hc u] at this
    simpa using this))
  obtain ⟨hK, -, -, hH⟩ := RamanujanSelberg.hkL K n v
  have hy' : ∀ k ∈ RamanujanSelberg.KO v n, (π.loc v).π k y = y := fun k hk => hy k (hK ▸ hk)
  have key := (hH (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif n le_rfl).2 (π.loc v) α y hα hy'
  rw [dia_eq_scalar] at key
  set T : GLv (Fin n) v := GeneralLinearGroup.scalar (Fin n) (SymplecticTransfer.unif v) with hT
  have orb : MulAction.orbit (RamanujanSelberg.KO v n) ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = {((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)} := by
    ext h
    simp only [Set.mem_singleton_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = _
      rw [show k.1 * T = T * k.1 from sc_comm _ _]
      exact QuotientGroup.eq.2 (by rw [show (T * k.1)⁻¹ * T = k.1⁻¹ by group]; exact (RamanujanSelberg.KO v n).inv_mem k.2)
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  rw [orb, finsum_mem_singleton] at key
  have hm := (RamanujanSelberg.KO v n).inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)))
  generalize hO : Quotient.out ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = O at key hm
  have e1 : O = T * (O⁻¹ * T)⁻¹ := by group
  rw [e1, map_mul, Module.End.mul_apply, hy' _ hm, hc (SymplecticTransfer.unif v)] at key
  rw [esymm_card_eq_prod₂] at key
  have e2 : ((ω.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = (ms α).prod := smul_left_injective ℂ y0 (by simpa using key)
  have e3 : ω.loc v (SymplecticTransfer.unif v) ^ r = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, e2, hpr, Units.val_one])
  intro x
  obtain ⟨k, u, h1, rfl⟩ := SymplecticTransfer.exists_unif_zpow x
  rw [map_mul, map_zpow, hu u h1, mul_one, ← zpow_natCast, zpow_comm, zpow_natCast, e3]
  simp
end
section
variable {k : Fld} [NumberField k]
theorem ker_of (ω : Hecke k) {c : Gal k →* ℂˣ} {N : Fld} (fN : FiniteDimensional ℚ N) (hN : ∀ g : Gal k, (g : G) ∈ Gal N → c g = 1)
    (art : IsArt c ω) {L : Fld} [NumberField L] (h : k ≤ L) {S : Finset ℕ}
    (H : ∀ P hP, Off S P → Dec P ≤ Gal L → ω.loc (PolarisedDeformation.pt k P hP).v = 1) (g : Gal k) (hg : (g : G) ∈ Gal L) : c g = 1 := by
  have cc : Continuous c := AutomorphicRepresentationsGL.cont_fin fN hN
  obtain ⟨P, hP, oS, dec, -, φ, hφ, e⟩ := ChebotarevDegreeOne₃.chebotarevDegreeOne_aux L (N ⊔ L) le_sup_right inferInstance g hg S
  have hF : IsFrob k P φ := ((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff h hP (inf_le_left.trans dec)).2 φ).1 hφ
  have a := PolarisedDeformation.hv.artin_local_reciprocity_apply cc art hP ⟨φ, WeilDeligneTheory.mem_weilGroup_of_isFrob hF⟩ hF.1
  rw [H P hP oS dec] at a
  have c1 : c ⟨φ, hF.1⟩ = 1 := a.symm.trans rfl
  have c2 : c (⟨φ, hF.1⟩⁻¹ * g) = 1 := hN _ (Gal_anti le_sup_left e)
  have : g = ⟨φ, hF.1⟩ * (⟨φ, hF.1⟩⁻¹ * g) := by group
  rw [this, map_mul, c1, c2, one_mul]
theorem triv_of (ω : Hecke k) {r : ℕ} (r0 : 0 < r) (hr : ∀ x, ω.χ x ^ r = 1) {L₁ L₂ : Fld} [NumberField L₁] [NumberField L₂]
    (h₁ : k ≤ L₁) (h₂ : k ≤ L₂) (dj : LinearlyDisjointFromGalois k L₂ L₁) {S₁ S₂ : Finset ℕ}
    (H₁ : ∀ P hP, Off S₁ P → Dec P ≤ Gal L₁ → ω.loc (PolarisedDeformation.pt k P hP).v = 1)
    (H₂ : ∀ P hP, Off S₂ P → Dec P ≤ Gal L₂ → ω.loc (PolarisedDeformation.pt k P hP).v = 1) (x) : ω.χ x = 1 := by
  obtain ⟨c, N, fN, hN, art⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.exists_artinCharacter_of_finite_order LocalCoefficients.wlf ω r0 hr
  have cc : Continuous c := AutomorphicRepresentationsGL.cont_fin fN hN
  have t : ∀ g, c g = 1 := fun g => by
    obtain ⟨a, ha, b⟩ := dj g g.2
    have e : g = ⟨a, Gal_anti h₂ ha⟩ * (⟨a, Gal_anti h₂ ha⟩⁻¹ * g) := by group
    rw [e, map_mul, ker_of ω fN hN art h₂ H₂ _ ha, ker_of ω fN hN art h₁ H₁ _ b, one_mul]
  obtain ⟨g, e⟩ := WeilDeligneTheory.F.toAb_surj (WeilDeligneTheory.globalArtinMap₂ k x)
  rw [art x, WeilDeligneTheory.F.hecke_spec cc x g e, t g, inv_one]
theorem fd_le {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') :
    AutomorphicTensorProduct.fd h w ≤ (Gal k').relIndex (Gal k) := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have lo : w.asIdeal.LiesOver (AutomorphicTensorProduct.und h w).asIdeal := ⟨((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl).symm⟩
  have : Fintype ((AutomorphicTensorProduct.und h w).asIdeal.primesOver (𝓞 k')) :=
    (Algebra.QuasiFinite.finite_primesOver (AutomorphicTensorProduct.und h w).asIdeal).fintype
  have hs := Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 k) (S := 𝓞 k') (AutomorphicTensorProduct.und h w).asIdeal
  rw [BaseChangeAndInduction.Q.finrank_int h] at hs
  let q : (AutomorphicTensorProduct.und h w).asIdeal.primesOver (𝓞 k') := ⟨w.asIdeal, w.isPrime, lo⟩
  rw [BaseChangeAndInduction.Q.fd_eq, ← hs]
  calc w.asIdeal.inertiaDeg (𝓞 k) ≤ q.1.ramificationIdx (𝓞 k) * q.1.inertiaDeg (𝓞 k) :=
        Nat.le_mul_of_pos_left _ (have := q.2.1; Ideal.ramificationIdx_pos q.1 (𝓞 k))
    _ ≤ _ := Finset.single_le_sum (f := fun q : (AutomorphicTensorProduct.und h w).asIdeal.primesOver (𝓞 k') =>
        q.1.ramificationIdx (𝓞 k) * q.1.inertiaDeg (𝓞 k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
theorem fin_of {L : Fld} [NumberField L] (h : k ≤ L) {ρ : Cusp k (Fin 2)} {π : Cusp L (Fin 2)}
    (b : AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf ρ two_pos} {AutomorphicTensorProduct.cf π two_pos}) {T : Finset ℕ}
    (H : ∀ P hP, Off T P → (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt L P hP).v)).prod = 1) {ω : Hecke k} (hω : ρ.IsCC ω) :
    ∃ r, 0 < r ∧ ∀ x, ω.χ x ^ r = 1 := by
  have ho : ∀ᶠ w : AutomorphicTensorProduct.Pl L in cofinite, Off T (WeilDeligneTheory.ptV L w).P := (Filter.eventually_all_finset T).2 fun p _ => by
    by_cases hq : p.Prime
    · haveI := Fact.mk hq
      exact (Se.ae_off L p).mono fun _ h _ => h
    · exact .of_forall fun _ h => (hq h).elim
  have key := (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 (b.and ho)
  refine ⟨((Gal L).relIndex (Gal k)).factorial, Nat.factorial_pos _, fun x => ?_⟩
  have e : ω.pow (((Gal L).relIndex (Gal k)).factorial : ℕ) = Hecke.one k := LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar (by
    filter_upwards [key, TwoFieldGluing.sph_ev ρ] with v a s
    obtain ⟨w, rfl⟩ := BaseChangeAndInduction.placeUnder_surjective h v
    obtain ⟨e, o⟩ := a w (BaseChangeAndInduction.mem_placesOver₆.2 rfl)
    have hP := (WeilDeligneTheory.ptV L w).max
    have p1 := H _ hP o
    have ev : (PolarisedDeformation.pt L _ hP).v = w := IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV L w).ov
    rw [ev] at p1
    simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind] at e
    rw [e, Multiset.prod_map_pow, Multiset.map_id'] at p1
    obtain ⟨t, ht⟩ := Nat.dvd_factorial (BaseChangeAndInduction.fd_pos h w) (fd_le h w)
    have lp := loc_pow ρ hω _ s ((Gal L).relIndex (Gal k)).factorial (by
      rw [ht, pow_mul]
      exact (congrArg (· ^ t) p1).trans (one_pow t))
    ext y
    have := congrArg Units.val (lp y)
    simpa [Hecke.loc_apply, Hecke.pow, Hecke.one] using this)
  have o := congrArg Hecke.χ e
  simpa [Hecke.pow, Hecke.one] using congrArg (· x) o
end
end TotallyRealModularity.CommonInductionMemberProof
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly HasArithmeticProgressionWeights apM)
open AutomorphicTensorProduct (Isob CF cf satI WBC)
open BaseChangeAndInduction (isobaricInfinitesimalCharacter)
open CMBaseChange (IsTemperedAlmostEverywhere₃ Tp)
open GaloisComparison (qq)
open TotallyRealModularity.PairingOfInductions (ae_and ae_up ae_mono unit_s)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.CommonInductionMemberProof
open TotallyRealModularity.G
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {R : Rep 2 (Ol l)} {ι : Ql l ≃+* ℂ}

theorem hp_two {K : Fld} [NumberField K] (π : Cusp K (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphyLifting.E.hp π (AutomorphyLifting.E.hf 2) P hP = hp2 π P hP := by
  have e : ((qq K P : ℕ) : ℂ) ^ (((AutomorphyLifting.E.hf 2 : ℤ) : ℂ) / 2) = ((√(qq K P : ℝ) : ℝ) : ℂ) := by
    have e1 : (((AutomorphyLifting.E.hf 2 : ℤ) : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num [AutomorphyLifting.E.hf]
    rw [e1, Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    simp
  unfold AutomorphyLifting.E.hp hp2
  simp_rw [e]

theorem tempered_ae_of_unitary_isCMField (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealFunctoriality.C3T) {K : Fld} [NumberField K] [IsCMField K] {π : Cusp K (Fin 2)} (u : π.Unitary) :
    IsTemperedAlmostEverywhere₃ {cf π two_pos} := by
  let U : UC K := ⟨⟨2, π⟩, two_pos, u⟩
  have T : TotallyRealAndCMFunctoriality.Tempered U := C K U (Or.inr inferInstance) (by show 2 ≤ 5; omega)
  refine (TwoFieldGluing.sph_ev π).mono fun v s => ⟨fun c hc => ?_, fun α hα => ?_⟩
  · rw [Multiset.mem_singleton.1 hc]
    exact s
  · have e : satI ({cf π two_pos} : Isob K) v = RamanujanSelberg.sat U v := Multiset.singleton_bind _ _
    rw [e] at hα
    exact ((RamanujanSelberg.TemperedSatakeParameter.tempered_parameter_iff_of_spherical H U v s).1 (T.1 _)).2 α hα

theorem res {L : Fld} (h : F ≤ L) {r : Rep 2 (Ol l)} (hr : IsRep (Gal F) r) : IsRep (Gal L) r :=
  ⟨fun a ha b hb => hr.1 a (Gal_anti h ha) b (Gal_anti h hb), hr.2.mono (Gal_anti h)⟩

theorem isTemperedCuspidalWitness_of_attached (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealFunctoriality.C3T) {L : Fld} [NumberField L] [IsCMField L] (h : F ≤ L) {s : Pl F → Multiset ℂ}
    {π : Cusp L (Fin 2)} (u : π.Unitary) (a : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) R) {S : Finset ℕ}
    (fr : ∀ P hP, Off S P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (qq F P) (s (pl F P hP)))) : IsTemperedCuspidalWitness F s π := by
  refine ⟨u, tempered_ae_of_unitary_isCMField H C u, ?_⟩
  obtain ⟨-, B, hB⟩ := a
  refine ⟨B ∪ S, fun P hP o d => ?_⟩
  obtain ⟨sp, f⟩ := hB P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o)
  rw [hp_two] at f
  exact TwoFieldGluing.sphericalWithParameterAt_of_frobH h hP (inf_le_left.trans d) sp f (fr P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o))

theorem exists_isTemperedCuspidalWitness_baseChange (hU : CuspidalityParallelWeight) (hI : InfinitesimalCharWeakBaseChange) (hB : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hF : CyclicBaseChange.BcF) (Tb : BaseChangeInductionTraces) {u : ℕ} (odd : Odd u) {L K : Fld}
    [NumberField L] [IsCMField L] [NumberField K] [IsCMField K] (hL : F ≤ L) (h : L ≤ K) {s : Pl F → Multiset ℂ}
    {π₁ : Cusp L (Fin 2)} (w : IsTemperedCuspidalWitness F s π₁) (ap : HasArithmeticProgressionWeights π₁ u) (hR : IsRep (Gal F) R) (hi : Irr (Gal K) (red R)) {S : Finset ℕ}
    (fr : ∀ P hP, Off S P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (qq F P) (s (pl F P hP)))) : ∃ π : Cusp K (Fin 2), IsTemperedCuspidalWitness F s π := by
  have hFK := hL.trans h
  obtain ⟨A, uA, bA⟩ := hB L K h (Or.inr inferInstance) (Or.inr inferInstance) {cf π₁ two_pos} (unit_s w.1)
  have rk : AutomorphicTensorProduct.rank A = 2 := ((hF L K h).1 _ _ bA).trans (by simp [AutomorphicTensorProduct.rank])
  have inf : ∀ φ, isobaricInfinitesimalCharacter A φ = apM 2 u := fun φ => by
    rw [hI L K h _ A (Or.inr inferInstance) (Or.inr inferInstance) (unit_s w.1) uA bA φ]
    simpa [isobaricInfinitesimalCharacter] using ap _
  obtain ⟨tA, sA⟩ := (Tb L K h {cf π₁ two_pos} A).1 bA
  have m : AlmostAllDegreeOnePlaces K fun P hP => sI A P hP = s (pl F P hP) := ae_mono (ae_and sA (ae_up h w.2.2)) fun P hP _ e => by
    rw [e.1]
    simpa [sI, satI] using e.2.2
  have f : AlmostAllDegreeOnePlaces K fun P hP => UnramifiedWithFrobeniusCharpoly ι K P R (hs (qq K P) (sI A P hP)) := by
    obtain ⟨B, hB'⟩ := m
    refine ⟨B ∪ S, fun P hP o d => ?_⟩
    have ld : loc F P ≤ Gal K := inf_le_left.trans d
    show UnramifiedWithFrobeniusCharpoly ι K P R (hs (qq K P) (sI A P hP))
    rw [hB' P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o) d, PolarisedDeformation.mh1.residueCard_eq_of_split₂ hFK hP ld]
    have f0 := fr P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o)
    exact ⟨fun g hg => f0.1 g ⟨hg.1, Gal_anti hFK hg.2⟩,
      fun φ hφ => f0.2 φ (((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff hFK hP ld).2 φ).1 hφ)⟩
  obtain ⟨π, rfl⟩ := hU l u K ι A R odd uA rk inf (res hFK hR) hi f
  obtain ⟨B, hB'⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (TwoFieldGluing.sph_ev π)
  refine ⟨π, uA _ (Multiset.mem_singleton_self _), tA w.2.1, ae_mono (ae_and m ⟨B, fun P hP o _ => hB' P hP o⟩) fun P hP _ e => ?_⟩
  exact ⟨⟨hP, e.2⟩, by simpa [sI, satI] using e.1⟩

theorem match0 (Tb : BaseChangeInductionTraces) {L : Fld} [NumberField L] (h : F ≤ L) {s : Pl F → Multiset ℂ} {ρ : Cusp F (Fin 2)}
    {π : Cusp L (Fin 2)} (b : WBC h {cf ρ two_pos} {cf π two_pos}) (w : IsTemperedCuspidalWitness F s π) :
    AlmostAllDegreeOnePlaces L fun P hP => Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt F P hP).v) = s (pl F P hP) := by
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (TwoFieldGluing.sph_ev ρ)
  refine ae_mono (ae_and (ae_and ((Tb F L h _ _).1 b).2 w.2.2) ⟨B, fun P hP o _ => hB P hP o⟩) fun P hP _ e => ?_
  refine ⟨⟨hP, e.2⟩, ?_⟩
  have e1 := e.1.1
  simp only [sI, satI, Multiset.singleton_bind] at e1
  exact e1.symm.trans e.1.2.2

theorem satake_prod_eq_one_of_attached {L : Fld} [NumberField L] {π : Cusp L (Fin 2)} (det : ∀ g ∈ Gal L, eps l g * (gen R g).val.det = 1)
    (a : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) R) : ∃ T : Finset ℕ, ∀ P hP, Off T P → (AutomorphicTensorProduct.sat (π.loc (pt L P hP).v)).prod = 1 := by
  obtain ⟨-, B, hB⟩ := a
  refine ⟨insert l B, fun P hP o => ?_⟩
  obtain ⟨⟨_, sp⟩, f⟩ := hB P hP (PotentialModularityFields₂.off_mono (Finset.subset_insert _ _) o)
  rw [hp_two] at f
  have hl : (l : Zb) ∉ P := o l (by simp) Fact.out
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob L P
  exact TwoFieldGluing.prod_one' det hP hl hφ (Se.sat_card π _ sp) (f.2 φ hφ)

theorem cc_triv (Tb : BaseChangeInductionTraces) {L₁ L₂ : Fld} [NumberField L₁] [NumberField L₂] (g₁ : F ≤ L₁) (g₂ : F ≤ L₂) (dj : LinearlyDisjointFromGalois F L₂ L₁)
    {s : Pl F → Multiset ℂ} {ρ : Cusp F (Fin 2)} {π₁ : Cusp L₁ (Fin 2)} {π₂ : Cusp L₂ (Fin 2)}
    (b₁ : WBC g₁ {cf ρ two_pos} {cf π₁ two_pos}) (b₂ : WBC g₂ {cf ρ two_pos} {cf π₂ two_pos}) (w₁ : IsTemperedCuspidalWitness F s π₁)
    (w₂ : IsTemperedCuspidalWitness F s π₂) (det : ∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1) (a₁ : AutomorphyLifting.E.IsAttachedHalfExponent π₁ ι (AutomorphyLifting.E.hf 2) R)
    (a₂ : AutomorphyLifting.E.IsAttachedHalfExponent π₂ ι (AutomorphyLifting.E.hf 2) R) {ω : Hecke F} (hω : ρ.IsCC ω) (x) : ω.χ x = 1 := by
  obtain ⟨T₁, t₁⟩ := satake_prod_eq_one_of_attached (fun g hg => det g (Gal_anti g₁ hg)) a₁
  obtain ⟨T₂, t₂⟩ := satake_prod_eq_one_of_attached (fun g hg => det g (Gal_anti g₂ hg)) a₂
  obtain ⟨r, r0, hr⟩ := fin_of g₁ b₁ t₁ hω
  have loc1 : ∀ {L : Fld} [NumberField L] {π : Cusp L (Fin 2)} {T : Finset ℕ},
      (∀ P hP, Off T P → (AutomorphicTensorProduct.sat (π.loc (pt L P hP).v)).prod = 1) → IsTemperedCuspidalWitness F s π →
      (AlmostAllDegreeOnePlaces L fun P hP => Sph ρ P ∧ AutomorphicTensorProduct.sat (ρ.loc (pt F P hP).v) = s (pl F P hP)) →
      ∃ S : Finset ℕ, ∀ P hP, Off S P → Dec P ≤ Gal L → ω.loc (pt F P hP).v = 1 := fun {L} _ {π T} t w m => by
    obtain ⟨B, hB⟩ := PairingOfInductions.ae_and m w.2.2
    refine ⟨B ∪ T, fun P hP o d => ?_⟩
    obtain ⟨⟨⟨_, sp⟩, e⟩, -, e'⟩ := hB P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o) d
    refine CentralCharacterSatake.loc_one ρ hω _ sp ?_
    have := t P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o)
    rw [e'] at this
    rw [← e] at this
    exact this
  obtain ⟨S₁, H₁⟩ := loc1 t₁ w₁ (match0 Tb g₁ b₁ w₁)
  obtain ⟨S₂, H₂⟩ := loc1 t₂ w₂ (match0 Tb g₂ b₂ w₂)
  exact triv_of ω r0 hr g₁ g₂ dj H₁ H₂ x

theorem eg0 (H : RamanujanSelberg.TemperedSatakeParameter.H) : DisjointCMDescentImplication := by
  intro gl com cu hI bw c3 hF tb cc l u _ B L₁ L₂ _ _ _ _ _ ι R π₁ π₂ odd tB g₁ g₂ dj hR ⟨S, hS⟩ det irr u₁ u₂ p₁ p₂ a₁ a₂
  have := tB.2
  have n₃ : NumberField (L₁ ⊔ L₂ : Fld) := CharactersWithLocalConditions.nf _
  have c₃ : IsCMField (L₁ ⊔ L₂ : Fld) := AutomorphicTensorProduct.isCMField_sup _ _
  have l₁ : Gal (L₁ ⊔ L₂) ≤ Gal L₁ := Gal_anti le_sup_left
  have l₂ : Gal (L₁ ⊔ L₂) ≤ Gal L₂ := Gal_anti le_sup_right
  have fr : ∀ P hP, Off S P → UnramifiedWithFrobeniusCharpoly ι B P R (hs (qq B P) (TwoFieldGluing.sR ι B R (pl B P hP))) :=
    fun P hP o => TwoFieldGluing.fr_sR hR.1 hP (hS P hP o)
  have W₁ := isTemperedCuspidalWitness_of_attached H c3 g₁.1 u₁ a₁ fr
  have W₂ := isTemperedCuspidalWitness_of_attached H c3 g₂.1 u₂ a₂ fr
  obtain ⟨σ, W⟩ := exists_isTemperedCuspidalWitness_baseChange (K := L₁ ⊔ L₂) cu hI bw hF tb odd g₁.1 le_sup_left W₁ p₁ hR irr fr
  obtain ⟨ρ, uρ, b₁, b₂⟩ := com B L₁ L₂ _ _ g₁ g₂ π₁ π₂ σ rfl dj W₁ W₂ W
  have ap : HasArithmeticProgressionWeights ρ u := fun φ => by
    obtain ⟨ψ, e⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb g₁.1 φ
    have i := hI B L₁ g₁.1 _ _ (Or.inl inferInstance) (Or.inr inferInstance) (PairingOfInductions.unit_s uρ) (PairingOfInductions.unit_s u₁) b₁ ψ
    rw [e] at i
    simpa [isobaricInfinitesimalCharacter, p₁ ψ] using i.symm
  obtain ⟨ω, hω⟩ := ρ.exists_cc
  have wu : IsUnitaryParallelWeight u ρ := ⟨uρ, ap, ω, hω, fun x => cc_triv tb g₁.1 g₂.1 dj b₁ b₂ W₁ W₂ det a₁ a₂ hω _⟩
  obtain ⟨R', hR', -, f'⟩ := gl u B ρ l ι odd wu
  have f'' : ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → (ρ.loc (pt B P hP).v).Sph → UnramifiedWithFrobeniusCharpoly ι B P R' (HilbertGaloisRepresentation.unitaryFrobeniusPolynomial ρ P hP) :=
    fun P hP hl sp => f' P hP hl ⟨hP, sp⟩
  have i₁ := TwoFieldGluing.iso_L g₁.1 hR hR' (irr.mono l₁) fr f'' (match0 tb g₁.1 b₁ W₁)
  have i₂ := TwoFieldGluing.iso_L g₂.1 hR hR' (irr.mono l₂) fr f'' (match0 tb g₂.1 b₂ W₂)
  obtain ⟨X, hX⟩ := TwoFieldGluing.iso_glue (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen hR.1) (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen hR'.1) (Gal_anti g₁.1) (Gal_anti g₂.1)
    ((TensorProductLifting.irr_gen irr).mono (le_inf l₁ l₂)) i₁ i₂ dj
  have cp : ∀ P (hP : P.IsMaximal) φ, (l : Zb) ∉ P → (ρ.loc (pt B P hP).v).Sph → IsFrob B P φ →
      (gen R φ⁻¹).val.charpoly.map ι.toRingHom = hp2 ρ P hP := fun P hP φ hl sp h => by
    have e := (f' P hP hl ⟨hP, sp⟩).2 φ h
    rw [hX _ (inv_mem h.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj] at e
    exact e
  obtain ⟨C, hC⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (TwoFieldGluing.sph_ev ρ)
  refine ⟨ρ, wu, insert l (C ∪ S), fun P hP o => ?_⟩
  have oC : Off C P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
  have oS : Off S P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
  have hl : (l : Zb) ∉ P := o l (by simp) Fact.out
  exact ⟨⟨hP, hC P hP oC⟩, hS P hP oS, fun φ h => cp P hP φ hl (hC P hP oC) h⟩
end TotallyRealModularity.CommonInductionMemberProof
namespace TotallyRealModularity.G
theorem comOf : CommonInductionMemberImplication := CommonInductionMemberProof.commonInductionMemberImplication_holds
theorem disjointCMDescentImplication_holds (H : RamanujanSelberg.TemperedSatakeParameter.H) : DisjointCMDescentImplication := CommonInductionMemberProof.eg0 H
end TotallyRealModularity.G
end
end
