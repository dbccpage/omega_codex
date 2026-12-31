import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.PairingOfInductions
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticExtensionPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedTraces
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp UC)
open PolarisedDeformation (pt Sph)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
noncomputable section
namespace TotallyRealModularity.PrimeCyclicDescent
theorem sol_refl (k : Fld) [NumberField k] : SolStep k k := by
  have e : (Gal k).subgroupOf (Gal k) = ⊤ := Subgroup.subgroupOf_self _
  refine ⟨le_rfl, inferInstance, ⟨by rw [e]; infer_instance, ?_⟩⟩
  have : Subsingleton (Gal k ⧸ (Gal k).subgroupOf (Gal k)) := by
    rw [e]; exact QuotientGroup.subsingleton_quotient_top
  infer_instance
theorem adm_tr (k : Fld) [NumberField k] [IsTotallyReal k] : SolubleTowers.Adm k :=
  ⟨k, k, inferInstance, inferInstance, le_rfl, le_rfl, sol_refl k⟩
variable {k K : Fld} [NumberField k] [NumberField K]
theorem tempered_ae_of_unitary_totallyReal [IsTotallyReal K] (H : RamanujanSelberg.TemperedSatakeParameter.H) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) {π : Cusp K (Fin 2)} (hu : π.Unitary) :
    IsTemperedAlmostEverywhere₃ ({cf π two_pos} : Isob K) := by
  let u : UC K := ⟨⟨2, π⟩, two_pos, hu⟩
  have T : TotallyRealAndCMFunctoriality.Tempered u := C.c3a K u (by show 2 ≤ 5; omega)
  filter_upwards [BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π] with w s
  refine ⟨fun c hc => ?_, fun α hα => ?_⟩
  · rw [Multiset.mem_singleton.1 hc]; exact s
  · rw [Bx.satI_singleton₂] at hα
    exact ((RamanujanSelberg.TemperedSatakeParameter.tempered_parameter_iff_of_spherical H u _ s).1 (T.1 _)).2 α hα
theorem real_parameter_eq_realParameterOfSum {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K} (u : TotallyRealAndCMFunctoriality.Unitary S) (w : AutomorphicRepresentationsGL.RP K) : (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re w = TotallyRealFunctoriality.realParameterOfSum (Bx.toI S) w := by
  show S.bind _ = (S.map _).bind _
  rw [Multiset.bind_map]
  refine Multiset.bind_congr fun p hp => ?_
  have e : p.2 = 0 := u p hp
  simp only [e, add_zero, Prod.mk.eta, Multiset.map_id']
  rfl
theorem wt_desc [IsTotallyReal k] [IsTotallyReal K] (M : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (h : k ≤ K) {ρ : Cusp k (Fin 2)}
    {π : Cusp K (Fin 2)} (uρ : ρ.Unitary) (w : QuaternionJacquetLanglands.IsWeightTwo π) (b : WBC h {cf ρ two_pos} {cf π two_pos}) : QuaternionJacquetLanglands.IsWeightTwo ρ := by
  let u : UC k := ⟨⟨2, ρ⟩, two_pos, uρ⟩
  obtain ⟨S, uS, hR⟩ := C.c6_totallyReal k K h ‹_› u
  have key := Bx.res_key h u uS hR
  have e1 : Bx.toI S = {cf π two_pos} := M K _ _ (Bx.unitary_toI₂ S) (fun x hx => by
    rw [Multiset.mem_singleton.1 hx]; exact w.1) (by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ), b] with v s c
    refine (key v s).2.trans (Eq.trans ?_ c.symm)
    rw [Bx.satI_singleton₂])
  refine ⟨uρ, fun v => ?_⟩
  let _ := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have sj : Function.Surjective (fun x : InfinitePlace K => x.comap (algebraMap k K)) := InfinitePlace.comap_surjective
  obtain ⟨x, hx⟩ := sj v.1
  have t := hR.2.1 v ⟨x, IsTotallyReal.isReal x⟩ hx
  rw [real_parameter_eq_realParameterOfSum uS, e1] at t
  have t' : π.parR ⟨x, IsTotallyReal.isReal x⟩ = ρ.parR v := (Multiset.singleton_bind _ _).symm.trans t
  rw [← t']
  exact w.2 _
theorem cyc (H : RamanujanSelberg.TemperedSatakeParameter.H) (AC : SolubleTowers.CyclicInductionAndBaseChange) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (f : CyclicBaseChange.BcF) (T : TrEq) (Tb : BaseChangeInductionTraces) : CyclicDescentTotallyReal := by
  intro k K _ _ _ _ g π t hd w ht hs
  obtain ⟨s, σ, η, Cy⟩ := CMBaseChange.cyc_of g.1 hd g (relfinrank_eq g.1).1.symm
  obtain ⟨hAI, -, Fm⟩ := AC k K _ s σ η Cy hd (adm_tr k)
  have ub := PairingOfInductions.unit_s w.1
  obtain ⟨A, uA, wA, -⟩ := hAI (cf π two_pos) w.1
  have tpb := tempered_ae_of_unitary_totallyReal H C w.1
  obtain ⟨tA, -, sA⟩ := (Tb k K g.1 A {cf π two_pos}).2 wA
  have tpA := tA tpb
  have S := sA g t ht hs
  have wO : WBC Cy.le A (BaseChangeAndInduction.orb σ (k.relfinrank K) {cf π two_pos}) :=
    ((H.1.p1 k K _ s σ η Cy hd A A {cf π two_pos} {cf π two_pos} uA uA ub ub).2.1.1 wA).1
  have uO : AutomorphicTensorProduct.Unit (BaseChangeAndInduction.orb σ (k.relfinrank K) {cf π two_pos}) := fun x hx => by
    rw [BaseChangeAndInduction.TwistActionPoleCount.orb_single] at hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary w.1 _
  obtain ⟨tO, sO⟩ := (Tb k K g.1 A _).1 wO
  have uR : AutomorphicTensorProduct.Unit (Multiset.replicate (k.relfinrank K) (cf π two_pos)) := fun x hx => by
    rw [Multiset.eq_of_mem_replicate hx]
    exact w.1
  have E : BaseChangeAndInduction.orb σ (k.relfinrank K) {cf π two_pos} = Multiset.replicate (k.relfinrank K) (cf π two_pos) :=
    T K _ _ uO uR (tO tpA) (PairingOfInductions.tempered_replicate _ tpb) <|
      PairingOfInductions.ae_mono (PairingOfInductions.ae_and (PairingOfInductions.ae_and sO (PairingOfInductions.ae_up g.1 S)) hs) fun P hP hd' e => by
        rw [e.1.1, e.1.2, if_pos hd', PairingOfInductions.sum_sI_replicate, e.2]
  have h1 : BaseChangeAndInduction.TwistActionPoleCount.Tc σ 1 (cf π two_pos) = cf π two_pos := by
    refine Multiset.eq_of_mem_replicate (n := k.relfinrank K) ?_
    rw [← E, BaseChangeAndInduction.TwistActionPoleCount.orb_single]
    exact Multiset.mem_map.2 ⟨1, Multiset.mem_range.2 hd.one_lt, rfl⟩
  have cj : BaseChangeAndInduction.cjI σ {cf π two_pos} = {cf π two_pos} := by
    have e : BaseChangeAndInduction.TwistActionPoleCount.Tc σ 1 (cf π two_pos) = cf (π.cj σ) two_pos := by simp [BaseChangeAndInduction.TwistActionPoleCount.Tc]
    simp only [BaseChangeAndInduction.cjI, Multiset.map_singleton]
    exact congrArg (fun z => ({z} : Isob K)) (e.symm.trans h1)
  obtain ⟨a, ua, -, wa⟩ := (Fm.2.1 (cf π two_pos) A ub uA wA).2 cj
  have r : a.rk = 2 := by
    have := (f k K g.1).1 _ _ wa
    simpa [AutomorphicTensorProduct.rank] using this.symm
  obtain ⟨⟨n, ρ⟩, hn⟩ := a
  obtain rfl : n = 2 := r
  exact ⟨ρ, wt_desc H.1.smo C g.1 (ua _ (Multiset.mem_singleton_self _)) w wa, wa⟩
end TotallyRealModularity.PrimeCyclicDescent
end
end
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp UC)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
noncomputable section
namespace TotallyRealModularity.PrimeCyclicDescent
variable {l : ℕ} [Fact l.Prime]
theorem tr_of (ι : Ql l ≃+* ℂ) (M : Matrix (Fin 2) (Fin 2) (Ql l)) (s : Multiset ℂ) (c : ℂ)
    (e : M.charpoly.map ι.toRingHom = (s.map fun α : ℂ => X - C (c * α)).prod) : ι M.trace = c * s.sum := by
  have e1 : (s.map fun α : ℂ => X - C (c * α)) = (s.map (c * ·)).map fun a => X - C a := by
    rw [Multiset.map_map]; rfl
  have := congrArg nextCoeff e
  rw [e1, multiset_prod_X_sub_C_nextCoeff, nextCoeff_map_eq, Multiset.sum_map_mul_left, Multiset.map_id'] at this
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, map_neg]
  exact neg_eq_iff_eq_neg.2 this
def nt (ι : Ql l ≃+* ℂ) (k : Fld) (r : Rep 2 (Ql l)) (P : Ideal Zb) : ℂ :=
  if P.IsMaximal ∧ Unram k P r then
    ι (r (Classical.epsilon fun φ => IsFrob k P φ)⁻¹).val.trace / ((√(GaloisComparison.qq k P) : ℝ) : ℂ) else 0
section
variable {k K : Fld} [NumberField k] [NumberField K] {r : Rep 2 (Ql l)} {P : Ideal Zb} {φ : G}
theorem nt_eq_trace_div_sqrt (ι : Ql l ≃+* ℂ) (hr : IsHom (Gal k) r) (hP : P.IsMaximal) (u : Unram k P r) (h : IsFrob k P φ) :
    nt ι k r P = ι (r φ⁻¹).val.trace / ((√(GaloisComparison.qq k P) : ℝ) : ℂ) := by
  have := hP
  have f : IsFrob k P (Classical.epsilon fun φ => IsFrob k P φ) := Classical.epsilon_spec ⟨φ, h⟩
  set ψ := Classical.epsilon fun φ => IsFrob k P φ
  have i : ψ⁻¹ * φ ∈ Ine P ⊓ Gal k := Subgroup.mem_inf.2 ⟨_root_.ClassFieldsTheory.A.frob_eq f h, mul_mem (inv_mem f.1) h.1⟩
  have e := u _ i
  rw [hr _ (inv_mem f.1) _ h.1, mul_eq_one_iff_eq_inv, ← LocalLiftingRing.IsHom.inv hr h.1] at e
  rw [nt, if_pos ⟨hP, u⟩, e]
theorem unram_smul (hr : IsHom (Gal k) r) {x : G} (hx : x ∈ Gal k) (u : Unram k P r) : Unram k (x • P) r := fun g hg => by
  have i : x⁻¹ * g * x ∈ Ine P ⊓ Gal k :=
    Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.1 (Subgroup.mem_inf.1 hg).1, mul_mem (mul_mem (inv_mem hx) (Subgroup.mem_inf.1 hg).2) hx⟩
  have e := u _ i
  rw [hr _ (mul_mem (inv_mem hx) hg.2) _ hx, hr _ (inv_mem hx) _ hg.2, LocalLiftingRing.IsHom.inv hr hx] at e
  have : r g = r x * ((r x)⁻¹ * r g * r x) * (r x)⁻¹ := by group
  rw [this, e]; group
theorem nt_smul (ι : Ql l ≃+* ℂ) (hr : IsHom (Gal k) r) {x : G} (hx : x ∈ Gal k) (P : Ideal Zb) :
    nt ι k r (x • P) = nt ι k r P := by
  by_cases c : P.IsMaximal ∧ Unram k P r
  · obtain ⟨hP, u⟩ := c
    obtain ⟨φ, f⟩ := WeilDeligneTheory.ex_frob k P
    have f' : IsFrob k (x • P) (x * φ * x⁻¹) := by
      simpa using _root_.ClassFieldsTheory.A.frob_conj f (inv_mem hx)
    rw [nt_eq_trace_div_sqrt ι hr hP u f, nt_eq_trace_div_sqrt ι hr (PairingOfInductions.max_smul x hP) (unram_smul hr hx u) f']
    have q : GaloisComparison.qq k (x • P) = GaloisComparison.qq k P := by
      simp only [GaloisComparison.qq]; rw [← Same.under ⟨x, hx, rfl⟩]
    have t : (r (x * φ * x⁻¹)⁻¹).val.trace = (r φ⁻¹).val.trace := by
      have m : (x * φ * x⁻¹)⁻¹ = x * φ⁻¹ * x⁻¹ := by group
      rw [m, hr _ (mul_mem hx (inv_mem f.1)) _ (inv_mem hx), hr _ hx _ (inv_mem f.1), LocalLiftingRing.IsHom.inv hr hx,
        Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simp
    rw [q, t]
  · have c' : ¬ ((x • P).IsMaximal ∧ Unram k (x • P) r) := fun ⟨a, b⟩ => c ⟨by simpa using PairingOfInductions.max_smul x⁻¹ a, by
      simpa using unram_smul hr (inv_mem hx) b⟩
    rw [nt, nt, if_neg c, if_neg c']
theorem frob_top (le : k ≤ K) (hP : P.IsMaximal) (h : IsFrob k P φ) (m : φ ∈ Gal K) :
    GaloisComparison.qq K P = GaloisComparison.qq k P ∧ IsFrob K P φ := by
  have := hP
  obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le P
  have w : φ ∈ WeilDeligneTheory.WW K P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) le ▸ Subgroup.mem_inf.2 ⟨WeilDeligneTheory.mem_weilGroup_of_isFrob h, m⟩
  have d := WeilDeligneTheory.deg_sub le hf w
  rw [WeilDeligneTheory.deg_frob h] at d
  obtain rfl : f = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) d.symm
  exact ⟨by simpa using hf, (WeilDeligneTheory.deg_eq_one w).1 (by simpa using d.symm)⟩
theorem sum_eq_nt_of_degree_one (ι : Ql l ≃+* ℂ) (le : k ≤ K) (hr : IsHom (Gal k) r) (hP : P.IsMaximal) (u : Unram k P r)
    (hd : Dec P ≤ Gal K) {s : Multiset ℂ}
    (e : ∀ φ, IsFrob K P φ → (r φ⁻¹).val.charpoly.map ι.toRingHom =
      (s.map fun α : ℂ => X - C (((√(GaloisComparison.qq K P) : ℝ) : ℂ) * α)).prod) : s.sum = nt ι k r P := by
  have := hP
  obtain ⟨φ, f⟩ := WeilDeligneTheory.ex_frob k P
  obtain ⟨q, f'⟩ := frob_top le hP f (hd (BaseChangeAndInduction.Ch.frob_dec f))
  have t := tr_of ι _ s _ (e φ f')
  rw [nt_eq_trace_div_sqrt ι hr hP u f, t, q]
  have q0 : ((√(GaloisComparison.qq k P) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √(GaloisComparison.qq k P) := Real.sqrt_pos.2 (by exact_mod_cast zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ k P))
    exact_mod_cast this.ne'
  field_simp
end
end TotallyRealModularity.PrimeCyclicDescent
end
end
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp UC Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und fd)
noncomputable section
namespace TotallyRealModularity.PrimeCyclicDescent
variable {l : ℕ} [Fact l.Prime] {k K : Fld} [NumberField k] [NumberField K]
def tf (ρ : Cusp k (Fin 2)) (P : Ideal Zb) : Multiset ℂ :=
  if hP : P.IsMaximal then (AutomorphicTensorProduct.sat (ρ.loc (pt k P hP).v)).map (((√(GaloisComparison.qq k P) : ℝ) : ℂ) * ·) else 0
theorem polyOf_tf_eq_hp2 (ρ : Cusp k (Fin 2)) {P : Ideal Zb} (hP : P.IsMaximal) : AutomorphicRepresentationsGL.polyOf (tf ρ P) = hp2 ρ P hP := by
  rw [tf, dif_pos hP, AutomorphicRepresentationsGL.polyOf, hp2, Multiset.map_map]; rfl
theorem sq_ne (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] : ((√(GaloisComparison.qq k P) : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < √(GaloisComparison.qq k P) := Real.sqrt_pos.2 (by exact_mod_cast zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ k P))
  exact_mod_cast this.ne'
theorem tf_map_pow_eq_satake_map (h : k ≤ K) (ρ : Cusp k (Fin 2)) {P : Ideal Zb} (hP : P.IsMaximal) :
    (tf ρ P).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ k K P) = ((AutomorphicTensorProduct.sat (ρ.loc (und h (pt K P hP).v))).map (· ^ fd h (pt K P hP).v)).map
      (((√(GaloisComparison.qq K P) : ℝ) : ℂ) * ·) := by
  have := hP
  obtain ⟨f, -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h P
  rw [PolarisedDeformation.ka.under_place_point, PolarisedDeformation.ka.fd_pt, tf, dif_pos hP, AutomorphicRepresentationsGL.GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow hq, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun α _ => ?_
  have e : √((GaloisComparison.qq K P : ℕ) : ℝ) = (√((GaloisComparison.qq k P : ℕ) : ℝ)) ^ f := by
    rw [hq, Nat.cast_pow, ← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) f), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [Function.comp, mul_pow, e, Complex.ofReal_pow]
theorem fr_up (ι : Ql l ≃+* ℂ) {T : Rep 2 (Ql l)} (h : k ≤ K) (rT : AutomorphicRepresentationsGL.IsRepQ (Gal k) T) {ρ : Cusp k (Fin 2)}
    {π : Cusp K (Fin 2)} (f : AutomorphicRepresentationsGL.HasFr k ι T (tf ρ)) (b : WBC h {cf ρ two_pos} {cf π two_pos}) : AutomorphicRepresentationsGL.HasFr K ι T (tf π) := by
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps 2 l k ι T _ inferInstance rT f
  refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps 2 l K ι T _ inferInstance (PolarisedDeformation.hv.isRepQ_mono_subgroup (Gal_anti h) rT) (F.2.2.2.1 K h inferInstance)).2.1 _ ?_
  refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance b).mono fun P hP H => ?_
  have a3 : AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) =
      (AutomorphicTensorProduct.sat (ρ.loc (und h (pt K P hP).v))).map (· ^ fd h (pt K P hP).v) :=
    (Bx.satI_singleton₂ _ _ _).symm.trans ((H hP).trans (congrArg _ (Bx.satI_singleton₂ _ _ _)))
  rw [tf_map_pow_eq_satake_map h ρ hP, tf, dif_pos hP, a3]
theorem weakBaseChange_of_eigenvalues_eq (h : k ≤ K) {ρ : Cusp k (Fin 2)} {π : Cusp K (Fin 2)}
    (e : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => (tf ρ P).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ k K P) = tf π P) : WBC h {cf ρ two_pos} {cf π two_pos} := by
  have key : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal, satI {cf π two_pos} (pt K P hP).v =
      (satI {cf ρ two_pos} (und h (pt K P hP).v)).map (· ^ fd h (pt K P hP).v) := e.mono fun P _ H hP => by
    have := hP
    rw [tf_map_pow_eq_satake_map h ρ hP, tf, dif_pos hP] at H
    exact (Bx.satI_singleton₂ _ _ _).trans ((Multiset.map_injective (mul_right_injective₀ (sq_ne K P)) H).symm.trans
      (congrArg _ (Bx.satI_singleton₂ _ _ _).symm))
  refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof (k := K) key).mono fun w e => ?_
  have t := e (WeilDeligneTheory.ptV K w).max
  rwa [LocalLanglandsCorrespondence.pg.place_point_of_placePoint] at t
theorem fr_tw {N : Fld} (fN : FiniteDimensional ℚ N) (ι : Ql l ≃+* ℂ) {T : Rep 2 (Ql l)} {χ : Gal k →* ℂˣ} {η : Hecke k}
    (tr : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) (a : AutomorphicRepresentationsGL.IsArt χ η) (rT : AutomorphicRepresentationsGL.IsRepQ (Gal k) T) {ρ : Cusp k (Fin 2)}
    (f : AutomorphicRepresentationsGL.HasFr k ι T (tf ρ)) : AutomorphicRepresentationsGL.HasFr k ι (AutomorphicRepresentationsGL.twF ι T χ) (tf (ρ.tw η)) := by
  refine (AutomorphicRepresentationsGL.characterTwist_spec fN ι tr rT).2.2.2 _ _ f ?_
  have hc := AutomorphicRepresentationsGL.cont_fin (N := N) fN tr
  refine (((AutomorphicRepresentationsGL.ae_Ine_le_gal fN).and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eta_unr_ae η))).and
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ))).mono fun P hP H φ hφ => ?_
  obtain ⟨⟨i, u⟩, s⟩ := H
  have u := u hP
  have s := s hP
  have := hP
  obtain ⟨hw, hi⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
  have e1 := PolarisedDeformation.hv.artin_local_uniformizer_eq_frobenius hc a hP u hw
  have e2 : χ φ⁻¹ = χ ⟨_, hw⟩ := by
    have : χ (φ * ⟨_, hw⟩) = 1 := tr _ (i hi.1)
    rw [map_mul] at this
    rw [map_inv]
    exact inv_eq_of_mul_eq_one_right this
  have s' : ((ρ.tw η).loc (pt k P hP).v).Sph := QuadraticExtensionCharacter.sph_tw u s
  rw [tf, tf, dif_pos hP, dif_pos hP, BaseChangeAndInduction.SupportCharacterSeparation.sat_tw AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds ρ two_pos η s s']
  rw [Multiset.map_map, Multiset.map_map, e2, e1]
  refine Multiset.map_congr rfl fun α _ => ?_
  simp only [Function.comp, mul_assoc]
end TotallyRealModularity.PrimeCyclicDescent
end
end
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp UC Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und fd)
noncomputable section
namespace TotallyRealModularity.PrimeCyclicDescent
variable {l : ℕ} [Fact l.Prime]
theorem satR_eq_sat_of_spherical {k : Fld} [NumberField k] (ρ : Cusp k (Fin 2)) (v : AutomorphicTensorProduct.Pl k) (s : (ρ.loc v).Sph) :
    RamanujanSelberg.satR ρ v = AutomorphicTensorProduct.sat (ρ.loc v) := by
  obtain ⟨α, hα, e⟩ := ((AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds k 2 ρ v two_pos).2.2.2.2.2.2.2.2.2.1 s).1
  rw [e]
  exact (RamanujanSelberg.satakeLocalComponentProperties_holds k 2 ρ v).2.2.2 α hα
theorem prod_one {k : Fld} [NumberField k] {r : Rep 2 (Ol l)} (ι : Ql l ≃+* ℂ) (det : ∀ g ∈ Gal k, eps l g * (gen r g).val.det = 1)
    {P : Ideal Zb} {φ : G} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (h : IsFrob k P φ) {s : Multiset ℂ} (c : s.card = 2)
    (e : (gen r φ⁻¹).val.charpoly.map ι.toRingHom = hs (GaloisComparison.qq k P) s) : s.prod = 1 := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 c
  have d := det _ (inv_mem h.1)
  have e1 := LocalLiftingRing.B.eps_mul (l := l) φ φ⁻¹
  rw [mul_inv_cancel, LocalLiftingRing.B.eps_one, LocalLiftingRing.B.eps_frob hP hl h] at e1
  have d' : (gen r φ⁻¹).val.det = GaloisComparison.qq k P := by
    linear_combination (GaloisComparison.qq k P : Ql l) * d + (gen r φ⁻¹).val.det * e1
  have := congrArg (coeff · 0) e
  have sq : ((√(GaloisComparison.qq k P) : ℝ) : ℂ) * (√(GaloisComparison.qq k P) : ℝ) = GaloisComparison.qq k P := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  have q0 : (GaloisComparison.qq k P : ℂ) ≠ 0 := by
    have := hP
    exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ k P)).ne'
  simp [Matrix.charpoly_fin_two, d', hs] at this
  refine mul_left_cancel₀ q0 ?_
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
  linear_combination -this - a * b * sq
section
variable {k K : Fld} [NumberField k] [NumberField K]
theorem unr_gen {P : Ideal Zb} {R : Rep 2 (Ol l)} (u : Unram k P R) : Unram k P (gen R) := fun g hg => by
  simp [gen, u g hg]
def IsAttachedToWeightTwoForm {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) : Prop := ∃ π : Cusp F (Fin 2), QuaternionJacquetLanglands.IsWeightTwo π ∧
  ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
theorem isAttachedToWeightTwoForm_of_frobenius (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)} {ρ : Cusp k (Fin 2)} (w : QuaternionJacquetLanglands.IsWeightTwo ρ)
    (un : ∃ S : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off S P → Unram k P R)
    (f : AutomorphicRepresentationsGL.HasFr k ι (gen R) (tf ρ)) : IsAttachedToWeightTwoForm (F := k) ι R := by
  obtain ⟨S, hS⟩ := un
  obtain ⟨B, hB⟩ := f
  obtain ⟨C, hC⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ)
  refine ⟨ρ, w, S ∪ B ∪ C, fun P hP o => ?_⟩
  have oS : Off S P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_left _ m))
  have oB : Off B P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_right _ m))
  have oC : Off C P := fun p m => o p (Finset.mem_union_right _ m)
  exact ⟨⟨hP, hC P hP oC⟩, hS P hP oS, fun φ h => by rw [← polyOf_tf_eq_hp2 ρ hP]; exact (hB P hP oB).2 φ h⟩
theorem modG_of_det_eq_inv_cyclotomic [IsTotallyReal k] (cc : CentralCharacterFromSatake) (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)}
    (det : ∀ g ∈ Gal k, eps l g * (gen R g).val.det = 1) (m : IsAttachedToWeightTwoForm (F := k) ι R) : IsModularWeightTwo (F := k) ι R := by
  obtain ⟨ρ, w, B, hB⟩ := m
  refine ⟨ρ, ⟨w, cc k 2 ρ two_pos w.1 (LocalLanglandsCorrespondence.pg.ev_of_off (B := B ∪ {l}) fun P hP o => ?_)⟩, B, hB⟩
  have oB : Off B P := fun p m => o p (Finset.mem_union_left _ m)
  have hl : (l : Zb) ∉ P := o l (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Fact.out
  have s : (ρ.loc (pt k P hP).v).Sph := (hB P hP oB).1.2
  obtain ⟨φ, h⟩ := WeilDeligneTheory.ex_frob k P
  refine prod_one ι det hP hl h (Se.sat_card ρ _ s) ?_
  rw [satR_eq_sat_of_spherical ρ _ s]
  exact (hB P hP oB).2.2 φ h
theorem conj_top [IsTotallyReal K] {c : G} {v : InfinitePlace k} (h : WeilDeligneTheory.IsConjAt k v c) : c ∈ Gal K := by
  obtain ⟨φ, -, f⟩ := h
  refine mem_Gal.2 fun x hx => φ.injective ((f x).trans ?_)
  exact RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1
    (IsTotallyReal.isReal (InfinitePlace.mk (φ.comp (algebraMap K Qb))))) ⟨x, hx⟩
theorem wt_tw [IsTotallyReal K] {χ : Gal k →* ℂˣ} {η : Hecke k} (hc : Continuous χ)
    (tr : ∀ g : Gal k, (g : G) ∈ Gal K → χ g = 1) (a : AutomorphicRepresentationsGL.IsArt χ η) {ρ : Cusp k (Fin 2)} (w : QuaternionJacquetLanglands.IsWeightTwo ρ)
    (u : (ρ.tw η).Unitary) : QuaternionJacquetLanglands.IsWeightTwo (ρ.tw η) := by
  refine ⟨u, fun v => ?_⟩
  obtain ⟨c, φ, hcv, -⟩ := AutomorphicRepresentationsGL.conj_ex' k v
  have e : ∀ y : ℝˣ, (η.χ (AutomorphicRepresentationsGL.adelicDet (AutomorphicRepresentationsGL.jR v (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) =
      AutomorphicRepresentationsGL.chR (false).toNat (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) y := fun y => by
    have e0 : AutomorphicRepresentationsGL.adelicDet (AutomorphicRepresentationsGL.jR v (Matrix.GeneralLinearGroup.scalar (Fin 1) y)) = ((Pi.mulSingle v y, 1), 1) :=
      Prod.ext (Prod.ext (by
        ext x
        by_cases h : x = v
        · subst h; simp [AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.jR]
        · simp [AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.jR, Pi.mulSingle_eq_of_ne h]) (by funext x; simp [AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.jR])) (by simp [AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.jR])
    rw [e0, a]
    have hy : (y : ℝ) ≠ 0 := y.ne_zero
    rcases lt_or_gt_of_ne hy with n | p
    · rw [((WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k hc).1 v y).2 n c hcv, tr c (conj_top hcv)]
      simp [AutomorphicRepresentationsGL.chR]
    · rw [((WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k hc).1 v y).1 p]
      simp [AutomorphicRepresentationsGL.chR]
  rw [((LocalCoefficients.locInf k 2 ρ).1 v).2.2.2.1 η false 0 0 e, TotallyRealFunctoriality.tensorParameter_absChar, w.2 v]
  simp
theorem step [IsTotallyReal k] [IsTotallyReal K] (gl : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (cy : CyclicDescentTotallyReal) (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)}
    (g : GalOver k K) (hd : (k.relfinrank K).Prime) (rep : IsRep (Gal k) R)
    (un : ∃ S : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off S P → Unram k P R)
    (irr : Irr (Gal K) (red R)) (m : IsAttachedToWeightTwoForm (F := K) ι R) : IsAttachedToWeightTwoForm (F := k) ι R := by
  obtain ⟨π, w, B, hB⟩ := m
  obtain ⟨S, hS⟩ := un
  have rQ := AutomorphicRepresentationsGL.isRep_genericFibre rep
  have rK := PolarisedDeformation.hv.isRepQ_mono_subgroup (Gal_anti g.1) rQ
  have hs : AlmostAllDegreeOnePlaces K fun P hP => (sI ({cf π two_pos} : Isob K) P hP).sum = nt ι k (gen R) P :=
    ⟨B ∪ S, fun P hP o hd => by
      have oB : Off B P := fun p m => o p (Finset.mem_union_left _ m)
      have oS : Off S P := fun p m => o p (Finset.mem_union_right _ m)
      have e : sI ({cf π two_pos} : Isob K) P hP = AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) := Bx.satI_singleton₂ _ _ _
      show (sI ({cf π two_pos} : Isob K) P hP).sum = nt ι k (gen R) P
      rw [e]
      exact sum_eq_nt_of_degree_one ι g.1 rQ.1 hP (unr_gen (hS P hP oS)) hd fun φ f => (hB P hP oB).2.2 φ f⟩
  obtain ⟨ρ, wρ, b⟩ := cy k K g π (nt ι k (gen R)) hd w (fun x hx P => nt_smul ι rQ.1 hx P) hs
  obtain ⟨R', rep', ss', fr'⟩ := gl k ρ l ι wρ
  have rQ' := AutomorphicRepresentationsGL.isRep_genericFibre rep'
  obtain ⟨C, hC⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ)
  have f' : AutomorphicRepresentationsGL.HasFr k ι (gen R') (tf ρ) := ⟨C ∪ {l}, fun P hP o => by
    have oC : Off C P := fun p m => o p (Finset.mem_union_left _ m)
    have hl : (l : Zb) ∉ P := o l (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Fact.out
    have f := fr' P hP hl (hC P hP oC)
    exact ⟨unr_gen f.1, fun φ h => by rw [polyOf_tf_eq_hp2 ρ hP]; exact f.2 φ h⟩⟩
  have f : AutomorphicRepresentationsGL.HasFr K ι (gen R) (tf π) := ⟨B, fun P hP o => by
    have f := (hB P hP o).2
    exact ⟨unr_gen f.1, fun φ h => by rw [polyOf_tf_eq_hp2 π hP]; exact f.2 φ h⟩⟩
  have iG : Irr (Gal K) (gen R) := TensorProductLifting.irr_gen irr
  have cheb := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨Y, hY⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev cheb 2 l K ι (gen R) (gen R') (tf π) inferInstance rK
    (PolarisedDeformation.hv.isRepQ_mono_subgroup (Gal_anti g.1) rQ') (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ iG)
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff 2 l k K (gen R') inferInstance g.1 rQ'.1 ss') f (fr_up ι g.1 rQ' f' b)
  obtain ⟨ψ, p1, p2⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_of_res two_pos ι g rQ.1 rQ'.1 iG Y hY
  have p3 : ∀ g : Gal k, (g : G) ∈ Gal K → ψ⁻¹ g = 1 := fun g hg => by simp [p1 g hg]
  obtain ⟨η, uη, hcη, a⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.ex_h (L := K) ψ⁻¹ p3
  have F : AutomorphicRepresentationsGL.HasFr k ι (gen R) (tf (ρ.tw η)) :=
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps 2 l k ι _ _ inferInstance (AutomorphicRepresentationsGL.characterTwist_spec inferInstance ι p3 rQ').1 (fr_tw inferInstance ι p3 a rQ' f')).1 _
      (Iso.symm ⟨Y, fun g hg => Units.ext ?_⟩)
  · have uρ : (ρ.tw η).Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist uη (PairingOfInductions.unit_s wρ.1) (cf (ρ.tw η) two_pos)
      (Multiset.mem_map.2 ⟨_, Multiset.mem_singleton_self _, rfl⟩)
    exact isAttachedToWeightTwoForm_of_frobenius ι (wt_tw hcη p3 a wρ uρ) ⟨S, hS⟩ F
  · rw [AutomorphicRepresentationsGL.characterTwist_val _ _ _ hg, p2 g hg, Units.val_mul, Units.val_mul, AutomorphicRepresentationsGL.characterTwist_val _ _ _ hg, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, ← map_mul]
    simp
end
end TotallyRealModularity.PrimeCyclicDescent
end
end
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace TotallyRealModularity.PrimeCyclicDescent
variable {l : ℕ} [Fact l.Prime]
theorem tr_sub {k K : Fld} [NumberField k] [NumberField K] [IsTotallyReal K] (h : k ≤ K) : IsTotallyReal k :=
  let _ := (AutomorphicRepresentationsGL.incl h).toAlgebra
  IsTotallyReal.of_algebra k K
theorem sol_aux (gl : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (cy : CyclicDescentTotallyReal) {B : Fld} [NumberField B] (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)}
    (tB : TR B) (irr : Irr (Gal B) (red R)) (m : IsAttachedToWeightTwoForm (F := B) ι R) (n : ℕ) :
    ∀ (F : Fld) [NumberField F], F.relfinrank B = n → TR F → SolStep F B → IsRep (Gal F) R →
      (∃ S : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off S P → Unram F P R) → IsAttachedToWeightTwoForm (F := F) ι R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F _ e tF ss rep un
    by_cases hFB : F = B
    · subst hFB
      exact m
    obtain ⟨k₁, nf, d, s, σ, η, hd, C, s1, lt⟩ := SolubleTowers.Tw.first_step F B ss hFB
    have := tB.2
    have := tF.2
    have t₁ : IsTotallyReal k₁ := tr_sub s1.1
    have hr : (F.relfinrank k₁).Prime := (AutomorphicTensorProduct.relfinrank_cyc C hd).symm ▸ hd
    obtain ⟨χ₀, c, -⟩ := C.eta
    have go : GalOver F k₁ := ⟨C.le, AutomorphicRepresentationsGL.ker_norm χ₀ c (Gal_anti C.le)⟩
    obtain ⟨S, hS⟩ := un
    refine step gl cy ι go hr rep ⟨S, hS⟩ (Irr.mono irr (Gal_anti s1.1))
      (ih _ (e ▸ lt) k₁ rfl ⟨inferInstance, t₁⟩ s1 ⟨rep.1.mono (Gal_anti C.le), rep.2.mono (Gal_anti C.le)⟩
        ⟨S, fun P hP o g hg => hS P hP o g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, Gal_anti C.le (Subgroup.mem_inf.1 hg).2⟩)⟩)
end TotallyRealModularity.PrimeCyclicDescent
namespace TotallyRealModularity
theorem cycDOf (AC : SolubleTowers.CyclicInductionAndBaseChange) : CycDOf := fun C _ _ _ f T Tb =>
  PrimeCyclicDescent.cyc ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal⟩ AC C f T Tb
theorem solDOf : SolDOf := fun gl cy cc _ _ F _ _ _ ι _ tF tB ss rep un det irr ⟨π, w, B, h⟩ =>
  have := tF.2
  PrimeCyclicDescent.modG_of_det_eq_inv_cyclotomic cc ι det (PrimeCyclicDescent.sol_aux gl cy ι tB irr ⟨π, w.1, B, h⟩ _ F rfl tF ss rep un)
end TotallyRealModularity
end
end
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Matrix
open AutomorphicRepresentationsGL (Cusp UC Hecke)
open PolarisedDeformation (pt Sph)
open AutomorphicTensorProduct (Isob cf satI WBC und fd)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.CyclicDescentNormLemmas
theorem loc_prod {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) {ω : Hecke K} (hω : π.IsCC ω) (v)
    (hs : (π.loc v).Sph) : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (ω.loc v) ∧ ((ω.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = (RamanujanSelberg.satR π v).prod := by
  obtain ⟨-, -, hS, hM⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hS.1 hs
  have hc : AutomorphicRepresentationsGL.IsLocalCentralCharacter (π.loc v) (ω.loc v) := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.2.2.2.1 ω hω
  obtain ⟨y, y0, hy⟩ := hs
  have hu : ∀ u : (AdelicSymplecticBasics.Fv K v)ˣ, ‖u.val‖ = 1 → ω.loc v u = 1 := fun u h => Units.ext (smul_left_injective ℂ y0 (by
    have := hy _ (CentralCharacterSatake.sc_k v u h)
    rw [hc u] at this
    simpa using this))
  refine ⟨hu, ?_⟩
  obtain ⟨hK, -, -, hH⟩ := RamanujanSelberg.hkL K n v
  have hy' : ∀ k ∈ RamanujanSelberg.KO v n, (π.loc v).π k y = y := fun k hk => hy k (hK ▸ hk)
  have key := (hH (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif n le_rfl).2 (π.loc v) α y hα hy'
  rw [CentralCharacterSatake.dia_eq_scalar] at key
  set T : GLv (Fin n) v := GeneralLinearGroup.scalar (Fin n) (SymplecticTransfer.unif v) with hT
  have orb : MulAction.orbit (RamanujanSelberg.KO v n) ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = {((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)} := by
    ext h
    simp only [Set.mem_singleton_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = _
      rw [show k.1 * T = T * k.1 from CentralCharacterSatake.sc_comm _ _]
      exact QuotientGroup.eq.2 (by rw [show (T * k.1)⁻¹ * T = k.1⁻¹ by group]; exact (RamanujanSelberg.KO v n).inv_mem k.2)
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  rw [orb, finsum_mem_singleton] at key
  have hm := (RamanujanSelberg.KO v n).inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)))
  generalize hO : Quotient.out ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = O at key hm
  have e1 : O = T * (O⁻¹ * T)⁻¹ := by group
  rw [e1, map_mul, Module.End.mul_apply, hy' _ hm, hc (SymplecticTransfer.unif v)] at key
  rw [CentralCharacterSatake.esymm_card_eq_prod₂, ← hM α hα] at key
  exact smul_left_injective ℂ y0 (by simpa using key)
section
variable {k K : Fld} [NumberField k] [NumberField K]
theorem centralChar_eq_heckeCharCompNorm (h : k ≤ K) {ρ : Cusp k (Fin 2)} {π : Cusp K (Fin 2)} (b : WBC h {cf ρ two_pos} {cf π two_pos}) {ω' : Hecke k}
    {ω : Hecke K} (c' : ρ.IsCC ω') (c : π.IsCC ω) : ω = LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ω' := by
  have key : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal, ω.loc (pt K P hP).v = (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ω').loc (pt K P hP).v := by
    refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance ((b.and (BaseChangeAndInduction.eventually_placeUnder (h := h) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ))).and (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π))).mono fun P _ H hP => ?_
    obtain ⟨⟨bb, sρ⟩, sπ⟩ := H hP
    rw [PolarisedDeformation.ka.under_place_point] at sρ
    rw [PolarisedDeformation.ka.under_place_point, PolarisedDeformation.ka.fd_pt] at bb
    have bb' : AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) = (AutomorphicTensorProduct.sat (ρ.loc (pt k P hP).v)).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ k K P) :=
      (Bx.satI_singleton₂ _ _ _).symm.trans (bb.trans (congrArg _ (Bx.satI_singleton₂ _ _ _)))
    have a := loc_prod ρ c' _ sρ
    have a' := loc_prod π c _ sπ
    have n := LocalCoefficients.BaseChangeRankOne.ur_norm_of_ur (LocalCoefficients.BaseChangeRankOne.lePt h P hP) a.1
    rw [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc]
    refine a'.1.ext n.1 (Units.ext ?_)
    refine a'.2.trans ?_
    have n2 := congrArg (Units.val) n.2
    have e3 : (AutomorphicTensorProduct.sat (ρ.loc (pt k P hP).v)).prod = ((ω'.loc (pt k P hP).v (SymplecticTransfer.unif (pt k P hP).v) : ℂˣ) : ℂ) :=
      (congrArg Multiset.prod (PrimeCyclicDescent.satR_eq_sat_of_spherical ρ _ sρ)).symm.trans a.2.symm
    rw [PrimeCyclicDescent.satR_eq_sat_of_spherical π _ sπ, bb', Multiset.prod_map_pow, Multiset.map_id', e3]
    exact (n2.trans (Units.val_pow_eq_pow_val _ _)).symm
  refine LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof (k := K) key).mono fun w e => ?_)
  have t := e (WeilDeligneTheory.ptV K w).max
  rwa [LocalLanglandsCorrespondence.pg.place_point_of_placePoint] at t
theorem trivial_at_infinity_of_heckeCharCompNorm [IsTotallyReal k] [IsTotallyReal K] (h : k ≤ K) {ω' : Hecke k} (t : ∀ x, (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ω').χ (x, 1) = 1) (x) :
    ω'.χ (x, 1) = 1 := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have re : ∀ (v : AutomorphicRepresentationsGL.RP k) y, ω'.χ (AutomorphicRepresentationsGL.iR v y) = 1 := fun v y => by
    have sj : Function.Surjective (fun x : InfinitePlace K => x.comap (algebraMap k K)) := InfinitePlace.comap_surjective
    obtain ⟨x, hx⟩ := sj v.1
    rw [← AutomorphicRepresentationsGL.relativeIdeleNorm_realInclusion (L := K) ⟨x, IsTotallyReal.isReal x⟩ v hx y]
    exact t _
  obtain ⟨a, c⟩ := x
  have : IsEmpty (AutomorphicRepresentationsGL.CP k) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal _)⟩
  obtain rfl : c = 1 := Subsingleton.elim _ _
  let f : (AutomorphicRepresentationsGL.RP k → ℝˣ) →* ℂˣ := (ω'.χ.comp (MonoidHom.inl _ _)).comp (MonoidHom.inl _ _)
  have e : f = 1 := MonoidHom.functions_ext _ _ _ fun i y => re i y
  exact DFunLike.congr_fun e a
theorem emb_ext (h : k ≤ K) (φ : k →+* ℂ) : ∃ ψ : K →+* ℂ, ψ.comp (AutomorphicRepresentationsGL.incl h) = φ := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  letI := φ.toAlgebra
  have : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.of_finite k K
  exact ⟨(IsAlgClosed.lift : K →ₐ[k] ℂ).toRingHom, RingHom.ext fun x => AlgHom.commutes (IsAlgClosed.lift : K →ₐ[k] ℂ) x⟩
theorem weight_descends_of_weakBaseChange [IsTotallyReal k] [IsTotallyReal K] (ib : G.InfinitesimalCharWeakBaseChange) (h : k ≤ K) {u : ℕ} {ρ : Cusp k (Fin 2)} {π : Cusp K (Fin 2)}
    (uρ : ρ.Unitary) (w : G.IsUnitaryParallelWeight u π) (b : WBC h {cf ρ two_pos} {cf π two_pos}) : G.IsUnitaryParallelWeight u ρ := by
  obtain ⟨uπ, ap, ω, c, t⟩ := w
  obtain ⟨ω', c'⟩ := ρ.exists_cc
  refine ⟨uρ, fun φ => ?_, ω', c', ?_⟩
  · obtain ⟨ψ, rfl⟩ := emb_ext h φ
    have e := ib k K h _ _ (.inl ‹_›) (.inl ‹_›) (PairingOfInductions.unit_s uρ) (PairingOfInductions.unit_s uπ) b ψ
    have e1 : BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf π two_pos} : Isob K) ψ = π.inf ψ := Multiset.singleton_bind _ _
    have e2 : BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf ρ two_pos} : Isob k) (ψ.comp (AutomorphicRepresentationsGL.incl h)) = ρ.inf (ψ.comp (AutomorphicRepresentationsGL.incl h)) := Multiset.singleton_bind _ _
    rw [← e2, ← e, e1]
    exact ap ψ
  · exact trivial_at_infinity_of_heckeCharCompNorm h fun x => by rw [← centralChar_eq_heckeCharCompNorm h b c' c]; exact t x
end
end TotallyRealModularity.CyclicDescentNormLemmas
end
end
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp UC Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und fd)
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.CyclicDescentNormLemmas
open PrimeCyclicDescent G
variable {l : ℕ} [Fact l.Prime]
def CyclicPrimeDegreeUnitaryDescent : Prop := ∀ (k K : Fld) [NumberField k] [IsTotallyReal k] [NumberField K] [IsTotallyReal K] (g : GalOver k K)
  (π : Cusp K (Fin 2)) (t : Ideal Zb → ℂ), (k.relfinrank K).Prime → π.Unitary → (∀ x ∈ Gal k, ∀ P, t (x • P) = t P) →
  AlmostAllDegreeOnePlaces K (fun P hP => (sI {cf π two_pos} P hP).sum = t P) →
  ∃ ρ : Cusp k (Fin 2), ρ.Unitary ∧ WBC g.1 {cf ρ two_pos} {cf π two_pos}
theorem cyclicPrimeDegreeUnitaryDescent_of_traces (H : RamanujanSelberg.TemperedSatakeParameter.H) (AC : SolubleTowers.CyclicInductionAndBaseChange) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (f : CyclicBaseChange.BcF) (T : TrEq) (Tb : BaseChangeInductionTraces) : CyclicPrimeDegreeUnitaryDescent := by
  intro k K _ _ _ _ g π t hd w ht hs
  obtain ⟨s, σ, η, Cy⟩ := CMBaseChange.cyc_of g.1 hd g (relfinrank_eq g.1).1.symm
  obtain ⟨hAI, -, Fm⟩ := AC k K _ s σ η Cy hd (adm_tr k)
  have ub := PairingOfInductions.unit_s w
  obtain ⟨A, uA, wA, -⟩ := hAI (cf π two_pos) w
  have tpb := tempered_ae_of_unitary_totallyReal H C w
  obtain ⟨tA, -, sA⟩ := (Tb k K g.1 A {cf π two_pos}).2 wA
  have tpA := tA tpb
  have S := sA g t ht hs
  have wO : WBC Cy.le A (BaseChangeAndInduction.orb σ (k.relfinrank K) {cf π two_pos}) :=
    ((H.1.p1 k K _ s σ η Cy hd A A {cf π two_pos} {cf π two_pos} uA uA ub ub).2.1.1 wA).1
  have uO : AutomorphicTensorProduct.Unit (BaseChangeAndInduction.orb σ (k.relfinrank K) {cf π two_pos}) := fun x hx => by
    rw [BaseChangeAndInduction.TwistActionPoleCount.orb_single] at hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary w _
  obtain ⟨tO, sO⟩ := (Tb k K g.1 A _).1 wO
  have uR : AutomorphicTensorProduct.Unit (Multiset.replicate (k.relfinrank K) (cf π two_pos)) := fun x hx => by
    rw [Multiset.eq_of_mem_replicate hx]
    exact w
  have E : BaseChangeAndInduction.orb σ (k.relfinrank K) {cf π two_pos} = Multiset.replicate (k.relfinrank K) (cf π two_pos) :=
    T K _ _ uO uR (tO tpA) (PairingOfInductions.tempered_replicate _ tpb) <|
      PairingOfInductions.ae_mono (PairingOfInductions.ae_and (PairingOfInductions.ae_and sO (PairingOfInductions.ae_up g.1 S)) hs) fun P hP hd' e => by
        rw [e.1.1, e.1.2, if_pos hd', PairingOfInductions.sum_sI_replicate, e.2]
  have h1 : BaseChangeAndInduction.TwistActionPoleCount.Tc σ 1 (cf π two_pos) = cf π two_pos := by
    refine Multiset.eq_of_mem_replicate (n := k.relfinrank K) ?_
    rw [← E, BaseChangeAndInduction.TwistActionPoleCount.orb_single]
    exact Multiset.mem_map.2 ⟨1, Multiset.mem_range.2 hd.one_lt, rfl⟩
  have cj : BaseChangeAndInduction.cjI σ {cf π two_pos} = {cf π two_pos} := by
    have e : BaseChangeAndInduction.TwistActionPoleCount.Tc σ 1 (cf π two_pos) = cf (π.cj σ) two_pos := by simp [BaseChangeAndInduction.TwistActionPoleCount.Tc]
    simp only [BaseChangeAndInduction.cjI, Multiset.map_singleton]
    exact congrArg (fun z => ({z} : Isob K)) (e.symm.trans h1)
  obtain ⟨a, ua, -, wa⟩ := (Fm.2.1 (cf π two_pos) A ub uA wA).2 cj
  have r : a.rk = 2 := by
    have := (f k K g.1).1 _ _ wa
    simpa [AutomorphicTensorProduct.rank] using this.symm
  obtain ⟨⟨n, ρ⟩, hn⟩ := a
  obtain rfl : n = 2 := r
  exact ⟨ρ, ua _ (Multiset.mem_singleton_self _), wa⟩
section
variable {k K : Fld} [NumberField k] [NumberField K]
theorem isAttachedToParallelWeightForm_of_frobenius (ι : Ql l ≃+* ℂ) {u : ℕ} {R : Rep 2 (Ol l)} {ρ : Cusp k (Fin 2)} (w : IsUnitaryParallelWeight u ρ) (un : AutomorphyLifting.UnrAe k R)
    (f : AutomorphicRepresentationsGL.HasFr k ι (gen R) (tf ρ)) : IsAttachedToParallelWeightForm (F := k) u ι R := by
  obtain ⟨S, hS⟩ := un
  obtain ⟨B, hB⟩ := f
  obtain ⟨C, hC⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ)
  refine ⟨ρ, w, S ∪ B ∪ C, fun P hP o => ?_⟩
  have oS : Off S P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_left _ m))
  have oB : Off B P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_right _ m))
  have oC : Off C P := fun p m => o p (Finset.mem_union_right _ m)
  exact ⟨⟨hP, hC P hP oC⟩, hS P hP oS, fun φ h => by rw [← polyOf_tf_eq_hp2 ρ hP]; exact (hB P hP oB).2 φ h⟩
theorem weakBaseChange_of_frobenius_eq (ι : Ql l ≃+* ℂ) {T : Rep 2 (Ql l)} (h : k ≤ K) (rT : AutomorphicRepresentationsGL.IsRepQ (Gal k) T) {ρ : Cusp k (Fin 2)}
    {π : Cusp K (Fin 2)} (f : AutomorphicRepresentationsGL.HasFr k ι T (tf ρ)) (f' : AutomorphicRepresentationsGL.HasFr K ι T (tf π)) : WBC h {cf ρ two_pos} {cf π two_pos} := by
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps 2 l k ι T _ inferInstance rT f
  have G' := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps 2 l K ι T _ inferInstance (PolarisedDeformation.hv.isRepQ_mono_subgroup (Gal_anti h) rT) (F.2.2.2.1 K h inferInstance)
  exact weakBaseChange_of_eigenvalues_eq h (G'.2.2.1 _ f')
theorem isAttachedToParallelWeightForm_descent_prime [IsTotallyReal k] [IsTotallyReal K] (gu : GaloisRepParallelEvenWeight) (cy : CyclicPrimeDegreeUnitaryDescent) (ib : InfinitesimalCharWeakBaseChange) (ι : Ql l ≃+* ℂ) {u : ℕ} (hu : Odd u)
    {R : Rep 2 (Ol l)} (g : GalOver k K) (hd : (k.relfinrank K).Prime) (rep : IsRep (Gal k) R) (un : AutomorphyLifting.UnrAe k R)
    (irr : Irr (Gal K) (red R)) (m : IsAttachedToParallelWeightForm (F := K) u ι R) : IsAttachedToParallelWeightForm (F := k) u ι R := by
  obtain ⟨π, w, B, hB⟩ := m
  obtain ⟨S, hS⟩ := un
  have rQ := AutomorphicRepresentationsGL.isRep_genericFibre rep
  have rK := PolarisedDeformation.hv.isRepQ_mono_subgroup (Gal_anti g.1) rQ
  have hs : AlmostAllDegreeOnePlaces K fun P hP => (sI ({cf π two_pos} : Isob K) P hP).sum = nt ι k (gen R) P :=
    ⟨B ∪ S, fun P hP o hd => by
      have oB : Off B P := fun p m => o p (Finset.mem_union_left _ m)
      have oS : Off S P := fun p m => o p (Finset.mem_union_right _ m)
      have e : sI ({cf π two_pos} : Isob K) P hP = AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) := Bx.satI_singleton₂ _ _ _
      show (sI ({cf π two_pos} : Isob K) P hP).sum = nt ι k (gen R) P
      rw [e]
      exact sum_eq_nt_of_degree_one ι g.1 rQ.1 hP (unr_gen (hS P hP oS)) hd fun φ f => (hB P hP oB).2.2 φ f⟩
  obtain ⟨ρ, uρ, b⟩ := cy k K g π (nt ι k (gen R)) hd w.1 (fun x hx P => nt_smul ι rQ.1 hx P) hs
  have wρ : IsUnitaryParallelWeight u ρ := weight_descends_of_weakBaseChange ib g.1 uρ w b
  obtain ⟨R', rep', ss', fr'⟩ := gu u k ρ l ι hu wρ
  have rQ' := AutomorphicRepresentationsGL.isRep_genericFibre rep'
  obtain ⟨C, hC⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ)
  have f' : AutomorphicRepresentationsGL.HasFr k ι (gen R') (tf ρ) := ⟨C ∪ {l}, fun P hP o => by
    have oC : Off C P := fun p m => o p (Finset.mem_union_left _ m)
    have hl : (l : Zb) ∉ P := o l (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Fact.out
    have f := fr' P hP hl ⟨hP, hC P hP oC⟩
    exact ⟨unr_gen f.1, fun φ h => by rw [polyOf_tf_eq_hp2 ρ hP]; exact f.2 φ h⟩⟩
  have f : AutomorphicRepresentationsGL.HasFr K ι (gen R) (tf π) := ⟨B, fun P hP o => by
    have f := (hB P hP o).2
    exact ⟨unr_gen f.1, fun φ h => by rw [polyOf_tf_eq_hp2 π hP]; exact f.2 φ h⟩⟩
  have iG : Irr (Gal K) (gen R) := TensorProductLifting.irr_gen irr
  have cheb := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨Y, hY⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev cheb 2 l K ι (gen R) (gen R') (tf π) inferInstance rK
    (PolarisedDeformation.hv.isRepQ_mono_subgroup (Gal_anti g.1) rQ') (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ iG)
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff 2 l k K (gen R') inferInstance g.1 rQ'.1 ss') f (fr_up ι g.1 rQ' f' b)
  obtain ⟨ψ, p1, p2⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_of_res two_pos ι g rQ.1 rQ'.1 iG Y hY
  have p3 : ∀ g : Gal k, (g : G) ∈ Gal K → ψ⁻¹ g = 1 := fun g hg => by simp [p1 g hg]
  obtain ⟨η, uη, hcη, a⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.ex_h (L := K) ψ⁻¹ p3
  have F : AutomorphicRepresentationsGL.HasFr k ι (gen R) (tf (ρ.tw η)) :=
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps 2 l k ι _ _ inferInstance (AutomorphicRepresentationsGL.characterTwist_spec inferInstance ι p3 rQ').1 (fr_tw inferInstance ι p3 a rQ' f')).1 _
      (Iso.symm ⟨Y, fun g hg => Units.ext ?_⟩)
  · have uτ : (ρ.tw η).Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist uη (PairingOfInductions.unit_s uρ) (cf (ρ.tw η) two_pos)
      (Multiset.mem_map.2 ⟨_, Multiset.mem_singleton_self _, rfl⟩)
    exact isAttachedToParallelWeightForm_of_frobenius ι (weight_descends_of_weakBaseChange ib g.1 uτ w (weakBaseChange_of_frobenius_eq ι g.1 rQ F f)) ⟨S, hS⟩ F
  · rw [AutomorphicRepresentationsGL.characterTwist_val _ _ _ hg, p2 g hg, Units.val_mul, Units.val_mul, AutomorphicRepresentationsGL.characterTwist_val _ _ _ hg, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, ← map_mul]
    simp
end
theorem sol_aux (gu : GaloisRepParallelEvenWeight) (cy : CyclicPrimeDegreeUnitaryDescent) (ib : InfinitesimalCharWeakBaseChange) {B : Fld} [NumberField B] (ι : Ql l ≃+* ℂ) {u : ℕ} (hu : Odd u)
    {R : Rep 2 (Ol l)} (tB : TR B) (irr : Irr (Gal B) (red R)) (m : IsAttachedToParallelWeightForm (F := B) u ι R) (n : ℕ) :
    ∀ (F : Fld) [NumberField F], F.relfinrank B = n → TR F → SolStep F B → IsRep (Gal F) R → AutomorphyLifting.UnrAe F R →
      IsAttachedToParallelWeightForm (F := F) u ι R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F _ e tF ss rep un
    by_cases hFB : F = B
    · subst hFB
      exact m
    obtain ⟨k₁, nf, d, s, σ, η, hd, C, s1, lt⟩ := SolubleTowers.Tw.first_step F B ss hFB
    have := tB.2
    have := tF.2
    have t₁ : IsTotallyReal k₁ := tr_sub s1.1
    have hr : (F.relfinrank k₁).Prime := (AutomorphicTensorProduct.relfinrank_cyc C hd).symm ▸ hd
    obtain ⟨χ₀, c, -⟩ := C.eta
    have go : GalOver F k₁ := ⟨C.le, AutomorphicRepresentationsGL.ker_norm χ₀ c (Gal_anti C.le)⟩
    obtain ⟨S, hS⟩ := un
    refine isAttachedToParallelWeightForm_descent_prime gu cy ib ι hu go hr rep ⟨S, hS⟩ (Irr.mono irr (Gal_anti s1.1))
      (ih _ (e ▸ lt) k₁ rfl ⟨inferInstance, t₁⟩ s1 ⟨rep.1.mono (Gal_anti C.le), rep.2.mono (Gal_anti C.le)⟩
        ⟨S, fun P hP o g hg => hS P hP o g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, Gal_anti C.le (Subgroup.mem_inf.1 hg).2⟩)⟩)
end TotallyRealModularity.CyclicDescentNormLemmas
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Big)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.CyclicDescentNormLemmas
open G Pg
variable {l : ℕ} [Fact l.Prime]
theorem ek_mul_det_red_eq_one {R : Rep 2 (Ol l)} {g : G} (h : eps l g * (gen R g).val.det = 1) : ek l g * (red R g).val.det = 1 := by
  obtain ⟨e, h1, h2⟩ := eps_res (l := l) g
  have d1 : (gen R g).val.det = (((R g).val.det : Ol l) : Ql l) := (RingHom.map_det (algebraMap (Ol l) (Ql l)) _).symm
  have d2 : (red R g).val.det = residue (Ol l) (R g).val.det := (RingHom.map_det (residue (Ol l)) _).symm
  have e1 : e * (R g).val.det = 1 := Subtype.ext (by
    show (e : Ql l) * (((R g).val.det : Ol l) : Ql l) = 1
    rw [h1, ← d1, h])
  have k : ek l g = residue (Ol l) e := by
    rw [h2, ek, ZMod.natCast_val]
    rfl
  rw [k, d2, ← map_mul, e1, map_one]
theorem tr_inv2 {A : Type} [CommRing A] (M : GL (Fin 2) A) {e : A} (h : e * M.val.det = 1) :
    (M⁻¹).val.trace = e * M.val.trace := by
  have a : M.val.adjugate * M.val = M.val.det • 1 := Matrix.adjugate_mul _
  have b : M.val * (M⁻¹).val = 1 := by rw [← Units.val_mul]; simp
  have c : (M⁻¹).val = e • M.val.adjugate := by
    calc (M⁻¹).val = (e * M.val.det) • (M⁻¹).val := by rw [h, one_smul]
      _ = e • ((M.val.adjugate * M.val) * (M⁻¹).val) := by rw [a]; simp [smul_smul]
      _ = e • M.val.adjugate := by rw [Matrix.mul_assoc, b, Matrix.mul_one]
  rw [c, Matrix.trace_smul, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [add_comm]
theorem pol_of {N L : Fld} (hk : N ≤ PolarisedDeformation.kp L) (hL : N ≤ L) {R : Rep 2 (Ol l)} (hR : IsHom (Gal N) R)
    (hd : ∀ g ∈ Gal N, eps l g * (gen R g).val.det = 1) : PolarisedDeformation.Pol (PolarisedDeformation.kp L) L (eps l) (gen R) := by
  intro s hs _ g hg
  have sN := Gal_anti hk hs
  have gN := Gal_anti hL hg
  have hT : IsHom (Gal N) (gen R) := AutomorphyLiftingStatement.IsHom.gen hR
  have e1 : (gen R (s * g * s⁻¹)).val.trace = (gen R g).val.trace := by
    rw [hT _ (mul_mem sN gN) _ (inv_mem sN), hT _ sN _ gN, LocalLiftingRing.IsHom.inv hT sN, Units.val_mul, Units.val_mul,
      Matrix.trace_units_conj]
  rw [e1, LocalLiftingRing.IsHom.inv hT gN, tr_inv2 _ (hd g gN)]
  simp
theorem lift_at (lg : AutomorphyLifting.E.AutomorphyLiftingStepCM) {u : ℕ} {a : ℤ} {F N K L : Fld} [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ)
    {R : Rep 2 (Ol l)} (hu : Odd u) (nl : ¬ l ∣ 2 * u) (ha : 2 * a = 1 - u) (t : PotCrystallineOddWeightRep u a F R) (hFN : F ≤ N) (hNK : N ≤ K)
    (tK : TR K) (hKL : K ≤ L) (hd : ∀ g ∈ Gal N, eps l g * (gen R g).val.det = 1) (big : Big L (red R))
    (ra : IsResiduallyAutomorphicOverCM ι L (red R)) : ∃ π : Cusp L (Fin 2), π.Unitary ∧ PolarisedDeformation.HasArithmeticProgressionWeights π u ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) R := by
  obtain ⟨π, r, cs, rA, at', iso⟩ := ra
  have hNL := hNK.trans hKL
  have le := Gal_anti (hFN.trans hNL)
  have fL : FiniteDimensional ℚ L := inferInstance
  obtain ⟨B, hB⟩ := t.ae
  have lf : AutomorphyLifting.IsPolarisedLift L R r := ⟨t.rep.mono le, pol_of (hNK.trans (PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield tK hKL)) hNL
    (t.rep.1.mono (Gal_anti hFN)) hd, iso, ⟨B, fun P hm o g hg => hB P hm o g ⟨hg.1, le hg.2⟩⟩, big⟩
  obtain ⟨π₁, c, ap, at₁⟩ := lg l 2 u a L ι π r R (by omega) hu nl (by push_cast; linarith) cs rA at' lf
    (fun P hm hl => by
      obtain ⟨M, fM, hM⟩ := t.fin P hm hl
      exact ⟨M, fM, fun g hg => hM g ⟨⟨hg.1.1, le hg.1.2⟩, hg.2⟩⟩)
    (fun P hP hl => by
      obtain ⟨⟨k, lek, fk, c⟩, d⟩ := t.pcr P hP hl
      have lo : AutomorphyLiftingStatement.loc L P ≤ AutomorphyLiftingStatement.loc F P := inf_le_inf_left _ le
      have lo' : AutomorphyLiftingStatement.loc (k ⊔ L) P ≤ AutomorphyLiftingStatement.loc k P := inf_le_inf_left _ (Gal_anti le_sup_left)
      exact ⟨⟨k ⊔ L, le_sup_right, inferInstance, PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) inferInstance lo' ⟨1, by simp⟩ c⟩,
        PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fL lo ⟨1, by simp⟩ d⟩)
  exact ⟨π₁, c.1, ap, at₁⟩
theorem fontaineMazurOddWeightImplication_holds : FontaineMazurOddWeightImplication := by
  intro lg lk eg su C Q hC rpa l u a _ F _ ι R k₀ Y hl tF hu nlu ha t rs
  have l7 : 7 ≤ l := by omega
  obtain ⟨N, tN, sN, dN⟩ := t.det
  have fF := tF.1
  have fN := tN.1
  have : NumberField N := nf N
  have hFN := sN.1
  have leN := Gal_anti hFN
  have fzU : ∀ {M : Fld}, F ≤ M → IsOpenKernelHom (Gal M) (red R) := fun h => by
    obtain ⟨a₁, M₀, f₀, k₀'⟩ := rs.fz
    exact ⟨a₁.mono (Gal_anti h), M₀, f₀, fun g hg => k₀' g ⟨Gal_anti h hg.1, hg.2⟩⟩
  have lgN : HasLargeImage₂ (Gal N) (red R) k₀ Y := (lk l F (red R) k₀ Y l7 fF rs.fz rs.lg).2.1 N sN
  have rsN : LargeResidualData Q N (red R) k₀ Y := ⟨fzU hFN, lgN, fun g hg => rs.cnd g (leN hg)⟩
  have dtN : ∀ g ∈ Gal N, ek l g * (red R g).val.det = 1 := fun g hg => ek_mul_det_red_eq_one (dN g hg)
  have gN : GalOver N N := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨K₁, E₁, L₁, _, _, rfl, g₁, tK₁, iE₁, lg₁, ra₁, -⟩ := rpa l N N ι (red R) k₀ Y (by omega) tN fN gN rsN dtN
  have gL₁ : GalOver N (K₁ ⊔ E₁) := go_sup g₁ fun g _ h hh => conj_mem_galois_imaginaryQuadratic iE₁ g hh
  have fL₁ : FiniteDimensional ℚ (K₁ ⊔ E₁ : Fld) := inferInstance
  obtain ⟨K₂, E₂, L₂, _, _, rfl, g₂, tK₂, iE₂, lg₂, ra₂, B, sB, tB, bK₂, bL₁, dj⟩ :=
    rpa l N (K₁ ⊔ E₁) ι (red R) k₀ Y (by omega) tN fL₁ gL₁ rsN dtN
  have gL₂ : GalOver N (K₂ ⊔ E₂) := go_sup g₂ fun g _ h hh => conj_mem_galois_imaginaryQuadratic iE₂ g hh
  have fL₂ : FiniteDimensional ℚ (K₂ ⊔ E₂ : Fld) := inferInstance
  have fB := tB.1
  have : NumberField B := nf B
  have hNB := Gal_anti sB.1
  have hN₁ : F ≤ K₁ ⊔ E₁ := hFN.trans gL₁.1
  have hN₂ : F ≤ K₂ ⊔ E₂ := hFN.trans gL₂.1
  have lgLL := ((lk l N (red R) k₀ Y l7 fN (fzU hFN) lgN).2.2.2) _ _ gL₁ gL₂ lg₁ lg₂
  have fLL : FiniteDimensional ℚ ((K₁ ⊔ E₁) ⊔ (K₂ ⊔ E₂) : Fld) := inferInstance
  have irr : Irr (Gal ((K₁ ⊔ E₁) ⊔ (K₂ ⊔ E₂))) (red R) :=
    (lk l _ (red R) k₀ Y l7 fLL (fzU (hN₁.trans le_sup_left)) lgLL).1.1
  have big₁ := (lk l _ (red R) k₀ Y l7 fL₁ (fzU hN₁) lg₁).1.2 fun g hg => dtN g (Gal_anti gL₁.1 hg)
  have big₂ := (lk l _ (red R) k₀ Y l7 fL₂ (fzU hN₂) lg₂).1.2 fun g hg => dtN g (Gal_anti gL₂.1 hg)
  have nl : ¬ l ∣ 2 * u := fun h => ((Fact.out : l.Prime).dvd_mul.1 h).elim (fun h => by
    have := Nat.le_of_dvd two_pos h
    omega) nlu
  obtain ⟨π₁, u₁, ap₁, at₁⟩ := lift_at lg ι hu nl ha t hFN g₁.1 tK₁ le_sup_left dN big₁ ra₁
  obtain ⟨π₂, u₂, ap₂, at₂⟩ := lift_at lg ι hu nl ha t hFN g₂.1 tK₂ le_sup_left dN big₂ ra₂
  have hFB := Gal_anti (hFN.trans sB.1)
  obtain ⟨S, hS⟩ := t.ae
  have aeN : AutomorphyLifting.UnrAe N R := ⟨S, fun P hP o g hg => hS P hP o g ⟨hg.1, leN hg.2⟩⟩
  have m := eg l u B _ _ ι R π₁ π₂ hu tB ⟨bL₁, fun g hg h hh => gL₁.2 g (hNB hg) h hh⟩
    ⟨bK₂.trans le_sup_left, fun g hg h hh => gL₂.2 g (hNB hg) h hh⟩ dj (t.rep.mono hFB)
    ⟨S, fun P hP o g hg => hS P hP o g ⟨hg.1, hFB hg.2⟩⟩ (fun g hg => dN g (hNB hg)) irr u₁ u₂ ap₁ ap₂ at₁ at₂
  have iB : Irr (Gal B) (red R) := Irr.mono irr (Gal_anti (bL₁.trans le_sup_left))
  have iN : Irr (Gal N) (red R) := Irr.mono iB hNB
  exact su l u F N ι R hu tF tN sN t.rep t.ae iN (su l u N B ι R hu tN tB sB (t.rep.mono leN) aeN iB m)
end TotallyRealModularity.CyclicDescentNormLemmas
namespace TotallyRealModularity.G
theorem solUOf : SolUOf := fun gu ib AC C f T Tb l u _ F B _ _ ι R hu tF tB ss rep un irr m =>
  CyclicDescentNormLemmas.sol_aux gu (CyclicDescentNormLemmas.cyclicPrimeDegreeUnitaryDescent_of_traces ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal⟩ AC C f T Tb) ib ι hu tB irr m _ F rfl tF ss rep un
theorem fontaineMazur_oddWeight_implication : FontaineMazurOddWeightImplication := CyclicDescentNormLemmas.fontaineMazurOddWeightImplication_holds
end TotallyRealModularity.G
end
end
