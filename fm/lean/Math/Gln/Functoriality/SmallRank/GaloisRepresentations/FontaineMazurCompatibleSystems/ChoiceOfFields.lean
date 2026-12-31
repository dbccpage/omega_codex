import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.SolubleTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentity
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.HeckeCharacter
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.QuadraticStep
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TwistedCountsIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
namespace InitialDataFieldChoice
open PolarisedDeformation

lemma frob_root {K : Fld} {P : Ideal Zb} [hP : P.IsMaximal] {φ : G} (h : IsFrob K P φ) {e : ℕ}
    (he : (e : Zb) ∉ P) {z : Qb} (hz : z ^ e = 1) : φ z = z ^ GaloisComparison.qq K P := by
  have e0 : e ≠ 0 := by
    rintro rfl
    exact he (by simp)
  let y : Zb := ⟨z, IsIntegral.of_pow (Nat.pos_of_ne_zero e0) (hz ▸ isIntegral_one)⟩
  have hy : y ^ e = 1 := RingOfIntegers.ext hz
  have hyP : y ^ GaloisComparison.qq K P ∉ P := fun h' => hP.ne_top (by
    rw [Ideal.eq_top_iff_one, ← hy]
    exact P.pow_mem_of_mem (hP.isPrime.mem_of_pow_mem _ h') _ (Nat.pos_of_ne_zero e0))
  have h1 : (φ • y) ^ e = (y ^ GaloisComparison.qq K P) ^ e := by
    rw [← smul_pow', hy, smul_one, ← pow_mul, mul_comm, pow_mul, hy, one_pow]
  have := kummer_eq he hyP h1 (h.2 y)
  exact congrArg (fun x : Zb => (x : Qb)) this

lemma maximalRealSubfield_le₂ (F : Fld) : kp F ≤ F := inf_le_left

lemma conj_mem_gal_of_mem_gal_maximalRealSubfield {F : Fld} [NumberField F] [IsCMField F] {h x : G} (hh : h ∈ Gal (kp F)) (hx : x ∈ Gal F) :
    h * x * h⁻¹ ∈ Gal F := by
  have i2 : (Gal F).relIndex (Gal (kp F)) = 2 := kb.maximalReal_eq_maximalReal F ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two F
  have hN : ((Gal F).subgroupOf (Gal (kp F))).Normal := Subgroup.normal_of_index_eq_two i2
  have := hN.conj_mem ⟨x, Gal_anti (maximalRealSubfield_le₂ F) hx⟩ (by simpa [Subgroup.mem_subgroupOf] using hx) ⟨h, hh⟩
  simpa [Subgroup.mem_subgroupOf] using this

lemma two_F {F : Fld} [NumberField F] [IsCMField F] {g h : G} (hg : g ∈ Gal (kp F)) (hh : h ∈ Gal (kp F))
    (gn : g ∉ Gal F) (hn : h ∉ Gal F) : g * h ∈ Gal F := by
  have i2 : (Gal F).relIndex (Gal (kp F)) = 2 := kb.maximalReal_eq_maximalReal F ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two F
  exact (Subgroup.mul_mem_iff_of_index_two (H := (Gal F).subgroupOf (Gal (kp F))) i2
      (a := ⟨g, hg⟩) (b := ⟨h, hh⟩)).2 (iff_of_false gn hn)

lemma smul_max {P : Ideal Zb} (hP : P.IsMaximal) (g : G) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

lemma qq_smul_le_of_normalizes {K : Fld} [FiniteDimensional ℚ K] {P : Ideal Zb} [hP : P.IsMaximal] {g : G}
    (h1 : ∀ x ∈ Gal K, g * x * g⁻¹ ∈ Gal K) : GaloisComparison.qq K (g • P) ≤ GaloisComparison.qq K P := by
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  have := smul_max hP g
  refine ke.qq_le_of_smul_sub_pow_mem (h1 _ hφ.1) (fun x => ?_) (WeilDeligneTheory.one_lt_residueCard₁₃ K P)
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : φ • g⁻¹ • x - (g⁻¹ • x) ^ GaloisComparison.qq K P ∈ P := hφ.2 (g⁻¹ • x)
  simpa [smul_sub, smul_pow', mul_smul] using this

lemma residueCard_smul_eq {K : Fld} [FiniteDimensional ℚ K] {P : Ideal Zb} [hP : P.IsMaximal] {g : G}
    (h1 : ∀ x ∈ Gal K, g * x * g⁻¹ ∈ Gal K) (h2 : ∀ x ∈ Gal K, g⁻¹ * x * g ∈ Gal K) :
    GaloisComparison.qq K (g • P) = GaloisComparison.qq K P := by
  refine le_antisymm (qq_smul_le_of_normalizes h1) ?_
  have := smul_max hP g
  have := qq_smul_le_of_normalizes (K := K) (P := g • P) (g := g⁻¹) (by simpa using h2)
  simpa using this

lemma par_of {e n q : ℕ} (ep : e.Prime) (e3 : 3 ≤ e) (np : n.Prime) (n2 : n ≠ 2)
    (ho : orderOf (q : ZMod e) = n) : Par e n q := by
  have : Fact e.Prime := ⟨ep⟩
  refine ⟨ep.odd_of_ne_two (by omega), e3, np, n2, ho, fun j j0 jn => ?_⟩
  refine IsUnit.mk0 _ (sub_ne_zero.2 fun h => ?_)
  exact pow_ne_one_of_lt_orderOf j0.ne' (ho ▸ jn) h.symm

lemma K0_eq {e n u q : ℕ} [he : Fact e.Prime] (hu : orderOf (u : ZMod e) = n) (hq : orderOf (q : ZMod e) = n) :
    K0 e n q = K0 e n u := by
  unfold K0
  congr 1
  have key : ∀ (z : Qb), z ^ e = 1 → ∀ a : ℕ, ∑ j ∈ Finset.range n, z ^ (a ^ j) =
      (((Multiset.range n).map fun j => (a : ZMod e) ^ j).map fun b : ZMod e => z ^ b.val).sum := fun z hz a => by
    rw [Multiset.map_map, Finset.sum, Finset.range_val]
    refine congrArg _ (Multiset.map_congr rfl fun j _ => ?_)
    simp only [Function.comp]
    rw [← Nat.cast_pow, M.MonodromyTraceIdentity.pow_val he.out.pos hz]
  ext y
  constructor <;> rintro ⟨z, hz, rfl⟩ <;> refine ⟨z, hz, ?_⟩
  · rw [key z hz, key z hz, SolubleExtensionTower.range_pow_eq hu hq]
  · rw [key z hz, key z hz, SolubleExtensionTower.range_pow_eq hq hu]

lemma frob_K0 {K : Fld} {P : Ideal Zb} [hP : P.IsMaximal] {φ : G} (h : IsFrob K P φ) {e n u : ℕ} (ep : e.Prime)
    (e3 : 3 ≤ e) (np : n.Prime) (n2 : n ≠ 2) (hu : orderOf (u : ZMod e) = n)
    (ho : orderOf (GaloisComparison.qq K P : ZMod e) = n) (he : (e : Zb) ∉ P) : φ ∈ Gal (K0 e n u) := by
  have : Fact e.Prime := ⟨ep⟩
  rw [← K0_eq hu ho]
  exact M.MonodromyTraceIdentity.tau_K0 (par_of ep e3 np n2 ho) fun z hz => frob_root h he hz

section sq
variable {F : Fld} [NumberField F]

lemma exists_finset_places_over_primes (T : Finset ℕ) : ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ (P : Ideal Zb) (hP : P.IsMaximal), ¬ Off T P →
    (pt F P hP).v ∈ B₀ := by
  have fin : {v : AutomorphicTensorProduct.Pl F | ∃ p ∈ T, p.Prime ∧ ((p : ℕ) : 𝓞 F) ∈ v.asIdeal}.Finite := by
    have : {v : AutomorphicTensorProduct.Pl F | ∃ p ∈ T, p.Prime ∧ ((p : ℕ) : 𝓞 F) ∈ v.asIdeal} ⊆
        ⋃ p ∈ T.filter Nat.Prime, {v : AutomorphicTensorProduct.Pl F | v.asIdeal ∣ Ideal.span {((p : ℕ) : 𝓞 F)}} := by
      rintro v ⟨p, pT, pp, pv⟩
      refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨pT, pp⟩)) ?_
      exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 pv)
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_) this
    refine Ideal.finite_factors ?_
    have : p ≠ 0 := (Finset.mem_filter.1 hp).2.ne_zero
    simpa using this
  refine ⟨fin.toFinset, fun P hP o => ?_⟩
  simp only [Off, not_forall] at o
  obtain ⟨p, pT, pp, pP⟩ := o
  rw [not_not] at pP
  refine fin.mem_toFinset.2 ⟨p, pT, pp, ?_⟩
  show _ ∈ Ideal.under (𝓞 F) P
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
  exact pP

lemma sq_loc (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {B₀ : Finset (AutomorphicTensorProduct.Pl F)} (hQ : Q.Spl B₀) {P : Ideal Zb} (hP : P.IsMaximal)
    (hv : (pt F P hP).v ∈ B₀) : loc F P ≤ Gal Q.k := by
  obtain ⟨a, b, -⟩ := hQ _ hv
  exact (BaseChangeAndInduction.Q.splitIn_iff Q.le _).1 (AutomorphicTensorProduct.splitIn_trans _ _ _ a b) P hP rfl

lemma sq_fd (hFl : K.Fl) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) : Fd Q.k := hFl.2.2.2.2.2.2.1 Q.k Q.base

lemma sq_spl (hFl : K.Fl) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {B₀ : Finset (AutomorphicTensorProduct.Pl F)} (hQ : Q.Spl B₀) {P : Ideal Zb} (hP : P.IsMaximal)
    (hv : (pt F P hP).v ∈ B₀) : Spl Q.k P := by
  obtain ⟨-, -, c⟩ := hQ _ hv
  exact ((hFl.2.2.2.2.2.2.2 Q.k P hP (sq_fd hFl Q)).1).2 (c _ (ke.under_place_point_of_le F Q.k P hP Q.le))

end sq
end InitialDataFieldChoice
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
namespace InitialDataFieldChoice
open PolarisedDeformation

lemma normal_of_galOver_bot {X : Fld} (h : GalOver ⊥ X) : IsGaloisOverRat₂ X := fun g => h.2 g (Gal_bot g)

lemma smul_nat (g : G) (m : ℕ) : g • (m : Zb) = (m : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb g) m

lemma fd_top {K K' : Fld} (h : FieldTower₃ K K') (f : Fd K) : Fd K' := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨M, -, d, s⟩
  · exact e ▸ f
  · exact s.2.1

lemma tower (hFl : K.Fl) {L₀ : Fld} (hL : Fd L₀) (T : Finset ℕ) (Nf : Ideal Zb → Fld)
    (fN : ∀ P, FiniteDimensional ℚ (Nf P)) (nN : ∀ P, IsGaloisOverRat₂ (Nf P)) :
    ∃ L, FieldTower₃ L₀ L ∧ Fd L ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off T P → Spl L P ∧
      ∃ (u : Ideal Zb) (g : G), u.IsMaximal ∧ g ∈ Gal (kp L₀) ∧ P = g • u ∧
        ∀ x, x ∈ loc L P ↔ x ∈ loc L₀ P ∧ x ∈ Gal (Nf u) := by
  obtain ⟨S, s1, s2, s3⟩ := hf.reps_ex (kp L₀) hL.1.tr.1 {P | P.IsMaximal ∧ ¬ Off T P} T fun _ h => h
  obtain ⟨L, a, b, -, -, f⟩ := hFl.1 L₀ (kp L₀) S Nf hL hL.1.tr.1
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ s1
    fun P _ => ⟨fN P, fun g _ x hx => nN P g x hx.2⟩
  refine ⟨L, a, b, fun P hP o => ?_⟩
  obtain ⟨u, hu, g, hg, rfl⟩ := s3 P ⟨hP, o⟩
  refine ⟨(f u hu g hg).1, u, g, (s2 u hu).1, hg, rfl, fun x => ?_⟩
  have := (f u hu g hg).2 (g⁻¹ * x * g)
  rw [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this
  refine ⟨fun z => ⟨⟨z.1, Gal_anti (PolarisedDeformation.hu.le_of_fieldTower₂ a) z.2⟩, ?_⟩, fun z => this.2 ⟨⟨hf.dec_conj z.1.1,
    hf.inv_conj_mem_gal_of_fd hL hg z.1.2⟩, by simpa using nN u g⁻¹ _ z.2⟩⟩
  simpa [mul_assoc] using nN u g _ (this.1 z).2

structure AuxiliaryFieldConditions (n e f p : ℕ) (u : ℕ) (F Qk L Nb : Fld) (T : Finset ℕ) (D : Set (Ideal Zb)) : Prop where
  twr : FieldTower₃ Qk L
  fd : Fd L
  k0 : K0 e n u ≤ L
  FL : F ≤ L
  splD : ∀ P ∈ D, Spl L P
  inertia_le_gal : ∀ P ∈ D, Ine P ⊓ Gal F ≤ Gal L
  qD : ∀ P ∈ D, GaloisComparison.qq L P = GaloisComparison.qq F P ^ f
  splitAboveP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc F P ≤ Gal L
  bad : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off T P → P ∉ D → (p : Zb) ∉ P → Ine P ⊓ Gal L ≤ Gal Nb

section
variable {F : Fld} [NumberField F] [IsCMField F]

theorem field_stage (hFl : K.Fl) (hCyc : Z.CyclotomicTower) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {B₀ : Finset (AutomorphicTensorProduct.Pl F)} (hQ : Q.Spl B₀)
    {T : Finset ℕ} (hB : ∀ (P : Ideal Zb) (hP : P.IsMaximal), ¬ Off T P → (pt F P hP).v ∈ B₀)
    {n e f p u : ℕ} (ep : e.Prime) (e3 : 3 ≤ e) (np : n.Prime) (n2 : n ≠ 2) (pp : p.Prime)
    (eT : e ∈ T) (pT : p ∈ T) (f0 : 0 < f) (hu : orderOf (u : ZMod e) = n)
    {D : Set (Ideal Zb)} (hDm : ∀ P ∈ D, P.IsMaximal) (hDT : ∀ P ∈ D, ¬ Off T P)
    (hDi : ∀ P ∈ D, ∀ g ∈ Gal (kp F), g • P ∈ D) (hDe : ∀ P ∈ D, (e : Zb) ∉ P) (hDp : ∀ P ∈ D, (p : Zb) ∉ P)
    (hDo : ∀ P ∈ D, orderOf (GaloisComparison.qq F P : ZMod e) = n)
    (hpe : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal (cyc e))
    {Nb : Fld} (fNb : FiniteDimensional ℚ Nb) (nNb : IsGaloisOverRat₂ Nb) :
    ∃ L, AuxiliaryFieldConditions n e f p u F Q.k L Nb T D := by
  have : Fact e.Prime := ⟨ep⟩
  have fk := sq_fd hFl Q
  have par := par_of ep e3 np n2 hu
  have tw0 : FieldTower₃ Q.k (Q.k ⊔ K0 e n u) := hCyc Q.k e n u fk par ep fun P hP eP =>
    sq_spl hFl Q hQ hP (hB P hP fun o => o e eT ep eP)
  set L₀ : Fld := Q.k ⊔ K0 e n u with hL₀
  have f0' := fd_top tw0 fk
  have fL₀ : FiniteDimensional ℚ L₀ := f0'.1.fd
  have FL₀ : F ≤ L₀ := Q.le.trans le_sup_left
  have hkp : Gal (kp L₀) ≤ Gal (kp F) := Gal_anti (mh1.maximalReal_mono FL₀)
  have exN : ∀ u' : Ideal Zb, ∃ N : Fld, FiniteDimensional ℚ N ∧ IsGaloisOverRat₂ N ∧
      (u' ∈ D → Ine u' ≤ Gal N ∧ GaloisComparison.qq (L₀ ⊔ N) u' = GaloisComparison.qq L₀ u' ^ f) ∧
      (u' ∉ D → (p : Zb) ∈ u' → N = ⊥) ∧ (u' ∉ D → (p : Zb) ∉ u' → N = Nb) := fun u' => by
    by_cases hD : u' ∈ D
    · obtain ⟨N, a, b, c, d⟩ := hFl.2.1 L₀ u' f fL₀ (hDm _ hD) f0
      exact ⟨N, a, normal_of_galOver_bot b, fun _ => ⟨c, d⟩, fun h => absurd hD h, fun h => absurd hD h⟩
    · by_cases hp : (p : Zb) ∈ u'
      · exact ⟨⊥, inferInstance, normal_of_galOver_bot ⟨le_rfl, fun g _ h _ => Gal_bot _⟩, fun h => absurd h hD,
          fun _ _ => rfl, fun _ h => absurd hp h⟩
      · exact ⟨Nb, fNb, nNb, fun h => absurd h hD, fun _ h => absurd h hp, fun _ _ => rfl⟩
  choose Nf fN nN hN1 hN2 hN3 using exN
  obtain ⟨L, tw, fL, hL⟩ := tower hFl f0' T Nf fN nN
  have fLd : FiniteDimensional ℚ L := fL.1.fd
  have L₀L : L₀ ≤ L := PolarisedDeformation.hu.le_of_fieldTower₂ tw
  have hDinv : ∀ {P u' : Ideal Zb} {g : G}, g ∈ Gal (kp L₀) → P = g • u' → (P ∈ D ↔ u' ∈ D) := fun {P u' g} hg e' => by
    refine ⟨fun h => ?_, fun h => e' ▸ hDi _ h _ (hkp hg)⟩
    have := hDi _ h _ (inv_mem (hkp hg))
    rwa [e', inv_smul_smul] at this
  have pinv : ∀ {P u' : Ideal Zb} {g : G}, P = g • u' → ((p : Zb) ∈ P ↔ (p : Zb) ∈ u') := fun {P u' g} e' => by
    subst e'
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_nat]
  have q0 : ∀ P ∈ D, GaloisComparison.qq L₀ P = GaloisComparison.qq F P := fun P hP => by
    have := hDm P hP
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
    have m1 : φ ∈ Gal Q.k := sq_loc Q hQ (hDm P hP) (hB P _ (hDT P hP)) (WeilDeligneTheory.frob_loc hφ)
    have m2 : φ ∈ Gal (K0 e n u) := frob_K0 hφ ep e3 np n2 hu (hDo P hP) (hDe P hP)
    have a1 : GaloisComparison.qq L₀ P ≤ GaloisComparison.qq F P :=
      ke.qq_le_of_smul_sub_pow_mem (mem_Gal_sup.2 ⟨m1, m2⟩) hφ.2 (WeilDeligneTheory.one_lt_residueCard₁₃ F P)
    obtain ⟨a, a0, ha⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ FL₀ P
    exact le_antisymm a1 (ha ▸ Nat.le_self_pow a0.ne' _)
  have i0 : ∀ P ∈ D, Ine P ⊓ Gal F ≤ Gal L₀ := fun P hP x hx => by
    have := hDm P hP
    refine mem_Gal_sup.2 ⟨sq_loc Q hQ (hDm P hP) (hB P _ (hDT P hP)) (hf.mem_local_of_mem_inertia₂ hx.1 hx.2), ?_⟩
    exact Gal_anti (SolubleExtensionTower.K0_le_cyc e n u) (ha.x_cyc (hDm P hP) (hDe P hP) hx.1)
  refine ⟨L, ⟨tw0.trans tw, fL, (le_sup_right.trans L₀L), FL₀.trans L₀L, fun P hP => (hL P (hDm P hP) (hDT P hP)).1,
    fun P hP x hx => ?_, fun P hP => ?_, fun P hP pP => ?_, fun P hP o nD nP x hx => ?_⟩⟩
  · obtain ⟨-, u', g, mu, hg, rfl, h⟩ := hL P (hDm P hP) (hDT P hP)
    have uD := (hDinv hg rfl).1 hP
    have a1 : x ∈ Gal (Nf u') := by
      have := nN u' g _ ((hN1 u' uD).1 (hf.inv_conj_mem_inertia_of_smul hx.1))
      simpa [mul_assoc] using this
    exact ((h x).2 ⟨hf.mem_local_of_mem_inertia₂ hx.1 (i0 _ hP hx), a1⟩).2
  · obtain ⟨-, u', g, mu, hg, e', h⟩ := hL P (hDm P hP) (hDT P hP)
    have := hDm P hP
    have uD := (hDinv hg e').1 hP
    have := mu
    have fM : FiniteDimensional ℚ (L₀ ⊔ Nf u' : Fld) := inferInstance
    have b1 : loc L P = loc (L₀ ⊔ Nf u') P := by
      ext x
      rw [h x]
      simp only [AutomorphyLiftingStatement.loc, Subgroup.mem_inf, mem_Gal_sup, and_assoc]
    have b2 := ke.residueCard_eq_of_decomposition_eq fLd fM (hDm P hP) b1
    have n0 : ∀ x ∈ Gal (L₀ ⊔ Nf u'), g * x * g⁻¹ ∈ Gal (L₀ ⊔ Nf u') := fun x hx => by
      obtain ⟨x1, x2⟩ := mem_Gal_sup.1 hx
      exact mem_Gal_sup.2 ⟨by simpa using hf.inv_conj_mem_gal_of_fd f0' (inv_mem hg) x1, nN _ _ _ x2⟩
    have n1 : ∀ x ∈ Gal (L₀ ⊔ Nf u'), g⁻¹ * x * g ∈ Gal (L₀ ⊔ Nf u') := fun x hx => by
      obtain ⟨x1, x2⟩ := mem_Gal_sup.1 hx
      exact mem_Gal_sup.2 ⟨hf.inv_conj_mem_gal_of_fd f0' hg x1, by simpa using nN _ g⁻¹ _ x2⟩
    rw [b2, e', residueCard_smul_eq n0 n1, (hN1 u' uD).2, q0 _ uD, ← residueCard_smul_eq (K := F) (g := g) (fun x hx => conj_mem_gal_of_mem_gal_maximalRealSubfield (hkp hg) hx)
      (fun x hx => by simpa using conj_mem_gal_of_mem_gal_maximalRealSubfield (inv_mem (hkp hg)) hx)]
  · obtain ⟨sp, u', g, mu, hg, e', h⟩ := hL P hP fun o => o p pT pp pP
    refine ⟨sp, fun x hx => ?_⟩
    have nD : u' ∉ D := fun m => hDp _ m ((pinv e').1 pP)
    have m1 : x ∈ Gal L₀ := mem_Gal_sup.2 ⟨sq_loc Q hQ hP (hB P hP fun o => o p pT pp pP) hx,
      Gal_anti (SolubleExtensionTower.K0_le_cyc e n u) (hpe P hP pP hx.1)⟩
    have m2 : x ∈ Gal (Nf u') := by
      rw [hN2 u' nD ((pinv e').1 pP)]
      exact Gal_bot _
    exact ((h x).2 ⟨⟨hx.1, m1⟩, m2⟩).2
  · obtain ⟨-, u', g, mu, hg, e', h⟩ := hL P hP o
    have nD' : u' ∉ D := fun m => nD ((hDinv hg e').2 m)
    have a := ((h x).1 (hf.mem_local_of_mem_inertia₂ hx.1 hx.2)).2
    rwa [hN3 u' nD' fun m => nP ((pinv e').2 m)] at a

end
end InitialDataFieldChoice
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
namespace InitialDataFieldChoice
open PolarisedDeformation

variable {p n : ℕ} [Fact p.Prime]

lemma hom1 {A : Type} [Group A] {H : Subgroup G} {θ : G → A} (h : IsHom H θ) : θ 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  simpa using this

lemma isHom_map_inv {A : Type} [Group A] {H : Subgroup G} {θ : G → A} (h : IsHom H θ) {k : G} (hk : k ∈ H) :
    θ k⁻¹ = (θ k)⁻¹ := by
  have := h k hk k⁻¹ (inv_mem hk)
  rw [mul_inv_cancel, hom1 h] at this
  exact eq_inv_of_mul_eq_one_right this.symm

lemma gen_hom {H : Subgroup G} {R : Rep n (Ol p)} (h : IsHom H R) : IsHom H (gen R) := fun a ha b hb => by
  simp [gen, h a ha b hb]

lemma tw_val {A : Type} [CommRing A] (r : Rep n A) (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.tw r θ g).val = (θ g : A) • (r g).val := by
  ext i j
  simp [TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul]

lemma red_val (r : Rep n (Ol p)) (g : G) (i j : Fin n) :
    (red r g).val i j = residue (Ol p) ((r g).val i j) := rfl

lemma red_tw_val (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) (g : G) :
    (red (TensorProductLifting.tw r θ) g).val = (residue (Ol p) (θ g : Ol p)) • (red r g).val := by
  ext i j
  simp [red_val, tw_val]

lemma res_ne (a : (Ol p)ˣ) : residue (Ol p) (a : Ol p) ≠ 0 :=
  (a.isUnit.map (residue (Ol p))).ne_zero

lemma irr_tw {H : Subgroup G} {r : Rep n (Ol p)} (θ : G → (Ol p)ˣ) (h : Irr H (red r)) :
    Irr H (red (TensorProductLifting.tw r θ)) := fun V hV => h V fun x hx v hv => by
  have := hV x hx v hv
  rw [red_tw_val, Matrix.smul_mulVec] at this
  exact (Submodule.smul_mem_iff V (res_ne _)).1 this

lemma hom_tw {H : Subgroup G} {r : Rep n (Ol p)} {θ : G → (Ol p)ˣ} (h : IsHom H r) (ht : IsHom H θ) :
    IsHom H (red (TensorProductLifting.tw r θ)) := fun a ha b hb => by
  refine Units.ext ?_
  rw [Units.val_mul, red_tw_val, red_tw_val, red_tw_val, h.red a ha b hb, ht a ha b hb, Units.val_mul, Units.val_mul,
    map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma smooth_red_twist {K : Fld} (fK : FiniteDimensional ℚ K) {r : Rep n (Ol p)} {θ : G → (Ol p)ˣ} (h : IsRep (Gal K) r)
    (ht : IsRep (Gal K) (c1 θ)) : Sm (Gal K) (red (TensorProductLifting.tw r θ)) := by
  obtain ⟨N, fN, hN⟩ := th2.sm_red_of_isRep h
  obtain ⟨N', fN', hN'⟩ := hf.exists_finite_field_ru_eq_one fK ht
  refine ⟨N ⊔ N', inferInstance, fun g hg m => ?_⟩
  obtain ⟨m1, m2⟩ := mem_Gal_sup.1 m
  refine Units.ext ?_
  have e : residue (Ol p) (θ g : Ol p) = 1 := by
    simpa [hf.ru] using congrArg Units.val (hN' g m2).2
  rw [red_tw_val, hN g hg m1, e, one_smul]

lemma tr_gen (r : Rep n (Ol p)) (g : G) : (gen r g).val.trace = (((r g).val.trace : Ol p) : Ql p) := by
  simp [gen, Matrix.trace, Matrix.diag]

lemma tr_red (r : Rep n (Ol p)) (g : G) : (red r g).val.trace = residue (Ol p) ((r g).val.trace) := by
  simp [Matrix.trace, Matrix.diag, red_val]

lemma pol_tr {N : ℕ} {L : Fld} {r : Rep n (Ol p)} {ψ : G → (Ol p)ˣ} (hn : n + 1 ≤ N) (n1 : 1 ≤ n) (hψ : IsHom (Gal L) ψ)
    (polarization_condition : Pol (kp L) L (eps p) (gen r))
    (hc : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
      eps p g ^ (N - n - 1) * (((ψ g : Ol p) : Ql p) * ((ψ (s * g * s⁻¹) : Ol p) : Ql p)) = 1) :
    ∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
      ((b.val : ℕ) : kl p) ^ (N - 2) * (red (TensorProductLifting.tw r ψ) (s * g * s⁻¹)).val.trace =
        (red (TensorProductLifting.tw r ψ) g⁻¹).val.trace := by
  intro s hs sn g hg b hb
  set E : Ol p := (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g : Ol p) with hE
  have eE : ((E : Ol p) : Ql p) = eps p g := WeilDeligneTheory.A.coe_integralCyclotomicCharacter g
  have h1 : E ^ (n - 1) * (r (s * g * s⁻¹)).val.trace = (r g⁻¹).val.trace := by
    apply Subtype.ext
    have := polarization_condition s hs sn g hg
    rw [tr_gen, tr_gen, ← eE] at this
    simpa using this
  have h2 : E ^ (N - n - 1) * ((ψ g : Ol p) * (ψ (s * g * s⁻¹) : Ol p)) = 1 := by
    apply Subtype.ext
    have := hc s hs sn g hg
    rw [← eE] at this
    simpa using this
  have eB : residue (Ol p) E = ((b.val : ℕ) : kl p) := M.TwistedCountIntegrality.modCyclotomicCharacter_eq_of_action (a := b.val) hb
  have h3 := congrArg (residue (Ol p)) h1
  have h4 := congrArg (residue (Ol p)) h2
  have h5 : residue (Ol p) (ψ g⁻¹ : Ol p) * residue (Ol p) (ψ g : Ol p) = 1 := by
    rw [← map_mul, isHom_map_inv hψ hg]
    simp
  simp only [map_mul, map_pow, map_one, eB] at h3 h4
  rw [red_tw_val, red_tw_val, Matrix.trace_smul, Matrix.trace_smul, tr_red, tr_red]
  simp only [smul_eq_mul]
  have e2 : ((b.val : ℕ) : kl p) ^ (N - 2) = ((b.val : ℕ) : kl p) ^ (N - n - 1) * ((b.val : ℕ) : kl p) ^ (n - 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e2]
  linear_combination (((b.val : ℕ) : kl p) ^ (N - n - 1) * residue (Ol p) (ψ (s * g * s⁻¹) : Ol p)) * h3 +
    (residue (Ol p) (ψ g⁻¹ : Ol p) * residue (Ol p) ((r g⁻¹).val.trace)) * h4 -
    (((b.val : ℕ) : kl p) ^ (N - n - 1) * residue (Ol p) (ψ (s * g * s⁻¹) : Ol p) *
      residue (Ol p) ((r g⁻¹).val.trace)) * h5

end InitialDataFieldChoice
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
namespace InitialDataFieldChoice
open PolarisedDeformation

variable {p n : ℕ} [Fact p.Prime]

lemma galoisType_repConj {ι : Ql p ≃+* ℂ} {K : Fld} {P : Ideal Zb} {R : Rep n (Ol p)} (X : GL (Fin n) (Ol p)) {e : ℕ}
    (h : TyG ι K P R e) : TyG ι K P (cj X R) e := by
  obtain ⟨a, b, c, d, f, ϑ, g, hc, ho, χ, Y, hχ, hd⟩ := h
  refine ⟨a, b, c, d, f, ϑ, g, hc, ho, χ, Y * (gn X)⁻¹, hχ, fun x hx => ?_⟩
  rw [ConjugationInvariance.gen_repConj]
  have e1 : Y * (gn X)⁻¹ * cj (gn X) (gen R) x * (Y * (gn X)⁻¹)⁻¹ = Y * gen R x * Y⁻¹ := by
    simp only [cj]
    group
  rw [e1]
  exact hd x hx

lemma galoisType_smul {ι : Ql p ≃+* ℂ} {K : Fld} (fK : FiniteDimensional ℚ K) {P : Ideal Zb} {R : Rep n (Ol p)} {e : ℕ}
    (hR : IsHom (Gal K) R) (h : TyG ι K P R e) {g : G} (hg : g ∈ Gal K) : TyG ι K (g • P) R e := by
  obtain ⟨a, b, c, d, f, ϑ, ⟨t1, ⟨N, fN, hN⟩, t3, g₀, hg₀, og⟩, hc, ho, χ, Y, hχ, hd⟩ := h
  have hP : P.IsMaximal := d
  have hcj : ∀ x ∈ Ine (g • P) ⊓ Gal K, g⁻¹ * x * g ∈ Ine P ⊓ Gal K := fun x hx =>
    Subgroup.mem_inf.2 ⟨hf.inv_conj_mem_inertia_of_smul hx.1, mul_mem (mul_mem (inv_mem hg) hx.2) hg⟩
  have eq : GaloisComparison.qq K (g • P) = GaloisComparison.qq K P :=
    residueCard_smul_eq (fun x hx => mul_mem (mul_mem hg hx) (inv_mem hg)) fun x hx => mul_mem (mul_mem (inv_mem hg) hx) hg
  obtain ⟨N', fN', le, nN⟩ := exists_normal N
  refine ⟨a, b, c, smul_max d g, ?_, fun x => ϑ (g⁻¹ * x * g), ⟨fun x hx y hy => ?_, ⟨N', fN', fun x hx m => ?_⟩,
    fun x hx => t3 _ (hcj x hx), g * g₀ * g⁻¹, Subgroup.mem_inf.2 ⟨hf.conj_mem_inertia_smul₁₀ hg₀.1, mul_mem (mul_mem hg hg₀.2) (inv_mem hg)⟩, ?_⟩,
    eq ▸ hc, eq ▸ ho, fun j x => χ j (g⁻¹ * x * g), Y * (gen R g)⁻¹, ?_, fun x hx => ?_⟩
  · rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_nat]
    exact f
  · show ϑ (g⁻¹ * (x * y) * g) = ϑ (g⁻¹ * x * g) * ϑ (g⁻¹ * y * g)
    rw [show g⁻¹ * (x * y) * g = (g⁻¹ * x * g) * (g⁻¹ * y * g) by group]
    exact t1 _ (hcj x hx) _ (hcj y hy)
  · exact hN _ (hcj x hx) (Gal_anti le (by simpa using nN g⁻¹ x m))
  · simpa [mul_assoc] using og
  · have := congrArg (Multiset.map fun (f : G → ℂ) x => f (g⁻¹ * x * g)) hχ
    rw [Multiset.map_map] at this
    rw [eq]
    simpa [charPowerOrbit, Multiset.map_map, Function.comp_def] using this
  · have e1 : gen R (g⁻¹ * x * g) = (gen R g)⁻¹ * gen R x * gen R g := by
      have hG := gen_hom hR
      rw [hG _ (mul_mem (inv_mem hg) hx.2) _ hg, hG _ (inv_mem hg) _ hx.2, isHom_map_inv hG hg]
    have e2 : Y * (gen R g)⁻¹ * gen R x * (Y * (gen R g)⁻¹)⁻¹ = Y * gen R (g⁻¹ * x * g) * Y⁻¹ := by
      rw [e1]
      group
    rw [e2]
    exact hd _ (hcj x hx)

lemma iso_unr {H : Subgroup G} {r : Rep n (Ol p)} {ψ ψ' : G → (Ol p)ˣ} {σ : Rep n (kl p)} (h1 : ∀ g ∈ H, ψ g = ψ' g)
    (h : Iso H (red (TensorProductLifting.tw r ψ')) σ) : Iso H (red (TensorProductLifting.tw r ψ)) σ := by
  obtain ⟨X, hX⟩ := h
  refine ⟨X, fun g hg => ?_⟩
  have : red (TensorProductLifting.tw r ψ) g = red (TensorProductLifting.tw r ψ') g := Units.ext (by rw [red_tw_val, red_tw_val, h1 g hg])
  rw [this]
  exact hX g hg

lemma c1_one {θ : G → (Ol p)ˣ} {g : G} (h : c1 θ g = 1) : θ g = 1 := by
  have := congrArg (fun x : GL (Fin 1) (Ol p) => x.val 0 0) h
  exact Units.ext (by simpa [TensorProductLifting.dg] using this)

lemma unram_one {K : Fld} {P : Ideal Zb} : Unram K P (c1 (1 : G → (Ol p)ˣ)) := fun g _ => by
  apply Units.ext
  simp [TensorProductLifting.dg]

lemma semisimple_of_irreducible₉ {H : Subgroup G} {ρ : Rep n (Ql p)} (h : Irr H ρ) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H ρ := fun V hV => by
  rcases h V hV with rfl | rfl
  · exact ⟨⊤, fun _ _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · exact ⟨⊥, fun g _ v hv => by simp [(Submodule.mem_bot _).1 hv], isCompl_top_bot⟩

lemma frob_rat {F E L : Fld} [FiniteDimensional ℚ F] [NumberField F] [NumberField L] (FL : F ≤ L) {ι : Ql p ≃+* ℂ}
    {R : Rep n (Ol p)} {φ₀ : Qb →+* ℂ} {Hp : Qb[X]} {P : Ideal Zb} [hP : P.IsMaximal] (hR : IsHom (Gal F) R)
    (hE : ∀ i, Hp.coeff i ∈ E) (hF : UnramifiedWithFrobeniusCharpoly ι F P R (Hp.map φ₀)) {φ : G} (hφ : IsFrob L P φ) :
    ∃ f : Qb[X], (∀ i, f.coeff i ∈ E) ∧ (gen R φ⁻¹).val.charpoly = f.map (jOf ι φ₀) := by
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob F P
  have mon : (Hp.map φ₀).Monic := by
    rw [← hF.2 ψ hψ]
    exact (Matrix.charpoly_monic _).map _
  have monH : Hp.Monic := Polynomial.monic_of_injective φ₀.injective mon
  have hH : Hp = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Hp.roots := (IsAlgClosed.splits Hp).eq_prod_roots_of_monic monH
  have pm : ∀ {S : Type} [Field S] (M : Multiset Qb) (σ : Qb →+* S), (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M).map σ = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (M.map σ) :=
    fun M σ => by
      simp [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.map_multiset_prod, Multiset.map_map]
  have hF' : UnramifiedWithFrobeniusCharpoly ι F P R (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Hp.roots.map φ₀)) := by
    rw [← pm, ← hH]
    exact hF
  obtain ⟨a, -, ha⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ FL P
  have h1 := b6b.charpoly_frobenius_extension_eq_pow FL (gen_hom hR) hF' ha hφ
  refine ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Hp.roots.map (· ^ a)), fun i => mem_of_fixed fun σ hσ => ?_, ?_⟩
  · have e1 : Hp.map (σ : Qb →+* Qb) = Hp := by
      ext i
      rw [coeff_map]
      exact mem_Gal.1 hσ _ (hE i)
    have e2 : Hp.roots.map (σ : Qb →+* Qb) = Hp.roots := by
      rw [← (IsAlgClosed.splits Hp).roots_map, e1]
    have e3 : (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Hp.roots.map (· ^ a))).map (σ : Qb →+* Qb) = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Hp.roots.map (· ^ a)) := by
      rw [pm, Multiset.map_map]
      conv_rhs => rw [← e2, Multiset.map_map]
      simp [Function.comp_def]
    have := congrArg (fun f => f.coeff i) e3
    simpa [coeff_map] using this
  · apply Polynomial.map_injective ι.toRingHom ι.injective
    rw [Polynomial.map_map, h1]
    have e4 : ι.toRingHom.comp (jOf ι φ₀) = φ₀ := by
      ext x
      simp [jOf]
    rw [e4, pm, Multiset.map_map, Multiset.map_map]
    simp [Function.comp_def]

end InitialDataFieldChoice
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
namespace InitialDataFieldChoice
open PolarisedDeformation

lemma ex_max {t : ℕ} (tp : t.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (t : Zb) ∈ P := by
  have hm : (Ideal.span {(t : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 tp).irreducible
  obtain ⟨Q, hQ, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(t : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (algebraMap ℤ Zb).injective_int]; exact bot_le)
  refine ⟨Q, hQ, ?_⟩
  have : (t : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := e ▸ Ideal.mem_span_singleton_self _
  simpa using this

lemma coprime_residueCard {K : Fld} [FiniteDimensional ℚ K] {P : Ideal Zb} [hP : P.IsMaximal] {t : ℕ} (tp : t.Prime)
    (tP : (t : Zb) ∉ P) : t.Coprime (GaloisComparison.qq K P) := by
  obtain ⟨s, sp, sP⟩ := exists_prime_under P
  obtain ⟨a, -, ha⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (bot_le : (⊥ : Fld) ≤ K) P
  have e : GaloisComparison.qq ⊥ P = s := AutomorphyLiftingStatement.card_bot sp hP sP
  rw [ha, e]
  refine Nat.Coprime.pow_right _ ((Nat.coprime_primes tp sp).2 ?_)
  rintro rfl
  exact tP sP

lemma split_mod {t N : ℕ} (tp : t.Prime) (Np : N.Prime) (ne : t ≠ N)
    (h : ∀ P : Ideal Zb, P.IsMaximal → (t : Zb) ∈ P → Dec P ≤ Gal (cyc N)) : t ≡ 1 [MOD N] := by
  obtain ⟨P, hP, tP⟩ := ex_max tp
  have := hP
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob ⊥ P
  have hr : (N : Zb) ∉ P := fun c => ne (CharactersWithLocalConditions.prime_unique hP.ne_top Np tp c tP).symm
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim Np
  have m : φ ∈ Gal (cyc N) := h P hP tP (WeilDeligneTheory.frob_loc hφ).1
  have h1 := WeilDeligneTheory.frob_root hr hζ.pow_eq_one hφ
  have h2 : φ ζ = ζ := mem_Gal.1 m ζ (IntermediateField.subset_adjoin ℚ _ hζ.pow_eq_one)
  have hq : GaloisComparison.qq ⊥ P = t := AutomorphyLiftingStatement.card_bot tp hP tP
  rw [hq, h2] at h1
  have z0 : ζ ≠ 0 := hζ.ne_zero Np.ne_zero
  have h3 : ζ ^ (t - 1) = 1 := by
    have : ζ ^ (t - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel tp.one_le, one_mul]
      exact h1.symm
    exact mul_right_cancel₀ z0 this
  exact ((Nat.modEq_iff_dvd' tp.one_le).2 (hζ.dvd_of_pow_eq_one _ h3)).symm

lemma tot {n : ℕ} (np : n.Prime) (n2 : n ≠ 2) : (4 * n).totient = 2 * (n - 1) := by
  have c : Nat.Coprime 4 n := Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two np).2 (Ne.symm n2))
  rw [Nat.totient_mul c, Nat.totient_prime np]
  rfl

lemma f_cop {n : ℕ} (np : n.Prime) (n2 : n ≠ 2) : n.Coprime (2 * (n - 1)) := by
  refine (Nat.Prime.coprime_iff_not_dvd np).2 fun h => ?_
  rcases (Nat.Prime.dvd_mul np).1 h with h | h
  · exact n2 ((Nat.prime_dvd_prime_iff_eq np Nat.prime_two).1 h)
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt np.one_lt) h
    have := np.pos
    omega

lemma q_pow {n q : ℕ} (np : n.Prime) (n2 : n ≠ 2) (c2 : Nat.Coprime 2 q) (cn : n.Coprime q) :
    q ^ (2 * (n - 1)) ≡ 1 [MOD 4 * n] := by
  rw [← tot np n2]
  refine Nat.ModEq.pow_totient (Nat.Coprime.symm ?_)
  exact Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 c2) cn

variable {p n : ℕ} [Fact p.Prime]

lemma rep_mono {H H' : Subgroup G} (le : H' ≤ H) {R : Rep n (Ol p)} (h : IsRep H R) : IsRep H' R :=
  ⟨fun a ha b hb => h.1 a (le ha) b (le hb), h.2.mono le⟩

lemma irr_mono {A : Type} [Field A] {H H' : Subgroup G} (le : H ≤ H') {ρ : Rep n A} (h : Irr H ρ) : Irr H' ρ :=
  fun V hV => h V fun g hg => hV g (le hg)

def ConjugatePlacesOfPair (F : Fld) (P₁ P₂ : Ideal Zb) : Set (Ideal Zb) := {P | ∃ g ∈ Gal (kp F), P = g • P₁ ∨ P = g • P₂}

lemma smul_mem_Dset {F : Fld} {P₁ P₂ P : Ideal Zb} (h : P ∈ ConjugatePlacesOfPair F P₁ P₂) {g : G} (hg : g ∈ Gal (kp F)) :
    g • P ∈ ConjugatePlacesOfPair F P₁ P₂ := by
  obtain ⟨x, hx, rfl | rfl⟩ := h
  · exact ⟨g * x, mul_mem hg hx, Or.inl (mul_smul _ _ _).symm⟩
  · exact ⟨g * x, mul_mem hg hx, Or.inr (mul_smul _ _ _).symm⟩

lemma left_mem_Dset {F : Fld} {P₁ P₂ : Ideal Zb} : P₁ ∈ ConjugatePlacesOfPair F P₁ P₂ := ⟨1, one_mem _, Or.inl (one_smul _ _).symm⟩
lemma right_mem_Dset {F : Fld} {P₁ P₂ : Ideal Zb} : P₂ ∈ ConjugatePlacesOfPair F P₁ P₂ := ⟨1, one_mem _, Or.inr (one_smul _ _).symm⟩

lemma irreducible_local_of_galoisType (hIrr : K.TypeIrreducibleModEll) {e : ℕ} (pe : ¬ p ∣ e) {ι : Ql p ≃+* ℂ} {k : Fld} (fk : FiniteDimensional ℚ k) {P : Ideal Zb}
    {R : Rep n (Ol p)} (rep : IsRep (Gal k) R) (t : TyG ι k P R e) :
    Irr (loc k P) (gen R) ∧ Irr (loc k P) (red R) ∧ ∀ g ∈ Ine P ⊓ Gal k, R g ^ e = 1 := by
  obtain ⟨ep, hJ, el, hP, hl, ϑ, tm, cop, ord, inT⟩ := t
  obtain ⟨a, b⟩ := hIrr p n e k ι R P ϑ fk hP (rep_mono inf_le_right rep) tm cop ord inT
  obtain ⟨c, k', -, -, -, d⟩ := b pe
  exact ⟨a, c, d⟩

section
variable {F : Fld} [NumberField F] [IsCMField F]

theorem types (hCon : Z.TypeConjugatePlace) (hUp : Z.TypePersistsUnramified) (hIrr : K.TypeIrreducibleModEll) {L : Fld} (fL : Fd L) (FL : F ≤ L) {e : ℕ} (pe : ¬ p ∣ e)
    {ι : Ql p ≃+* ℂ} {R : Rep n (Ol p)} {P₁ P₂ : Ideal Zb} (rep : IsRep (Gal F) R) (pol : Pol (kp F) F (eps p) (gen R))
    (t₁ : TyG ι F P₁ R e) (t₂ : TyG ι F P₂ R e) (iD : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, Ine P ⊓ Gal F ≤ Gal L)
    (oD : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, orderOf (GaloisComparison.qq L P : ZMod e) = n) :
    ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, TyG ι L P R e := by
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have repL : IsRep (Gal L) R := rep_mono (Gal_anti FL) rep
  have polL := ConjugationInvariance.pol_up FL fL pol
  have up : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, TyG ι F P R e → TyG ι L P R e := fun P hP t =>
    hUp p n e ι F L P R t FL fd (iD P hP) (oD P hP)
  have semi : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen R) :=
    semisimple_of_irreducible₉ (irr_mono inf_le_right (irreducible_local_of_galoisType hIrr pe fd repL (up P₁ left_mem_Dset t₁)).1)
  have base : ∀ (g : G) (P : Ideal Zb), g ∈ Gal (kp F) → (P = g • P₁ ∨ P = g • P₂) → g ∈ Gal F → TyG ι L P R e := by
    rintro g P gk (rfl | rfl) gF
    · exact up _ ⟨g, gk, Or.inl rfl⟩ (galoisType_smul inferInstance rep.1 t₁ gF)
    · exact up _ ⟨g, gk, Or.inr rfl⟩ (galoisType_smul inferInstance rep.1 t₂ gF)
  rintro P ⟨g, gk, hg⟩
  by_cases gF : g ∈ Gal F
  · exact base g P gk hg gF
  · obtain ⟨c, hc⟩ := mh1.exists_conj
    have cL : c ∈ Gal (kp L) := kb.conj_mem hc
    have cF : c ∈ Gal (kp F) := kb.conj_mem hc
    have cn : c ∉ Gal F := ConjugationInvariance.conj_notin hc
    have cn' : c⁻¹ ∉ Gal F := fun m => cn (by simpa using inv_mem m)
    have hF : c⁻¹ * g ∈ Gal F := two_F (inv_mem cF) gk cn' gF
    have e1 : P = c • ((c⁻¹ * g) • (P₁)) ∨ P = c • ((c⁻¹ * g) • P₂) := by
      simpa [mul_smul] using hg
    rcases e1 with e1 | e1
    · have t := base (c⁻¹ * g) _ (Gal_anti (maximalRealSubfield_le₂ F) hF) (Or.inl rfl) hF
      rw [e1]
      exact hCon p n e ι L _ R fd fL.1 repL polL semi t c cL
    · have t := base (c⁻¹ * g) _ (Gal_anti (maximalRealSubfield_le₂ F) hF) (Or.inr rfl) hF
      rw [e1]
      exact hCon p n e ι L _ R fd fL.1 repL polL semi t c cL

lemma nbad {T : Finset ℕ} {R : Rep n (Ol p)} (rep : IsHom (Gal F) R)
    (fin : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, R g = 1) :
    ∃ Nb : Fld, FiniteDimensional ℚ Nb ∧ IsGaloisOverRat₂ Nb ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off T P → (p : Zb) ∉ P →
      ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal Nb, R g = 1 := by
  obtain ⟨S, -, s2, s3⟩ := hf.reps_ex F inferInstance {P | P.IsMaximal ∧ ¬ Off T P ∧ (p : Zb) ∉ P} T
    fun _ h => ⟨h.1, h.2.1⟩
  have ex : ∀ u : Ideal Zb, ∃ N : Fld, FiniteDimensional ℚ N ∧ (u ∈ S → ∀ g ∈ Ine u ⊓ Gal F ⊓ Gal N, R g = 1) := fun u => by
    by_cases hu : u ∈ S
    · obtain ⟨N, a, b⟩ := fin u (s2 u hu).1 (s2 u hu).2.2
      exact ⟨N, a, fun _ => b⟩
    · exact ⟨⊥, inferInstance, fun h => absurd h hu⟩
  choose Nf fN hN using ex
  obtain ⟨Nb, a, b, c⟩ := hf.big_ex S Nf fun u _ => fN u
  refine ⟨Nb, a, b, fun P hP o pP x hx => ?_⟩
  obtain ⟨u, hu, g, hg, rfl⟩ := s3 P ⟨hP, o, pP⟩
  obtain ⟨⟨x1, x2⟩, x3⟩ := hx
  have y : g⁻¹ * x * g ∈ Ine u ⊓ Gal F ⊓ Gal (Nf u) := by
    refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hf.inv_conj_mem_inertia_of_smul x1, mul_mem (mul_mem (inv_mem hg) x2) hg⟩, ?_⟩
    exact Gal_anti (c u hu) (by simpa using b g⁻¹ x x3)
  have r1 := hN u hu _ y
  rw [rep _ (mul_mem (inv_mem hg) x2) _ hg, rep _ (inv_mem hg) _ x2, isHom_map_inv rep hg] at r1
  exact (conj_eq_one_iff (a := (R g)⁻¹) (b := R x)).1 (by simpa using r1)

end

theorem im_field (hUp : Z.TypePersistsUnramified) (hIM : ImageBigOrPrimeToP) (hIrr : K.TypeIrreducibleModEll) (np : n.Prime) (n2 : n ≠ 2) (pn' : n < p) {e : ℕ} (pe : ¬ p ∣ e)
    (pn : ¬ p ≡ 1 [MOD n]) {ι : Ql p ≃+* ℂ} {L k : Fld} {P : Ideal Zb} {R : Rep n (Ol p)} (hLk : L ≤ k)
    (fL : FiniteDimensional ℚ L) (fk : FiniteDimensional ℚ k) (rep : IsRep (Gal L) R) (t : TyG ι L P R e)
    (hloc : loc L P ≤ Gal k) (pP : (p : Zb) ∉ P) :
    ImageBigOrPrimeToEll k (red R) ∧ Irr (Gal k ⊓ Gal (cyc p)) (red R) := by
  have hP : P.IsMaximal := t.2.2.2.1
  have := hP
  have pp : p.Prime := Fact.out
  have eq : GaloisComparison.qq L P = GaloisComparison.qq k P := ke.residueCard_eq_of_decomposition_eq fL fk hP
    (le_antisymm (fun g hg => ⟨hg.1, hloc hg⟩) fun g hg => ⟨hg.1, Gal_anti hLk hg.2⟩)
  have ordk : orderOf (GaloisComparison.qq k P : ZMod e) = n := by
    obtain ⟨-, -, -, -, -, -, -, -, o, -⟩ := t
    exact eq ▸ o
  have tk := hUp p n e ι L k P R t hLk fk (fun g hg => hloc (hf.mem_local_of_mem_inertia₂ hg.1 hg.2)) ordk
  have repk := rep_mono (Gal_anti hLk) rep
  refine ⟨hIM p n k ι R P e np n2 pn' fk repk tk, ?_⟩
  have fc : FiniteDimensional ℚ (cyc p) := AutomorphyLiftingStatement.fd_cyc pp.pos
  have fk' : FiniteDimensional ℚ (k ⊔ cyc p : Fld) := AutomorphyLiftingStatement.fd_sup fk fc
  have nk : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := fk }
  have nk' : NumberField (k ⊔ cyc p : Fld) := { to_charZero := inferInstance, to_finiteDimensional := fk' }
  obtain ⟨a, a0, ha⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (le_sup_left : k ≤ k ⊔ cyc p) P
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k P
  have hq : p.Coprime (GaloisComparison.qq k P) := coprime_residueCard pp pP
  have q1 := WeilDeligneTheory.one_lt_residueCard₁₃ k P
  have act : ∀ (j : ℕ) (z : Qb), z ^ p = 1 → (φ ^ j) z = z ^ (GaloisComparison.qq k P ^ j) := fun j => by
    induction j with
    | zero => intro z _; simp
    | succ j ih =>
      intro z hz
      have h2 : (z ^ GaloisComparison.qq k P) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
      rw [pow_succ, AlgEquiv.mul_apply, WeilDeligneTheory.frob_root pP hz hφ, ih _ h2, ← pow_mul, pow_succ']
  have m : φ ^ (p - 1) ∈ Gal (k ⊔ cyc p : Fld) := mem_Gal_sup.2 ⟨pow_mem hφ.1 _, SolubleExtensionTower.mem_Gal_cyc fun z hz => by
    have h1 := Nat.ModEq.pow_totient hq.symm
    rw [Nat.totient_prime pp] at h1
    have h2 : GaloisComparison.qq k P ^ (p - 1) % p = 1 := by
      rw [h1, Nat.mod_eq_of_lt pp.one_lt]
    rw [act _ z hz, pow_eq_pow_mod _ hz, h2, pow_one]⟩
  have d := da.frob_dvd (le_sup_left : k ≤ k ⊔ cyc p) hP hφ m
  have fa : AutomorphicRepresentationsGL.relativeResidueDegree₂ k (k ⊔ cyc p) P = a := by
    unfold AutomorphicRepresentationsGL.relativeResidueDegree₂
    rw [ha, Nat.log_pow q1]
  rw [fa] at d
  have nd : ¬ n ∣ a := fun h => pn ((Nat.modEq_iff_dvd' pp.one_le).2 (h.trans d)).symm
  have cop : (orderOf (GaloisComparison.qq k P : ZMod e)).Coprime a := ordk ▸ (Nat.Prime.coprime_iff_not_dvd np).2 nd
  have ord' : orderOf (GaloisComparison.qq (k ⊔ cyc p) P : ZMod e) = n := by
    rw [ha, Nat.cast_pow, cop.orderOf_pow, ordk]
  have iK : Ine P ⊓ Gal k ≤ Gal (k ⊔ cyc p : Fld) := fun x hx =>
    mem_Gal_sup.2 ⟨hx.2, PolarisedDeformation.ha.x_cyc hP pP hx.1⟩
  have tk' := hUp p n e ι k (k ⊔ cyc p) P R tk le_sup_left fk' iK ord'
  have rk' : IsRep (Gal (k ⊔ cyc p : Fld)) R := rep_mono (Gal_anti le_sup_left) repk
  have := (irreducible_local_of_galoisType hIrr pe fk' rk' tk').2.1
  exact irr_mono (fun x hx => (Gal_sup k (cyc p)).le (Subgroup.mem_inf.1 hx).2) this

end InitialDataFieldChoice
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
namespace InitialDataFieldChoice
open PolarisedDeformation

theorem after_L (h0 : Z.ExistsSplitPrime) (hOm : Z.ConjActsByNeg) (hUp : Z.TypePersistsUnramified) (hCon : Z.TypeConjugatePlace) (hCT : Z.KummerParameterTypeMatching) (hPsi : Z.PsiEx)
    (hRho : Z.LangSchurRationalReduction) (hPolM : Z.MatrixPolarisationOfTraces) (hIM : ImageBigOrPrimeToP) (hLTW : LocalRepsDifferByTwist) (hIrr : K.TypeIrreducibleModEll)
    {n e f u p : ℕ} [Fact p.Prime] {F E X₀ L Nb Qk : Fld} [NumberField F] [IsCMField F] [nL : NumberField L]
    {φ₀ : Qb →+* ℂ} {r : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l)} {H : Ideal Zb → Qb[X]} {Bad : Finset ℕ}
    {P₁ P₂ : Ideal Zb} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {C : ℕ} {ιp : Ql p ≃+* ℂ} {T : Finset ℕ}
    (h : FontaineMazurCompatibleSystemHypotheses n e F E φ₀ r H Bad P₁ P₂) (ep : e.Prime) (hne : n + 1 ≤ e)
    (hpar : Par e n u) (hp : ¬ p ∣ e) (t₁ : TyG ιp F P₁ (r p ιp) e) (t₂ : TyG ιp F P₂ (r p ιp) e)
    (cr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      PadicHodge.D.cris n p F P (r p ιp) ∧ PadicHodge.D.dR n p F P (r p ιp) (eta p n))
    (hCp : C < p) (hnp : n < p) (pn : ¬ p ≡ 1 [MOD n]) (p1 : p ≡ 1 [MOD e]) (p2 : p ≠ 2)
    (hG : ∀ (l : ℕ) [Fact l.Prime] (jl : Qb →+* Ql l) (Jl : Jac l jl) (Fl : Fam e n u l jl Jl), l ≡ 1 [MOD e] →
      p ^ (n ^ 2) < l → BigMonodromyGoursat (Fm p (jOf ιp φ₀) e u hpar hp) Fl)
    (fX₀ : FiniteDimensional ℚ X₀) (leX₀ : E ≤ X₀) (hpX : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal X₀)
    (out : AuxiliaryFieldConditions n e f p u F Qk L Nb T (ConjugatePlacesOfPair F P₁ P₂))
    (nb : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off T P → (p : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal Nb, r p ιp g = 1)
    (hTB : ∀ P, Off T P → Off Bad P)
    (hDm : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, P.IsMaximal) (hDe : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, (e : Zb) ∉ P)
    (hDp : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, (p : Zb) ∉ P) (hDB : ∃ B : Finset ℕ, ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, ¬ Off B P)
    (hq4 : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, GaloisComparison.qq L P ≡ 1 [MOD 4 * n])
    (hDo : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, orderOf (GaloisComparison.qq L P : ZMod e) = n)
    (hpD : ∃ P ∈ ConjugatePlacesOfPair F P₁ P₂, n < orderOf (GaloisComparison.qq L P : ZMod p))
    (hM : ∃ M : ℕ, ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, GaloisComparison.qq L P ≤ M) (htwo : Two (ConjugatePlacesOfPair F P₁ P₂) ∅) :
    ∃ (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ e) (c : Qb) (X : GL (Fin n) (Ol p))
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ),
      C < l ∧ p ^ (n ^ 2) < l ∧
      ResidualRealisationHypotheses e n u p l (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) L (ConjugatePlacesOfPair F P₁ P₂) c
        (red (TensorProductLifting.tw (cj X (r p ιp)) ψp)) ∧
      ChangeOfPrimeHypotheses e n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) C L c (ConjugatePlacesOfPair F P₁ P₂) (cj X (r p ιp)) ψp ψl := by
  have pp : p.Prime := Fact.out
  have fL := out.fd
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have FL := out.FL
  have np := h.np
  have n2 := h.n2
  obtain ⟨rep, pol⟩ := h.rep p ιp
  have repL : IsRep (Gal L) (r p ιp) := rep_mono (Gal_anti FL) rep
  have polL := ConjugationInvariance.pol_up FL fL pol
  have tyL := types hCon hUp hIrr fL FL hp rep pol t₁ t₂ out.inertia_le_gal hDo
  have irrL : Irr (Gal L) (red (r p ιp)) := irr_mono inf_le_right (irreducible_local_of_galoisType hIrr hp fd repL (tyL P₁ left_mem_Dset)).2.1
  obtain ⟨X, hX⟩ := hRho p n L (r p ιp) X₀ fd fX₀ repL irrL hpX ⟨Bad, fun P hP o pP => by
    have fr := h.frob p ιp P hP o pP
    have := hP
    refine ⟨fun g hg => fr.1 g ⟨hg.1, Gal_anti FL hg.2⟩, fun φ hφ => ?_⟩
    obtain ⟨f', a, b⟩ := frob_rat FL rep.1 (h.hE P) fr hφ
    exact ⟨f', fun i => leX₀ (a i), jOf ιp φ₀, b⟩⟩
  have repL' : IsRep (Gal L) (cj X (r p ιp)) := ConjugationInvariance.isRep_repConj X repL
  have polL' := ConjugationInvariance.polarised_repConj X polL
  have tyL' : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, TyG ιp L P (cj X (r p ιp)) e := fun P hP => galoisType_repConj X (tyL P hP)
  have iD := fun P (hP : P ∈ ConjugatePlacesOfPair F P₁ P₂) => irreducible_local_of_galoisType hIrr hp fd repL' (tyL' P hP)
  have semi : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen (cj X (r p ιp))) := semisimple_of_irreducible₉ (irr_mono inf_le_right (iD P₁ left_mem_Dset).1)
  have dinv : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, ∀ g ∈ Gal (kp L), g • P ∈ ConjugatePlacesOfPair F P₁ P₂ := fun P hP g hg =>
    smul_mem_Dset hP (Gal_anti (mh1.maximalReal_mono FL) hg)
  have dv : IsSplitPlaceSetAwayFromEll p L (ConjugatePlacesOfPair F P₁ P₂) := ⟨hDm, out.splD, hDp, hDB, dinv⟩
  obtain ⟨c, cm, c0, ⟨Bc, hBc⟩, isoD, tyW⟩ := hCT e n u p (jOf ιp φ₀) ιp (J p (jOf ιp φ₀))
    (Fm p (jOf ιp φ₀) e u hpar hp) L (ConjugatePlacesOfPair F P₁ P₂) (cj X (r p ιp)) 1 hpar ep hp fL out.k0 dv hDe repL' polL' semi tyL'
    fun _ _ => unram_one
  obtain ⟨ψ, Bψ, hψ⟩ := hPsi e n u φ₀ J Fm L c (ConjugatePlacesOfPair F P₁ P₂) hpar ep fL out.k0 cm c0
    (fun P hP => ⟨hDm P hP, out.splD P hP⟩) hDe hDB
  obtain ⟨ψrep, ψcd, ψunr, ψcmp, -⟩ := hψ p ιp hp
  have ψhom := hf.c1_hom ψrep
  have hom : IsHom (Gal L) (red (TensorProductLifting.tw (cj X (r p ιp)) (ψ p ιp))) := hom_tw repL'.1 ψhom
  have sm := smooth_red_twist fd repL' ψrep
  have irrρ : Irr (Gal L) (red (TensorProductLifting.tw (cj X (r p ιp)) (ψ p ιp))) :=
    irr_tw _ (irr_mono inf_le_right (iD P₁ left_mem_Dset).2.1)
  have irrD : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, Irr (loc L P) (red (TensorProductLifting.tw (cj X (r p ιp)) (ψ p ιp))) := fun P hP =>
    irr_tw _ (iD P hP).2.1
  have repF : IsRep (Gal L) ((Fm p (jOf ιp φ₀) e u hpar hp).R c 0) :=
    (Fm p (jOf ιp φ₀) e u hpar hp).rep L c 0 fd out.k0 (maximalRealSubfield_le₂ L cm) (zero_mem _) c0
      (by rw [zero_pow ep.ne_zero]; exact c0.symm)
  have ψ1 : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, ∀ g ∈ Ine P ⊓ Gal L, ψ p ιp g = (1 : G → (Ol p)ˣ) g := fun P hP g hg =>
    c1_one (ψunr P hP (hDp P hP) g hg)
  have isoI : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, Iso (Ine P ⊓ Gal L) (red (TensorProductLifting.tw (cj X (r p ιp)) (ψ p ιp)))
      (red ((Fm p (jOf ιp φ₀) e u hpar hp).R c 0)) := fun P hP => iso_unr (ψ1 P hP) (isoD P hP)
  have smF := th2.sm_red_of_isRep repF
  have locm : FermatFibreLocalMatch (Fm p (jOf ιp φ₀) e u hpar hp) L (ConjugatePlacesOfPair F P₁ P₂) c (red (TensorProductLifting.tw (cj X (r p ιp)) (ψ p ιp))) := fun P hP => by
    obtain ⟨N₁, a1, a2⟩ := sm
    obtain ⟨N₂, b1, b2⟩ := smF
    obtain ⟨μ, Y, -, m1, m2⟩ := hLTW p n L P _ _ fd (hDm P hP) (hDp P hP)
      (fun a ha b hb => hom a ha.2 b hb.2) (fun a ha b hb => repF.1.red a ha.2 b hb.2)
      ⟨N₁, a1, fun g hg m => a2 g hg.2 m⟩ ⟨N₂, b1, fun g hg m => b2 g hg.2 m⟩ (irrD P hP) (isoI P hP)
    exact ⟨Y, μ, m1, m2⟩
  have n1 : 1 ≤ n := np.pos
  have rho : ResidualRepHypotheses e n p L (red (TensorProductLifting.tw (cj X (r p ιp)) (ψ p ιp))) := ⟨hom, sm,
    ⟨red (cj X (r p ιp)), fun g => M.TwistedCountIntegrality.rU p (ψ p ιp g), repL'.1.red, hX, fun g _ => red_tw_val _ _ g⟩, irrρ,
    hPolM p n e L _ fL hom irrρ (pol_tr hne n1 ψhom polL' ψcd)⟩
  have ex : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, ∃ e' : ℕ, Nat.Coprime e' n ∧ ∀ g ∈ Ine P ⊓ Gal L,
      red (TensorProductLifting.tw (cj X (r p ιp)) (ψ p ιp)) g ^ e' = 1 := fun P hP => by
    refine ⟨e, (Nat.Prime.coprime_iff_not_dvd ep).2 fun d => ?_, fun g hg => ?_⟩
    · have := Nat.le_of_dvd n1 d
      omega
    · have e1 : red (TensorProductLifting.tw (cj X (r p ιp)) (ψ p ιp)) g = red (cj X (r p ιp)) g := Units.ext (by
        have : ψ p ιp g = 1 := ψ1 P hP g hg
        rw [red_tw_val, this]
        simp)
      rw [e1]
      show (Matrix.GeneralLinearGroup.map (residue (Ol p))) _ ^ e = 1
      rw [← map_pow, (iD P hP).2.2 g hg, map_one]
  obtain ⟨N₁, fN₁, hN₁⟩ := sm
  obtain ⟨N₂, fN₂, hN₂⟩ := smF
  have fc : FiniteDimensional ℚ (cyc e) := AutomorphyLiftingStatement.fd_cyc ep.pos
  have fW : FiniteDimensional ℚ (L ⊔ N₁ ⊔ N₂ ⊔ cyc e : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fd fN₁) fN₂) fc
  obtain ⟨X₂, fX₂, leX₂, nX₂⟩ := exists_normal (L ⊔ N₁ ⊔ N₂ ⊔ cyc e : Fld)
  have l1' : L ≤ X₂ := (le_sup_left.trans (le_sup_left.trans le_sup_left)).trans leX₂
  have l2' : N₁ ≤ X₂ := (le_sup_right.trans (le_sup_left.trans le_sup_left)).trans leX₂
  have l3' : N₂ ≤ X₂ := (le_sup_right.trans le_sup_left).trans leX₂
  have l4' : cyc e ≤ X₂ := le_sup_right.trans leX₂
  obtain ⟨Bd, hBd⟩ := hDB
  obtain ⟨Mq, hMq⟩ := hM
  obtain ⟨l, lp, Cl, hlX⟩ := h0 X₂ (C + p ^ (n ^ 2) + e + Bc.sup id + Bψ.sup id + Bd.sup id + Mq ^ n) fX₂
    ⟨bot_le, fun g _ h hh => nX₂ g h hh⟩
  have : Fact l.Prime := ⟨lp⟩
  obtain ⟨ιl⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have notin : ∀ {B : Finset ℕ}, B.sup id + 0 < l → l ∉ B := fun {B} hb m => by
    have := Finset.le_sup (f := id) m
    simp only [id] at this
    omega
  have lBc : l ∉ Bc := notin (by omega)
  have lBψ : l ∉ Bψ := notin (by omega)
  have lBd : l ∉ Bd := notin (by omega)
  have hl : ¬ l ∣ e := fun d => by
    have := Nat.le_of_dvd ep.pos d
    omega
  have l1 : l ≡ 1 [MOD e] := split_mod lp ep (by omega) fun P hP lP => (hlX P hP lP).trans (Gal_anti l4')
  have dl : ∀ P ∈ ConjugatePlacesOfPair F P₁ P₂, (l : Zb) ∉ P := fun P hP lP => by
    have := hDm P hP
    have o := hBd P hP
    simp only [Off, not_forall, not_not] at o
    obtain ⟨t, tB, tp, tP⟩ := o
    exact lBd (CharactersWithLocalConditions.prime_unique (hDm P hP).ne_top tp lp tP lP ▸ tB)
  have unit : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c := fun P hP lP =>
    hBc P hP fun t tB tp tP => lBc (CharactersWithLocalConditions.prime_unique hP.ne_top tp lp tP lP ▸ tB)
  have decL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L := fun P hP lP =>
    (hlX P hP lP).trans (Gal_anti l1')
  obtain ⟨lrep, lcd, lunr, lcmp, lwt⟩ := hψ l ιl hl
  obtain ⟨B₁, c1'⟩ := ψcmp l ιl hl
  obtain ⟨B₂, c2'⟩ := lcmp p ιp hp
  have wt := lwt lBψ hl l1 fun P hP lP => ⟨decL P hP lP, unit P hP lP⟩
  have comp : ∀ x : Qb, ιl (jOf ιl φ₀ x) = ιp (jOf ιp φ₀ x) := fun x => by simp [jOf]
  have dvl : IsSplitPlaceSetAwayFromEll l L (ConjugatePlacesOfPair F P₁ P₂) := ⟨hDm, out.splD, dl, ⟨Bd, hBd⟩, dinv⟩
  have npl : p ≠ l := fun e' => by
    have : p ≤ p ^ (n ^ 2) := Nat.le_self_pow (by positivity) _
    omega
  refine ⟨l, ‹_›, ιl, hl, c, X, ψ p ιp, ψ l ιl, by omega, by omega, ?_, ?_⟩
  · exact { par := hpar, pl := npl, pN := hp, lN := hl, p1 := p1, l1 := l1, pn := pn, p2 := p2,
            auxiliary_condition := hG l _ _ _ l1 (by omega), fd := fL, k0 := out.k0, om := hOm L e n u fL hpar ep out.k0, const_mem_plusField := cm, c0 := c0,
            dv := dv, dl := dl, rho := rho, irr := irrD, ex := ex, fermatFibreLocalMatch₂ := locm,
            atl := fun P hP lP => ⟨unit P hP lP, fun x hx => decL P hP lP hx.1, fun g hg => ⟨⟨1, by
              rw [hN₁ g hg.2 (Gal_anti l2' (hlX P hP lP hg.1))]; simp⟩, ⟨1, by
              rw [hN₂ g hg.2 (Gal_anti l3' (hlX P hP lP hg.1))]; simp⟩⟩⟩ }
  · exact { par := hpar, prime := ep, comp := comp, fd := fL, k0 := out.k0, c0 := c0, const_mem_plusField := cm,
            dgp := ⟨dv, htwo, hq4⟩, dvl := dvl, dN := hDe, localType_at_primes := tyL', tyW := tyW l _ ιl _ _ comp hl dl,
            rep := repL', pol := polL',
            cris := fun P hP pP => by
              have a := FamilyDeRhamWeights.laws.res n p F L P (r p ιp) (cj X (r p ιp)) ⟨inferInstance, hP, pP⟩ ⟨fd, hP, pP⟩
                (fun g hg => ⟨hg.1, Gal_anti FL hg.2⟩) (rep_mono inf_le_right rep) (rep_mono inf_le_right repL')
                (FamilyDeRhamWeights.iso_gen X _ _)
              exact ⟨a.1 (cr P hP pP).1, a.2 _ (cr P hP pP).2⟩,
            unr := fun P hP nD pP => by
              by_cases o : Off T P
              · have fr := h.frob p ιp P hP (hTB P o) pP
                exact GaloisDataAscent.unramified_repConj X fun g hg => fr.1 g ⟨hg.1, Gal_anti FL hg.2⟩
              · exact GaloisDataAscent.unramified_repConj X fun g hg => nb P hP o pP g
                  ⟨⟨hg.1, Gal_anti FL hg.2⟩, out.bad P hP o nD pP hg⟩,
            im := fun k hLk fk hloc => im_field hUp hIM hIrr np n2 hnp hp pn hLk fd fk repL' (tyL' P₁ left_mem_Dset)
              (hloc P₁ left_mem_Dset) (hDp P₁ left_mem_Dset),
            ψrp := ψrep, ψrl := lrep, ψcd := lcd, psiConjugateDual := ψcd,
            ψcmp := ⟨B₁ ∪ B₂, fun P hP o pP lP => by
              have a := c1' P hP (fun t ht => o t (Finset.mem_union_left _ ht)) pP lP
              have b := c2' P hP (fun t ht => o t (Finset.mem_union_right _ ht)) lP pP
              exact ⟨a.1, b.1, a.2⟩⟩,
            ψD := fun P hP => ⟨ψunr P hP (hDp P hP), lunr P hP (dl P hP)⟩,
            ψl1 := fun P hP lP => (wt P hP lP).1, wtW := fun P hP lP => (wt P hP lP).2,
            lC := by omega, boundLtPrime := hCp, pl := npl, lN := hl, l1N := l1, pN := hp, lsplit := decL, cl := unit,
            split_over_p := fun P hP pP => (out.splitAboveP P hP pP).1,
            lD := fun P hP c' => by
              have := hDm P hP
              have fL' := WeilDeligneTheory.one_lt_residueCard₁₃ L P
              have a1 : GaloisComparison.qq L P ^ n ≤ Mq ^ n := Nat.pow_le_pow_left (hMq P hP) n
              have a2 : 1 < GaloisComparison.qq L P ^ n := Nat.one_lt_pow np.ne_zero fL'
              have a3 := c'
              unfold Nat.ModEq at a3
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt lp.one_lt] at a3
              omega,
            pD := hpD }

end InitialDataFieldChoice
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
namespace InitialDataFieldChoice
open PolarisedDeformation

lemma nat_mem {t : ℕ} {g : G} {P : Ideal Zb} : (t : Zb) ∈ g • P ↔ (t : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_nat]

lemma ord_big {y p n : ℕ} [hp : Fact p.Prime] (y1 : 1 < y) (n0 : n ≠ 0) (hy : y ^ n < p) :
    n < orderOf (y : ZMod p) := by
  by_contra hk
  have pp : p.Prime := hp.out
  have yp : y < p := lt_of_le_of_lt (Nat.le_self_pow n0 y) hy
  have y0 : (y : ZMod p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega
  have k0 : 0 < orderOf (y : ZMod p) :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one y0)) (Nat.sub_pos_of_lt pp.one_lt)
  have h1 := pow_orderOf_eq_one (y : ZMod p)
  have h2 : y ^ orderOf (y : ZMod p) ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [h1]
  have h3 : y ^ orderOf (y : ZMod p) ≤ y ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 1 < y ^ orderOf (y : ZMod p) := Nat.one_lt_pow k0.ne' y1
  unfold Nat.ModEq at h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt pp.one_lt] at h2
  omega

section
variable {n e : ℕ} {F E : Fld} [NumberField F] [IsCMField F] {φ₀ : Qb →+* ℂ}
  {r : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l)} {H : Ideal Zb → Qb[X]} {Bad : Finset ℕ}
  {P₁ P₂ : Ideal Zb}

lemma nums (h : FontaineMazurCompatibleSystemHypotheses n e F E φ₀ r H Bad P₁ P₂) : e.Prime ∧ PrimeOrderBound n < e ∧ n + 1 ≤ e ∧ 3 ≤ e ∧ ¬ n ∣ e ∧ P₁.IsMaximal ∧
    P₂.IsMaximal ∧ e.Coprime (GaloisComparison.qq F P₁) ∧ e.Coprime (GaloisComparison.qq F P₂) ∧ orderOf (GaloisComparison.qq F P₁ : ZMod e) = n ∧
    orderOf (GaloisComparison.qq F P₂ : ZMod e) = n := by
  obtain ⟨Cty, hty⟩ := h.ty
  obtain ⟨l₀, hl₀, lp⟩ := Nat.exists_infinite_primes (Cty + 1)
  have : Fact l₀.Prime := ⟨lp⟩
  obtain ⟨ι₀⟩ : Nonempty (Ql l₀ ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l₀
  obtain ⟨⟨ep, hJ, -, m₁, -, -, -, c₁, o₁, -⟩, ⟨-, -, -, m₂, -, -, -, c₂, o₂, -⟩⟩ := hty l₀ ι₀ (by omega)
  have np := h.np
  have : Fact e.Prime := ⟨ep⟩
  have y0 : ((GaloisComparison.qq F P₁ : ℕ) : ZMod e) ≠ 0 := fun h0 =>
    (Nat.Prime.coprime_iff_not_dvd ep).1 c₁ ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one y0)
  rw [o₁] at d
  have e1 := Nat.le_of_dvd (Nat.sub_pos_of_lt ep.one_lt) d
  have e2 := ep.one_lt
  have hn := np.two_le
  have e3 : 23 ≤ PrimeOrderBound n := by
    have a : 23 ^ n ^ 2 ≤ PrimeOrderBound n := le_max_right _ _
    have b : 23 ≤ 23 ^ n ^ 2 := Nat.le_self_pow (by positivity) 23
    omega
  refine ⟨ep, hJ, by omega, by omega, fun dn => ?_, m₁, m₂, c₁, c₂, o₁, o₂⟩
  have := Nat.le_of_dvd ep.pos dn
  rcases (Nat.dvd_prime ep).1 dn with a | a <;> omega

end

theorem step0_aux (h0 : Z.ExistsSplitPrime) (hN : Z.ExistsSplitPrimeIncongruent) (hOm : Z.ConjActsByNeg) (hCyc : Z.CyclotomicTower) (hUp : Z.TypePersistsUnramified) (hCon : Z.TypeConjugatePlace)
    (hCT : Z.KummerParameterTypeMatching) (hPsi : Z.PsiEx) (hRho : Z.LangSchurRationalReduction) (hPolM : Z.MatrixPolarisationOfTraces) (hBIG : BigMonodromyGoursatTwoPrimes) (hGRS : GoursatOfBigMonodromy) (hIM : ImageBigOrPrimeToP)
    (hLTW : LocalRepsDifferByTwist) (hFl : K.Fl) (hIrr : K.TypeIrreducibleModEll) (_hV4 : TotallyRealFunctoriality.V4) : InitialDataExists := by
  intro n e F E _ _ φ₀ r H Bad P₁ P₂ J Fm C h
  obtain ⟨ep, hJ, hne, e3, ne, m₁, m₂, c₁, c₂, o₁, o₂⟩ := nums h
  have np := h.np
  have n2 := h.n2
  have := m₁
  have := m₂
  obtain ⟨Cty, hty⟩ := h.ty
  obtain ⟨Cc, hc⟩ := h.cris
  obtain ⟨C₂, hC₂⟩ := hBIG n np n2
  have f0 : 0 < 2 * (n - 1) := by
    have := np.two_le
    omega
  have q₁1 := WeilDeligneTheory.one_lt_residueCard₁₃ F P₁
  have q₂1 := WeilDeligneTheory.one_lt_residueCard₁₃ F P₂
  have fc : FiniteDimensional ℚ (cyc e) := AutomorphyLiftingStatement.fd_cyc ep.pos
  have fE := h.fE
  have fS : FiniteDimensional ℚ (E ⊔ F ⊔ cyc e : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fE inferInstance) fc
  have fX : FiniteDimensional ℚ (CyclotomicCompositumGaloisClosure E F e) := by
    unfold CyclotomicCompositumGaloisClosure
    infer_instance
  have gX : GalOver ⊥ (CyclotomicCompositumGaloisClosure E F e) := ⟨bot_le, fun g _ x hx => by
    unfold CyclotomicCompositumGaloisClosure at hx ⊢
    have : IsGalois ℚ (IntermediateField.normalClosure ℚ (E ⊔ F ⊔ cyc e : Fld) Qb) :=
      { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
        to_normal := normalClosure.normal ℚ _ Qb }
    exact ((InfiniteGalois.normal_iff_isGalois _).2 this).conj_mem x hx g⟩
  have leX : (E ⊔ F ⊔ cyc e : Fld) ≤ CyclotomicCompositumGaloisClosure E F e := IntermediateField.le_normalClosure _
  have leE : E ≤ CyclotomicCompositumGaloisClosure E F e := (le_sup_left.trans le_sup_left).trans leX
  have leC : cyc e ≤ CyclotomicCompositumGaloisClosure E F e := le_sup_right.trans leX
  obtain ⟨p, pp, Cp, pn, hpX⟩ := hN (CyclotomicCompositumGaloisClosure E F e) n
    (C + Cty + Cc + C₂ + e + n + 2 + (GaloisComparison.qq F P₁ ^ (2 * (n - 1))) ^ n + (GaloisComparison.qq F P₂ ^ (2 * (n - 1))) ^ n) fX gX np h.hz
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨ιp⟩ : Nonempty (Ql p ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota p
  have hpe : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal (cyc e) := fun P hP pP =>
    (hpX P hP pP).trans (Gal_anti leC)
  have p1 : p ≡ 1 [MOD e] := split_mod pp ep (by omega) hpe
  have hp : ¬ p ∣ e := fun d => by
    have := Nat.le_of_dvd ep.pos d
    omega
  obtain ⟨t₁, t₂⟩ := hty p ιp (by omega)
  have cr := fun P hP pP => hc p ιp P (by omega) hP pP
  have lq : ∀ q : ℕ, 1 < q → q ≤ (q ^ (2 * (n - 1))) ^ n := fun q hq =>
    (Nat.le_self_pow f0.ne' q).trans (Nat.le_self_pow np.ne_zero _)
  have b₁ := lq _ q₁1
  have b₂ := lq _ q₂1
  set B₁ : Finset ℕ := (GaloisComparison.qq F P₁).primeFactors ∪ (GaloisComparison.qq F P₂).primeFactors with hB₁
  set T : Finset ℕ := insert p (insert e (Bad ∪ B₁)) with hT
  have pT : p ∈ T := Finset.mem_insert_self _ _
  have eT : e ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hTB : ∀ P, Off T P → Off Bad P := fun P o t ht =>
    o t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ ht)))
  obtain ⟨B₀, hB₀⟩ := exists_finset_places_over_primes (F := F) T
  have cF : ∀ {g : G} {P : Ideal Zb} [P.IsMaximal], g ∈ Gal (kp F) → GaloisComparison.qq F (g • P) = GaloisComparison.qq F P := fun hg =>
    residueCard_smul_eq (fun x hx => conj_mem_gal_of_mem_gal_maximalRealSubfield hg hx) fun x hx => conj_mem_gal_of_mem_gal_maximalRealSubfield (inv_mem hg) hx
  have hDm : ∀ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, P.IsMaximal := by
    rintro P ⟨g, -, rfl | rfl⟩
    · exact smul_max m₁ g
    · exact smul_max m₂ g
  have hDq : ∀ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, (GaloisComparison.qq F P = GaloisComparison.qq F P₁ ∧ ∀ t : ℕ, (t : Zb) ∈ P → (t : Zb) ∈ P₁) ∨
      (GaloisComparison.qq F P = GaloisComparison.qq F P₂ ∧ ∀ t : ℕ, (t : Zb) ∈ P → (t : Zb) ∈ P₂) := by
    rintro P ⟨g, hg, rfl | rfl⟩
    · exact Or.inl ⟨cF hg, fun t => nat_mem.1⟩
    · exact Or.inr ⟨cF hg, fun t => nat_mem.1⟩
  have t2 : ((2 : ℕ) : Zb) ∉ P₁ := by exact_mod_cast h.t₁
  have t2' : ((2 : ℕ) : Zb) ∉ P₂ := by exact_mod_cast h.t₂
  have hD2 : ∀ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, ((2 : ℕ) : Zb) ∉ P := fun P hP m => by
    rcases hDq P hP with ⟨-, a⟩ | ⟨-, a⟩
    · exact t2 (a _ m)
    · exact t2' (a _ m)
  have hDn : ∀ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, (n : Zb) ∉ P := fun P hP m => by
    rcases hDq P hP with ⟨-, a⟩ | ⟨-, a⟩
    · exact h.n₁ (a _ m)
    · exact h.n₂ (a _ m)
  have hDo : ∀ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, orderOf (GaloisComparison.qq F P : ZMod e) = n := fun P hP => by
    rcases hDq P hP with ⟨a, -⟩ | ⟨a, -⟩
    · rw [a]; exact o₁
    · rw [a]; exact o₂
  have hDe : ∀ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, (e : Zb) ∉ P := fun P hP m => by
    rcases hDq P hP with ⟨-, a⟩ | ⟨-, a⟩
    · exact (Nat.Prime.coprime_iff_not_dvd ep).1 c₁ (kf.prime_dvd_residueCard inferInstance m₁ ep (a _ m))
    · exact (Nat.Prime.coprime_iff_not_dvd ep).1 c₂ (kf.prime_dvd_residueCard inferInstance m₂ ep (a _ m))
  have hDp : ∀ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, (p : Zb) ∉ P := fun P hP m => by
    rcases hDq P hP with ⟨-, a⟩ | ⟨-, a⟩
    · have := Nat.le_of_dvd (by omega : 0 < GaloisComparison.qq F P₁) (kf.prime_dvd_residueCard inferInstance m₁ pp (a _ m))
      omega
    · have := Nat.le_of_dvd (by omega : 0 < GaloisComparison.qq F P₂) (kf.prime_dvd_residueCard inferInstance m₂ pp (a _ m))
      omega
  have hDB : ∀ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, ¬ Off B₁ P := fun P hP o => by
    have := hDm P hP
    obtain ⟨s, sp, sP⟩ := exists_prime_under P
    rcases hDq P hP with ⟨-, b⟩ | ⟨-, b⟩
    · exact o s (Finset.mem_union_left _ (Nat.mem_primeFactors.2 ⟨sp, kf.prime_dvd_residueCard inferInstance m₁ sp (b _ sP),
        by omega⟩)) sp sP
    · exact o s (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨sp, kf.prime_dvd_residueCard inferInstance m₂ sp (b _ sP),
        by omega⟩)) sp sP
  have hDT : ∀ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, ¬ Off T P := fun P hP o =>
    hDB P hP fun t ht => o t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht)))
  obtain ⟨rep, -⟩ := h.rep p ιp
  obtain ⟨Nb, fNb, nNb, hNb⟩ := nbad (T := T) (F := F) (p := p) (R := r p ιp) rep.1 fun P hP pP => h.fin p ιp P hP pP
  have hu := o₁
  have hpar := par_of ep e3 np n2 o₁
  refine ⟨p, ‹_›, ιp, InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, B₀, by omega, ⟨B₁, hDB⟩, fun Q hQ => ?_⟩
  obtain ⟨L, out⟩ := field_stage hFl hCyc Q hQ hB₀ ep e3 np n2 pp eT pT f0 hu hDm hDT (fun P hP g hg => smul_mem_Dset hP hg)
    hDe hDp hDo hpe fNb nNb
  have fLd : FiniteDimensional ℚ L := out.fd.1.fd
  have nL : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fLd }
  have hq4 : ∀ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, GaloisComparison.qq L P ≡ 1 [MOD 4 * n] := fun P hP => by
    have := hDm P hP
    rw [out.qD P hP]
    exact q_pow np n2 (coprime_residueCard Nat.prime_two (hD2 P hP)) (coprime_residueCard np (hDn P hP))
  have cf : ∀ a : ℕ, orderOf (a : ZMod e) = n → orderOf ((a ^ (2 * (n - 1)) : ℕ) : ZMod e) = n := fun a ha => by
    have : (orderOf (a : ZMod e)).Coprime (2 * (n - 1)) := by
      rw [ha]
      exact f_cop np n2
    rw [Nat.cast_pow, this.orderOf_pow, ha]
  have hDoL : ∀ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, orderOf (GaloisComparison.qq L P : ZMod e) = n := fun P hP => by
    rw [out.qD P hP]
    exact cf _ (hDo P hP)
  have hpD : ∃ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, n < orderOf (GaloisComparison.qq L P : ZMod p) := ⟨P₁, left_mem_Dset, by
    rw [out.qD P₁ left_mem_Dset]
    exact ord_big (Nat.one_lt_pow f0.ne' q₁1) np.ne_zero (by omega)⟩
  have hM : ∃ M : ℕ, ∀ P ∈ InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂, GaloisComparison.qq L P ≤ M :=
    ⟨(GaloisComparison.qq F P₁ + GaloisComparison.qq F P₂) ^ (2 * (n - 1)), fun P hP => by
      rw [out.qD P hP]
      refine Nat.pow_le_pow_left ?_ _
      rcases hDq P hP with ⟨a, -⟩ | ⟨a, -⟩ <;> omega⟩
  have htwo : Two (InitialDataFieldChoice.ConjugatePlacesOfPair F P₁ P₂) ∅ := ⟨P₁, left_mem_Dset, P₂, right_mem_Dset, h.far, by simp, by simp⟩
  obtain ⟨l, fl, ιl, hl, c, X, ψp, ψl, a1, a2, a3, a4⟩ := after_L (J := J) (Fm := Fm) (C := C) (ιp := ιp) h0 hOm hUp hCon hCT hPsi hRho hPolM hIM hLTW hIrr h ep hne hpar hp
    t₁ t₂ cr (by omega) (by omega) pn p1 (by omega)
    (fun l _ jl Jl Fl l1 hl' => hGRS e n _ p l _ jl _ Jl _ Fl hpar pn
      (hC₂ e _ e p l _ jl _ Jl _ Fl hpar ep dvd_rfl hu hJ ne p1 l1 (by omega) hl' pn))
    fX leE hpX out (fun P hP o pP => hNb P hP o pP) hTB hDm hDe hDp ⟨B₁, hDB⟩ hq4 hDoL hpD hM htwo
  refine ⟨L, nL, _, l, fl, ιl, hpar, hp, hl, c, X, ψp, ψl, out.twr, a1, a2, hu, ne, a3, a4, htwo, ?_, ?_⟩
  · exact ⟨hDm, fun P hP => sq_spl hFl Q hQ (hDm P hP) (hB₀ P _ (hDT P hP)), hDp, ⟨B₁, hDB⟩,
      fun P hP g hg => smul_mem_Dset hP (Gal_anti (mh1.maximalReal_mono Q.le) hg)⟩
  · intro P hP
    by_cases o : Off T P
    · have fr := h.frob p ιp P hP (hTB P o) (o p pT pp)
      exact Or.inr ⟨o p pT pp, fun g hg => fr.1 g ⟨hg.1, Gal_anti Q.le hg.2⟩⟩
    · exact Or.inl (sq_spl hFl Q hQ hP (hB₀ P hP o))

end InitialDataFieldChoice
end DworkFamily
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DworkFamily

theorem step0_of (h0 : Z.ExistsSplitPrime) (hN : Z.ExistsSplitPrimeIncongruent) (hOm : Z.ConjActsByNeg) (hCyc : Z.CyclotomicTower) (hUp : Z.TypePersistsUnramified) (hCon : Z.TypeConjugatePlace)
    (hCT : Z.KummerParameterTypeMatching) (hPsi : Z.PsiEx) (hRho : Z.LangSchurRationalReduction) (hPolM : Z.MatrixPolarisationOfTraces) (hBIG : BigMonodromyGoursatTwoPrimes) (hGRS : GoursatOfBigMonodromy) (hIM : ImageBigOrPrimeToP)
    (hLTW : LocalRepsDifferByTwist) (hFl : PolarisedDeformation.K.Fl) (hIrr : PolarisedDeformation.K.TypeIrreducibleModEll) (hV4 : TotallyRealFunctoriality.V4) : InitialDataExists :=
  InitialDataFieldChoice.step0_aux h0 hN hOm hCyc hUp hCon hCT hPsi hRho hPolM hBIG hGRS hIM hLTW hFl hIrr hV4

end DworkFamily

end
