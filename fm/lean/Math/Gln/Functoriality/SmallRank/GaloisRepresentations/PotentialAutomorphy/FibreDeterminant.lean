import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.DecompositionAndGeometricGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.FormalGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over cnt MemPowersMod ActsOnRootsOfUnityByPow GK kc tt rd gn)
open DworkFamily.M (HasFrobeniusFixedEntries IsAdaptedBasisAtZero om rs chr FQx IsDiagonalGL)
noncomputable section
namespace TotallyRealModularity.D.o
open DworkFamily.M.MonodromyTraceIdentity (exists_decomposition_elt_scaling)
open EllipticTateModule.SolubleExtensionBadPlaces
variable {N l q : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j}

theorem om_one_or_neg_one (hN : RankTwoDworkParameters N) {σ : G} (h : σ ∈ Gal (K0 N 2 (N - 1))) : ActsOnRootsOfUnityByPow N σ 1 ∨ ActsOnRootsOfUnityByPow N σ (-1) := by
  have N0 : 0 < N := by have := hN.2; omega
  have : NeZero N := ⟨N0.ne'⟩
  have : Fact (1 < N) := ⟨by have := hN.2; omega⟩
  obtain ⟨z, hz⟩ := DworkFamily.M.MonodromyDecompositionGroup.ex_prim N0
  have inv : ∀ w : Qb, w ^ N = 1 → w * w ^ (N - 1) = 1 := fun w hw => by rw [← pow_succ', Nat.sub_add_cancel N0, hw]
  have e := mem_Gal.1 h _ (IntermediateField.subset_adjoin ℚ _ ⟨z, hz.pow_eq_one, rfl⟩)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, map_add, map_pow] at e
  have i1 := inv z hz.pow_eq_one
  have i2 := inv (σ z) (by rw [← map_pow, hz.pow_eq_one, map_one])
  have : (σ z - z) * (σ z - z ^ (N - 1)) = 0 := by linear_combination σ z * e + i1 - i2
  rcases mul_eq_zero.1 this with a | a
  · refine Or.inl fun w hw => ?_
    obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hw
    rw [ZMod.val_one, pow_one, map_pow, sub_eq_zero.1 a]
  · refine Or.inr fun w hw => ?_
    rw [← t.cast_u N0, DworkFamily.M.MonodromyTraceIdentity.pow_val N0 hw]
    obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hw
    rw [map_pow, sub_eq_zero.1 a, ← pow_mul, ← pow_mul, mul_comm]

theorem inA_neg_one (hN : RankTwoDworkParameters N) : MemPowersMod N 2 (N - 1) (-1) :=
  ⟨1, one_lt_two, by rw [t.cast_u (by have := hN.2; omega), pow_one]⟩

theorem exists_inA_and_om (hN : RankTwoDworkParameters N) {σ : G} (h : σ ∈ Gal (K0 N 2 (N - 1))) : ∃ a, MemPowersMod N 2 (N - 1) a ∧ ActsOnRootsOfUnityByPow N σ a :=
  (om_one_or_neg_one hN h).elim (fun h => ⟨_, inA_one hN.1, h⟩) fun h => ⟨_, inA_neg_one hN, h⟩

theorem red_conj {r r' : Rep 2 (Ol l)} {X : GL (Fin 2) (Ol l)} {g : G} (h : r' g = X * r g * X⁻¹) :
    (red r' g).val.det = (red r g).val.det := by
  rw [red, h, map_mul, map_mul, map_inv, det_conj]; rfl

variable (F : RankTwoDworkFamily N l j J) (hN : RankTwoDworkParameters N) {K : Fld} {a : Qb}
include hN

theorem det_red {Y} (m : Mon F q Y) (fK : FiniteDimensional ℚ K) (hK : K0 N 2 (N - 1) ≤ K) (ha : a ∈ K) (h1 : a ^ N ≠ 1)
    {σ : G} (hσ : σ ∈ Gal K) : (red (F.R 1 a) σ).val.det * om l σ ^ (N - 2) = 1 := by
  obtain ⟨p⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 a
  obtain ⟨g, g1, g2, g3, -⟩ := exists_decomposition_elt_scaling p σ 1 one_ne_zero (by rw [one_mul, mem_Gal.1 hσ a ha])
  obtain ⟨b, b1, b2⟩ := exists_inA_and_om hN (Gal_anti hK hσ)
  have hg : ScalesParameterByRootOfUnity N 2 (N - 1) g := ⟨σ, b, 1, g1, b1, b2, one_pow _, g2⟩
  rw [← m.det g σ hg g1]
  congr 1
  rcases eq_or_ne a 0 with rfl | a0
  · obtain ⟨X, hX⟩ := F.spec0 p
    rw [hX g σ 1 hg g3 g2, det_conj, F.v0R σ (Gal_anti hK hσ)]; rfl
  · obtain ⟨X, hX⟩ := F.spec a p a0 h1
    obtain ⟨Z, hZ⟩ := F.scale₃ K 1 a a⁻¹ fK hK (one_mem _) ha (inv_mem ha) (inv_ne_zero a0)
    have := hZ σ hσ
    rw [one_mul, mul_inv_cancel₀ a0, inv_pow] at this
    rw [hX g σ hg g3, det_conj, red_conj this]

theorem det_cm {L : Fld} (cm : PolarisedDeformation.CM (PolarisedDeformation.kp L) L) (tK : TR K) (hL : K ≤ L) (hK : K0 N 2 (N - 1) ≤ K) (ha : a ∈ K)
    (h1 : a ^ N ≠ 1) {g : G} (hg : g ∈ Gal L) : (eps l (g * g) ^ (N - 2) * (gen (F.R 1 a) (g * g)).val.det) = 1 := by
  have kp := PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield tK hL
  have pol := F.pol L 1 a cm.fd (hK.trans hL) cm (one_mem _) (kp ha) one_ne_zero h1 fun s hs _ =>
    (om_one_or_neg_one hN (Gal_anti (hK.trans kp) hs)).elim (fun h => ⟨-1, inA_neg_one hN, by rwa [neg_neg]⟩) fun h => ⟨1, inA_one hN.1, h⟩
  obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom⟩
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have cc : PolarisedDeformation.GreenbergWilesCohomology.Conj c := ⟨φ, hc⟩
  have cK := PolarisedDeformation.hf.tr_conj tK cc
  have hom : IsHom (Gal K) (gen (F.R 1 a)) := (F.rep K 1 a tK.1 hK (one_mem _) ha one_ne_zero h1).1.gen
  set r := gen (F.R 1 a)
  have key : ∀ g ∈ Gal L, (r g).val.trace ≠ 0 → eps l g ^ (N - 2) * (r g).val.det = 1 := fun g hg ht => by
    have gK := Gal_anti hL hg
    have e := pol c (PolarisedDeformation.hf.tr_conj cm.tr cc) (cm.cx c cc) g hg
    rw [hom _ (mul_mem cK gK) _ (inv_mem cK), hom _ cK _ gK, SmoothingRotationAverages.hom_inv hom cK, tr_conj, SmoothingRotationAverages.hom_inv hom gK] at e
    apply mul_right_cancel₀ ht
    linear_combination (r g).val.det * e + tr_inv (r g)
  have gK := Gal_anti hL hg
  by_cases ht : (r g).val.trace = 0
  · refine key _ (mul_mem hg hg) fun z => GL2_det_entries_ne_zero (r g) ?_
    rw [hom _ gK _ gK] at z
    simp only [Units.val_mul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at z ht
    apply mul_left_cancel₀ (two_ne_zero (α := Ql l))
    linear_combination ((r g).val 0 0 + (r g).val 1 1) * ht - z
  · have := key g hg ht
    rw [hom _ gK _ gK, Units.val_mul, Matrix.det_mul, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, map_mul, Units.val_mul]
    rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter] at this
    push_cast
    rw [mul_pow, mul_mul_mul_comm, this, one_mul]

omit hN in
theorem ex_cm (tK : TR K) : ∃ L : Fld, PolarisedDeformation.CM (PolarisedDeformation.kp L) L ∧ K ≤ L ∧ ∀ g ∈ Gal K, g * g ∈ Gal L := by
  obtain ⟨d, δ, dp, -, d7, dδ, -, inE⟩ := SmoothingRotationAverages.exD ∅ 0
  obtain ⟨d₁, δ₁, d1p, dd, -, dδ₁, -, inE₁⟩ := SmoothingRotationAverages.exD ∅ d
  have x2 : (δ * δ₁) ^ 2 = ((d * d₁ : ℕ) : Qb) := by rw [mul_pow, dδ, dδ₁]; push_cast; ring
  have δ₁0 : δ₁ ≠ 0 := fun z => by
    rw [z] at dδ₁
    have : (d₁ : Qb) = 0 := by simpa using dδ₁.symm
    exact d1p.ne_zero (by exact_mod_cast this)
  have t₀ := (EllipticTateModule.InertPlaceTraceZero.quadratic_adjoin_sqrt_imaginary_or_real K (d * d₁) _ tK (Nat.mul_pos dp.pos d1p.pos)).2 x2
  have sq : ∀ (g : G) (y : Qb) (m : ℤ), y ^ 2 = m → (g * g) y = y := fun g y m h => by
    have e : (g y) ^ 2 = y ^ 2 := by rw [← map_pow, h]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e <;> simp [e]
  refine ⟨_, (bs t₀ ⟨d, δ, d7, dδ, rfl⟩ (fun P hP g hg => ?_) ⟨d * d₁, _, SmoothingRotationAverages.not_sq dp d1p dd.ne,
    le_sup_right (α := Fld) (IntermediateField.mem_adjoin_simple_self ℚ _), x2⟩).2.2.1.1,
    le_sup_left.trans le_sup_left, fun g hg => mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨mul_mem hg hg,
      mem_Gal_adjoin.2 (sq g _ (d * d₁) (by rw [x2]; simp))⟩, mem_Gal_adjoin.2 (sq g _ (-d) (by rw [dδ]; simp))⟩⟩
  by_cases hd : (d : Zb) ∈ P
  · have e1 : g δ₁ = δ₁ := mem_Gal_adjoin.1 (inE₁ P hP (fun c => SmoothingRotationAverages.two_primes hP dp d1p dd.ne hd c) hg.1)
    have e2 := mem_Gal_adjoin.1 (mem_Gal_sup.1 hg.2).2
    rw [map_mul, e1] at e2
    exact mem_Gal_adjoin.2 (mul_right_cancel₀ δ₁0 e2)
  · exact inE P hP hd hg.1

theorem det_R (l2 : l ≠ 2) {Y} (m : Mon F q Y) (tK : TR K) (hK : K0 N 2 (N - 1) ≤ K) (ha : a ∈ K) (h1 : a ^ N ≠ 1)
    {g : G} (hg : g ∈ Gal K) : eps l g ^ (N - 2) * (gen (F.R 1 a) g).val.det = 1 := by
  obtain ⟨L, cm, hL, sq⟩ := ex_cm tK
  have h4 := det_cm F hN cm tK hL hK ha h1 (sq g hg)
  have h0 := det_red F hN m tK.1 hK ha h1 hg
  have hom := (F.rep K 1 a tK.1 hK (one_mem _) ha one_ne_zero h1).1
  let δ : G → Ol l := fun g => (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g : Ol l) ^ (N - 2) * (F.R 1 a g).val.det
  have v : ∀ g, eps l g ^ (N - 2) * (gen (F.R 1 a) g).val.det = algebraMap (Ol l) (Ql l) (δ g) := fun g => by
    rw [map_mul, map_pow, RingHom.map_det, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter]; rfl
  have mul : ∀ g ∈ Gal K, δ (g * g) = δ g ^ 2 := fun g hg => by
    simp only [δ, hom g hg g hg, map_mul, Units.val_mul, Matrix.det_mul]; ring
  have res : residue (Ol l) (δ g) = 1 := by
    rw [← h0, map_mul, map_pow, RingHom.map_det, om, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, DworkFamily.M.MonodromyTraceIdentity.residueMap_coe, mul_comm]; rfl
  rw [v, mul _ (mul_mem hg hg), mul g hg, ← map_one (algebraMap (Ol l) (Ql l))] at h4
  have h5 : (δ g ^ 2) ^ 2 = 1 := Subtype.ext h4
  have n2 := t.two_ne l2
  have h6 : (δ g - 1) * ((δ g + 1) * (δ g ^ 2 + 1)) = 0 := by linear_combination h5
  rw [v, sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right fun z => ?_), map_one]
  have := congrArg (residue (Ol l)) z
  simp only [map_mul, map_add, map_pow, res, map_one, map_zero, one_pow, one_add_one_eq_two] at this
  exact mul_ne_zero n2 n2 this

end TotallyRealModularity.D.o
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over cnt MemPowersMod ActsOnRootsOfUnityByPow GK kc tt rd gn)
open DworkFamily.M (HasFrobeniusFixedEntries IsAdaptedBasisAtZero om rs chr FQx IsDiagonalGL)
noncomputable section
namespace TotallyRealModularity.D.o
variable {N l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j}

theorem eu_eq_epsO (g : G) : eu l g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g := Units.ext (Subtype.ext ((WeilDeligneTheory.A.coe_integralCyclotomicCharacter g).trans rfl).symm)

theorem isCh_eu_pow₂ (H : Subgroup G) (m : ℕ) : TensorProductLifting.IsCh H fun g => eu l g ^ m := by
  simpa only [eu_eq_epsO, zpow_natCast] using WeilDeligneTheory.A.isWeilCharacter_zpow (H := H) (WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter (l := l)) m

theorem unr_of (F : RankTwoDworkFamily N l j J) {K : Fld} {a : Qb} (fK : FiniteDimensional ℚ K) (hK : K0 N 2 (N - 1) ≤ K) (ha : a ∈ K)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hN : (N : Zb) ∉ P) {d n : Zb} (dK : (d : Qb) ∈ K)
    (e : a * d = n) (hd : d ∉ P) (hn : n ^ N - d ^ N ∉ P) : Unram K P (WeightZeroOneTwistedFibre F a) := fun g hg => by
  have d0 : (d : Qb) ≠ 0 := fun z => hd ((show d = 0 from Subtype.ext z) ▸ P.zero_mem)
  obtain ⟨X, hX⟩ := F.scale₃ K 1 a d fK hK (one_mem _) ha dK d0
  have u := F.unr K (1 * d ^ N) (a * d) P _ _ fK hK (mul_mem (one_mem _) (pow_mem dK N)) (mul_mem ha dK) hP hl hN
    ⟨d ^ N, n, by simp, e.symm, fun h => hd (hP.isPrime.mem_of_pow_mem N h), hn, rfl, rfl⟩ g hg
  have r1 : F.R 1 a g = 1 := by
    rw [hX g hg.2] at u
    simpa using u
  have e1 : eu l g = 1 := Units.ext (Subtype.ext (by rw [eu_eq_epsO, WeilDeligneTheory.A.coe_integralCyclotomicCharacter, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP hl hg.1]; rfl))
  refine Units.ext ?_
  rw [WeightZeroOneTwistedFibre, AutomorphicRepresentationsGL.tw_val, r1, e1]
  simp

theorem unr_ae (F : RankTwoDworkFamily N l j J) (N0 : 0 < N) {K : Fld} {a : Qb} (fK : FiniteDimensional ℚ K) (hK : K0 N 2 (N - 1) ≤ K)
    (ha : a ∈ K) (h1 : a ^ N ≠ 1) : AutomorphyLifting.UnrAe K (WeightZeroOneTwistedFibre F a) := by
  have al : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic a)
  obtain ⟨d, d0, hd⟩ := al.exists_integral_multiple
  let n : Zb := ⟨d • a, hd⟩
  have e : a * ((d : Zb) : Qb) = n := by simp [n, mul_comm]
  have d1 : ((d : Zb) : Qb) ≠ 0 := by simpa using d0
  have ne : n ^ N - (d : Zb) ^ N ≠ 0 := fun z => h1 (by
    have : (n : Qb) ^ N = ((d : Zb) : Qb) ^ N := congrArg Subtype.val (sub_eq_zero.1 z)
    rw [← e, mul_pow] at this
    exact (mul_left_eq_self₀.1 this).resolve_right (pow_ne_zero _ d1))
  obtain ⟨B, hB⟩ := DworkFamily.ClearedFamilyPolarisation.exists_finset_notMem_maximal_of_ne_zero (y := (d : Zb) * (n ^ N - (d : Zb) ^ N) * ((l : Zb) * (N : Zb)))
    (mul_ne_zero (mul_ne_zero (by exact_mod_cast d0) ne)
      (mul_ne_zero (by exact_mod_cast (Fact.out : l.Prime).ne_zero) (by exact_mod_cast N0.ne')))
  refine ⟨B, fun P hP o => ?_⟩
  have := hB P hP o
  simp only [hP.isPrime.mul_mem_iff_mem_or_mem, not_or] at this
  exact unr_of F fK hK ha hP this.2.1 this.2.2 (by simp) e this.1.1 this.1.2

theorem unr_at (F : RankTwoDworkFamily N l j J) (N0 : 0 < N) {K : Fld} {a : Qb} (fK : FiniteDimensional ℚ K) (hK : K0 N 2 (N - 1) ≤ K)
    (ha : a ∈ K) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hN : (N : Zb) ∉ P)
    (h : ∀ O, IsValuationRingOf O P → O.valuation a < 1) : Unram K P (WeightZeroOneTwistedFibre F a) := by
  have : NumberField K := ⟨⟩
  obtain ⟨O, hO⟩ := EllipticTateModule.GoodReductionValuationRing.exO hP
  have v := h O hO
  obtain ⟨n, ⟨d, hd⟩, e⟩ := (FormalGroupBadReduction.pv K P).exists_primeCompl_mul_eq_of_integer (⟨a, ha⟩ : K)
    ((FormalGroupBadReduction.comap_valuation_isEquiv_pv K hO).le_one_iff_le_one.1 v.le)
  have e' : a * (algebraMap (𝓞 K) Zb d : Zb) = (algebraMap (𝓞 K) Zb n : Zb) := congrArg Subtype.val e
  have hd' : algebraMap (𝓞 K) Zb d ∉ P := hd
  have hn : algebraMap (𝓞 K) Zb n ∈ P := (hO _).2.2 (by rw [← e', map_mul, EllipticTateModule.GoodReductionValuationRing.v1 hO hd', mul_one]; exact v)
  refine unr_of F fK hK ha hP hl hN (d := algebraMap (𝓞 K) Zb d) (d : K).2 e' hd' fun c => hd' (hP.isPrime.mem_of_pow_mem N ?_)
  simpa using P.sub_mem (P.pow_mem_of_mem hn N N0) c
end TotallyRealModularity.D.o

namespace TotallyRealModularity.D
theorem monOf : MonodromyReduction := o.mon

theorem dworkFibreDeterminant_holds : DworkFibreDeterminant := by
  intro N l q _ j J F Y K a hN l2 m tK hK ha h1 _
  have h7 := hN.2
  refine ⟨AutomorphicRepresentationsGL.rep_tw (F.rep K 1 a tK.1 hK (one_mem _) ha one_ne_zero h1) (o.isCh_eu_pow₂ _ _), o.unr_ae F (by omega) tK.1 hK ha h1,
    fun g hg => ?_, fun P hP hl hP' h => o.unr_at F (by omega) tK.1 hK ha hP hl hP' h⟩
  rw [← o.det_R F hN l2 m tK hK ha h1 hg, WeightZeroOneTwistedFibre, AutomorphicRepresentationsGL.gen_tw, Matrix.det_smul, o.eu_eq_epsO, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter,
    show N - 2 = (N - 3) / 2 * 2 + 1 by obtain ⟨r, hr⟩ := hN.1.odd; omega]
  push_cast
  simp only [Fintype.card_fin]
  ring
end TotallyRealModularity.D

end
end
