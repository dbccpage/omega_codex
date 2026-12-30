import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.BigImage
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CentreMap
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.CyclotomicResultantBound
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.MonodromyElements
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups
open DworkFamily.M

lemma constantInclusion_eq_algebraMap (x : Qb) : kc x = algebraMap Qb Kb x := by
  unfold kc
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma constantInclusion_mul (x y : Qb) : kc (x * y) = kc x * kc y := by simp [constantInclusion_eq_algebraMap]
lemma constantInclusion_one : kc 1 = 1 := by simp [constantInclusion_eq_algebraMap]
lemma constantInclusion_pow (x : Qb) (m : ℕ) : kc (x ^ m) = kc x ^ m := by simp [constantInclusion_eq_algebraMap]
lemma constantInclusion_inj {x y : Qb} (h : kc x = kc y) : x = y := by
  rw [constantInclusion_eq_algebraMap, constantInclusion_eq_algebraMap] at h
  exact (algebraMap Qb Kb).injective h

lemma mul_ap (g h : GK) (x : Kb) : (g * h) x = g (h x) := rfl
lemma ap_inv (g : GK) (x : Kb) : g (g⁻¹ x) = x := g.apply_symm_apply x
lemma inv_ap (g : GK) (x : Kb) : g⁻¹ (g x) = x := g.symm_apply_apply x

lemma algebraMap_polynomial_mem_subring₄ (S : Subring Kb) (hc : ∀ c, kc c ∈ S) (ht : tt ∈ S) (q : Qb[X]) :
    algebraMap Qb[X] Kb q ∈ S := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact S.mul_mem (hc a) (S.pow_mem ht m)

section zmod
variable {N n u : ℕ}

lemma pow_val {z : Qb} (hz : z ^ N = 1) (a b : ZMod N) (hN : 0 < N) :
    z ^ (a * b).val = (z ^ a.val) ^ b.val := by
  haveI : NeZero N := ⟨hN.ne'⟩
  rw [ZMod.val_mul, ← pow_eq_pow_mod _ hz, pow_mul]

lemma u_pow (P : IsDworkParameterAnyRank N n u) : (u : ZMod N) ^ n = 1 := by
  have := pow_orderOf_eq_one (u : ZMod N)
  rwa [P.ord] at this

lemma memPowersMod_one₆ (P : IsDworkParameterAnyRank N n u) : MemPowersMod N n u 1 := ⟨0, P.np.pos, by simp⟩

lemma memPowersMod_mul₇ (P : IsDworkParameterAnyRank N n u) {a b : ZMod N} (ha : MemPowersMod N n u a) (hb : MemPowersMod N n u b) :
    MemPowersMod N n u (a * b) := by
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hb
  refine ⟨(i + j) % n, Nat.mod_lt _ P.np.pos, ?_⟩
  rw [← pow_add, ← P.ord, pow_mod_orderOf]

lemma memPowersMod_exists_inv₃ (P : IsDworkParameterAnyRank N n u) {a : ZMod N} (ha : MemPowersMod N n u a) :
    ∃ b, MemPowersMod N n u b ∧ a * b = 1 := by
  obtain ⟨i, hi, rfl⟩ := ha
  refine ⟨(u : ZMod N) ^ (n - i), ⟨(n - i) % n, Nat.mod_lt _ P.np.pos, ?_⟩, ?_⟩
  · rw [← P.ord, pow_mod_orderOf]
  · rw [← pow_add, Nat.add_sub_cancel' hi.le, u_pow P]

lemma actsOnRootsOfUnityByPow_one₃ (P : IsDworkParameterAnyRank N n u) : ActsOnRootsOfUnityByPow N 1 1 := fun z _ => by
  haveI : Fact (1 < N) := ⟨by have := P.three; omega⟩
  rw [ZMod.val_one, pow_one]; rfl

lemma actsOnRootsOfUnityByPow_mul₄ (P : IsDworkParameterAnyRank N n u) {σ τ : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N σ a) (k : ActsOnRootsOfUnityByPow N τ b) :
    ActsOnRootsOfUnityByPow N (σ * τ) (a * b) := fun z hz => by
  have : 0 < N := by have := P.three; omega
  show σ (τ z) = _
  rw [k z hz, map_pow, h z hz, pow_val hz a b this]

lemma actsOnRootsOfUnityByPow_inv₄ (P : IsDworkParameterAnyRank N n u) {σ : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N σ a) (hb : a * b = 1) :
    ActsOnRootsOfUnityByPow N σ⁻¹ b := fun z hz => by
  have h0 : 0 < N := by have := P.three; omega
  have h1 : z ^ (1 : ZMod N).val = z := (actsOnRootsOfUnityByPow_one₃ P z hz).symm
  apply σ.injective
  have e : σ (σ⁻¹ z) = z := σ.apply_symm_apply z
  rw [e, map_pow, h z hz, ← pow_val hz a b h0, hb, h1]

variable (N n u) in
def G0 (P : IsDworkParameterAnyRank N n u) : Subgroup GK where
  carrier := {g | ScalesParameterByRootOfUnity N n u g}
  one_mem' := ⟨1, 1, 1, fun _ => rfl, memPowersMod_one₆ P, actsOnRootsOfUnityByPow_one₃ P, one_pow _, by rw [constantInclusion_one, one_mul]; rfl⟩
  mul_mem' := by
    rintro g h ⟨σ, a, z, hσ, ha, hO, hz, ht⟩ ⟨σ', a', z', hσ', ha', hO', hz', ht'⟩
    refine ⟨σ * σ', a * a', σ z' * z, fun x => ?_, memPowersMod_mul₇ P ha ha', actsOnRootsOfUnityByPow_mul₄ P hO hO', ?_, ?_⟩
    · rw [mul_ap, hσ', hσ]; rfl
    · rw [mul_pow, ← map_pow, hz', hz, map_one, one_mul]
    · rw [mul_ap, ht', map_mul, ht, hσ, constantInclusion_mul, mul_assoc]
  inv_mem' := by
    rintro g ⟨σ, a, z, hσ, ha, hO, hz, ht⟩
    obtain ⟨b, hb, hab⟩ := memPowersMod_exists_inv₃ P ha
    have hz0 : z ≠ 0 := by
      rintro rfl
      have : 0 < N := by have := P.three; omega
      simp [this.ne'] at hz
    have ho : Over g⁻¹ σ⁻¹ := fun x => by
      have e : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
      conv_lhs => rw [← e, ← hσ]
      exact inv_ap g _
    refine ⟨σ⁻¹, b, σ⁻¹ z⁻¹, ho, hb, actsOnRootsOfUnityByPow_inv₄ P hO hab, ?_, ?_⟩
    · rw [← map_pow, inv_pow, hz, inv_one, map_one]
    · have e : σ (σ⁻¹ z⁻¹) = z⁻¹ := σ.apply_symm_apply _
      apply g.injective
      rw [ap_inv, map_mul, hσ, e, ht, ← mul_assoc, ← constantInclusion_mul, inv_mul_cancel₀ hz0, constantInclusion_one, one_mul]

lemma geo_g0 (P : IsDworkParameterAnyRank N n u) {g : GK} (h : Geo g) : g ∈ G0 N n u P :=
  ⟨1, 1, 1, h.1, memPowersMod_one₆ P, actsOnRootsOfUnityByPow_one₃ P, one_pow _, by rw [constantInclusion_one, one_mul]; exact h.2⟩

variable (N n u) in
def DworkGeometricSubgroupAllRanks (P : IsDworkParameterAnyRank N n u) : Subgroup (G0 N n u P) where
  carrier := {g | Geo g.1}
  one_mem' := ⟨fun _ => rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun x => ?_, ?_⟩
    · show g.1 (h.1 _) = _
      rw [h3, h1]; rfl
    · show g.1 (h.1 _) = _
      rw [h4, h2]
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    refine ⟨fun x => ?_, ?_⟩
    · show g.1⁻¹ _ = _
      have : g.1 (kc x) = kc x := h1 x
      conv_lhs => rw [← this]
      exact inv_ap _ _
    · show g.1⁻¹ _ = _
      conv_lhs => rw [← h2]
      exact inv_ap _ _

instance ge_normal (P : IsDworkParameterAnyRank N n u) : (DworkGeometricSubgroupAllRanks N n u P).Normal := ⟨by
  rintro h ⟨h1, h2⟩ g
  obtain ⟨σ, a, z, hσ, -, -, -, ht⟩ := g.2
  obtain ⟨σ', a', z', hσ', -, -, -, ht'⟩ := (g⁻¹).2
  have hv : ∀ x, g.1 (g⁻¹.1 x) = x := fun x => ap_inv g.1 x
  have ho : ∀ x, (h.1 (kc x)) = kc x := h1
  refine ⟨fun x => ?_, ?_⟩
  · show g.1 (h.1 (g⁻¹.1 _)) = _
    rw [hσ', ho, ← hσ', hv]; rfl
  · show g.1 (h.1 (g⁻¹.1 _)) = _
    rw [ht', map_mul, ho, h2, ← ht', hv]⟩

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

def rr (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) :
    G0 N n u P →* GL (Fin n) (kl p) :=
  MonoidHom.mk' (fun g => X⁻¹ * F.rhob g.1 * X) fun a b => by
    rw [show ((a * b : G0 N n u P) : GK) = a.1 * b.1 from rfl, F.mul _ _ a.2 b.2]
    group

lemma conjResidualRep_apply₂ (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) (g : G0 N n u P) :
    rr P F X g = X⁻¹ * F.rhob g.1 * X := rfl

variable (N n u) in
def PlaceDecompositionGroup₄ (P : IsDworkParameterAnyRank N n u) {a : Qb} (p0 : MoretBaillyTheory.PlaceOverPoint₂ a) : Subgroup (G0 N n u P) where
  carrier := {g | ∀ z, g.1 z ∈ p0.O ↔ z ∈ p0.O}
  one_mem' _ := Iff.rfl
  mul_mem' {g h} hg hh z := by
    show g.1 (h.1 z) ∈ _ ↔ _
    rw [hg, hh]
  inv_mem' {g} hg z := by
    have := hg (g⁻¹.1 z)
    rw [show g.1 (g⁻¹.1 z) = z from ap_inv g.1 z] at this
    exact this.symm

end zmod
end DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups
open DworkFamily.M

variable {N n u : ℕ}

def PowerParameterSubfieldAllRanks (N : ℕ) : Subfield Kb := Subfield.closure {tt ^ N}

lemma groupZero_fixes_param_pow (P : IsDworkParameterAnyRank N n u) {g : GK} (hg : g ∈ G0 N n u P) : g (tt ^ N) = tt ^ N := by
  obtain ⟨σ, a, z, hσ, -, -, hz, ht⟩ := hg
  rw [map_pow, ht, mul_pow, ← constantInclusion_pow, hz, constantInclusion_one, one_mul]

lemma groupZero_apply_eq_self_of_mem (P : IsDworkParameterAnyRank N n u) {g : GK} (hg : g ∈ G0 N n u P) {w : Kb} (hw : w ∈ PowerParameterSubfieldAllRanks N) : g w = w := by
  have : PowerParameterSubfieldAllRanks N ≤ RingHom.eqLocusField (g : Kb →+* Kb) (RingHom.id Kb) :=
    Subfield.closure_le.2 (by rintro _ rfl; exact groupZero_fixes_param_pow P hg)
  exact this hw

lemma alg (hN : 0 < N) : Algebra.IsAlgebraic (PowerParameterSubfieldAllRanks N) Kb := by
  set L := PowerParameterSubfieldAllRanks N with hL
  let A := algebraicClosure L Kb
  have hwL : tt ^ N ∈ L := Subfield.subset_closure rfl
  have ht : tt ∈ A := by
    rw [mem_algebraicClosure_iff']
    apply IsIntegral.of_pow hN
    have : tt ^ N = algebraMap L Kb ⟨tt ^ N, hwL⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have hc : ∀ c, kc c ∈ A := fun c => by
    rw [mem_algebraicClosure_iff', constantInclusion_eq_algebraMap]
    have h1 : IsIntegral ℚ c := Algebra.IsIntegral.isIntegral c
    have h2 : IsIntegral ℚ (algebraMap Qb Kb c) := h1.map (IsScalarTower.toAlgHom ℚ Qb Kb)
    exact h2.tower_top
  have hF : ∀ y : FractionRing Qb[X], algebraMap (FractionRing Qb[X]) Kb y ∈ A := fun y => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Qb[X]) y
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (algebraMap_polynomial_mem_subring₄ A.toSubring hc ht a) (algebraMap_polynomial_mem_subring₄ A.toSubring hc ht b)
  let f : FractionRing Qb[X] →+* A := (algebraMap (FractionRing Qb[X]) Kb).codRestrict A.toSubring hF
  have hA : Algebra.IsAlgebraic A Kb := ⟨fun x => by
    obtain ⟨p, hp, h0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := FractionRing Qb[X]) x
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).2 hp, ?_⟩
    rw [aeval_def, eval₂_map]
    exact h0⟩
  exact Algebra.IsAlgebraic.trans L A Kb

lemma orbit (P : IsDworkParameterAnyRank N n u) (y : Kb) : ∃ O : Set Kb, O.Finite ∧ ∀ g ∈ G0 N n u P, g y ∈ O := by
  have hN : 0 < N := by have := P.three; omega
  have := alg (N := N) hN
  set q := minpoly (PowerParameterSubfieldAllRanks N) y with hq
  have q0 : q ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral y)
  refine ⟨q.rootSet Kb, q.rootSet_finite Kb, fun g hg => ?_⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨q0, ?_⟩
  have e : (g : Kb →+* Kb).comp (algebraMap (PowerParameterSubfieldAllRanks N) Kb) = algebraMap (PowerParameterSubfieldAllRanks N) Kb := by
    ext w
    exact groupZero_apply_eq_self_of_mem P hg w.2
  have h1 := Polynomial.hom_eval₂ q (algebraMap (PowerParameterSubfieldAllRanks N) Kb) (g : Kb →+* Kb) y
  rw [e] at h1
  rw [aeval_def]
  have h2 : eval₂ (algebraMap (PowerParameterSubfieldAllRanks N) Kb) y q = 0 := minpoly.aeval _ _
  rw [h2, map_zero] at h1
  exact h1.symm

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma fin_range (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) :
    Finite (rr P F X).range := by
  obtain ⟨S, hS⟩ := F.cont
  choose O hOf hO using fun y => orbit P y
  let A : Set (S → Kb) := Set.pi Set.univ fun y => O y.1
  have hA : A.Finite := Set.Finite.pi fun y => hOf y.1
  have := hA.to_subtype
  let ψ : (rr P F X).range → A := fun r => ⟨fun y => (r.2.choose).1 y.1, fun y _ => hO _ _ (r.2.choose).2⟩
  refine Finite.of_injective ψ fun r r' e => ?_
  have h1 := r.2.choose_spec
  have h2 := r'.2.choose_spec
  apply Subtype.ext
  rw [← h1, ← h2, conjResidualRep_apply₂, conjResidualRep_apply₂, hS _ _ r.2.choose.2 r'.2.choose.2 fun y hy =>
    congrFun (congrArg Subtype.val e) ⟨y, hy⟩]

def semilinearScalingHomAllRanks (σ : Qb ≃+* Qb) (z : Qb) : Qb[X] →+* Qb[X] :=
  eval₂RingHom (C.comp (σ : Qb →+* Qb)) (C z * X)

lemma semilinearScaling_C (σ : Qb ≃+* Qb) (z c : Qb) : semilinearScalingHomAllRanks σ z (C c) = C (σ c) := by simp [semilinearScalingHomAllRanks]
lemma semilinearScaling_X (σ : Qb ≃+* Qb) (z : Qb) : semilinearScalingHomAllRanks σ z X = C z * X := by simp [semilinearScalingHomAllRanks]

def th (σ : Qb ≃+* Qb) {z : Qb} (hz : z ≠ 0) : Qb[X] ≃+* Qb[X] :=
  RingEquiv.ofRingHom (semilinearScalingHomAllRanks σ z) (semilinearScalingHomAllRanks σ.symm (σ.symm z⁻¹))
    (by
      apply Polynomial.ringHom_ext
      · intro c; simp [semilinearScaling_C]
      · simp only [RingHom.comp_apply, semilinearScaling_X, map_mul, semilinearScaling_C, RingHom.id_apply,
          RingEquiv.apply_symm_apply, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hz, C_1, one_mul])
    (by
      apply Polynomial.ringHom_ext
      · intro c; simp [semilinearScaling_C]
      · simp only [RingHom.comp_apply, semilinearScaling_X, map_mul, semilinearScaling_C, RingHom.id_apply,
          RingEquiv.symm_apply_apply, ← mul_assoc, ← C_mul, ← map_mul σ.symm, mul_inv_cancel₀ hz,
          map_one, C_1, one_mul])

lemma ex_dec (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (σ : G) {z : Qb} (hz : z ≠ 0) :
    ∃ s : GK, Over s σ ∧ s tt = kc z * tt ∧ ∀ w, s w ∈ p0.O ↔ w ∈ p0.O := by
  let σ' : Qb ≃+* Qb := σ.toRingEquiv
  have hθ : ∀ q : Qb[X], (th σ' hz q).eval 0 = σ' (q.eval 0) := fun q => by
    have : (evalRingHom (0 : Qb)).comp (semilinearScalingHomAllRanks σ' z) = (σ' : Qb →+* Qb).comp (evalRingHom 0) := by
      apply Polynomial.ringHom_ext
      · intro c; simp [semilinearScaling_C]
      · simp [semilinearScaling_X]
    exact congrFun (congrArg DFunLike.coe this) q
  obtain ⟨s, h1, h2, -⟩ := MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds Qb 0 p0 σ' (th σ' hz) hθ
  refine ⟨s, fun x => ?_, ?_, h2⟩
  · have := h1 (C x)
    have e : th σ' hz (C x) = C (σ x) := semilinearScaling_C σ' z x
    rw [e] at this
    exact this
  · have := h1 X
    have e : th σ' hz X = C z * X := semilinearScaling_X σ' z
    rw [e, map_mul] at this
    exact this

lemma exists_decomposition_element_groupZero (P : IsDworkParameterAnyRank N n u) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (σ : G) {a : ZMod N} {z : Qb}
    (ha : MemPowersMod N n u a) (hO : ActsOnRootsOfUnityByPow N σ a) (hz : z ^ N = 1) :
    ∃ s : G0 N n u P, s ∈ PlaceDecompositionGroup₄ N n u P p0 ∧ Over s.1 σ ∧ s.1 tt = kc z * tt := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    have : 0 < N := by have := P.three; omega
    simp [this.ne'] at hz
  obtain ⟨s, h1, h2, h3⟩ := ex_dec p0 σ hz0
  exact ⟨⟨s, σ, a, z, h1, ha, hO, hz, h2⟩, h3, h1, h2⟩

lemma g0_split (P : IsDworkParameterAnyRank N n u) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (g : G0 N n u P) :
    ∃ s ∈ PlaceDecompositionGroup₄ N n u P p0, ∃ h ∈ DworkGeometricSubgroupAllRanks N n u P, g = s * h := by
  obtain ⟨σ, a, z, hσ, ha, hO, hz, ht⟩ := g.2
  obtain ⟨s, hs, h1, h2⟩ := exists_decomposition_element_groupZero P p0 σ ha hO hz
  refine ⟨s, hs, s⁻¹ * g, ⟨fun x => ?_, ?_⟩, by group⟩
  · show s.1⁻¹ (g.1 _) = _
    rw [hσ, ← h1]
    exact inv_ap _ _
  · show s.1⁻¹ (g.1 _) = _
    rw [ht, ← h2]
    exact inv_ap _ _

end DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups
end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups
open DworkFamily.M

variable {N n u : ℕ}

lemma pow_cong {z : Qb} (hz : z ^ N = 1) {a b : ℕ} (h : a ≡ b [MOD N]) : z ^ a = z ^ b := by
  rw [pow_eq_pow_mod a hz, pow_eq_pow_mod b hz, show a % N = b % N from h]

lemma sum_shift (f : ℕ → Qb) (n : ℕ) (hf : ∀ m, f (m + n) = f m) (i : ℕ) :
    ∑ j ∈ Finset.range n, f (i + j) = ∑ j ∈ Finset.range n, f j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun j => f (i + j)) n
    have h2 := Finset.sum_range_succ' (fun j => f (i + j)) n
    simp only [add_zero] at h2
    have h3 : f (i + n) = f i := hf i
    rw [h3, h2] at h1
    have h4 := add_right_cancel h1
    rw [← h4]
    exact Finset.sum_congr rfl fun j _ => by congr 1; omega

lemma mem_gal_of_actsOnRootsOfUnityByPow₃ (P : IsDworkParameterAnyRank N n u) {σ : G} {a : ZMod N} (ha : MemPowersMod N n u a) (hO : ActsOnRootsOfUnityByPow N σ a) :
    σ ∈ Gal (K0 N n u) := by
  have h0 : 0 < N := by have := P.three; omega
  have key : ∀ z : Qb, z ^ N = 1 → σ (∑ j ∈ Finset.range n, z ^ (u ^ j)) =
      ∑ j ∈ Finset.range n, z ^ (u ^ j) := fun z hz => by
    obtain ⟨i, -, rfl⟩ := ha
    have hper : ∀ m, z ^ (u ^ (m + n)) = z ^ (u ^ m) := fun m => pow_cong hz
      ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; rw [pow_add, u_pow P, mul_one]))
    rw [map_sum, ← sum_shift (fun m => z ^ (u ^ m)) n hper i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, hO z hz, ← pow_mul, pow_add]
    refine pow_cong hz (Nat.ModEq.mul_right _ ?_)
    have : ((u : ZMod N) ^ i) = ((u ^ i : ℕ) : ZMod N) := by push_cast; rfl
    rw [this, ZMod.val_natCast]
    exact Nat.mod_modEq _ _
  have hl : K0 N n u ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    apply IntermediateField.adjoin_le_iff.2
    rintro _ ⟨z, hz, rfl⟩
    have : Subgroup.zpowers σ ≤ MulAction.stabilizer G (∑ j ∈ Finset.range n, z ^ (u ^ j)) :=
      Subgroup.zpowers_le.2 (key z hz)
    exact fun f => this f.2
  show σ ∈ (K0 N n u).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 (hl hx) σ (Subgroup.mem_zpowers σ)

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma v0_a (F : Fam N n u p j J) {σ : G} (hσ : σ ∈ Gal (K0 N n u)) {z : Qb} (hz : z ^ N = 1) :
    F.V0 σ 1 * F.V0 1 z = F.V0 σ (σ z) := by
  have := F.v0mul σ 1 1 z hσ (one_mem _) (one_pow N) hz
  simpa using this.symm

lemma v0_b (F : Fam N n u p j J) {σ : G} (hσ : σ ∈ Gal (K0 N n u)) {z : Qb} (hz : z ^ N = 1) :
    F.V0 1 z * F.V0 σ 1 = F.V0 σ z := by
  have := F.v0mul 1 σ z 1 (one_mem _) hσ hz (one_pow N)
  simpa using this.symm

lemma diag_of_comm {R : Type} [CommRing R] [IsDomain R] (M : Matrix (Fin n) (Fin n) R) (d : Fin n → R)
    (hd : Function.Injective d) (h : M * Matrix.diagonal d = Matrix.diagonal d * M) (i i' : Fin n)
    (hne : i ≠ i') : M i i' = 0 := by
  have := congrFun (congrFun h i) i'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
  have h2 : M i i' * (d i' - d i) = 0 := by rw [mul_sub, this]; ring
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · exact absurd (hd (sub_eq_zero.1 h3)) hne.symm

lemma ex_prim (hN : 0 < N) : ∃ ζ : Qb, IsPrimitiveRoot ζ N := by
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : NeZero (N : Qb) := ⟨by exact_mod_cast hN.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb N

lemma d_inj (P : IsDworkParameterAnyRank N n u) {e : ZMod N} (he : IsUnit e) {ζ : Qb} (hζ : IsPrimitiveRoot ζ N) :
    Function.Injective fun i : Fin n => j ζ ^ (e * (u : ZMod N) ^ i.val).val := by
  have h0 : 0 < N := by have := P.three; omega
  haveI : NeZero N := ⟨h0.ne'⟩
  intro i i' h
  simp only at h
  rw [← map_pow, ← map_pow] at h
  have h1 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (j.injective h)
  have h2 := he.mul_left_cancel (ZMod.val_injective _ h1)
  exact Fin.ext (pow_injOn_Iio_orderOf (by simpa [P.ord] using i.2) (by simpa [P.ord] using i'.2) h2)

lemma extendScalarsGL_val (A : GL (Fin n) (Ol p)) (i i' : Fin n) :
    (gn A).val i i' = algebraMap (Ol p) (Ql p) (A.val i i') := rfl

lemma v0_diag (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) {σ : G} (hσ : σ ∈ Gal (K0 N n u))
    (hf : ∀ z : Qb, z ^ N = 1 → σ z = z) {z : Qb} (hz : z ^ N = 1) {i i' : Fin n} (hne : i ≠ i') :
    (gn (F.V0 σ z)).val i i' = 0 := by
  have h0 : 0 < N := by have := P.three; omega
  obtain ⟨e, he, hv⟩ := F.v0z
  obtain ⟨ζ, hζ⟩ := ex_prim h0
  have h1 : (gn (F.V0 σ 1)).val * (gn (F.V0 1 ζ)).val = (gn (F.V0 1 ζ)).val * (gn (F.V0 σ 1)).val := by
    have e1 := v0_a F hσ hζ.pow_eq_one
    rw [hf _ hζ.pow_eq_one, ← v0_b F hσ hζ.pow_eq_one] at e1
    have := congrArg (fun A => (gn A).val) e1
    simpa only [map_mul, Units.val_mul] using this
  rw [hv ζ hζ.pow_eq_one] at h1
  have h2 := diag_of_comm _ _ (d_inj P he hζ) h1
  have h3 : (gn (F.V0 σ 1)).val = Matrix.diagonal fun i => (gn (F.V0 σ 1)).val i i := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [h2 a b hab, Matrix.diagonal_apply_ne _ hab]
  have h4 : (gn (F.V0 σ z)).val = (gn (F.V0 1 z)).val * (gn (F.V0 σ 1)).val := by
    rw [← v0_b F hσ hz]; simp only [map_mul, Units.val_mul]
  rw [h4, hv z hz, h3, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hne]

lemma v0_comm (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) {σ σ' : G} (hσ : σ ∈ Gal (K0 N n u))
    (hσ' : σ' ∈ Gal (K0 N n u)) (hf : ∀ z : Qb, z ^ N = 1 → σ z = z)
    (hf' : ∀ z : Qb, z ^ N = 1 → σ' z = z) {z z' : Qb} (hz : z ^ N = 1) (hz' : z' ^ N = 1) :
    F.V0 σ z * F.V0 σ' z' = F.V0 σ' z' * F.V0 σ z := by
  have diag : ∀ (A : GL (Fin n) (Ol p)), (∀ i i', i ≠ i' → (gn A).val i i' = 0) →
      (gn A).val = Matrix.diagonal fun i => (gn A).val i i := fun A h => by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [h a b hab, Matrix.diagonal_apply_ne _ hab]
  have h1 := diag _ fun i i' h => v0_diag P F hσ hf hz h
  have h2 := diag _ fun i i' h => v0_diag P F hσ' hf' hz' h
  have h3 : (gn (F.V0 σ z * F.V0 σ' z')).val = (gn (F.V0 σ' z' * F.V0 σ z)).val := by
    simp only [map_mul, Units.val_mul]
    rw [h1, h2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  apply Units.ext
  ext a b
  have := congrFun (congrFun h3 a) b
  rw [extendScalarsGL_val, extendScalarsGL_val] at this
  exact this

lemma reductionGL_comm₂ {A B : GL (Fin n) (Ol p)} (h : A * B = B * A) : rd A * rd B = rd B * rd A := by
  rw [← map_mul, ← map_mul, h]

lemma conjResidualRep_decomposition_eq_reduction₂ (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)}
    (h0 : IsAdaptedBasisAtZero F p0 X0) {s : G0 N n u P} (hs : s ∈ PlaceDecompositionGroup₄ N n u P p0) {σ : G} {z : Qb} (h1 : Over s.1 σ)
    (h2 : s.1 tt = kc z * tt) : rr P F X0 s = rd (F.V0 σ z) := by
  rw [conjResidualRep_apply₂, h0 s.1 σ z s.2 ⟨hs, fun c _ => h1 c⟩ h2]
  group

lemma solv {D H : Type} [Group D] [Group H] (f : D →* H) (hf : Function.Surjective f)
    (N1 : Subgroup D) (hc : ∀ x y : D, ⁅x, y⁆ ∈ N1)
    (hab : ∀ x ∈ N1, ∀ y ∈ N1, f x * f y = f y * f x) : Group.IsSolvable H := by
  have h1 : derivedSeries H 1 ≤ N1.map f := by
    rw [derivedSeries_one, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hf b
    exact ⟨⁅x, y⁆, hc x y, map_commutatorElement f x y⟩
  refine (isSolvable_def H).2 ⟨2, ?_⟩
  rw [eq_bot_iff, derivedSeries_succ]
  refine (Subgroup.commutator_mono h1 h1).trans ?_
  rw [Subgroup.commutator_le]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact hab x hx y hy

variable (N n u) in
def N1 (P : IsDworkParameterAnyRank N n u) {a : Qb} (p0 : MoretBaillyTheory.PlaceOverPoint₂ a) : Subgroup (PlaceDecompositionGroup₄ N n u P p0) where
  carrier := {g | ∀ z : Qb, z ^ N = 1 → g.1.1 (kc z) = kc z}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh z hz := by
    show g.1.1 (h.1.1 _) = _
    rw [hh z hz, hg z hz]
  inv_mem' {g} hg z hz := by
    show g.1.1⁻¹ _ = _
    conv_lhs => rw [← hg z hz]
    exact inv_ap _ _

lemma act (P : IsDworkParameterAnyRank N n u) {g : GK} (hg : g ∈ G0 N n u P) :
    ∃ a : ZMod N, ∀ w : Qb, w ^ N = 1 → g (kc w) = kc (w ^ a.val) := by
  obtain ⟨σ, a, z, hσ, -, hO, -, -⟩ := hg
  exact ⟨a, fun w hw => by rw [hσ, hO w hw]⟩

lemma comm_mu (P : IsDworkParameterAnyRank N n u) {x y : GK} (hx : x ∈ G0 N n u P) (hy : y ∈ G0 N n u P) {w : Qb}
    (hw : w ^ N = 1) : x (y (kc w)) = y (x (kc w)) := by
  have h0 : 0 < N := by have := P.three; omega
  obtain ⟨a, ha⟩ := act P hx
  obtain ⟨b, hb⟩ := act P hy
  have pw : ∀ c : ℕ, (w ^ c) ^ N = 1 := fun c => by rw [← pow_mul, mul_comm, pow_mul, hw, one_pow]
  rw [hb w hw, ha _ (pw _), ha w hw, hb _ (pw _), ← pow_val hw b a h0, ← pow_val hw a b h0, mul_comm]

lemma mu_stable (P : IsDworkParameterAnyRank N n u) {x : GK} (hx : x ∈ G0 N n u P) {w : Qb} (hw : w ^ N = 1) :
    ∃ w' : Qb, w' ^ N = 1 ∧ x (kc w) = kc w' := by
  obtain ⟨a, ha⟩ := act P hx
  exact ⟨w ^ a.val, by rw [← pow_mul, mul_comm, pow_mul, hw, one_pow], ha w hw⟩

lemma comm_mem (P : IsDworkParameterAnyRank N n u) {a : Qb} (p0 : MoretBaillyTheory.PlaceOverPoint₂ a) (x y : PlaceDecompositionGroup₄ N n u P p0) :
    ⁅x, y⁆ ∈ N1 N n u P p0 := by
  intro w hw
  have hx := x.1.2
  have hy := y.1.2
  obtain ⟨v, hv, e1⟩ := mu_stable P ((G0 N n u P).inv_mem hy) hw
  obtain ⟨v', hv', e2⟩ := mu_stable P ((G0 N n u P).inv_mem hx) hv
  have e3 : y.1.1 (x.1.1 (kc v')) = kc w := by
    rw [← e2, ap_inv, ← e1, ap_inv]
  rw [commutatorElement_def]
  show x.1.1 (y.1.1 (x.1.1⁻¹ (y.1.1⁻¹ (kc w)))) = _
  rw [e1, e2, comm_mu P hx hy hv', e3]

lemma t_solv (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)}
    (h0 : IsAdaptedBasisAtZero F p0 X0) : Group.IsSolvable ((PlaceDecompositionGroup₄ N n u P p0).map (rr P F X0)) := by
  refine solv ((rr P F X0).subgroupMap _) ((rr P F X0).subgroupMap_surjective _) (N1 N n u P p0)
    (comm_mem P p0) fun x hx y hy => Subtype.ext ?_
  have key : ∀ x ∈ N1 N n u P p0, ∃ (σ : G) (z : Qb), σ ∈ Gal (K0 N n u) ∧
      (∀ w : Qb, w ^ N = 1 → σ w = w) ∧ z ^ N = 1 ∧ rr P F X0 x.1 = rd (F.V0 σ z) := by
    intro x hx
    obtain ⟨σ, a, z, hσ, ha, hO, hz, ht⟩ := x.1.2
    exact ⟨σ, z, mem_gal_of_actsOnRootsOfUnityByPow₃ P ha hO, fun w hw => constantInclusion_inj (by rw [← hσ, hx w hw]), hz,
      conjResidualRep_decomposition_eq_reduction₂ P F h0 x.2 hσ ht⟩
  obtain ⟨σ, z, h1, h2, h3, h4⟩ := key x hx
  obtain ⟨σ', z', h1', h2', h3', h4'⟩ := key y hy
  show rr P F X0 x.1 * rr P F X0 y.1 = rr P F X0 y.1 * rr P F X0 x.1
  rw [h4, h4']
  exact reductionGL_comm₂ (v0_comm P F h1 h1' h2 h2' h3 h3')

end DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups
open DworkFamily.M

variable {N n u : ℕ}

lemma pow_eq_pow_of_modEq_of_pow_eq_one₃ {M : Type} [Monoid M] {z : M} {N : ℕ} (hz : z ^ N = 1) {a b : ℕ} (h : a ≡ b [MOD N]) :
    z ^ a = z ^ b := by
  rw [pow_eq_pow_mod a hz, pow_eq_pow_mod b hz, show a % N = b % N from h]

lemma u_cop (P : IsDworkParameterAnyRank N n u) : u.Coprime N := by
  have h0 : 0 < orderOf (u : ZMod N) := by rw [P.ord]; exact P.np.pos
  exact (ZMod.isUnit_iff_coprime u N).1 (orderOf_pos_iff.1 h0).isUnit

lemma exists_actsOnRootsOfUnityByPow₃ (P : IsDworkParameterAnyRank N n u) : ∃ σ : G, ActsOnRootsOfUnityByPow N σ (u : ZMod N) := by
  have h0 : 0 < N := by have := P.three; omega
  haveI : NeZero N := ⟨h0.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim h0
  have hu := hζ.pow_of_coprime u (u_cop P)
  have hc : IsConjRoot ℚ (ζ ^ u) ζ := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hu h0,
      ← Polynomial.cyclotomic_eq_minpoly_rat hζ h0]
  obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
  refine ⟨σ, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, hσ, ZMod.val_natCast, ← pow_mul, mul_comm, pow_mul, ← pow_eq_pow_mod u hz]

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma fo (c : (kl p)ˣ) : IsOfFinOrder c := by
  obtain ⟨m, h1, h2⟩ := GaloisComparison.fin_order_kl c
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero ?_, h2⟩
  rintro rfl
  have : p = 1 := by simpa using h1.symm
  exact (Fact.out : p.Prime).one_lt.ne' this

lemma mem_integers_of_pow_eq_one₃ {x : Ql p} {e : ℕ} (he : e ≠ 0) (h : x ^ e = 1) : x ∈ Ol p := by
  rw [Valuation.mem_valuationSubring_iff]
  by_contra hc
  have h1 := one_lt_pow₀ (not_le.1 hc) he
  rw [← map_pow, h, map_one] at h1
  exact lt_irrefl _ h1

lemma ex_x (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)}
    (h0 : IsAdaptedBasisAtZero F p0 X0) {e : ℕ} (he : e.Prime) (hd : e ∣ N) (hp : ¬ p ∣ e) :
    ∃ (s : G0 N n u P) (z : Qb) (ζ : kl p), s ∈ PlaceDecompositionGroup₄ N n u P p0 ∧ z ^ N = 1 ∧
      rr P F X0 s = rd (F.V0 1 z) ∧ IsPrimitiveRoot ζ e ∧
      (rr P F X0 s).val = Matrix.diagonal fun i : Fin n => ζ ^ u ^ i.val := by
  have hN : 0 < N := by have := P.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : Fact e.Prime := ⟨he⟩
  obtain ⟨z, hz⟩ := ex_prim he.pos
  have hzN : z ^ N = 1 := by
    obtain ⟨c, rfl⟩ := hd
    rw [pow_mul, hz.pow_eq_one, one_pow]
  obtain ⟨s, hs, h1, h2⟩ := exists_decomposition_element_groupZero P p0 1 (memPowersMod_one₆ P) (actsOnRootsOfUnityByPow_one₃ P) hzN
  have hr := conjResidualRep_decomposition_eq_reduction₂ P F h0 hs h1 h2
  obtain ⟨e', he', hv⟩ := F.v0z
  have hw : j z ^ e = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
  have hwm := mem_integers_of_pow_eq_one₃ he.ne_zero hw
  let w' : Ol p := ⟨j z, hwm⟩
  have hw' : w' ^ e = 1 := Subtype.ext hw
  let ζ₀ : kl p := IsLocalRing.residue (Ol p) w'
  have e1 : ζ₀ ^ e = 1 := by rw [← map_pow, hw', map_one]
  have w1 : w' ≠ 1 := fun h => hz.ne_one he.one_lt (j.injective (by
    rw [map_one]; exact congrArg Subtype.val h))
  have gs : ∑ i ∈ Finset.range e, w' ^ i = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 w1)
    rw [mul_geom_sum, hw', sub_self, mul_zero]
  have e2 : ζ₀ ≠ 1 := fun h => by
    have := congrArg (IsLocalRing.residue (Ol p)) gs
    rw [map_sum, map_zero] at this
    simp only [map_pow] at this
    have h3 : ∀ i, IsLocalRing.residue (Ol p) w' ^ i = 1 := fun i => by
      show ζ₀ ^ i = 1
      rw [h, one_pow]
    simp only [h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    exact hp ((CharP.cast_eq_zero_iff (kl p) p e).1 this)
  have hprim : IsPrimitiveRoot ζ₀ e := orderOf_eq_prime e1 e2 ▸ IsPrimitiveRoot.orderOf ζ₀
  have cop : (e'.val).Coprime e := by
    have := ZMod.val_coe_unit_coprime he'.unit
    rw [IsUnit.unit_spec] at this
    exact this.coprime_dvd_right hd
  refine ⟨s, z, ζ₀ ^ e'.val, hs, hzN, hr, hprim.pow_of_coprime _ cop, ?_⟩
  rw [hr]
  ext i i'
  have hvv := congrFun (congrFun (hv z hzN) i) i'
  rw [extendScalarsGL_val] at hvv
  by_cases hii : i = i'
  · subst hii
    rw [Matrix.diagonal_apply_eq] at hvv ⊢
    have h4 : (F.V0 1 z).val i i = w' ^ (e' * (u : ZMod N) ^ i.val).val := Subtype.ext hvv
    show IsLocalRing.residue (Ol p) ((F.V0 1 z).val i i) = _
    rw [h4, map_pow, ← pow_mul]
    refine pow_eq_pow_of_modEq_of_pow_eq_one₃ e1 (Nat.ModEq.of_dvd hd ?_)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  · rw [Matrix.diagonal_apply_ne _ hii] at hvv ⊢
    have h4 : (F.V0 1 z).val i i' = 0 := Subtype.ext hvv
    show IsLocalRing.residue (Ol p) ((F.V0 1 z).val i i') = _
    rw [h4, map_zero]

lemma v0_pow (F : Fam N n u p j J) {z : Qb} (hz : z ^ N = 1) (m : ℕ) :
    F.V0 1 (z ^ m) = F.V0 1 z ^ m := by
  have h1 : (1 : G) ∈ Gal (K0 N n u) := one_mem _
  have hm : ∀ a b : Qb, a ^ N = 1 → b ^ N = 1 → F.V0 1 (a * b) = F.V0 1 a * F.V0 1 b := fun a b ha hb => by
    have := F.v0mul 1 1 a b h1 h1 ha hb
    simpa using this
  induction m with
  | zero =>
    have := hm 1 1 (one_pow N) (one_pow N)
    rw [mul_one] at this
    simpa using this
  | succ m ih =>
    rw [pow_succ, pow_succ, hm _ _ (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) hz, ih]

lemma ex_phi (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)}
    (h0 : IsAdaptedBasisAtZero F p0 X0) {z : Qb} (hz : z ^ N = 1) (hn : 1 < n) :
    ∃ s : G0 N n u P, s ∈ PlaceDecompositionGroup₄ N n u P p0 ∧
      rr P F X0 s * rd (F.V0 1 z) * (rr P F X0 s)⁻¹ = rd (F.V0 1 z) ^ u := by
  obtain ⟨σ, hO⟩ := exists_actsOnRootsOfUnityByPow₃ P
  have ha : MemPowersMod N n u (u : ZMod N) := ⟨1, hn, by simp⟩
  obtain ⟨s, hs, h1, h2⟩ := exists_decomposition_element_groupZero P p0 σ ha hO (one_pow N)
  rw [constantInclusion_one, one_mul] at h2
  refine ⟨s, hs, ?_⟩
  have hσ := mem_gal_of_actsOnRootsOfUnityByPow₃ P ha hO
  have hr : rr P F X0 s = rd (F.V0 σ 1) :=
    conjResidualRep_decomposition_eq_reduction₂ P F h0 hs h1 (by rw [constantInclusion_one, one_mul]; exact h2)
  have e1 : σ z = z ^ u := by
    rw [hO z hz, ZMod.val_natCast, ← pow_eq_pow_mod u hz]
  have hz' : (z ^ u) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have e2 : F.V0 σ 1 * F.V0 1 z = F.V0 1 z ^ u * F.V0 σ 1 := by
    rw [v0_a F hσ hz, e1, ← v0_b F hσ hz', v0_pow F hz]
  rw [hr, ← map_mul, e2, map_mul, map_pow, mul_inv_cancel_right]

end DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups
open DworkFamily.M

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma ex_xN (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)}
    (h0 : IsAdaptedBasisAtZero F p0 X0) (hp : ¬ p ∣ N) :
    ∃ (s : G0 N n u P) (z : Qb) (ζ : kl p), s ∈ PlaceDecompositionGroup₄ N n u P p0 ∧ IsPrimitiveRoot z N ∧
      rr P F X0 s = rd (F.V0 1 z) ∧ IsPrimitiveRoot ζ N ∧
      (rr P F X0 s).val = Matrix.diagonal fun i : Fin n => ζ ^ u ^ i.val := by
  have hN : 0 < N := by have := P.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨z, hz⟩ := ex_prim hN
  have hzN : z ^ N = 1 := hz.pow_eq_one
  obtain ⟨s, hs, h1, h2⟩ := exists_decomposition_element_groupZero P p0 1 (memPowersMod_one₆ P) (actsOnRootsOfUnityByPow_one₃ P) hzN
  have hr := conjResidualRep_decomposition_eq_reduction₂ P F h0 hs h1 h2
  obtain ⟨e', he', hv⟩ := F.v0z
  have hw : j z ^ N = 1 := by rw [← map_pow, hzN, map_one]
  have hwm := mem_integers_of_pow_eq_one₃ hN.ne' hw
  let w' : Ol p := ⟨j z, hwm⟩
  have hwp : IsPrimitiveRoot w' N := by
    have h3 : IsPrimitiveRoot (j z) N := hz.map_of_injective j.injective
    refine ⟨Subtype.ext (by simpa using h3.pow_eq_one), fun l hl => h3.dvd_of_pow_eq_one l ?_⟩
    have := congrArg Subtype.val hl
    simpa using this
  let ζ₀ : kl p := IsLocalRing.residue (Ol p) w'
  have hprim : IsPrimitiveRoot ζ₀ N := DworkFamily.M.DworkMonodromyPermutation.res_prim hN hp hwp
  have e1 : ζ₀ ^ N = 1 := hprim.pow_eq_one
  have cop : (e'.val).Coprime N := by
    have := ZMod.val_coe_unit_coprime he'.unit
    rwa [IsUnit.unit_spec] at this
  refine ⟨s, z, ζ₀ ^ e'.val, hs, hz, hr, hprim.pow_of_coprime _ cop, ?_⟩
  rw [hr]
  ext i i'
  have hvv := congrFun (congrFun (hv z hzN) i) i'
  rw [extendScalarsGL_val] at hvv
  by_cases hii : i = i'
  · subst hii
    rw [Matrix.diagonal_apply_eq] at hvv ⊢
    have h4 : (F.V0 1 z).val i i = w' ^ (e' * (u : ZMod N) ^ i.val).val := Subtype.ext hvv
    show IsLocalRing.residue (Ol p) ((F.V0 1 z).val i i) = _
    rw [h4, map_pow, ← pow_mul]
    refine pow_eq_pow_of_modEq_of_pow_eq_one₃ e1 ?_
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  · rw [Matrix.diagonal_apply_ne _ hii] at hvv ⊢
    have h4 : (F.V0 1 z).val i i' = 0 := Subtype.ext hvv
    show IsLocalRing.residue (Ol p) ((F.V0 1 z).val i i') = _
    rw [h4, map_zero]

end DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.MonodromyTransvectionRank
open DworkFamily.M DworkFamily.M.DworkMonodromyPermutation

variable {N n u : ℕ}

lemma tr_lt {O O' : ValuationSubring Kb} {e : GK} (h : ∀ x, x ∈ O' ↔ e x ∈ O) (x : Kb) :
    O'.valuation x < 1 ↔ O.valuation (e x) < 1 := by
  rw [MoretBaillyTheory.ValuationIntegrality.lt_iff, MoretBaillyTheory.ValuationIntegrality.lt_iff, map_eq_zero_iff _ e.injective, ← map_inv₀, h]

lemma ww_eq_algebraMap_one_sub_X_pow (N : ℕ) : ww N = algebraMap Qb[X] Kb (1 - X ^ N) := by
  rw [map_sub, map_one, map_pow]; rfl

lemma valuation_ww_lt_one {t0 : Qb} (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (ht : t0 ^ N = 1) : q.O.valuation (ww N) < 1 := by
  have hm : ww N ∈ q.O := by rw [ww_eq_algebraMap_one_sub_X_pow]; exact (q.pol _).1
  have h1 := (q.O.valuation_le_one_iff _).2 hm
  rw [← q.rd.ker _ h1, ww_eq_algebraMap_one_sub_X_pow, (q.pol _).2]
  simp [ht]

lemma move (P : IsDworkParameterAnyRank N n u) {t0 : Qb} (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (ht : t0 ^ N = 1) {e : GK}
    (he : e ∈ DworkMonodromySubgroups.G0 N n u P) :
    ∃ (t1 : Qb) (q1 : MoretBaillyTheory.PlaceOverPoint₂ t1), t1 ^ N = 1 ∧ ∀ x, x ∈ q1.O ↔ e⁻¹ x ∈ q.O := by
  have hN : 0 < N := by have := P.three; omega
  have he' := (DworkMonodromySubgroups.G0 N n u P).inv_mem he
  let O' : ValuationSubring Kb := q.O.comap ((e⁻¹ : GK) : Kb →+* Kb)
  have hO : ∀ x, x ∈ O' ↔ e⁻¹ x ∈ q.O := fun x => Iff.rfl
  have hw : (e⁻¹ : GK) (ww N) = ww N := by
    unfold ww
    rw [map_sub, map_one, DworkMonodromySubgroups.groupZero_fixes_param_pow P he']
  have hPl : IsPlaceOver Qb Kb (ww N) 0 O' := by
    refine ⟨fun c => ?_, ?_, ?_⟩
    · obtain ⟨σ, a, z, hσ, -, -, -, -⟩ := he'
      rw [hO, ← constEmbed_eq_algebraMap, hσ]
      exact (q.pol _).1
    · rw [hO, hw, ww_eq_algebraMap_one_sub_X_pow]; exact (q.pol _).1
    · rw [tr_lt hO, map_zero, sub_zero, hw]
      exact valuation_ww_lt_one q ht
  obtain ⟨t1, q1, h1, h2⟩ := exists_place hN hPl
  exact ⟨t1, q1, by rw [h1, sub_zero], fun x => by rw [h2, hO]⟩

lemma inv_over {k : GK} (h : Over k 1) : Over k⁻¹ 1 := fun x => by
  have e := h x
  apply k.injective
  rw [DworkMonodromySubgroups.ap_inv]
  exact e.symm

lemma back (P : IsDworkParameterAnyRank N n u) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) {t0 t1 : Qb} (q1 : MoretBaillyTheory.PlaceOverPoint₂ t1) (h0 : t0 ^ N = 1)
    (h1 : t1 ^ N = 1) :
    ∃ (k : GK) (q2 : MoretBaillyTheory.PlaceOverPoint₂ t0), k ∈ DworkMonodromySubgroups.G0 N n u P ∧ Over k 1 ∧ ∀ x, x ∈ q2.O ↔ k⁻¹ x ∈ q1.O := by
  have hN : 0 < N := by have := P.three; omega
  have ht0 : t0 ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at h0
    exact zero_ne_one h0
  have ht1 : t1 ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at h1
    exact zero_ne_one h1
  have hw : (t1 / t0) ^ N = 1 := by rw [div_pow, h0, h1, div_one]
  obtain ⟨s, -, hs1, hs2⟩ := DworkMonodromySubgroups.exists_decomposition_element_groupZero P p0 1 (DworkMonodromySubgroups.memPowersMod_one₆ P) (DworkMonodromySubgroups.actsOnRootsOfUnityByPow_one₃ P) hw
  obtain ⟨t2, q2, ht2, hq2⟩ := move P q1 h1 s.2
  have hinv : (s.1⁻¹ : GK) tt = kc (t0 / t1) * tt := by
    apply s.1.injective
    rw [DworkMonodromySubgroups.ap_inv, map_mul, hs1, hs2]
    show tt = kc (t0 / t1) * (kc (t1 / t0) * tt)
    have e0 : t0 / t1 * (t1 / t0) = 1 := by field_simp
    rw [← mul_assoc, ← constEmbed_mul, e0, constEmbed_one, one_mul]
  have hc := inv_over hs1
  have hv : q2.O.valuation (tt + algebraMap Qb[X] Kb (C (-t0))) < 1 := by
    rw [tr_lt hq2, map_add, hinv]
    have e1 : (s.1⁻¹ : GK) (algebraMap Qb[X] Kb (C (-t0))) = algebraMap Qb[X] Kb (C (-t0)) := hc _
    have e2 : kc (t0 / t1) * tt + algebraMap Qb[X] Kb (C (-t0)) =
        kc (t0 / t1) * (tt + algebraMap Qb[X] Kb (C (-t1))) := by
      show kc (t0 / t1) * tt + kc (-t0) = kc (t0 / t1) * (tt + kc (-t1))
      have e0 : t0 / t1 * (-t1) = -t0 := by field_simp
      rw [mul_add, ← constEmbed_mul, e0]
    rw [e1, e2, map_mul]
    have h3 : q1.O.valuation (kc (t0 / t1)) ≤ 1 := (q1.O.valuation_le_one_iff _).2 (q1.pol _).1
    have hm : tt ∈ q1.O := (q1.pol X).1
    have h4 : q1.O.valuation (tt + algebraMap Qb[X] Kb (C (-t1))) < 1 :=
      (MoretBaillyTheory.ValuationIntegrality.pi_eq q1 hm t1).1 ((q1.pol X).2.trans eval_X)
    calc _ ≤ 1 * q1.O.valuation (tt + algebraMap Qb[X] Kb (C (-t1))) := mul_le_mul_left h3 _
      _ < 1 := by rwa [one_mul]
  have hm2 : tt ∈ q2.O := (q2.pol X).1
  have e3 := (MoretBaillyTheory.ValuationIntegrality.pi_eq q2 hm2 t0).2 hv
  have e4 : q2.π tt = t2 := (q2.pol X).2.trans eval_X
  obtain rfl : t2 = t0 := e4.symm.trans e3
  exact ⟨s.1, q2, s.2, hs1, hq2⟩

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma ex_e [NeZero n] (P : IsDworkParameterAnyRank N n u) (F : Fam N n u p j J) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)}
    (h0 : IsAdaptedBasisAtZero F p0 X0) (hp : ¬ p ∣ N) {t0 : Qb} (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (ht : t0 ^ N = 1) :
    ∃ s d : DworkMonodromySubgroups.G0 N n u P, Over d.1 1 ∧
      LarsenPink.Mono (DworkMonodromySubgroups.rr P F X0 s) (Equiv.addRight (1 : Fin n))⁻¹ ∧
      ∀ x, (d.1 * s.1) x ∈ q.O ↔ x ∈ q.O := by
  have hN : N ≠ 0 := by have := P.three; omega
  obtain ⟨x, z, ζ, -, hzp, hx1, hζ, hx2⟩ := DworkMonodromySubgroups.ex_xN P F h0 hp
  obtain ⟨s, -, hs⟩ := DworkMonodromySubgroups.ex_phi P F h0 hzp.pow_eq_one (by have := P.n3; omega)
  rw [← hx1] at hs
  have hm := (Q.CompositeTorusExponents.cycle_on_eigenlines_of_conj_eq_pow hN P.ord hζ hx2 hs).2
  obtain ⟨t1, q1, h1, hq1⟩ := move P q ht s.2
  obtain ⟨k, q2, hk, hko, hq2⟩ := back P p0 q1 ht h1
  obtain ⟨-, hI, -, -⟩ := MoretBaillyTheory.placeExtension_holds Qb
  obtain ⟨h, hh, hm2, -⟩ := MoretBaillyTheory.ValuationIntegrality.conj hI q2 q
  have hg := lineGeometric_geo hh
  refine ⟨s, ⟨h * k, (DworkMonodromySubgroups.G0 N n u P).mul_mem (DworkMonodromySubgroups.geo_g0 P hg) hk⟩, fun c => ?_, hm, fun y => ?_⟩
  · show h (k (kc c)) = _
    rw [hko c]
    exact hg.1 _
  · show h (k (s.1 y)) ∈ q.O ↔ _
    rw [hm2, hq2, DworkMonodromySubgroups.inv_ap, hq1, DworkMonodromySubgroups.inv_ap]

lemma mem_monodromyGroup_of_geometric_decomposition (P : IsDworkParameterAnyRank N n u) {t0 : Qb} {q : MoretBaillyTheory.PlaceOverPoint₂ t0} {g : GK} (h : IsGeometricInertiaAt q g) :
    g ∈ DworkMonodromySubgroups.G0 N n u P ∧ Over g 1 := by
  have ov : Over g 1 := fun x => h.1.2 x (Set.mem_univ _)
  exact ⟨⟨1, 1, 1, ov, DworkMonodromySubgroups.memPowersMod_one₆ P, DworkMonodromySubgroups.actsOnRootsOfUnityByPow_one₃ P, one_pow _, by rw [DworkMonodromySubgroups.constantInclusion_one, one_mul]; exact h.2⟩, ov⟩

lemma isGeometricInertiaAt_mul {t0 : Qb} {q : MoretBaillyTheory.PlaceOverPoint₂ t0} {g h : GK} (hg : IsGeometricInertiaAt q g) (hh : IsGeometricInertiaAt q h) : IsGeometricInertiaAt q (g * h) := by
  refine ⟨⟨fun z => ?_, fun c _ => ?_⟩, ?_⟩
  · show g (h z) ∈ _ ↔ _
    rw [hg.1.1, hh.1.1]
  · show g (h _) = _
    rw [hh.1.2 c (Set.mem_univ _)]
    exact hg.1.2 c (Set.mem_univ _)
  · show g (h tt) = _
    rw [hh.2, hg.2]

lemma isGeometricInertiaAt_conj (P : IsDworkParameterAnyRank N n u) {t0 : Qb} {q : MoretBaillyTheory.PlaceOverPoint₂ t0} {g e : GK} (he : e ∈ DworkMonodromySubgroups.G0 N n u P)
    (hq : ∀ x, e x ∈ q.O ↔ x ∈ q.O) (hg : IsGeometricInertiaAt q g) : IsGeometricInertiaAt q (e * g * e⁻¹) := by
  obtain ⟨σ, a, z, hσ, -, -, -, hz⟩ := (DworkMonodromySubgroups.G0 N n u P).inv_mem he
  have ho := (mem_monodromyGroup_of_geometric_decomposition P hg).2
  refine ⟨⟨fun y => ?_, fun c _ => ?_⟩, ?_⟩
  · show e (g (e⁻¹ y)) ∈ _ ↔ _
    rw [hq, hg.1.1, ← hq, DworkMonodromySubgroups.ap_inv]
  · show e (g (e⁻¹ (kc c))) = kc c
    rw [hσ, show g (kc (σ c)) = kc (σ c) from ho _, ← hσ, DworkMonodromySubgroups.ap_inv]
  · show e (g (e⁻¹ tt)) = tt
    rw [hz, map_mul, show g (kc z) = kc z from ho _, hg.2, ← hz, DworkMonodromySubgroups.ap_inv]

end DworkFamily.DworkMonodromyAllRanks.MonodromyTransvectionRank
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.MonodromyTransvectionRank

lemma rank_conj {n : ℕ} {k : Type} [Field k] (X Y : GL (Fin n) k) (h : (Y.val - 1).rank ≤ 1) :
    ((X⁻¹ * Y * X).val - 1).rank ≤ 1 := by
  have e : (X⁻¹ * Y * X).val - 1 = X⁻¹.val * (Y.val - 1) * X.val := by
    have e1 : (1 : Matrix (Fin n) (Fin n) k) = X⁻¹.val * 1 * X.val := by
      rw [Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    conv_lhs => rw [e1]
    rw [Units.val_mul, Units.val_mul, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans h)

end DworkFamily.DworkMonodromyAllRanks.MonodromyTransvectionRank

namespace DworkFamily.DworkMonodromyAllRanks
open DworkFamily.DworkMonodromyAllRanks.MonodromyTransvectionRank

theorem blockDiagonalMonodromyCriterion_holds : BlockDiagonalMonodromyCriterion := by
  intro N n u p _ _ j J F p0 X0 H P hp hPL h0 hH hB hD t0 q g ht hg
  obtain ⟨s, d, hdo, hS, hq⟩ := ex_e P F h0 hp q ht
  obtain ⟨hgG, -⟩ := mem_monodromyGroup_of_geometric_decomposition P hg
  have hbd : ∀ x : DworkMonodromySubgroups.G0 N n u P, Over x.1 1 → IsCosetBlockDiagonal H (DworkMonodromySubgroups.rr P F X0 x) := fun x hx => hD x.1 x.2 hx
  have hrk : ∀ x : DworkMonodromySubgroups.G0 N n u P, IsGeometricInertiaAt q x.1 → ((DworkMonodromySubgroups.rr P F X0 x).val - 1).rank ≤ 1 := fun x hx =>
    rank_conj X0 _ (hPL t0 q x.1 ht hx.1 hx.2)
  let g' : DworkMonodromySubgroups.G0 N n u P := ⟨g, hgG⟩
  let c : DworkMonodromySubgroups.G0 N n u P := d * s
  let w : DworkMonodromySubgroups.G0 N n u P := g' * (c * g' * c⁻¹)
  have hw : IsGeometricInertiaAt q w.1 := isGeometricInertiaAt_mul hg (isGeometricInertiaAt_conj P c.2 hq hg)
  have ew : DworkMonodromySubgroups.rr P F X0 g' * (DworkMonodromySubgroups.rr P F X0 d * DworkMonodromySubgroups.rr P F X0 s * DworkMonodromySubgroups.rr P F X0 g' *
      (DworkMonodromySubgroups.rr P F X0 d * DworkMonodromySubgroups.rr P F X0 s)⁻¹) = DworkMonodromySubgroups.rr P F X0 w := by
    simp only [w, c, map_mul, map_inv]
  have key : DworkMonodromySubgroups.rr P F X0 g' = 1 := by
    refine pure_main hH (hbd g' (mem_monodromyGroup_of_geometric_decomposition P hg).2) (hrk g' hg) (hbd d hdo) ?_ hS ?_ ?_
    · rw [← map_inv]
      exact hbd d⁻¹ (inv_over hdo)
    · rw [ew]
      exact hbd w (mem_monodromyGroup_of_geometric_decomposition P hw).2
    · rw [ew]
      exact hrk w hw
  have e : X0⁻¹ * F.rhob g * X0 = 1 := key
  have e2 : F.rhob g = X0 * (X0⁻¹ * F.rhob g * X0) * X0⁻¹ := by group
  rw [e2, e]
  group

end DworkFamily.DworkMonodromyAllRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks
open DworkFamily.M DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups DworkFamily.F.BigMonodromyFqLemmas

namespace ModulusParameterMonotone

lemma Prm_of_le {n N u J J' : ℕ} {e : ℕ → ℕ} (h : Q.HasPrimesOfPrescribedOrder n N u J e) (le : J' ≤ J) : Q.HasPrimesOfPrescribedOrder n N u J' e :=
  fun d h1 h2 => by
    obtain ⟨a, b, c, d'⟩ := h d h1 h2
    exact ⟨a, b, le.trans_lt c, d'⟩

end ModulusParameterMonotone

open ModulusParameterMonotone

theorem dwork_big_image_of_specialLinear_blocks (gt : MonodromyContainsSpecialLinear) (blk : MonodromyNotImprimitive) : BigMonodromyAnyRank := by
  intro n hn
  obtain ⟨J₀, hJ₀⟩ := gt n hn
  refine ⟨max J₀ (8 * n + 8), ?_⟩
  intro N u p f e _ j J F P hPL braidPermutation₂ hnN hf hpN hC hc1 hc2
  have : NeZero n := ⟨by omega⟩
  have hpp : p.Prime := Fact.out
  have hpN' := not_dvd' hpp hf hpN
  have hCp : 8 * n + 8 < p := (le_max_right _ _).trans_lt hC
  have hp2 : ¬ p ∣ 2 * N := fun h => by
    rcases (hpp.dvd_mul).1 h with h | h
    · have := Nat.le_of_dvd two_pos h
      omega
    · exact hpN' h
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨X0, hX0⟩ := F.spec0 p0
  have h0 : IsAdaptedBasisAtZero F p0 X0 := hX0
  obtain ⟨s0, z, ζ, hs0, hz, hr, hζ, hx⟩ := ex_xN P F h0 hpN'
  obtain ⟨s1, hs1, hφ⟩ := ex_phi P F h0 hz.pow_eq_one P.np.one_lt
  rw [← hr] at hφ
  have hnorm : ∀ g ∈ (rr P F X0).range, ∀ h ∈ (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0),
      g * h * g⁻¹ ∈ (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b * a⁻¹, (ge_normal P).conj_mem b hb a, by simp⟩
  have hsup : (rr P F X0).range ≤
      (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0) ⊔ (PlaceDecompositionGroup₄ N n u P p0).map (rr P F X0) := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨s, hs, h, hh, rfl⟩ := g0_split P p0 g
    rw [map_mul, sup_comm]
    exact Subgroup.mul_mem_sup ⟨s, hs, rfl⟩ ⟨h, hh, rfl⟩
  have htr : ∀ g ∈ (rr P F X0).range, g.val.trace ^ (p ^ f) = g.val.trace := by
    rintro _ ⟨g, rfl⟩
    have e1 : (rr P F X0 g).val.trace = (F.rhob g.1).val.trace := by
      rw [conjResidualRep_apply₂, Units.val_mul, Units.val_mul]
      exact Matrix.trace_units_conj' X0 _
    rw [e1]
    exact F.ratG g.1 g.2 f hpN
  have main := hJ₀ p f N u e (kl p) (rr P F X0).range ((DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0))
    ((PlaceDecompositionGroup₄ N n u P p0).map (rr P F X0)) (rr P F X0 s0) (rr P F X0 s1) ζ hpp hf fo (fin_range P F X0)
    (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) hnorm (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) (t_solv P F h0)
    hsup hζ P.ord P.unit1 (Prm_of_le braidPermutation₂ (le_max_left _ _)) hnN hc1 hc2 hx ⟨_, rfl⟩ ⟨_, rfl⟩ hφ htr
  rcases main with ⟨H, hH, hb⟩ | ⟨X, f', hf0, hfd, hpe', h1, h2⟩
  · exact (blk N n u p j J F p0 X0 H P hp2 hCp hPL h0 hH fun g hg => hb _ ⟨⟨g, hg⟩, rfl⟩).elim
  · refine ⟨X * X0⁻¹, f', hf0, hfd, hpe', fun h hrat hdet => ?_, fun g hg => ?_⟩
    · obtain ⟨b, hb, e1⟩ := h1 h hrat hdet
      refine ⟨b.1, hb, ?_⟩
      rw [conjResidualRep_apply₂] at e1
      have e2 : F.rhob b.1 = X0 * (X0⁻¹ * F.rhob b.1 * X0) * X0⁻¹ := by group
      rw [e2, e1]
      group
    · obtain ⟨c, hc⟩ := h2 _ ⟨⟨g, hg⟩, rfl⟩
      refine ⟨c, ?_⟩
      have e1 : X * rr P F X0 ⟨g, hg⟩ * X⁻¹ = X * X0⁻¹ * F.rhob g * (X * X0⁻¹)⁻¹ := by
        rw [conjResidualRep_apply₂]; group
      rw [← e1]
      exact hc

theorem big2qX_of (gt : MonodromyContainsSpecialLinear) (blk : MonodromyNotImprimitive) (gour : DworkFamily.M.GoursatSimpleFactor) : BigMonodromyGoursatAnyRank := by
  intro n hn
  obtain ⟨C, hC⟩ := dwork_big_image_of_specialLinear_blocks gt blk n hn
  refine ⟨max C (4 * n ^ 2 + n + 23), ?_⟩
  intro N u p f l e _ _ jp jl Jp Jl Fp Fl P hPp hPl braidPermutation₂ hnN hf hpN hlN hCp hl h1 h2
  have hC1 : C < p := (le_max_left _ _).trans_lt hCp
  have hC2 : 4 * n ^ 2 + n + 23 < p := (le_max_right _ _).trans_lt hCp
  have hn0 : n ≠ 0 := by omega
  have hPrm' : Q.HasPrimesOfPrescribedOrder n N u C e := Prm_of_le braidPermutation₂ (le_max_left _ _)
  have hle : p ≤ p ^ (f * n ^ 2) := Nat.le_self_pow (by positivity) p
  have hl1 : (l : ZMod N) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff l 1 N).2 hlN
    simpa using this
  obtain ⟨Xp, f', hf', hfd, hpe, b1, b2⟩ := hC N u p f e jp Jp Fp P hPp hPrm' hnN hf hpN hC1 h1 h2
  obtain ⟨Xl, f2, -, hfd2, -, d1, d2⟩ := hC N u l 1 e jl Jl Fl P hPl hPrm' hnN one_pos
    (by simpa using hlN) (by omega)
    (fun a b hab => by
      rw [hl1, one_pow, one_mul] at hab
      refine P.neg ⟨b % n, Nat.mod_lt _ (by omega), ?_⟩
      rw [← hab, ← P.ord, pow_mod_orderOf])
    (fun a b _ => by rw [hl1, one_pow])
  obtain rfl : f2 = 1 := Nat.dvd_one.1 hfd2
  simp only [pow_one] at d1 d2
  refine ⟨Xp, Xl, f', hf', hfd, hpe, b2, d2, d1, ?_⟩
  let Y₁ : DworkGeometricSubgroupAllRanks N n u P →* GL (Fin n) (kl p) := (rr P Fp Xp⁻¹).comp (DworkGeometricSubgroupAllRanks N n u P).subtype
  let Y₂ : DworkGeometricSubgroupAllRanks N n u P →* GL (Fin n) (kl l) := (rr P Fl Xl⁻¹).comp (DworkGeometricSubgroupAllRanks N n u P).subtype
  have e1 : ∀ g, Y₁ g = Xp * Fp.rhob g.1.1 * Xp⁻¹ := fun g => by
    show rr P Fp Xp⁻¹ g.1 = _
    rw [conjResidualRep_apply₂, inv_inv]
  have e2 : ∀ g, Y₂ g = Xl * Fl.rhob g.1.1 * Xl⁻¹ := fun g => by
    show rr P Fl Xl⁻¹ g.1 = _
    rw [conjResidualRep_apply₂, inv_inv]
  have hl' : (p ^ f') ^ n ^ 2 < l := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd hf hfd))).trans_lt hl
  rintro h hh ⟨a, ha, hdet⟩
  have hd0 : h.val.det ≠ 0 := (Matrix.isUnits_det_units h).ne_zero
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hdet
    exact hd0 hdet.symm
  let c : (kl p)ˣ := Units.mk0 a a0
  have hs : c⁻¹ • h ∈ LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f' (kl p)) := by
    refine mem_special_fixed_iterateFrobeniusGL_iff.2 ⟨DworkFamily.M.MonodromyDecompositionGroup.rat_smul ?_ hh, ?_⟩
    · show (a⁻¹) ^ (p ^ f') = a⁻¹
      rw [inv_pow, ha]
    · rw [DworkFamily.M.MonodromyDecompositionGroup.smul_val, Matrix.det_smul, Fintype.card_fin]
      show (a⁻¹) ^ n * _ = 1
      rw [inv_pow, hdet, inv_mul_cancel₀ hd0]
  obtain ⟨g, ⟨c₁, hc⟩, c', hc'⟩ := goursat_exists_of_mem_SF gour Y₁ Y₂ hf' hn hC2 (by omega) hl'
    (fun g => by rw [e1]; exact b2 g.1.1 g.1.2)
    (fun h h1 h2 => by
      obtain ⟨g, hg, hr⟩ := b1 h h1 h2
      refine ⟨⟨⟨g, geo_g0 P hg⟩, hg⟩, ?_⟩
      rw [e1]
      show Xp * Fp.rhob g * Xp⁻¹ = h
      rw [hr]
      group)
    (fun g => by rw [e2]; exact d2 g.1.1 g.1.2)
    (fun h h1 h2 => by
      obtain ⟨g, hg, hr⟩ := d1 h h1 h2
      refine ⟨⟨⟨g, geo_g0 P hg⟩, hg⟩, ?_⟩
      rw [e2]
      show Xl * Fl.rhob g * Xl⁻¹ = h
      rw [hr]
      group)
    (c⁻¹ • h) hs
  refine ⟨g.1.1, g.2, ⟨c₁ * c⁻¹, by rw [← e1, hc, mul_smul]⟩, c', ?_⟩
  have e3 := e2 g
  rw [hc'] at e3
  have e4 : Fl.rhob g.1.1 = Xl⁻¹ * (Xl * Fl.rhob g.1.1 * Xl⁻¹) * Xl := by group
  rw [e4, ← e3, mul_assoc, DworkFamily.M.MonodromyDecompositionGroup.smul_one_comm, inv_mul_cancel_left]

end DworkFamily.DworkMonodromyAllRanks

end
end
