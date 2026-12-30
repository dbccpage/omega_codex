import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

lemma constant_eq_algebraMap (x : Qb) : kc x = algebraMap Qb Kb x := by
  unfold kc
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma constant_mul₂ (x y : Qb) : kc (x * y) = kc x * kc y := by simp [constant_eq_algebraMap]
lemma constant_one₂ : kc 1 = 1 := by simp [constant_eq_algebraMap]
lemma constant_pow (x : Qb) (m : ℕ) : kc (x ^ m) = kc x ^ m := by simp [constant_eq_algebraMap]
lemma constant_inj {x y : Qb} (h : kc x = kc y) : x = y := by
  rw [constant_eq_algebraMap, constant_eq_algebraMap] at h
  exact (algebraMap Qb Kb).injective h

lemma mul_ap (g h : GK) (x : Kb) : (g * h) x = g (h x) := rfl
lemma ap_inv (g : GK) (x : Kb) : g (g⁻¹ x) = x := g.apply_symm_apply x
lemma inv_ap (g : GK) (x : Kb) : g⁻¹ (g x) = x := g.symm_apply_apply x

lemma algebraMap_polynomial_mem_subring₂ (S : Subring Kb) (hc : ∀ c, kc c ∈ S) (ht : tt ∈ S) (q : Qb[X]) :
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

lemma u_pow (P : Par N n u) : (u : ZMod N) ^ n = 1 := by
  have := pow_orderOf_eq_one (u : ZMod N)
  rwa [P.ord] at this

lemma memPowersMod_one₄ (P : Par N n u) : MemPowersMod N n u 1 := ⟨0, P.np.pos, by simp⟩

lemma memPowersMod_mul₄ (P : Par N n u) {a b : ZMod N} (ha : MemPowersMod N n u a) (hb : MemPowersMod N n u b) :
    MemPowersMod N n u (a * b) := by
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hb
  refine ⟨(i + j) % n, Nat.mod_lt _ P.np.pos, ?_⟩
  rw [← pow_add, ← P.ord, pow_mod_orderOf]

lemma exists_memPowersMod_inv (P : Par N n u) {a : ZMod N} (ha : MemPowersMod N n u a) :
    ∃ b, MemPowersMod N n u b ∧ a * b = 1 := by
  obtain ⟨i, hi, rfl⟩ := ha
  refine ⟨(u : ZMod N) ^ (n - i), ⟨(n - i) % n, Nat.mod_lt _ P.np.pos, ?_⟩, ?_⟩
  · rw [← P.ord, pow_mod_orderOf]
  · rw [← pow_add, Nat.add_sub_cancel' hi.le, u_pow P]

lemma actsOnRootsOfUnityByPow_one₂ (P : Par N n u) : ActsOnRootsOfUnityByPow N 1 1 := fun z _ => by
  haveI : Fact (1 < N) := ⟨by have := P.three; omega⟩
  rw [ZMod.val_one, pow_one]; rfl

lemma actsOnRootsOfUnityByPow_mul (P : Par N n u) {σ τ : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N σ a) (k : ActsOnRootsOfUnityByPow N τ b) :
    ActsOnRootsOfUnityByPow N (σ * τ) (a * b) := fun z hz => by
  have : 0 < N := by have := P.three; omega
  show σ (τ z) = _
  rw [k z hz, map_pow, h z hz, pow_val hz a b this]

lemma actsOnRootsOfUnityByPow_inv₂ (P : Par N n u) {σ : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N σ a) (hb : a * b = 1) :
    ActsOnRootsOfUnityByPow N σ⁻¹ b := fun z hz => by
  have h0 : 0 < N := by have := P.three; omega
  have h1 : z ^ (1 : ZMod N).val = z := (actsOnRootsOfUnityByPow_one₂ P z hz).symm
  apply σ.injective
  have e : σ (σ⁻¹ z) = z := σ.apply_symm_apply z
  rw [e, map_pow, h z hz, ← pow_val hz a b h0, hb, h1]

variable (N n u) in
def G0 (P : Par N n u) : Subgroup GK where
  carrier := {g | ScalesParameterByRootOfUnity N n u g}
  one_mem' := ⟨1, 1, 1, fun _ => rfl, memPowersMod_one₄ P, actsOnRootsOfUnityByPow_one₂ P, one_pow _, by rw [constant_one₂, one_mul]; rfl⟩
  mul_mem' := by
    rintro g h ⟨σ, a, z, hσ, ha, hO, hz, ht⟩ ⟨σ', a', z', hσ', ha', hO', hz', ht'⟩
    refine ⟨σ * σ', a * a', σ z' * z, fun x => ?_, memPowersMod_mul₄ P ha ha', actsOnRootsOfUnityByPow_mul P hO hO', ?_, ?_⟩
    · rw [mul_ap, hσ', hσ]; rfl
    · rw [mul_pow, ← map_pow, hz', hz, map_one, one_mul]
    · rw [mul_ap, ht', map_mul, ht, hσ, constant_mul₂, mul_assoc]
  inv_mem' := by
    rintro g ⟨σ, a, z, hσ, ha, hO, hz, ht⟩
    obtain ⟨b, hb, hab⟩ := exists_memPowersMod_inv P ha
    have hz0 : z ≠ 0 := by
      rintro rfl
      have : 0 < N := by have := P.three; omega
      simp [this.ne'] at hz
    have ho : Over g⁻¹ σ⁻¹ := fun x => by
      have e : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
      conv_lhs => rw [← e, ← hσ]
      exact inv_ap g _
    refine ⟨σ⁻¹, b, σ⁻¹ z⁻¹, ho, hb, actsOnRootsOfUnityByPow_inv₂ P hO hab, ?_, ?_⟩
    · rw [← map_pow, inv_pow, hz, inv_one, map_one]
    · have e : σ (σ⁻¹ z⁻¹) = z⁻¹ := σ.apply_symm_apply _
      apply g.injective
      rw [ap_inv, map_mul, hσ, e, ht, ← mul_assoc, ← constant_mul₂, inv_mul_cancel₀ hz0, constant_one₂, one_mul]

lemma geo_g0 (P : Par N n u) {g : GK} (h : Geo g) : g ∈ G0 N n u P :=
  ⟨1, 1, 1, h.1, memPowersMod_one₄ P, actsOnRootsOfUnityByPow_one₂ P, one_pow _, by rw [constant_one₂, one_mul]; exact h.2⟩

variable (N n u) in
def DworkGeometricSubgroup₂ (P : Par N n u) : Subgroup (G0 N n u P) where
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

instance ge_normal (P : Par N n u) : (DworkGeometricSubgroup₂ N n u P).Normal := ⟨by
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

def rr (P : Par N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) :
    G0 N n u P →* GL (Fin n) (kl p) :=
  MonoidHom.mk' (fun g => X⁻¹ * F.rhob g.1 * X) fun a b => by
    rw [show ((a * b : G0 N n u P) : GK) = a.1 * b.1 from rfl, F.mul _ _ a.2 b.2]
    group

lemma conjResidualRep_apply (P : Par N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) (g : G0 N n u P) :
    rr P F X g = X⁻¹ * F.rhob g.1 * X := rfl

variable (N n u) in
def DecompositionGroupAtPlace (P : Par N n u) {a : Qb} (p0 : MoretBaillyTheory.PlaceOverPoint₂ a) : Subgroup (G0 N n u P) where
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
end DworkFamily.M.MonodromyDecompositionGroup
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

variable {N n u : ℕ}

def PowerParameterSubfield (N : ℕ) : Subfield Kb := Subfield.closure {tt ^ N}

lemma apply_parameter_pow_eq_self (P : Par N n u) {g : GK} (hg : g ∈ G0 N n u P) : g (tt ^ N) = tt ^ N := by
  obtain ⟨σ, a, z, hσ, -, -, hz, ht⟩ := hg
  rw [map_pow, ht, mul_pow, ← constant_pow, hz, constant_one₂, one_mul]

lemma apply_eq_self_of_mem_baseField (P : Par N n u) {g : GK} (hg : g ∈ G0 N n u P) {w : Kb} (hw : w ∈ PowerParameterSubfield N) : g w = w := by
  have : PowerParameterSubfield N ≤ RingHom.eqLocusField (g : Kb →+* Kb) (RingHom.id Kb) :=
    Subfield.closure_le.2 (by rintro _ rfl; exact apply_parameter_pow_eq_self P hg)
  exact this hw

lemma alg (hN : 0 < N) : Algebra.IsAlgebraic (PowerParameterSubfield N) Kb := by
  set L := PowerParameterSubfield N with hL
  let A := algebraicClosure L Kb
  have hwL : tt ^ N ∈ L := Subfield.subset_closure rfl
  have ht : tt ∈ A := by
    rw [mem_algebraicClosure_iff']
    apply IsIntegral.of_pow hN
    have : tt ^ N = algebraMap L Kb ⟨tt ^ N, hwL⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have hc : ∀ c, kc c ∈ A := fun c => by
    rw [mem_algebraicClosure_iff', constant_eq_algebraMap]
    have h1 : IsIntegral ℚ c := Algebra.IsIntegral.isIntegral c
    have h2 : IsIntegral ℚ (algebraMap Qb Kb c) := h1.map (IsScalarTower.toAlgHom ℚ Qb Kb)
    exact h2.tower_top
  have hF : ∀ y : FractionRing Qb[X], algebraMap (FractionRing Qb[X]) Kb y ∈ A := fun y => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Qb[X]) y
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (algebraMap_polynomial_mem_subring₂ A.toSubring hc ht a) (algebraMap_polynomial_mem_subring₂ A.toSubring hc ht b)
  let f : FractionRing Qb[X] →+* A := (algebraMap (FractionRing Qb[X]) Kb).codRestrict A.toSubring hF
  have hA : Algebra.IsAlgebraic A Kb := ⟨fun x => by
    obtain ⟨p, hp, h0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := FractionRing Qb[X]) x
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).2 hp, ?_⟩
    rw [aeval_def, eval₂_map]
    exact h0⟩
  exact Algebra.IsAlgebraic.trans L A Kb

lemma orbit (P : Par N n u) (y : Kb) : ∃ O : Set Kb, O.Finite ∧ ∀ g ∈ G0 N n u P, g y ∈ O := by
  have hN : 0 < N := by have := P.three; omega
  have := alg (N := N) hN
  set q := minpoly (PowerParameterSubfield N) y with hq
  have q0 : q ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral y)
  refine ⟨q.rootSet Kb, q.rootSet_finite Kb, fun g hg => ?_⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨q0, ?_⟩
  have e : (g : Kb →+* Kb).comp (algebraMap (PowerParameterSubfield N) Kb) = algebraMap (PowerParameterSubfield N) Kb := by
    ext w
    exact apply_eq_self_of_mem_baseField P hg w.2
  have h1 := Polynomial.hom_eval₂ q (algebraMap (PowerParameterSubfield N) Kb) (g : Kb →+* Kb) y
  rw [e] at h1
  rw [aeval_def]
  have h2 : eval₂ (algebraMap (PowerParameterSubfield N) Kb) y q = 0 := minpoly.aeval _ _
  rw [h2, map_zero] at h1
  exact h1.symm

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma fin_range (P : Par N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) :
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
  rw [← h1, ← h2, conjResidualRep_apply, conjResidualRep_apply, hS _ _ r.2.choose.2 r'.2.choose.2 fun y hy =>
    congrFun (congrArg Subtype.val e) ⟨y, hy⟩]

def semilinearScalingHom (σ : Qb ≃+* Qb) (z : Qb) : Qb[X] →+* Qb[X] :=
  eval₂RingHom (C.comp (σ : Qb →+* Qb)) (C z * X)

lemma semilinearScaling_C (σ : Qb ≃+* Qb) (z c : Qb) : semilinearScalingHom σ z (C c) = C (σ c) := by simp [semilinearScalingHom]
lemma semilinearScaling_X (σ : Qb ≃+* Qb) (z : Qb) : semilinearScalingHom σ z X = C z * X := by simp [semilinearScalingHom]

def th (σ : Qb ≃+* Qb) {z : Qb} (hz : z ≠ 0) : Qb[X] ≃+* Qb[X] :=
  RingEquiv.ofRingHom (semilinearScalingHom σ z) (semilinearScalingHom σ.symm (σ.symm z⁻¹))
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
    have : (evalRingHom (0 : Qb)).comp (semilinearScalingHom σ' z) = (σ' : Qb →+* Qb).comp (evalRingHom 0) := by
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

lemma exists_mem_decompositionGroupAtPlace_over (P : Par N n u) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (σ : G) {a : ZMod N} {z : Qb}
    (ha : MemPowersMod N n u a) (hO : ActsOnRootsOfUnityByPow N σ a) (hz : z ^ N = 1) :
    ∃ s : G0 N n u P, s ∈ DecompositionGroupAtPlace N n u P p0 ∧ Over s.1 σ ∧ s.1 tt = kc z * tt := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    have : 0 < N := by have := P.three; omega
    simp [this.ne'] at hz
  obtain ⟨s, h1, h2, h3⟩ := ex_dec p0 σ hz0
  exact ⟨⟨s, σ, a, z, h1, ha, hO, hz, h2⟩, h3, h1, h2⟩

lemma g0_split (P : Par N n u) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (g : G0 N n u P) :
    ∃ s ∈ DecompositionGroupAtPlace N n u P p0, ∃ h ∈ DworkGeometricSubgroup₂ N n u P, g = s * h := by
  obtain ⟨σ, a, z, hσ, ha, hO, hz, ht⟩ := g.2
  obtain ⟨s, hs, h1, h2⟩ := exists_mem_decompositionGroupAtPlace_over P p0 σ ha hO hz
  refine ⟨s, hs, s⁻¹ * g, ⟨fun x => ?_, ?_⟩, by group⟩
  · show s.1⁻¹ (g.1 _) = _
    rw [hσ, ← h1]
    exact inv_ap _ _
  · show s.1⁻¹ (g.1 _) = _
    rw [ht, ← h2]
    exact inv_ap _ _

end DworkFamily.M.MonodromyDecompositionGroup
end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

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

lemma mem_gal_of_actsOnRootsOfUnityByPow₂ (P : Par N n u) {σ : G} {a : ZMod N} (ha : MemPowersMod N n u a) (hO : ActsOnRootsOfUnityByPow N σ a) :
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

lemma d_inj (P : Par N n u) {e : ZMod N} (he : IsUnit e) {ζ : Qb} (hζ : IsPrimitiveRoot ζ N) :
    Function.Injective fun i : Fin n => j ζ ^ (e * (u : ZMod N) ^ i.val).val := by
  have h0 : 0 < N := by have := P.three; omega
  haveI : NeZero N := ⟨h0.ne'⟩
  intro i i' h
  simp only at h
  rw [← map_pow, ← map_pow] at h
  have h1 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (j.injective h)
  have h2 := he.mul_left_cancel (ZMod.val_injective _ h1)
  exact Fin.ext (pow_injOn_Iio_orderOf (by simpa [P.ord] using i.2) (by simpa [P.ord] using i'.2) h2)

lemma genericFibreGL_val (A : GL (Fin n) (Ol p)) (i i' : Fin n) :
    (gn A).val i i' = algebraMap (Ol p) (Ql p) (A.val i i') := rfl

lemma v0_diag (P : Par N n u) (F : Fam N n u p j J) {σ : G} (hσ : σ ∈ Gal (K0 N n u))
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

lemma v0_comm (P : Par N n u) (F : Fam N n u p j J) {σ σ' : G} (hσ : σ ∈ Gal (K0 N n u))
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
  rw [genericFibreGL_val, genericFibreGL_val] at this
  exact this

lemma reductionGL_comm {A B : GL (Fin n) (Ol p)} (h : A * B = B * A) : rd A * rd B = rd B * rd A := by
  rw [← map_mul, ← map_mul, h]

lemma conjResidualRep_decomposition_eq_reduction (P : Par N n u) (F : Fam N n u p j J) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)}
    (h0 : IsAdaptedBasisAtZero F p0 X0) {s : G0 N n u P} (hs : s ∈ DecompositionGroupAtPlace N n u P p0) {σ : G} {z : Qb} (h1 : Over s.1 σ)
    (h2 : s.1 tt = kc z * tt) : rr P F X0 s = rd (F.V0 σ z) := by
  rw [conjResidualRep_apply, h0 s.1 σ z s.2 ⟨hs, fun c _ => h1 c⟩ h2]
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
def N1 (P : Par N n u) {a : Qb} (p0 : MoretBaillyTheory.PlaceOverPoint₂ a) : Subgroup (DecompositionGroupAtPlace N n u P p0) where
  carrier := {g | ∀ z : Qb, z ^ N = 1 → g.1.1 (kc z) = kc z}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh z hz := by
    show g.1.1 (h.1.1 _) = _
    rw [hh z hz, hg z hz]
  inv_mem' {g} hg z hz := by
    show g.1.1⁻¹ _ = _
    conv_lhs => rw [← hg z hz]
    exact inv_ap _ _

lemma act (P : Par N n u) {g : GK} (hg : g ∈ G0 N n u P) :
    ∃ a : ZMod N, ∀ w : Qb, w ^ N = 1 → g (kc w) = kc (w ^ a.val) := by
  obtain ⟨σ, a, z, hσ, -, hO, -, -⟩ := hg
  exact ⟨a, fun w hw => by rw [hσ, hO w hw]⟩

lemma comm_mu (P : Par N n u) {x y : GK} (hx : x ∈ G0 N n u P) (hy : y ∈ G0 N n u P) {w : Qb}
    (hw : w ^ N = 1) : x (y (kc w)) = y (x (kc w)) := by
  have h0 : 0 < N := by have := P.three; omega
  obtain ⟨a, ha⟩ := act P hx
  obtain ⟨b, hb⟩ := act P hy
  have pw : ∀ c : ℕ, (w ^ c) ^ N = 1 := fun c => by rw [← pow_mul, mul_comm, pow_mul, hw, one_pow]
  rw [hb w hw, ha _ (pw _), ha w hw, hb _ (pw _), ← pow_val hw b a h0, ← pow_val hw a b h0, mul_comm]

lemma mu_stable (P : Par N n u) {x : GK} (hx : x ∈ G0 N n u P) {w : Qb} (hw : w ^ N = 1) :
    ∃ w' : Qb, w' ^ N = 1 ∧ x (kc w) = kc w' := by
  obtain ⟨a, ha⟩ := act P hx
  exact ⟨w ^ a.val, by rw [← pow_mul, mul_comm, pow_mul, hw, one_pow], ha w hw⟩

lemma comm_mem (P : Par N n u) {a : Qb} (p0 : MoretBaillyTheory.PlaceOverPoint₂ a) (x y : DecompositionGroupAtPlace N n u P p0) :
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

lemma t_solv (P : Par N n u) (F : Fam N n u p j J) {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)}
    (h0 : IsAdaptedBasisAtZero F p0 X0) : Group.IsSolvable ((DecompositionGroupAtPlace N n u P p0).map (rr P F X0)) := by
  refine solv ((rr P F X0).subgroupMap _) ((rr P F X0).subgroupMap_surjective _) (N1 N n u P p0)
    (comm_mem P p0) fun x hx y hy => Subtype.ext ?_
  have key : ∀ x ∈ N1 N n u P p0, ∃ (σ : G) (z : Qb), σ ∈ Gal (K0 N n u) ∧
      (∀ w : Qb, w ^ N = 1 → σ w = w) ∧ z ^ N = 1 ∧ rr P F X0 x.1 = rd (F.V0 σ z) := by
    intro x hx
    obtain ⟨σ, a, z, hσ, ha, hO, hz, ht⟩ := x.1.2
    exact ⟨σ, z, mem_gal_of_actsOnRootsOfUnityByPow₂ P ha hO, fun w hw => constant_inj (by rw [← hσ, hx w hw]), hz,
      conjResidualRep_decomposition_eq_reduction P F h0 x.2 hσ ht⟩
  obtain ⟨σ, z, h1, h2, h3, h4⟩ := key x hx
  obtain ⟨σ', z', h1', h2', h3', h4'⟩ := key y hy
  show rr P F X0 x.1 * rr P F X0 y.1 = rr P F X0 y.1 * rr P F X0 x.1
  rw [h4, h4']
  exact reductionGL_comm (v0_comm P F h1 h1' h2 h2' h3 h3')

end DworkFamily.M.MonodromyDecompositionGroup
end
end
