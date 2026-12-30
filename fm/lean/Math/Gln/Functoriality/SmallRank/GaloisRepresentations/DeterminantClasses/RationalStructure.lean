import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CongruentCaseStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.MonodromyElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.Curves.MoretBailly.PlaneModels
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Hypotheses

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q.FamilyRationalStructure
open DworkFamily DworkFamily.M

section lin
variable {n : ℕ} {K : Type} [Field K] (p f : ℕ) [Fact p.Prime] [CharP K p]

lemma pw (x : K) : x ^ (p ^ f) = iterateFrobenius K p f x := (iterateFrobenius_def p f x).symm

lemma fix_dot {B A : Matrix (Fin n) (Fin n) K} (hB : C.Fix (p ^ f) B) (hA : C.Fix (p ^ f) A) :
    (B * A).trace ^ (p ^ f) = (B * A).trace := by
  rw [pw]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum, map_mul, ← pw, hB _ _, hA _ _]

lemma fix_tr {A : Matrix (Fin n) (Fin n) K} (hA : C.Fix (p ^ f) A) : A.trace ^ (p ^ f) = A.trace := by
  rw [pw]
  simp only [Matrix.trace, Matrix.diag, map_sum, ← pw, hA _ _]

lemma one_add (v w : Fin n → K) (hv : ∀ i, v i ^ (p ^ f) = v i) (hw : ∀ i, w i ^ (p ^ f) = w i)
    (h0 : w ⬝ᵥ v = 0) (B : Matrix (Fin n) (Fin n) K) :
    C.Fix (p ^ f) (1 + Matrix.vecMulVec v w) ∧ (1 + Matrix.vecMulVec v w).det = 1 ∧
      (1 + Matrix.vecMulVec v w).trace = n ∧
      (B * (1 + Matrix.vecMulVec v w)).trace = B.trace + w ⬝ᵥ (B *ᵥ v) := by
  refine ⟨fun i j => ?_, ?_, ?_, ?_⟩
  · rw [pw]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, map_add, map_mul, ← pw, hv, hw]
    congr 1
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.one_apply_ne h]
      exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  · rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow, h0, add_zero]
  · rw [Matrix.trace_add, Matrix.trace_one, Matrix.trace_vecMulVec, dotProduct_comm, h0]
    simp
  · rw [mul_add, mul_one, Matrix.trace_add, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

lemma exA (hn : (n : K) ≠ 0) (B : Matrix (Fin n) (Fin n) K) (hB0 : B ≠ 0) :
    ∃ A : Matrix (Fin n) (Fin n) K, C.Fix (p ^ f) A ∧ A.det = 1 ∧ A.trace ≠ 0 ∧ (B * A).trace ≠ 0 := by
  have key : ∀ v w : Fin n → K, (∀ i, v i ^ (p ^ f) = v i) → (∀ i, w i ^ (p ^ f) = w i) → w ⬝ᵥ v = 0 →
      B.trace + w ⬝ᵥ (B *ᵥ v) ≠ 0 →
      ∃ A : Matrix (Fin n) (Fin n) K, C.Fix (p ^ f) A ∧ A.det = 1 ∧ A.trace ≠ 0 ∧ (B * A).trace ≠ 0 := by
    intro v w hv hw h0 hne
    obtain ⟨a, b, c, d⟩ := one_add p f v w hv hw h0 B
    exact ⟨_, a, b, by rw [c]; exact hn, by rw [d]; exact hne⟩
  have hz : (0 : K) ^ (p ^ f) = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hs1 : ∀ (i : Fin n) k, (Pi.single i (1 : K) : Fin n → K) k ^ (p ^ f) = (Pi.single i (1 : K) : Fin n → K) k := by
    intro i k
    by_cases h : k = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h, hz]
  by_cases ht : B.trace = 0
  swap
  · exact key 0 0 (fun _ => hz) (fun _ => hz) (by simp) (by simpa using ht)
  by_cases h1 : ∃ i j, i ≠ j ∧ B j i ≠ 0
  · obtain ⟨i, j, hij, hb⟩ := h1
    refine key (Pi.single i 1) (Pi.single j 1) (hs1 i) (hs1 j) ?_ ?_
    · simp [hij]
    · simpa [ht] using hb
  push Not at h1
  by_cases h2 : ∃ i j, B i i ≠ B j j
  · obtain ⟨i, j, hb⟩ := h2
    have hij : i ≠ j := fun h => hb (by rw [h])
    refine key (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 - Pi.single j 1) ?_ ?_ ?_ ?_
    · intro k
      simp only [Pi.add_apply]
      rw [pw, map_add, ← pw, ← pw, hs1, hs1]
    · intro k
      simp only [Pi.sub_apply]
      rw [pw, map_sub, ← pw, ← pw, hs1, hs1]
    · simp [hij, hij.symm]
    · simp [Matrix.mulVec_add, ht, h1 i j hij, h1 j i hij.symm]
      intro h
      exact hb (by linear_combination h)
  push Not at h2
  exfalso
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
  have hB : B = B i₀ i₀ • (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [h2 i i₀]
    · simp [Matrix.one_apply_ne h, h1 j i (Ne.symm h)]
  have : (n : K) * B i₀ i₀ = 0 := by
    rw [hB, Matrix.trace_smul, Matrix.trace_one] at ht
    simpa [mul_comm] using ht
  have hb0 : B i₀ i₀ = 0 := (mul_eq_zero.1 this).resolve_left hn
  exact hB0 (by rw [hB, hb0, zero_smul])
end lin

section fam
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)

lemma det_v0 (P : Par N n u) {z : Qb} (hz : z ^ N = 1) : (rd (F.V0 1 z)).val.det = 1 := by
  obtain ⟨e, he, hv⟩ := F.v0z
  have hN : NeZero N := ⟨by have := P.three; omega⟩
  have hsum : ∑ i : Fin n, (u : ZMod N) ^ i.val = 0 := by
    have h1 : IsUnit ((1 : ZMod N) - (u : ZMod N) ^ 1) :=
      P.unit 1 one_pos (by have := P.np.two_le; omega)
    rw [pow_one] at h1
    have h2 := mul_neg_geom_sum (u : ZMod N) n
    have h3 : (u : ZMod N) ^ n = 1 := by
      have := pow_orderOf_eq_one (u : ZMod N)
      rwa [P.ord] at this
    rw [h3, sub_self] at h2
    rw [Fin.sum_univ_eq_sum_range (fun i => (u : ZMod N) ^ i) n]
    exact (h1.mul_right_eq_zero).1 h2
  have hd : N ∣ ∑ i : Fin n, (e * (u : ZMod N) ^ i.val).val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    rw [← Finset.mul_sum, hsum, mul_zero]
  have h1 : (gn (F.V0 1 z)).val.det = 1 := by
    rw [hv z hz, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
    obtain ⟨m, hm⟩ := hd
    rw [hm, pow_mul, ← map_pow, hz, map_one, one_pow]
  have h2 : algebraMap (Ol p) (Ql p) (F.V0 1 z).val.det = 1 := by
    rw [← h1]
    exact RingHom.map_det _ _
  have h3 : (F.V0 1 z).val.det = 1 := by
    apply Subtype.ext
    exact h2
  show (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) (F.V0 1 z)).val.det = 1
  have : (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) (F.V0 1 z)).val.det =
      IsLocalRing.residue (Ol p) (F.V0 1 z).val.det := (RingHom.map_det _ _).symm
  rw [this, h3, map_one]

lemma conj_residualRep_fixed_frobenius (P : Par N n u) {f : ℕ} (hq : p ^ f ≡ 1 [MOD N]) (hnp : n < p) (Y : GL (Fin n) (kl p))
    (h1 : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ, C.Fix (p ^ f) ((μ : kl p) • (Y⁻¹.val * (F.rhob g).val * Y.val)))
    (h2 : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (F.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val))
    (g : GK) (hg : ScalesParameterByRootOfUnity N n u g) : C.Fix (p ^ f) (Y⁻¹.val * (F.rhob g).val * Y.val) := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have hn0 : 0 < n := P.np.pos
  have hnK : (n : kl p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd hn0 ((CharP.cast_eq_zero_iff (kl p) p n).1 h)) (by omega)
  obtain ⟨μ, hμ⟩ := h1 g hg
  set M := Y⁻¹.val * (F.rhob g).val * Y.val with hM
  have hMu : M = (Y⁻¹ * F.rhob g * Y).val := rfl
  have hμ0 : (μ : kl p) ≠ 0 := μ.ne_zero
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hB0 : (μ : kl p) • M ≠ 0 := by
    intro h
    have hM0 : M = 0 := (smul_eq_zero.1 h).resolve_left hμ0
    rw [hMu] at hM0
    exact (Y⁻¹ * F.rhob g * Y).ne_zero hM0
  obtain ⟨A, hAf, hAd, hAt, hBA⟩ := exA p f hnK _ hB0
  let AG : GL (Fin n) (kl p) := Matrix.GeneralLinearGroup.mkOfDetNeZero A (by rw [hAd]; exact one_ne_zero)
  have hAG : AG.val = A := rfl
  obtain ⟨k, hk, hinn⟩ := h2 AG hAf hAd
  obtain ⟨c, hc⟩ := C.InnerOuterScalars.sc1 hn0 (F.rhob k) (Y * AG * Y⁻¹) hinn
  have hki := C.InnerActionGeometricSubgroup.geo_inG0 P k hk
  have hgk : ScalesParameterByRootOfUnity N n u (g * k) := by
    obtain ⟨σ, a, z, ho, ha, hO, hz, ht⟩ := hg
    refine ⟨σ, a, z, fun x => ?_, ha, hO, hz, ?_⟩
    · show g (k (kc x)) = _
      rw [hk.1 x]; exact ho x
    · show g (k tt) = _
      rw [hk.2]; exact ht
  have t1 : (F.rhob k).val.trace = (c : kl p) * A.trace := by
    rw [hc, Matrix.trace_smul, smul_eq_mul]
    congr 1
    exact Matrix.trace_units_conj Y A
  have t2 : (F.rhob (g * k)).val.trace = (μ : kl p)⁻¹ * (c * ((μ : kl p) • M * A).trace) := by
    rw [F.mul g k hg hki, Units.val_mul, hc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have : ((F.rhob g).val * (Y * AG * Y⁻¹).val).trace = (M * A).trace := by
      rw [hM, ← hAG]
      show ((F.rhob g).val * (Y.val * AG.val * Y⁻¹.val)).trace = _
      rw [Matrix.mul_assoc (Y⁻¹.val * (F.rhob g).val), Matrix.mul_assoc Y⁻¹.val, Matrix.trace_mul_comm Y⁻¹.val]
      simp only [Matrix.mul_assoc]
    rw [this]
    field_simp
  have rk := F.ratG k hki f hq
  have rgk := F.ratG _ hgk f hq
  have tA := fix_tr p f hAf
  have tBA := fix_dot p f hμ hAf
  have hc1 : (c : kl p) ^ (p ^ f) = c := by
    rw [t1, mul_pow, tA] at rk
    exact mul_right_cancel₀ hAt rk
  have hμ1 : ((μ : kl p)⁻¹) ^ (p ^ f) = (μ : kl p)⁻¹ := by
    rw [t2, mul_pow, mul_pow, hc1, tBA] at rgk
    exact mul_right_cancel₀ (mul_ne_zero c.ne_zero hBA) rgk
  intro a b
  have e : M a b = (μ : kl p)⁻¹ * ((μ : kl p) • M) a b := by
    rw [Matrix.smul_apply, smul_eq_mul]; field_simp
  rw [e, mul_pow, hμ1, hμ a b]
end fam
end DworkFamily.Q.FamilyRationalStructure

namespace DworkFamily.Q
open DworkFamily DworkFamily.M

theorem familyDetClassTrivial_of_fermatDetIsNthPower (fermat_det_isNthPower : FermatDetIsNthPower) : FamilyDetClassTrivial := by
  intro N n u p f l _ _ jp jl Jp Jl Fp Fl L P hpN hnN hf hq hnp gr fd k0 cm hom
  obtain ⟨Y, h1, h2⟩ := gr.sl
  refine ⟨Y, h1, h2, ?_⟩
  intro g σ hov hσ hg
  obtain ⟨σ', a, z, ho', ha, hO, hz, ht⟩ := hg
  have e : σ' = σ := AlgEquiv.ext fun x => MoretBaillyTheory.SimpleRootsOfFibre.cH_injective _ _ ((ho' x).symm.trans (hov x))
  subst e
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 (0 : Qb)
  obtain ⟨X, hX⟩ := Fp.spec0 p0
  have hN0 : N ≠ 0 := by have := P.three; omega
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow hN0] at hz; exact zero_ne_one hz
  obtain ⟨s, hso, hst, hsd, -⟩ := MonodromyTraceIdentity.exists_decomposition_elt_scaling p0 σ' z hz0 (by simp)
  have hs : ScalesParameterByRootOfUnity N n u s := ⟨σ', a, z, hso, ha, hO, hz, hst⟩
  have hr := hX s σ' z hs hsd hst
  have hk : Geo (s⁻¹ * g) := MonodromyTraceIdentity.geo_of hso ho' hst ht
  have hki := C.InnerActionGeometricSubgroup.geo_inG0 P _ hk
  have hmul : Fp.rhob g = Fp.rhob s * Fp.rhob (s⁻¹ * g) := by
    rw [← Fp.mul s _ hs hki, mul_inv_cancel_left]
  have hM : Y⁻¹ * Fp.rhob g * (Fp.rhob (s⁻¹ * g))⁻¹ * Y = Y⁻¹ * Fp.rhob s * Y := by
    rw [hmul]; group
  have hK : σ' ∈ Gal (K0 N n u) := Gal_anti k0 hσ
  set z' : Qb := σ'⁻¹ z with hz'
  have hz'N : z' ^ N = 1 := by
    rw [hz', ← map_pow, hz, map_one]
  have hσz : σ' z' = z := by
    rw [hz']; exact AlgEquiv.apply_symm_apply σ' z
  have hv := Fp.v0mul σ' 1 1 z' hK (one_mem _) (one_pow _) hz'N
  rw [mul_one, one_mul, hσz, Fp.v0R σ' hK] at hv
  obtain ⟨x, hx1, hx2⟩ := fermat_det_isNthPower N n u p f jp Jp Fp L 1 P hpN hnN hf hq hnp fd k0 cm (one_mem _) one_ne_zero hom σ' hσ
  have hdet : (Fp.rhob s).val.det = x ^ n := by
    rw [hr, hv, hx2]
    have d1 := FamilyRationalStructure.det_v0 Fp P hz'N
    have e1 : rd (Fp.R 1 0 σ' * Fp.V0 1 z') = red (Fp.R 1 0) σ' * rd (Fp.V0 1 z') := map_mul _ _ _
    rw [e1]
    simp only [Units.val_mul, Matrix.det_mul, d1, mul_one]
    rw [mul_comm (X.val.det), mul_assoc]
    have : X.val.det * (X⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [this, mul_one]
  refine ⟨s⁻¹ * g, hk, 1, ?_, x, hx1, ?_⟩
  · rw [hM, Units.val_one, one_smul]
    exact FamilyRationalStructure.conj_residualRep_fixed_frobenius Fp P hq hnp Y h1 h2 s hs
  · rw [hM, Units.val_one, one_smul, ← hdet]
    simp only [Units.val_mul, Matrix.det_mul]
    have : Y.val.det * (Y⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [mul_comm, ← mul_assoc, this, one_mul]
end DworkFamily.Q
