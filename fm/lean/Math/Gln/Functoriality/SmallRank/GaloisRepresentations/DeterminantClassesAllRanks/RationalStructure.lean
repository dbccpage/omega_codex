import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.GaussSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.GeometricElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.RationalStructure

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.FamilyDetClassAnyRank
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.M DworkFamily.Q DworkFamily.Q.FamilyRationalStructure

section fam
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)

lemma det_reduction_V0_eq_one (P : IsDworkParameterAnyRank N n u) {z : Qb} (hz : z ^ N = 1) : (rd (F.V0 1 z)).val.det = 1 := by
  obtain ⟨e, he, hv⟩ := F.v0z
  have hN : NeZero N := ⟨by have := P.three; omega⟩
  have hsum : ∑ i : Fin n, (u : ZMod N) ^ i.val = 0 := by
    have h1 : IsUnit ((1 : ZMod N) - (u : ZMod N)) := P.unit1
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

lemma conj_monodromy_rational_any_rank (P : IsDworkParameterAnyRank N n u) {f : ℕ} (hq : p ^ f ≡ 1 [MOD N]) (hnp : n < p) (Y : GL (Fin n) (kl p))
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
  have hki := DworkFamily.DworkMonodromyAllRanks.GoursatStructureAnyRank.mem_groupZero_of_geometric P k hk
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

theorem family_detClass_trivial_of_fibre {N n u p f l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (P : IsDworkParameterAnyRank N n u)
    (hq : p ^ f ≡ 1 [MOD N]) (hnp : n < p) (gr : BigMonodromyGoursatFq Fp Fl (p ^ f)) (k0 : K0 N n u ≤ L)
    (detc : ∀ g ∈ Gal L, ∃ x : kl p, x ^ (p ^ f) = x ∧ x ^ n = (red (Fp.R 1 0) g).val.det) :
    FamSq Fp (p ^ f) L := by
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
  have hki := DworkFamily.DworkMonodromyAllRanks.GoursatStructureAnyRank.mem_groupZero_of_geometric P _ hk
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
  obtain ⟨x, hx1, hx2⟩ := detc σ' hσ
  have hdet : (Fp.rhob s).val.det = x ^ n := by
    rw [hr, hv, hx2]
    have d1 := det_reduction_V0_eq_one Fp P hz'N
    have e1 : rd (Fp.R 1 0 σ' * Fp.V0 1 z') = red (Fp.R 1 0) σ' * rd (Fp.V0 1 z') := map_mul _ _ _
    rw [e1]
    simp only [Units.val_mul, Matrix.det_mul, d1, mul_one]
    rw [mul_comm (X.val.det), mul_assoc]
    have : X.val.det * (X⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [this, mul_one]
  refine ⟨s⁻¹ * g, hk, 1, ?_, x, hx1, ?_⟩
  · rw [hM, Units.val_one, one_smul]
    exact conj_monodromy_rational_any_rank Fp P hq hnp Y h1 h2 s hs
  · rw [hM, Units.val_one, one_smul, ← hdet]
    simp only [Units.val_mul, Matrix.det_mul]
    have : Y.val.det * (Y⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [mul_comm, ← mul_assoc, this, one_mul]

def FamilyDetClassTrivialCoprime : Prop := ∀ (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld),
  IsDworkParameterAnyRank N n u → ¬ p ∣ N → Nat.Coprime n N → (Even n → 4 * n ^ 2 * (p - 1) ∣ p ^ f - 1) → 0 < f →
  p ^ f ≡ 1 [MOD N] → n < p → BigMonodromyGoursatFq Fp Fl (p ^ f) →
  FiniteDimensional ℚ L → K0 N n u ≤ L → PolarisedDeformation.CM (PolarisedDeformation.kp L) L →
  (∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) → FamSq Fp (p ^ f) L

theorem family_detClass_trivial_coprime (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) : FamilyDetClassTrivialCoprime := by
  intro N n u p f l _ _ jp jl Jp Jl Fp Fl L P hpN hco hev hf hq hnp gr fd k0 cm hom
  exact family_detClass_trivial_of_fibre Fp Fl L P hq hnp gr k0
    (DworkFamily.DeterminantClassAllRanks.fermat_det_isNthPower_any_rank cheb N n u p f jp Jp Fp L 1 P hpN hco hf hq hnp hev fd k0 cm (one_mem _) one_ne_zero hom)

lemma dvd_pow_sub_one_of_dworkParameterChoices {N n u p f a : ℕ} (ch : DworkFamily.FontaineMazurAllRanks.DworkParameterChoices N n u p f a) : 4 * n ^ 2 * (p - 1) ∣ p ^ f - 1 :=
  (Nat.mul_dvd_mul_left _ (by simpa using Nat.sub_dvd_pow_sub_pow p 1 a)).trans ch.pw

theorem famSq_of_dworkParameterChoices (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) {N n u p f a l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p}
    {jl : Qb →+* Ql l} {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld)
    (ch : DworkFamily.FontaineMazurAllRanks.DworkParameterChoices N n u p f a) (hq : p ^ f ≡ 1 [MOD N]) (hnp : n < p) (gr : BigMonodromyGoursatFq Fp Fl (p ^ f))
    (fd : FiniteDimensional ℚ L) (k0 : K0 N n u ≤ L) (cm : PolarisedDeformation.CM (PolarisedDeformation.kp L) L)
    (hom : ∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) : FamSq Fp (p ^ f) L :=
  family_detClass_trivial_coprime cheb N n u p f l jp jl Jp Jl Fp Fl L ch.par ch.pN ch.cop (fun _ => dvd_pow_sub_one_of_dworkParameterChoices ch) ch.f0 hq hnp gr fd k0 cm hom

def FermatDetIsNthPowerGeneral : Prop := ∀ (N n u p f : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (L : Fld) (c : Qb), IsDworkParameterAnyRank N n u → ¬ p ∣ N → ¬ n ∣ N → 0 < f → p ^ f ≡ 1 [MOD N] → n < p →
  FiniteDimensional ℚ L → K0 N n u ≤ L → PolarisedDeformation.CM (PolarisedDeformation.kp L) L → c ∈ PolarisedDeformation.kp L → c ≠ 0 →
  (∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  ∀ g ∈ Gal L, ∃ x : kl p, x ^ (p ^ f) = x ∧ x ^ n = (red (F.R c 0) g).val.det

theorem family_detClass_trivial_of_fermat_det (fermat_det_isNthPower : FermatDetIsNthPowerGeneral) : DworkFamilySquareClass := by
  intro N n u p f l _ _ jp jl Jp Jl Fp Fl L P hpN hnN hf hq hnp gr fd k0 cm hom
  exact family_detClass_trivial_of_fibre Fp Fl L P hq hnp gr k0
    (fermat_det_isNthPower N n u p f jp Jp Fp L 1 P hpN hnN hf hq hnp fd k0 cm (one_mem _) one_ne_zero hom)
end DworkFamily.ResidualMatchingAllRanks.FamilyDetClassAnyRank
