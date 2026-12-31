import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.TraceIdentity
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.BrauerNesbitt
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.KummerCovers
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.M DworkFamily.DworkMonodromyAllRanks
namespace CharacterMultiplicityCount

theorem count_of_sum {H L α : Type} [Group H] [Field L] (X Y : Multiset α) (χ : α → H →* L)
    (hs : ∀ h, (X.map fun a => χ a h).sum = (Y.map fun a => χ a h).sum) (m : H →* L) :
    (((X.map χ).count m : ℕ) : L) = ((Y.map χ).count m : ℕ) := by
  set X' := X.map χ with hX'
  set Y' := Y.map χ with hY'
  set S := (X' + Y').toFinset with hS
  have key : ∀ (Z : Multiset (H →* L)), Z.toFinset ⊆ S → ∀ h,
      (Z.map fun m => m h).sum = ∑ m ∈ S, (Z.count m : L) * m h := by
    intro Z hZ h
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    refine Finset.sum_subset hZ fun m _ hm => ?_
    rw [Multiset.count_eq_zero_of_notMem (by simpa using hm)]
    simp
  have hsX : X'.toFinset ⊆ S := fun m hm => by
    rw [hS, Multiset.mem_toFinset, Multiset.mem_add]; exact Or.inl (by simpa using hm)
  have hsY : Y'.toFinset ⊆ S := fun m hm => by
    rw [hS, Multiset.mem_toFinset, Multiset.mem_add]; exact Or.inr (by simpa using hm)
  have li := linearIndependent_iff'.1 (linearIndependent_monoidHom H L) S
    (fun m => (X'.count m : L) - (Y'.count m : L)) (by
      funext h
      have h1 := key X' hsX h
      have h2 := key Y' hsY h
      have h3 : (X'.map fun m => m h).sum = (Y'.map fun m => m h).sum := by
        rw [hX', hY', Multiset.map_map, Multiset.map_map]; exact hs h
      rw [h1, h2] at h3
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Pi.zero_apply, h3, sub_self])
  by_cases hm : m ∈ S
  · exact sub_eq_zero.1 (li m hm)
  · rw [Multiset.count_eq_zero_of_notMem fun h => hm (hsX (by simpa using h)),
      Multiset.count_eq_zero_of_notMem fun h => hm (hsY (by simpa using h))]

end CharacterMultiplicityCount

def CharacterMultiplicityAgreementModP : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) (X Y : Multiset (G → (kl p)ˣ)),
  FiniteDimensional ℚ M → (∀ θ ∈ X + Y, IsHom (Gal M) θ ∧ Sm (Gal M) θ) →
  (∃ B : Finset ℕ, ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq M P).Prime → IsFrob M P φ →
    (X.map fun θ => ((θ φ : (kl p)ˣ) : kl p)).sum = (Y.map fun θ => ((θ φ : (kl p)ˣ) : kl p)).sum) →
  ∀ θ₀ ∈ X + Y, ((Multiset.card (X.filter fun θ => ∀ g ∈ Gal M, θ g = θ₀ g) : ℕ) : kl p) =
    ((Multiset.card (Y.filter fun θ => ∀ g ∈ Gal M, θ g = θ₀ g) : ℕ) : kl p)

theorem characterMultiplicityAgreementModP_holds : CharacterMultiplicityAgreementModP := by
  intro p _ M X Y hM hθ hex θ₀ h₀
  have hs := MonodromyResidueSums.sums PolarisedDeformation.hu.cheb p M X Y hM hθ hex
  have hc := CharacterMultiplicityCount.count_of_sum (H := Gal M) (L := kl p) X Y (MonodromyResidueSums.res (Gal M)) (fun h => by
    rw [Multiset.map_congr rfl fun θ hm => MonodromyResidueSums.res_apply (Gal M)
        (hθ θ (Multiset.mem_add.2 (Or.inl hm))).1 h,
      Multiset.map_congr (t := Y) rfl fun θ hm => MonodromyResidueSums.res_apply (Gal M)
        (hθ θ (Multiset.mem_add.2 (Or.inr hm))).1 h]
    exact hs h h.2) (MonodromyResidueSums.res (Gal M) θ₀)
  have key : ∀ Z : Multiset (G → (kl p)ˣ), (∀ θ ∈ Z, IsHom (Gal M) θ) →
      (Z.map (MonodromyResidueSums.res (Gal M))).count (MonodromyResidueSums.res (Gal M) θ₀) =
        Multiset.card (Z.filter fun θ => ∀ g ∈ Gal M, θ g = θ₀ g) := by
    intro Z hZ
    rw [Multiset.count_map]
    congr 1
    refine Multiset.filter_congr fun θ hm => ?_
    constructor
    · intro e g hg
      have h1 := DFunLike.congr_fun e ⟨g, hg⟩
      rw [MonodromyResidueSums.res_apply _ (hθ θ₀ h₀).1, MonodromyResidueSums.res_apply _ (hZ θ hm)] at h1
      exact (Units.ext h1).symm
    · intro e
      refine MonoidHom.ext fun h => ?_
      rw [MonodromyResidueSums.res_apply _ (hθ θ₀ h₀).1, MonodromyResidueSums.res_apply _ (hZ θ hm), e h h.2]
  rw [key X fun θ hm => (hθ θ (Multiset.mem_add.2 (Or.inl hm))).1,
    key Y fun θ hm => (hθ θ (Multiset.mem_add.2 (Or.inr hm))).1] at hc
  exact hc

def DworkTraceIdentitySmallPrime : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)), IsDworkParameterAnyRank N n u → ¬ p ∣ 2 * N → IsAdaptedBasisAtZero F p0 X0 →
  (∀ g, Geo g → IsDiagonalGL (X0⁻¹ * F.rhob g * X0)) →
  ∃ (θ : Fin n → G → (kl p)ˣ) (e : Fin n → ZMod N) (b : Fin n → ZMod (2 * N)) (B : Finset ℕ),
    (∀ i, IsHom (Gal (cyc N)) (θ i) ∧ Sm (Gal (cyc N)) (θ i) ∧ e i ≠ 0 ∧
      ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal (cyc N), ((θ i g * θ i (c * g * c⁻¹) : (kl p)ˣ) : kl p) * om p g ^ (N - 2) = 1) ∧
    ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (cyc N) P).Prime → IsFrob (cyc N) P φ →
      ∀ s ∈ FQx P (GaloisComparison.qq (cyc N) P), s ≠ 1 →
        rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
          ∑ i, ((θ i φ⁻¹ : (kl p)ˣ) : kl p) * rs p (j (chr N P (GaloisComparison.qq (cyc N) P) s)) ^ (e i).val *
            rs p (j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))) ^ (b i).val


open DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank in
theorem dworkTraceIdentitySmallPrime_of_kummer (kum : KummerCoversOfLine) : DworkTraceIdentitySmallPrime := by
  intro N n u p _ j J F p0 X0 hpar hp hat hgeo
  have c : Ctx F p0 X0 := ⟨hpar, hp, hat, hgeo⟩
  have hN0 := c.N0
  have hodd := hpar.odd
  have h2N : 0 < 2 * N := by omega
  haveI : NeZero N := ⟨hN0.ne'⟩
  haveI : NeZero (2 * N) := ⟨h2N.ne'⟩
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  obtain ⟨e, he, hv⟩ := F.v0z
  obtain ⟨y, hy, hy0, hyO, hπ⟩ := exists_y p0 hN0
  obtain ⟨b, hb⟩ := Lc_all c kum hy hy0 hyO hπ hv he
  refine ⟨Th F, fun i => -(e * (u : ZMod N) ^ i.val), fun i => -((b i : ℕ) : ZMod (2 * N)),
    {2, p} ∪ N.primeFactors, fun i => ⟨Th_hom F hpar c.pN he hv i, smooth_diagonalCharAtZero₂ F hpar i, ?_, ?_⟩, ?_⟩
  · exact neg_ne_zero.2 (he.mul ((u_unit hpar).pow _)).ne_zero
  · exact fun c' hc' g hg => Th_weight F hpar c.pN he hv i c' hc' g hg
  intro P φ hP hOff hQ hF s hs hs1
  have h2 : ((2 : ℕ) : Zb) ∉ P := hOff 2 (by simp) Nat.prime_two
  have hpP : (p : Zb) ∉ P := hOff p (by simp) Fact.out
  have hNP : (N : Zb) ∉ P := off_nat hP hN0 fun q hq hd =>
    hOff q (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, hd, hN0.ne'⟩)) hq
  obtain ⟨c₀, t₀, ht0, hinv, hne, hmk, hcP, h1P, hzN, hzchr, hyc⟩ := spec_data hodd hP hF hQ h2 hNP hs hs1
  have hσ : φ⁻¹ ∈ Gal (cyc N) := inv_mem hF.1
  obtain ⟨z, hzd⟩ : ∃ z, z = φ⁻¹ t₀ / t₀ := ⟨_, rfl⟩
  rw [← hzd] at hzN hzchr
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow hN0.ne'] at hzN; exact zero_ne_one hzN
  obtain ⟨p1⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 t₀
  obtain ⟨g, ho, ht, hd, hπ1⟩ := exists_decomposition_element_over p1 φ⁻¹ z hz0 (by rw [hzd]; field_simp)
  have hg : IsOverCyclotomicGaloisAnyRank N g := ⟨φ⁻¹, hσ, ho, z, hzN, ht⟩
  obtain ⟨X, hX⟩ := F.spec t₀ p1 ht0 hne
  have hX1 := hX g φ⁻¹ (Gm_G0 hpar hg) hd
  rw [hinv] at hX1
  have hyv : p1.O.valuation y = 1 := by
    refine val_root _ h2N hy ?_
    rw [one_sub_alg]
    refine val_pol p1 _ ?_
    simp only [eval_sub, eval_one, eval_pow, eval_X]
    exact sub_ne_zero.2 (Ne.symm hne)
  have hyO1 : y ∈ p1.O := (p1.O.valuation_le_one_iff _).1 hyv.le
  have hy1 : p1.π y ^ (2 * N) = 1 - t₀ ^ N := by
    rw [← pi_pow p1 hyO1, hy, one_sub_alg, (p1.pol _).2]
    simp
  obtain ⟨hc'1, hgy⟩ := kummerCocycle_spec₃ hN0 hy hy0 hg
  have hσy : φ⁻¹ (p1.π y) = ky y g * p1.π y := by
    rw [← hπ1 y hyO1, hgy, pi_mul p1 (constEmbedding_mem_valuationRing p1 _) hyO1, place_residue_constEmbedding]
  have hcchr := hyc _ _ hy1 hσy
  have hL := fun i => hb i g φ⁻¹ z (ky y g) hσ ho hzN ht hgy
  have hNdvd : GaloisComparison.qq (cyc N) P ≡ 1 [MOD N] :=
    ((Nat.modEq_iff_dvd' hQ.one_le).2 ((Dvd.intro_left 2 rfl).trans (Q_mod hodd hP hF hQ h2 hNP))).symm
  have hfr := F.frob (cyc N) (c₀ : Qb) 1 P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 φ 1 (TraceIdentityAnyRank.fd_cyc hN0) (K0_le N n u)
    (_root_.natCast_mem _ _) (one_mem _) hP hpP hNP ⟨(c₀ : Zb), 1, algebraicInteger_coe_natCast₂ c₀, algebraicInteger_coe_one₂, hcP, h1P, hmk, map_one _⟩ hF
    one_pos (by rwa [pow_one])
  rw [pow_one, pow_one] at hfr
  have hlhs : rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
      (F.rhob g).val.trace := by
    rw [map_mul, map_pow, map_neg, map_one, ← hfr]
    show rs p (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) _).val.trace = _
    rw [trace_red, hX1]
    show _ = (X.val * (red (F.R (c₀ : Qb) 1) φ⁻¹).val * (X⁻¹).val).trace
    exact (Matrix.trace_units_conj X _).symm
  rw [hlhs]
  have hsum : (F.rhob g).val.trace = ∑ i, (DiagonalMonodromyCharAnyRank F X0 i g : kl p) := by
    have h1 : (F.rhob g).val.trace = (X0⁻¹ * F.rhob g * X0).val.trace :=
      (Matrix.trace_units_conj' X0 _).symm
    rw [h1, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => (coe_diagonalEntryUnit₂ (Dgl_gm c hg) i).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc1 : chr N P (GaloisComparison.qq (cyc N) P) s ^ N = 1 := by rw [← hzchr, inv_pow, hzN, inv_one]
  have hc2 : chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s) ^ (2 * N) = 1 := by
    rw [← hcchr, inv_pow, hc'1, inv_one]
  have h1 : ((iu j z ^ (e * (u : ZMod N) ^ i.val).val : (kl p)ˣ) : kl p) =
      io j (chr N P (GaloisComparison.qq (cyc N) P) s) ^ (-(e * (u : ZMod N) ^ i.val)).val := by
    have := coe_rootReductionUnit_inv_pow₂ j hN0 hc1 (e * (u : ZMod N) ^ i.val).val
    have hz' : (chr N P (GaloisComparison.qq (cyc N) P) s)⁻¹ = z := by rw [← hzchr, inv_inv]
    rwa [ZMod.natCast_zmod_val, hz'] at this
  have h2 : ((iu j (ky y g) ^ b i : (kl p)ˣ) : kl p) =
      io j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s)) ^ (-((b i : ℕ) : ZMod (2 * N))).val := by
    have := coe_rootReductionUnit_inv_pow₂ j h2N hc2 (b i)
    have hz' : (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))⁻¹ = ky y g := by rw [← hcchr, inv_inv]
    rwa [hz'] at this
  rw [hL i, Units.val_mul, Units.val_mul, h1, h2]


end DworkFamily.FontaineMazurCoprimeCase

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.DworkTraceIdentitySmallPrimes
open DworkFamily.M DworkFamily.DworkMonodromyAllRanks DworkFamily.FontaineMazurCoprimeCase
namespace TraceIdentityDivisibility

open DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank in
theorem dvd_b {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} {F : Fam N n u p j J}
    {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)} (c : Ctx F p0 X0)
    (hC : ∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 → IsGeometricInertiaAt q g → F.rhob g = 1)
    {y : Kb} (hy : y ^ (2 * N) = 1 - tt ^ N) (hy0 : y ≠ 0) {e : ZMod N} {i : Fin n} {b : ℕ}
    (hb : ∀ (g : GK) (σ : G) (z c' : Qb), σ ∈ Gal (cyc N) → Over g σ → z ^ N = 1 →
      g tt = kc z * tt → g y = kc c' * y →
      DiagonalMonodromyCharAnyRank F X0 i g = Th F i σ * iu j z ^ (e * (u : ZMod N) ^ i.val).val * iu j c' ^ b) :
    2 * N ∣ b := by
  have hN0 := c.N0
  have h2N : 0 < 2 * N := by omega
  obtain ⟨p1⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 (1 : Qb)
  obtain ⟨w, hw⟩ : ∃ w : Kb, w ^ (2 * N) = tt - algebraMap Qb Kb 1 := IsAlgClosed.exists_pow_nat_eq _ h2N
  have hne : tt - algebraMap Qb Kb 1 ≠ 0 := fun h0 => by
    have := sub_eq_zero.1 h0
    exact transc (this ▸ isAlgebraic_algebraMap 1)
  have hw0 : w ≠ 0 := fun h0 => hne (by rw [← hw, h0, zero_pow h2N.ne'])
  have : NeZero (2 * N) := ⟨h2N.ne'⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (2 * N)
  obtain ⟨Gg, hG, hGs, hGw⟩ := tot p1 h2N hw hξ.pow_eq_one
  obtain ⟨v, hvdef⟩ : ∃ v, v = y / w := ⟨_, rfl⟩
  have hv : v ^ (2 * N) = algebraMap Qb[X] Kb (fq N) := by
    rw [hvdef, div_pow, hy, hw, ← cofactor_mul_sub_one_eq_one_sub_pow]
    exact mul_div_cancel_right₀ _ hne
  have hvv := val_root _ h2N hv (val_pol p1 _ (cofactor_eval_one_ne_zero hN0))
  have hfv : Gg v = v := fix_unit p1 hG hGs h2N hv (geo_pol hG _) hvv
  have hyv : y = v * w := by
    rw [hvdef]; field_simp
  have hact : Gg y = kc ξ * y := by
    calc Gg y = Gg (v * w) := by rw [← hyv]
      _ = v * (kc ξ * w) := by rw [map_mul, hfv, hGw]
      _ = kc ξ * (v * w) := by ring
      _ = _ := by rw [← hyv]
  have hrho : F.rhob Gg = 1 := hC 1 p1 Gg (one_pow N) ⟨⟨hGs, fun x _ => hG.1 x⟩, hG.2⟩
  have hL1 : DiagonalMonodromyCharAnyRank F X0 i Gg = 1 := by
    show diagonalEntryUnit₂ (X0⁻¹ * F.rhob Gg * X0) i = 1
    rw [hrho, mul_one, inv_mul_cancel, diagUnit_one]
  have hV : F.V0 1 1 = 1 := by
    have h1 : (1 : G) ∈ Gal (K0 N n u) := (Gal (K0 N n u)).one_mem
    have e' := F.v0mul 1 1 1 1 h1 h1 (one_pow _) (one_pow _)
    have e1 : (1 : G) * 1 = 1 := mul_one _
    have e2 : (1 : Qb) * (1 : G) 1 = 1 := by simp
    rw [e1, e2] at e'
    exact (left_eq_mul.1 e')
  have hTh : Th F i (1 : G) = 1 := by
    show diagonalEntryUnit₂ (rd (F.V0 1 1)) i = 1
    rw [hV, reductionGL_one₂, diagUnit_one]
  have hiu1 : iu j (1 : Qb) = 1 := by
    apply Units.ext
    rw [coe_rootReductionUnit₂ j one_pos (one_pow 1), rootReduction_one₂, Units.val_one]
  have h1 := hb Gg 1 1 ξ (one_mem _) hG.1 (one_pow N) (by rw [constEmbedding_one₂, one_mul]; exact hG.2) hact
  rw [hL1, hTh, hiu1, one_pow, one_mul, one_mul] at h1
  have h2 : io j ξ ^ b = 1 := by
    rw [← coe_rootReductionUnit₂ j h2N hξ.pow_eq_one, ← Units.val_pow_eq_pow_val, ← h1, Units.val_one]
  exact (isPrimitiveRoot_rootReduction₂ j h2N c.hp hξ).dvd_of_pow_eq_one _ h2

end TraceIdentityDivisibility

open DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank in
theorem dwork_trace_identity_zero : TrIdX0 := by
  intro N n u p _ j J F p0 X0 hpar hp hat hgeo hC
  have kum : KummerCoversOfLine := DworkFamily.M.kummer_covers_holds
  have c : Ctx F p0 X0 := ⟨hpar, hp, hat, hgeo⟩
  have hN0 := c.N0
  have hodd := hpar.odd
  have h2N : 0 < 2 * N := by omega
  have : NeZero N := ⟨hN0.ne'⟩
  have : NeZero (2 * N) := ⟨h2N.ne'⟩
  have : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  obtain ⟨e, he, hv⟩ := F.v0z
  obtain ⟨y, hy, hy0, hyO, hπ⟩ := exists_y p0 hN0
  obtain ⟨b, hb⟩ := Lc_all c kum hy hy0 hyO hπ hv he
  have hb0 : ∀ i, 2 * N ∣ b i := fun i => TraceIdentityDivisibility.dvd_b c hC hy hy0 (hb i)
  refine ⟨Th F, fun i => -(e * (u : ZMod N) ^ i.val), {2, p} ∪ N.primeFactors, fun i => ?_, ?_⟩
  · exact neg_ne_zero.2 (he.mul ((u_unit hpar).pow _)).ne_zero
  intro P φ hP hOff hQ hF s hs hs1
  have h2 : ((2 : ℕ) : Zb) ∉ P := hOff 2 (by simp) Nat.prime_two
  have hpP : (p : Zb) ∉ P := hOff p (by simp) Fact.out
  have hNP : (N : Zb) ∉ P := off_nat hP hN0 fun q hq hd =>
    hOff q (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, hd, hN0.ne'⟩)) hq
  obtain ⟨c₀, t₀, ht0, hinv, hne, hmk, hcP, h1P, hzN, hzchr, hyc⟩ := spec_data hodd hP hF hQ h2 hNP hs hs1
  have hσ : φ⁻¹ ∈ Gal (cyc N) := inv_mem hF.1
  obtain ⟨z, hzd⟩ : ∃ z, z = φ⁻¹ t₀ / t₀ := ⟨_, rfl⟩
  rw [← hzd] at hzN hzchr
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow hN0.ne'] at hzN; exact zero_ne_one hzN
  obtain ⟨p1⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 t₀
  obtain ⟨g, ho, ht, hd, hπ1⟩ := exists_decomposition_element_over p1 φ⁻¹ z hz0 (by rw [hzd]; field_simp)
  have hg : IsOverCyclotomicGaloisAnyRank N g := ⟨φ⁻¹, hσ, ho, z, hzN, ht⟩
  obtain ⟨X, hX⟩ := F.spec t₀ p1 ht0 hne
  have hX1 := hX g φ⁻¹ (Gm_G0 hpar hg) hd
  rw [hinv] at hX1
  have hyv : p1.O.valuation y = 1 := by
    refine val_root _ h2N hy ?_
    rw [one_sub_alg]
    refine val_pol p1 _ ?_
    simp only [eval_sub, eval_one, eval_pow, eval_X]
    exact sub_ne_zero.2 (Ne.symm hne)
  have hyO1 : y ∈ p1.O := (p1.O.valuation_le_one_iff _).1 hyv.le
  have hy1 : p1.π y ^ (2 * N) = 1 - t₀ ^ N := by
    rw [← pi_pow p1 hyO1, hy, one_sub_alg, (p1.pol _).2]
    simp
  obtain ⟨hc'1, hgy⟩ := kummerCocycle_spec₃ hN0 hy hy0 hg
  have hσy : φ⁻¹ (p1.π y) = ky y g * p1.π y := by
    rw [← hπ1 y hyO1, hgy, pi_mul p1 (constEmbedding_mem_valuationRing p1 _) hyO1, place_residue_constEmbedding]
  have hcchr := hyc _ _ hy1 hσy
  have hL := fun i => hb i g φ⁻¹ z (ky y g) hσ ho hzN ht hgy
  have hNdvd : GaloisComparison.qq (cyc N) P ≡ 1 [MOD N] :=
    ((Nat.modEq_iff_dvd' hQ.one_le).2 ((Dvd.intro_left 2 rfl).trans (Q_mod hodd hP hF hQ h2 hNP))).symm
  have hfr := F.frob (cyc N) (c₀ : Qb) 1 P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 φ 1 (TraceIdentityAnyRank.fd_cyc hN0) (K0_le N n u)
    (_root_.natCast_mem _ _) (one_mem _) hP hpP hNP ⟨(c₀ : Zb), 1, algebraicInteger_coe_natCast₂ c₀, algebraicInteger_coe_one₂, hcP, h1P, hmk, map_one _⟩ hF
    one_pos (by rwa [pow_one])
  rw [pow_one, pow_one] at hfr
  have hlhs : rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
      (F.rhob g).val.trace := by
    rw [map_mul, map_pow, map_neg, map_one, ← hfr]
    show rs p (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) _).val.trace = _
    rw [trace_red, hX1]
    show _ = (X.val * (red (F.R (c₀ : Qb) 1) φ⁻¹).val * (X⁻¹).val).trace
    exact (Matrix.trace_units_conj X _).symm
  rw [hlhs]
  have hsum : (F.rhob g).val.trace = ∑ i, (DiagonalMonodromyCharAnyRank F X0 i g : kl p) := by
    have h1 : (F.rhob g).val.trace = (X0⁻¹ * F.rhob g * X0).val.trace :=
      (Matrix.trace_units_conj' X0 _).symm
    rw [h1, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => (coe_diagonalEntryUnit₂ (Dgl_gm c hg) i).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc1 : chr N P (GaloisComparison.qq (cyc N) P) s ^ N = 1 := by rw [← hzchr, inv_pow, hzN, inv_one]
  have hc2 : chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s) ^ (2 * N) = 1 := by
    rw [← hcchr, inv_pow, hc'1, inv_one]
  have h1 : ((iu j z ^ (e * (u : ZMod N) ^ i.val).val : (kl p)ˣ) : kl p) =
      io j (chr N P (GaloisComparison.qq (cyc N) P) s) ^ (-(e * (u : ZMod N) ^ i.val)).val := by
    have := coe_rootReductionUnit_inv_pow₂ j hN0 hc1 (e * (u : ZMod N) ^ i.val).val
    have hz' : (chr N P (GaloisComparison.qq (cyc N) P) s)⁻¹ = z := by rw [← hzchr, inv_inv]
    rwa [ZMod.natCast_zmod_val, hz'] at this
  have h2 : ((iu j (ky y g) ^ b i : (kl p)ˣ) : kl p) =
      io j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s)) ^ (-((b i : ℕ) : ZMod (2 * N))).val := by
    have := coe_rootReductionUnit_inv_pow₂ j h2N hc2 (b i)
    have hz' : (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))⁻¹ = ky y g := by rw [← hcchr, inv_inv]
    rwa [hz'] at this
  have hz0 : ((b i : ℕ) : ZMod (2 * N)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hb0 i)
  rw [hz0, neg_zero, ZMod.val_zero, pow_zero] at h2
  rw [hL i, Units.val_mul, Units.val_mul, h1, h2, mul_one]


end DworkFamily.DworkTraceIdentitySmallPrimes

end
end
