import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp coE CP Hecke chC rhoB)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.CrystallineWeightTwist
open PadicHodge (localPullbackRep)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallineWeightTwist.side (I : SpectralInputs) (hMU : CharactersUnramifiedAtPlaces) (hEX : ExistsHeckeCharacter) (hRm : Rmf) (hCI : CrI) {E₀ : Fld} {M n : ℕ} {P : Cusp k (Fin (n + 1))}
    {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {S : Set (Pl k)} {r : Rep (n + 1) (Ol p)} (ev : Even M) (n0 : 0 < n) (nM : n ≤ M)
    (bl : IsLargeBaseField k E₀ (M + 1) p) (coh : Coh a P) (sph : SphIn P) (fS : S.Finite)
    (at' : AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r) (rmf : IsResiduallyMultiplicityFree (Gal k) r) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p)
    (hsph : (P.loc w).Sph) (hsp : UnitarySimilitudeShimura.SplitE E₀ w) (hfree : Free ι w) (t : CP k → ℤ)
    (ht : ∀ i, 0 ≤ a (coE i) (Fin.last n) + t i ∧ a (coE i) 0 + t i + n ≤ M) :
    PadicHodge.cris (n + 1) p k v.P r ∧ ∀ M', PadicHodge.deRhamWithHodgeTateWeights (n + 1) p k v.P r M' → ∀ j, PadicHodge.Ind j v.P → ∀ h ∈ M' j, ∀ i,
      (ι.toRingHom.comp (j.comp (algebraMap k Qb)) = coE i → 0 ≤ h + t i ∧ h + t i ≤ M) ∧
      (ι.toRingHom.comp (j.comp (algebraMap k Qb)) = ComplexEmbedding.conjugate (coE i) →
        0 ≤ h - t i + ((M : ℤ) - n) ∧ h - t i + ((M : ℤ) - n) ≤ M) := by
  have hN : 0 < n + 1 := Nat.succ_pos n
  have gl : BaseChangeAndInduction.Glob := AttachedGaloisRepresentation.i_gl I
  have unr : UnitaryLift.Unr k := bl.2.1.1.1
  obtain ⟨μ, R, hμ, hR, dj⟩ := hMU k unr {w, cP w}
  have wR : w ∉ R := fun h => Finset.disjoint_left.1 dj h (by simp)
  have cR : cP w ∉ R := fun h => Finset.disjoint_left.1 dj h (by simp)
  obtain ⟨ν, aν, hν, alν, a0, a1⟩ := ex_nu' ι hμ
  obtain ⟨P₁, P₂, -, cP₁, -, s1, -, sT⟩ := hEX k unr {w, cP w} (bt t) (bt_conjugate_eq_neg t)
  have e1 := eq_cusp_char P₁
  have wχ : (ch P₁).cusp.Wt (bt t) := e1 ▸ cP₁.2.2
  obtain ⟨θ, hθ⟩ := LocalCoefficients.rChar (ch P₁) _ (LocalCoefficients.alg_of_wt wχ) ι
  have hpv : (p : Zb) ∈ v.P := by
    have : (p : 𝓞 k) ∈ w.asIdeal := hw
    rw [v.ov, Ideal.mem_comap] at this
    simpa using this
  have coh' := (FurtherClosedImplications.Crystallinity₂.CrystallineWeightTwist.coh_tw hGA1) (AttachedGaloisRepresentation.strongMultiplicityOneSplit_holds I) hN coh cP₁
  have ac := UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev coh'.2.1 coh'.2.2
  obtain ⟨l, hl⟩ := AttachedGaloisRepresentation.exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i j => a (coE i) j + bt t (coE i) 0) (fun i => (coh'.2.2 _).1)
  have la : l.a = fun τ j => a τ j + bt t τ 0 := AttachedGaloisRepresentation.a_eq l.cj ac fun i => congrFun hl i
  have coh2 : Coh l.a (P.tw (ch P₁)) := by rw [la]; exact coh'
  have uP := coh.1
  have sph' : SphIn (P.tw (ch P₁)) := fun u hu => ((FurtherClosedImplications.Crystallinity₂.CrystallineWeightTwist.tw_sph hGA1) hN uP P₁ (sph u hu) (s1 u hu)).1
  let S₁ : Set (Pl k) := S ∪ R ∪ ovP k p ∪ {u | ¬ (P.loc u).Sph} ∪ {u | ¬ (P₁.loc u).Sph}
  have fS₁ : S₁.Finite := (((fS.union R.finite_toSet).union AttachedGaloisRepresentation.finite_placesOver₄).union (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl P hN)).union
    (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl P₁ Nat.one_pos)
  have rθ := CrystallineTwistLimits.rep_tw at'.1 (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hθ.ch)
  have at₂ : AtS ι E₀ S₁ (fun u => AutomorphicTensorProduct.sat ((P.tw (ch P₁)).loc u)) (TensorProductLifting.tw r θ) := by
    refine ⟨rθ, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.semisimple_of_scalar_multiple (fun g _ => ⟨((θ g : Ol p) : Ql p), fun h => (θ g).ne_zero (Subtype.ext h), gen_tw r θ g⟩) at'.2.1,
      fun u v' hu hs => ?_⟩
    have h1 : (P.loc u).Sph := not_not.1 fun h => hu (.inl (.inr h))
    have h2 : (P₁.loc u).Sph := not_not.1 fun h => hu (.inr h)
    have h3 : (p : Zb) ∉ v'.P := fun c => hu (.inl (.inl (.inr (by
      show (p : 𝓞 k) ∈ u.asIdeal
      rw [v'.ov, Ideal.mem_comap]
      simpa using c))))
    have h4 : u ∉ S := fun h => hu (.inl (.inl (.inl (.inl h))))
    have ur : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((ch P₁).loc u) := (AttachedGaloisRepresentation.sph_iff _ u).1 (e1 ▸ h2)
    show UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P (TensorProductLifting.tw r θ) (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) u (AutomorphicTensorProduct.sat ((P.tw (ch P₁)).loc u)))
    rw [((FurtherClosedImplications.Crystallinity₂.CrystallineWeightTwist.tw_sph hGA1) hN uP P₁ h1 h2).2]
    exact frob_tw (at'.2.2 u v' h4 hs) (CMHeckeCharacter.frob_w ι θ hθ.rc v'.max h3 v'.ov ur)
  have rmf' : IsResiduallyMultiplicityFree (Gal k) (TensorProductLifting.tw r θ) :=
    ((hRm p (n + 1) (Gal k) r at'.1.1).2.1 θ (TensorProductLifting.tw r θ) (fun g _ => TwistedDualForm.tw_val _ _ _)).1 rmf
  have atν := TwistedDualForm.attached_char_inv_mul_norm_half (E₀ := E₀) hν (S := S₁) (fun x hx => .inl (.inl (.inr hx))) (fun x hx => .inl (.inl (.inl (.inr hx)))) hR
  have wl : ∀ i j, wt l i j = a (coE i) j + t i := fun i j => by
    have := congrFun (congrFun hl i) j
    rwa [bt_coE_zero] at this
  have s1w : (P₁.loc w).Sph := (sT w (by simp)).1
  have box := hCI k p ι E₀ M n (P.tw (ch P₁)) l S₁ (TensorProductLifting.tw r θ) (TensorProductLifting.tw (TensorProductLifting.tw r θ) (ν ^ (M - n))) μ R ν ev n0 nM bl coh2 sph' fS₁
    at₂ rmf' hμ hR atν (fun g _ => TwistedDualForm.tw_val _ _ _) w v hw wR cR ((FurtherClosedImplications.Crystallinity₂.CrystallineWeightTwist.tw_sph hGA1) hN uP P₁ hsph s1w).1 hsp hfree (fun i _ => by
      have := ht i
      rw [wl, wl]
      omega)
  have alη := LocalCoefficients.Det.alg_mul (LocalCoefficients.alg_of_wt wχ) (alg_pow alν ((M - n : ℕ) : ℤ))
  obtain ⟨κ, hκ⟩ := LocalCoefficients.rChar _ _ alη ι
  have eκ := LocalCoefficients.Gal.rc_uniq hκ.rc (LocalCoefficients.Lift.rc_mul hθ.rc (rc_pow hν.rc (M - n)))
  have tw : IsTw (Gal k) κ r (TensorProductLifting.tw (TensorProductLifting.tw r θ) (ν ^ (M - n))) := fun g hg => by
    rw [TwistedDualForm.tw_val, TwistedDualForm.tw_val, smul_smul]
    congr 1
    refine Subtype.ext ?_
    simpa [mul_comm] using (eκ g hg).symm
  have urw : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((ch P₁).loc w) := (AttachedGaloisRepresentation.sph_iff _ w).1 (e1 ▸ s1w)
  have urη : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (((ch P₁).mul ((AttachedGaloisRepresentation.kap μ).pow ((M - n : ℕ) : ℤ))).loc w) := fun x hx => by
    rw [LocalCoefficients.Lift.mul_loc, LocalCoefficients.Lift.pow_loc, urw x hx, AttachedGaloisRepresentation.kap_unr (hR w wR) x hx, one_zpow, one_mul]
  have U := crystalline_of_twist (c := fun j => bt t (ι.toRingHom.comp (j.comp (algebraMap k Qb))) 0 +
    ((M - n : ℕ) : ℤ) * aν (ι.toRingHom.comp (j.comp (algebraMap k Qb)))) at'.1 (cris_r1_of_isRChar_of_Ur hκ v hpv urη)
    (LocalCoefficients.rChar_at_l hκ v.P v.max hpv).1 tw box
  refine ⟨U.1, fun M' hM j hj h hh i => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have := U.2 M' hM j hj h hh
    simp only [e, bt_coE_zero, a0, mul_zero, add_zero] at this
    exact this
  · have := U.2 M' hM j hj h hh
    simp only [e, bt_conjugate_coE_zero_eq_neg, a1, mul_one] at this
    rw [Nat.cast_sub nM] at this
    constructor <;> [have := this.1; have := this.2] <;> omega
end Crystallinity.CrystallineWeightTwist
namespace Crystallinity
open CrystallineWeightTwist
open PadicHodge (localPullbackRep)
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.crystallineOverBaseFieldOf_holds₂ : CrystallineOverBaseFieldOf := by
  intro I hMU hEX hRm hCI k _ _ p _ ι E₀ M n P a S r ev n0 bl coh hb sph fS at' rmf w v hw hsph hsp hfree
  have cj := UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev coh.2.1 coh.2.2
  have nM : n ≤ M := by
    obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
    have h1 := hb τ
    have h2 := (coh.2.2 τ).1 (Fin.zero_le (Fin.last n))
    omega
  have s1 := (FurtherClosedImplications.Crystallinity₂.CrystallineWeightTwist.side hGA1) I hMU hEX hRm hCI ev n0 nM bl coh sph fS at' rmf v hw hsph hsp hfree (fun i => -a (coE i) (Fin.last n))
    (fun i => by
      have := hb (coE i)
      constructor <;> omega)
  have s2 := (FurtherClosedImplications.Crystallinity₂.CrystallineWeightTwist.side hGA1) I hMU hEX hRm hCI ev n0 nM bl coh sph fS at' rmf v hw hsph hsp hfree (fun i => (M : ℤ) - n - a (coE i) 0)
    (fun i => by
      have := hb (coE i)
      constructor <;> omega)
  have hL := PadicHodge.local_admissibility_laws p
  have ex : ∀ j, ∃ Q, PadicHodge.Ind j v.P → PadicHodge.HasHT (PadicHodge.localGaloisComap j k v.P) (localPullbackRep j r) 1 Q := fun j => by
    by_cases hj : PadicHodge.Ind j v.P
    · obtain ⟨Q, -, hQ⟩ := (hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ (s1.1.2 j hj))).2 1
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose Q hQ using ex
  have dR : PadicHodge.deRhamWithHodgeTateWeights (n + 1) p k v.P r Q := ⟨s1.1.1, fun j hj => ⟨hL.cris_dR _ _ _ (s1.1.2 j hj), hQ j hj⟩⟩
  refine ⟨s1.1, Q, dR, fun j hj h hh => ?_⟩
  obtain ⟨i, e | e⟩ := TwistInfinitesimalCharacter.emb_cases' (ι.toRingHom.comp (j.comp (algebraMap k Qb)))
  · have A := (s1.2 Q dR j hj h hh i).1 e
    have B := (s2.2 Q dR j hj h hh i).1 e
    rw [e]
    constructor <;> omega
  · have A := (s1.2 Q dR j hj h hh i).2 e
    have B := (s2.2 Q dR j hj h hh i).2 e
    rw [e, cj (coE i) (Fin.last n), cj (coE i) 0, Fin.rev_last, Fin.rev_zero]
    constructor <;> omega
end Crystallinity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
namespace CrystallineTowerWeights
open ResidualFieldFrobenius
section bc
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction AutomorphicTensorProduct UnitaryTraceFormula.RamifiedTwistIsobaric
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.bCW (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (s σ η)
    (C : CycExt k k' 2 s σ η) (N : ℕ) (P : Cusp k (Fin N)) (hN : 0 < N) (rc : P.IsRegularAlgebraicConjSelfDual)
    (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraicConjSelfDual ∧ (∀ a, P.Wt a → P'.Wt fun φ => a (φ.comp (incl C.le))) ∧
      ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
      (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w) := by
  obtain ⟨v, hs, x, hx, hne⟩ := hv
  have I : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.Top.inn hGA1)
  have O : TotallyRealFunctoriality.Open := (ClosedImplications.AutomorphicImplications.T.op hGA1)
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  obtain ⟨a, ha⟩ := rc.1
  refine ⟨τ, ⟨⟨_, UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' ha⟩, UnitarySimilitudeShimura.SupercuspidalBaseChange.conjugateSelfDual_of_weakBaseChange C I hN un' W' rc.2⟩,
    fun b hb => UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' hb, fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.bcw {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {R T : Finset ℕ}
    {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} (q : IsQuadraticStep k R T X e k' m δ η) {N : ℕ} (hN : 0 < N)
    {Pi : Cusp k (Fin N)} (hRA : Pi.IsRegularAlgebraicConjSelfDual) (hT : ∀ l ∈ T, l.Prime)
    (hcov : ∀ w : AdelicSymplecticBasics.Pl k, ¬ (Pi.loc w).Sph → ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin N)), Pi'.IsRegularAlgebraicConjSelfDual ∧ (∀ a, Pi.Wt a → Pi'.Wt fun φ => a (φ.comp (incl h))) ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph →
      (Pi'.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi'.loc w) = (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und h w))).map (· ^ AutomorphicTensorProduct.fd h w) := by
  obtain ⟨s, σ, C⟩ := q.cyc
  obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
  have hv : (Pi.loc v).Sph := by
    by_contra hv
    obtain ⟨l, hl, hlv⟩ := hcov v hv
    have hlm : l ≠ m := fun h => q.pr.2 (h ▸ hl)
    have cop : Nat.Coprime l m := (Nat.coprime_primes (hT l hl) q.pr.1).2 hlm
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
    have h1 : (1 : 𝓞 k) ∈ v.asIdeal := by
      have h2 : (a : 𝓞 k) * (l : 𝓞 k) + (b : 𝓞 k) * (m : 𝓞 k) = 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hab
      rw [← h2]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hlv) (v.asIdeal.mul_mem_left _ hmv)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨P', h1, h0, h2⟩ := (FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.bCW hGA1) k k' s σ η C N Pi hN hRA ⟨v, hv, x, hx, hne⟩
  exact ⟨C.le, P', h1, h0, h2⟩
end bc
variable {p : ℕ} [Fact p.Prime]
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.exists_cusp_lift_preserving_spherical (hL : PlaceSplittingProperties) (hR : Rmf) (hT : ∀ l ∈ T, l.Prime) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k]
    [IsCMField k'] {R : Finset ℕ} {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} {Pi : Cusp k (Fin (n + 1))} {a}
    (S : Sw ι n r T Q Pi a) (q : IsQuadraticStep k R T X e k' m δ η) (kX : k ≤ X) (hX : ∀ g ∈ Gal X, red r g = 1) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin (n + 1))), Sw ι n r T Q Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph → (Pi'.loc w).Sph := by
  obtain ⟨h, Pi', h1, h0, hbc⟩ := (FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.bcw hGA1) q (Nat.succ_pos n) S.rc hT (S.cov hL)
  refine ⟨h, Pi', ⟨h1, h0 a S.wt, rep_mono S.rep h,
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff (n + 1) p k k' (gen r) inferInstance h (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen S.rep.1) S.ss,
    isResiduallyMultiplicityFree_of_disjoint hR S.rep.1 h kX S.rm q.dis hX, ?_, ?_⟩, fun w hw => (hbc w hw).1⟩
  · intro w v ho
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    obtain ⟨s1, f1⟩ := S.fr _ u (hu ▸ ho)
    obtain ⟨s2, e2⟩ := hbc w s1
    refine ⟨s2, ?_⟩
    rw [e2]
    exact frob_up h S.rep.1 v u hu (hu ▸ f1)
  · intro w v hv
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    exact (hbc w (S.sq _ u (hu.trans hv))).1
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.exists_real_quadratic_splitAt_of_primes {N : ℕ} (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hR : Rmf) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} {a} (S : Sw ι n r T Q Pi a) (hG : Gd k E₀ N p) (hS : SphIn Pi) (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∈ Q) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      Sw ι n r T Q Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ Gd k' E₀ N p ∧ SphIn Pi' ∧
      Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧ SplitAt Q k k' ∧ ∃ σ ∈ Gal k, σ ∉ Gal k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.rep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} T X fX gX hG.unr
  obtain ⟨hle, Pi', S', sp⟩ := (FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.exists_cusp_lift_preserving_spherical hGA1) hL hR hT S q gX.1 hX
  have hsa : SplitAt Q k k' := q.at' _ (q.spl p (by simp) Fact.out Q hQ hp)
  refine ⟨k', i1, i2, Pi', hle, S', ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩, ?_, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩, hsa, ?_⟩
  · exact fun w hw => sp w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))
  · by_contra hc
    push Not at hc
    have e := q.idx
    rw [Subgroup.relIndex_eq_one.2 hc] at e
    omega
end
end CrystallineTowerWeights
end Crystallinity
end
end
