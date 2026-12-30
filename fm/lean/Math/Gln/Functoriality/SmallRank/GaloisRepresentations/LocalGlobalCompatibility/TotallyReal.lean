import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyRealStatement
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.IntegralJInvariant
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.TateModule
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConstantTraceCosets
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.RankTwoParameters
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.PrescribedCompletion
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.LocalExactness
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.Restriction
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.SelfDualUnitary
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.UnramifiedPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
namespace LocalGlobalTotallyRealAssembly
variable {l : ℕ} [Fact l.Prime]

theorem trivialMonodromy_shift_iff {x : Pt} (c : ℝ) (φ : Par x) : NoN (SymmetricPowerDeduction.Loc.shift c φ) ↔ NoN φ := by
  unfold NoN SymmetricPowerDeduction.Loc.shift
  simp only [Multiset.forall_mem_map_iff]

theorem trivialMonodromy_of_unramified {x : Pt} {φ : Par x} (h : SymmetricPowerDeduction.Loc.Unr φ) : NoN φ := fun e he => (h e he).1

theorem normalizedParameter_eq_shift {m : ℕ} (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal) :
    π.normalizedTwistParameter P hP = SymmetricPowerDeduction.Loc.shift ((1 - (m : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π) :=
  (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal m (π.pt P hP) π.π).2.2.2.1

theorem keyStep (uf : TrivialMonodromyPotentiallyUnramified) (rp : ResPt) (un : RegularAlgebraicSelfDualUnitary) (sp : UnramifiedCompatibilityTotallyReal) (ch : WeilDeligneTraceCharacter) {m : ℕ} (π : AutomorphicRepresentationsGL.FC m) (hm : m.Prime)
    (hπ : π.IsRegularAlgebraicSelfDual) {ι : Ql l ≃+* ℂ} {r : Rep m (Ol l)} (a : IsAttachedSemisimple π l ι r) (P : Ideal Zb) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (N : Fld) (fN : FiniteDimensional ℚ N) (gN : GalOver π.k N)
    (hN : ∀ y : Pt, y.P = (π.pt P hP).P → (π.pt P hP).k ≤ y.k → Ine (π.pt P hP).P ⊓ Gal y.k ≤ Gal N →
      SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.resP (π.pt P hP) y 1 (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π)))
    {g : G} (hg : g ∈ (π.pt P hP).W) (hd : deg π.k P g < 0) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ ι (gen r g).val.trace = chP (π.pt P hP) (π.normalizedTwistParameter P hP) g ∧
      ∀ σ ∈ LocalInertiaGroup π.k P, σ ∈ Gal K → gen r σ = 1 := by
  haveI : IsTotallyReal π.k := hπ.1
  have hgi : g⁻¹ ∈ (π.pt P hP).W := inv_mem hg
  have hdeg : deg π.k P g⁻¹ = -deg π.k P g := deg_inv hg
  set d : ℕ := (deg π.k P g⁻¹).toNat with hd0
  have hdi : deg (π.pt P hP).k (π.pt P hP).P g⁻¹ = (d : ℤ) := by
    show deg π.k P g⁻¹ = _
    omega
  have dpos : 0 < d := by omega
  obtain ⟨gk, gc, -⟩ := TotallyRealModularity.TateModuleCompatibility.pos_deg hgi hdi
  obtain ⟨K, hkK, fK, trK, frK, -, iK⟩ := TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds π.k P g⁻¹ N d hP gk gc fN gN dpos
  haveI : NumberField K := { to_finiteDimensional := fK }
  haveI : IsTotallyReal K := trK
  obtain ⟨τK, raK, dK, w, res⟩ := CyclicBaseChange.automorphic_half_thmB0 m π.k K hkK π.π hm hπ.2.1 hπ.2.2
  have u := un π.k m π.π hm.pos hπ.2.1 hπ.2.2
  obtain ⟨u', hres⟩ := res u
  have e1 := rp π.k K hkK m hm.pos π.π τK u u' hres P hP
  have hu : SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τK) := by
    rw [e1]; exact hN (ptP K inferInstance P hP) rfl hkK iK
  have attK : AutomorphyLifting.E.IsAttachedHalfExponent τK ι (AutomorphyLifting.E.hf m) r := (AutomorphyLifting.E.HalfExponentBaseChange.baseChange_iff_isAttachedHalfExponent hm.pos a.1 τK hkK).1 ⟨hkK, hm.pos, w⟩
  have ssK : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff m l π.k K (gen r) fK hkK (AutomorphicRepresentationsGL.isRep_genericFibre a.1.1).1 a.2
  have wK := sp l m ι K τK r P hP hm.pos raK dK attK ssK hl hu
  have hT := normalizedParameter_eq_shift π P hP
  have wY : wdPar (ptP K inferInstance P hP) ι (fun g => (gen r g).val) =
      AutomorphicRepresentationsGL.resP (π.pt P hP) (ptP K inferInstance P hP) 1 (π.normalizedTwistParameter P hP) := by
    rw [wK, e1, hT, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.restrictParameter_shift]
  have hgy : g ∈ (ptP K inferInstance P hP).W := by
    have h1 : g⁻¹ ∈ (ptP K inferInstance P hP).W := Subgroup.subset_closure frK
    simpa using inv_mem h1
  have nonN : NoN (wdPar (ptP K inferInstance P hP) ι fun g => (gen r g).val) := by
    rw [wK]; exact (trivialMonodromy_shift_iff _ _).2 (trivialMonodromy_of_unramified hu)
  have repK : IsRep (Gal K) r := a.1.1.mono (Gal_anti hkK)
  have c1 := ch l m (ptP K inferInstance P hP) ι r repK hl nonN g hgy
  have ov : WeilDeligneTheory.Ov (π.pt P hP) (ptP K inferInstance P hP) 1 := ⟨hkK, one_mem _, by simp [ptP, AutomorphicRepresentationsGL.FC.pt, ptP]⟩
  refine ⟨K, fK, ?_, fun σ hσ hK => ?_⟩
  · rw [c1, wY, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over ov]
    simp [restrictConjCharacter, subgroupExtendByZero₃, hgy]
  · have U := (AutomorphicRepresentationsGL.weilDeligneFacts_holds.unr l m (ptP K inferInstance P hP) ι (gen r) hl
      ((AutomorphicRepresentationsGL.isRep_genericFibre repK).mono inf_le_right)).1 (by rw [wK]; exact AutomorphicRepresentationsGL.unr_shift.2 hu)
    exact U σ ⟨hσ.1, hK⟩

theorem localGlobalTotallyReal_of_unramifiedCompatibility (lo : LocalParameterFromTraces) (ch : WeilDeligneTraceCharacter) (uf : TrivialMonodromyPotentiallyUnramified) (rp : ResPt) (un : RegularAlgebraicSelfDualUnitary) (sp : UnramifiedCompatibilityTotallyReal) : LocalGlobalTrivialMonodromyTotallyReal := by
  intro m π l _ ι r hm hπ a P hP hl hN
  have hT := normalizedParameter_eq_shift π P hP
  have hN' : NoN (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π) := by
    refine (trivialMonodromy_shift_iff ((1 - (m : ℝ)) / 2) _).1 ?_
    rw [← hT]; exact hN
  obtain ⟨N, fN, gN, hNy⟩ := uf (π.pt P hP) (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π) hN'
  have dim : SymmetricPowerDeduction.Loc.parameterDim (π.normalizedTwistParameter P hP) = m := by
    rw [hT, TotallyRealModularity.TateModuleCompatibility.dimP_shift_eq]
    exact (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal m (π.pt P hP) π.π).2.2.2.2.1
  refine lo l m (π.pt P hP) ι r (π.normalizedTwistParameter P hP) a.1.1 hl dim hN
    (fun g hg hd => (keyStep uf rp un sp ch π hm hπ a P hP hl N fN gN hNy hg hd).choose_spec.2.1) ?_
  have ph := TotallyRealModularity.TateModuleCompatibility.weil'.phi (π.pt P hP)
  have hd : deg π.k P (Phi (π.pt P hP).k (π.pt P hP).P) < 0 := lt_of_eq_of_lt ph.2.1 (by norm_num)
  obtain ⟨K, fK, -, hK⟩ := keyStep uf rp un sp ch π hm hπ a P hP hl N fN gN hNy ph.1 hd
  exact ⟨K, fK, hK⟩

end LocalGlobalTotallyRealAssembly
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
namespace LocalGlobalCMAssembly
open LocalGlobalTotallyRealAssembly
variable {l : ℕ} [Fact l.Prime]

theorem keyCM (fc : ExistsCMFieldWithFrobenius) (sc : UnramifiedCompatibilityCM) (ch : WeilDeligneTraceCharacter) {m : ℕ} (π : AutomorphicRepresentationsGL.FC m) (hm : 0 < m)
    (hπ : π.IsRegularAlgebraicConjSelfDualCM) (bcc : BCc π) {ι : Ql l ≃+* ℂ} {r : Rep m (Ol l)} (a : IsAttachedSemisimple π l ι r) (P : Ideal Zb)
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (N : Fld) (fN : FiniteDimensional ℚ N) (gN : GalOver π.k N)
    (hN : ∀ y : Pt, y.P = (π.pt P hP).P → (π.pt P hP).k ≤ y.k → Ine (π.pt P hP).P ⊓ Gal y.k ≤ Gal N →
      SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.resP (π.pt P hP) y 1 (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π)))
    {g : G} (hg : g ∈ (π.pt P hP).W) (hd : deg π.k P g < 0) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ ι (gen r g).val.trace = chP (π.pt P hP) (π.normalizedTwistParameter P hP) g ∧
      ∀ σ ∈ LocalInertiaGroup π.k P, σ ∈ Gal K → gen r σ = 1 := by
  obtain ⟨cm, -⟩ := hπ
  have hgi : g⁻¹ ∈ (π.pt P hP).W := inv_mem hg
  have hdeg : deg π.k P g⁻¹ = -deg π.k P g := deg_inv hg
  set d : ℕ := (deg π.k P g⁻¹).toNat with hd0
  have hdi : deg (π.pt P hP).k (π.pt P hP).P g⁻¹ = (d : ℤ) := by
    show deg π.k P g⁻¹ = _
    omega
  have dpos : 0 < d := by omega
  obtain ⟨gk, gc, -⟩ := TotallyRealModularity.TateModuleCompatibility.pos_deg hgi hdi
  obtain ⟨K, nK, hkK, cmK, frK, iK⟩ := fc π.k P g⁻¹ N d hP gk gc fN gN dpos
  have fK : FiniteDimensional ℚ K := nK.to_finiteDimensional
  obtain ⟨τK, racK, bc, ex⟩ := bcc K hkK
  have e1 := ex P hP
  have hu : SymmetricPowerDeduction.Loc.Unr (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τK) := by
    rw [e1]; exact hN (ptP K inferInstance P hP) rfl hkK iK
  have attK : AutomorphyLifting.E.IsAttachedHalfExponent τK ι (AutomorphyLifting.E.hf m) r := (AutomorphyLifting.E.HalfExponentBaseChange.baseChange_iff_isAttachedHalfExponent hm a.1 τK hkK).1 bc
  have ssK : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff m l π.k K (gen r) fK hkK (AutomorphicRepresentationsGL.isRep_genericFibre a.1.1).1 a.2
  have wK := sc l m ι K τK r P hP hm racK attK ssK hl hu
  have hT := normalizedParameter_eq_shift π P hP
  have wY : wdPar (ptP K inferInstance P hP) ι (fun g => (gen r g).val) =
      AutomorphicRepresentationsGL.resP (π.pt P hP) (ptP K inferInstance P hP) 1 (π.normalizedTwistParameter P hP) := by
    rw [wK, e1, hT, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.restrictParameter_shift]
  have hgy : g ∈ (ptP K inferInstance P hP).W := by
    have h1 : g⁻¹ ∈ (ptP K inferInstance P hP).W := Subgroup.subset_closure frK
    simpa using inv_mem h1
  have nonN : NoN (wdPar (ptP K inferInstance P hP) ι fun g => (gen r g).val) := by
    rw [wK]; exact (trivialMonodromy_shift_iff _ _).2 (trivialMonodromy_of_unramified hu)
  have repK : IsRep (Gal K) r := a.1.1.mono (Gal_anti hkK)
  have c1 := ch l m (ptP K inferInstance P hP) ι r repK hl nonN g hgy
  have ov : WeilDeligneTheory.Ov (π.pt P hP) (ptP K inferInstance P hP) 1 := ⟨hkK, one_mem _, by simp [ptP, AutomorphicRepresentationsGL.FC.pt, ptP]⟩
  refine ⟨K, fK, ?_, fun σ hσ hK => ?_⟩
  · rw [c1, wY, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over ov]
    simp [restrictConjCharacter, subgroupExtendByZero₃, hgy]
  · have U := (AutomorphicRepresentationsGL.weilDeligneFacts_holds.unr l m (ptP K inferInstance P hP) ι (gen r) hl
      ((AutomorphicRepresentationsGL.isRep_genericFibre repK).mono inf_le_right)).1 (by rw [wK]; exact AutomorphicRepresentationsGL.unr_shift.2 hu)
    exact U σ ⟨hσ.1, hK⟩

theorem localGlobalCMCuspidalBaseChange_of_traceCharacter (lo : LocalParameterFromTraces) (ch : WeilDeligneTraceCharacter) (uf : TrivialMonodromyPotentiallyUnramified) (fc : ExistsCMFieldWithFrobenius) (sc : UnramifiedCompatibilityCM) : LocalGlobalTrivialMonodromyCMCuspidalBC := by
  intro m π l _ ι r hm hπ bcc a P hP hl hN
  have hT := normalizedParameter_eq_shift π P hP
  have hN' : NoN (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π) := by
    refine (trivialMonodromy_shift_iff ((1 - (m : ℝ)) / 2) _).1 ?_
    rw [← hT]; exact hN
  obtain ⟨N, fN, gN, hNy⟩ := uf (π.pt P hP) (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π) hN'
  have dim : SymmetricPowerDeduction.Loc.parameterDim (π.normalizedTwistParameter P hP) = m := by
    rw [hT, TotallyRealModularity.TateModuleCompatibility.dimP_shift_eq]
    exact (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal m (π.pt P hP) π.π).2.2.2.2.1
  refine lo l m (π.pt P hP) ι r (π.normalizedTwistParameter P hP) a.1.1 hl dim hN
    (fun g hg hd => (keyCM fc sc ch π hm hπ bcc a P hP hl N fN gN hNy hg hd).choose_spec.2.1) ?_
  have ph := TotallyRealModularity.TateModuleCompatibility.weil'.phi (π.pt P hP)
  have hd : deg π.k P (Phi (π.pt P hP).k (π.pt P hP).P) < 0 := lt_of_eq_of_lt ph.2.1 (by norm_num)
  obtain ⟨K, fK, -, hK⟩ := keyCM fc sc ch π hm hπ bcc a P hP hl N fN gN hNy ph.1 hd
  exact ⟨K, fK, hK⟩

end LocalGlobalCMAssembly
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility.WeilGroupTraceCharacter

theorem tr_map {m : ℕ} {E E' : Type} [Field E] [Field E'] (f : E →+* E') (A : Matrix (Fin m) (Fin m) E) :
    (A.map f).trace = f A.trace := by
  simp [Matrix.trace, map_sum]

theorem sum_tr {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} {p : Polynomial ℂ} (hp : Polynomial.aeval M p = 0)
    (X : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (M ^ (n + i) * X).trace = 0 := by
  have h := congrArg (fun Q => (Q * (M ^ n * X)).trace) hp
  simp only [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.zero_mul, Matrix.trace_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc, ← pow_add, add_comm n i]

theorem rec_zero {p : Polynomial ℂ} (h0 : p.coeff 0 ≠ 0) {u : ℕ → ℂ}
    (hu : ∀ n, ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u (n + i) = 0) (n0 : ℕ)
    (hz : ∀ n, n0 ≤ n → u n = 0) (n : ℕ) : u n = 0 := by
  have key : ∀ j n, n0 ≤ n + j → u n = 0 := by
    intro j
    induction j with
    | zero => intro n hn; exact hz n (by simpa using hn)
    | succ j ih =>
      intro n hn
      have e := hu n
      rw [Finset.sum_range_succ'] at e
      have z : ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) * u (n + (i + 1)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [ih (n + (i + 1)) (by omega), mul_zero]
      rw [z, zero_add, add_zero] at e
      exact (mul_eq_zero.1 e).resolve_left h0
  exact key n0 n (by omega)

theorem cpoly_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (h : M.det ≠ 0) : M.charpoly.coeff 0 ≠ 0 := by
  intro z
  apply h
  rw [Matrix.det_eq_sign_charpoly_coeff, z, mul_zero]

theorem seq_eq {m : ℕ} {M M' X Y : Matrix (Fin m) (Fin m) ℂ} (hM : M.det ≠ 0) (hM' : M'.det ≠ 0) (n0 : ℕ)
    (h : ∀ n, n0 ≤ n → (M ^ n * X).trace = (M' ^ n * Y).trace) : X.trace = Y.trace := by
  set p := M.charpoly * M'.charpoly
  have a : Polynomial.aeval M p = 0 := by simp [p, Matrix.aeval_self_charpoly]
  have b : Polynomial.aeval M' p = 0 := by simp [p, Matrix.aeval_self_charpoly]
  have c : p.coeff 0 ≠ 0 := by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero (cpoly_zero hM) (cpoly_zero hM')
  have e := rec_zero c (u := fun n => (M ^ n * X).trace - (M' ^ n * Y).trace) (fun n => by
      simp only [mul_sub, Finset.sum_sub_distrib, sum_tr a X n, sum_tr b Y n, sub_zero])
    n0 (fun n hn => sub_eq_zero.2 (h n hn)) 0
  have e' : (M ^ 0 * X).trace - (M' ^ 0 * Y).trace = 0 := e
  simpa using sub_eq_zero.1 e'

theorem tr_all {x : Pt} {m : ℕ} (A B : x.W →* Mat m ℂ)
    (h : ∀ w : x.W, deg x.k x.P w < 0 → (A w).trace = (B w).trace) (w : x.W) : (A w).trace = (B w).trace := by
  have := x.fd; have := x.max
  let F : x.W := ⟨Phi x.k x.P, (TotallyRealModularity.TateModuleCompatibility.weil'.phi x).1⟩
  have dF : deg x.k x.P F = -1 := (TotallyRealModularity.TateModuleCompatibility.weil'.phi x).2.1
  have dpow : ∀ n : ℕ, deg x.k x.P ((F ^ n * w : x.W) : G) = -n + deg x.k x.P w := fun n => by
    rw [Subgroup.coe_mul, Subgroup.coe_pow, TotallyRealModularity.TateModuleCompatibility.weil'.mul x _ (pow_mem F.2 n) _ w.2, ← zpow_natCast,
      deg_zpow F.2, dF]; ring
  have d0 : ∀ C : x.W →* Mat m ℂ, (C F).det ≠ 0 := fun C z => by
    have inv : C F * C F⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have := congrArg Matrix.det inv
    rw [Matrix.det_mul, z, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  refine seq_eq (d0 A) (d0 B) ((deg x.k x.P w).toNat + 1) fun n hn => ?_
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
  exact h _ (by rw [dpow]; omega)

theorem character_eq_of_trace_eq₂ {x : Pt} {m : ℕ} {A B : x.W →* Mat m ℂ} (h : ∀ w, (A w).trace = (B w).trace) : ch A = ch B := by
  funext g
  by_cases hg : g ∈ x.W
  · simp only [ch, subgroupExtendByZero_of_mem₂ _ hg, h]
  · simp only [ch, subgroupExtendByZero_of_not_mem _ hg]

theorem N0_of_unr {x : Pt} {m : ℕ} {r : G → Mat m ℂ} {V : WeilDeligneRep₂ x.k x.P ℂ m} (a : AlgebraicWeilDeligne r V) {K : Fld}
    (fK : FiniteDimensional ℚ K) (h : ∀ σ ∈ LocalInertiaGroup x.k x.P, σ ∈ Gal K → r σ = 1) : V.N = 0 := by
  obtain ⟨t, N₀, fN, e, ex⟩ := a.t
  have := fN; have := fK
  obtain ⟨σ, hσ, hσK, t0⟩ := ex (N₀ ⊔ K) inferInstance
  have e1 := (e σ hσ (Gal_anti le_sup_left hσK)).symm.trans (h σ hσ (Gal_anti le_sup_right hσK))
  have z := WeilDeligneTheory.exp_inj (V.nil.smul _) .zero (e1.trans IsNilpotent.exp_zero.symm)
  exact (smul_eq_zero_iff_right t0).1 z

end AutomorphyLifting.TrivialMonodromyCompatibility.WeilGroupTraceCharacter
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
open AutomorphyLifting.TrivialMonodromyCompatibility.WeilGroupTraceCharacter

theorem localParameterFromTraces_holds : LocalParameterFromTraces := by
  intro l m _ x ι r φ hrep hl hd hn htr hunr
  have := x.fd; have := x.max
  have hr : AutomorphicRepresentationsGL.IsRepQ x.D (gen r) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep).mono inf_le_right
  have aw := ((AutomorphicRepresentationsGL.Wf.wd_spec hl hr).awd).map ι.toRingHom
  obtain ⟨V', hV'⟩ := LocalCoefficients.Det.ex_wd (n := m) φ hd
  obtain ⟨K, fK, hK⟩ := hunr
  have N0 : ((wd x.k x.P fun g => (gen r g).val).map ι.toRingHom).N = 0 :=
    N0_of_unr aw fK fun σ hσ hσK => by simp [hK σ hσ hσK]
  have N0' : V'.N = 0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.N_iff V').2 (by rw [hV']; exact hn)
  show ((wd x.k x.P fun g => (gen r g).val).map ι.toRingHom).par = φ
  rw [← hV', WeilDeligneTheory.P.par_N0 _ N0, WeilDeligneTheory.P.par_N0 V' N0']
  congr 1
  refine character_eq_of_trace_eq₂ (tr_all _ _ fun w hw => ?_)
  have e1 : ((gen r w).val).map ι.toRingHom = _ := AutomorphicRepresentationsGL.Wf.eq_N0 aw N0 w
  have e2 : ι.toRingHom ((gen r w).val.trace) = ι ((gen r w).val.trace) := rfl
  rw [← e1, tr_map, e2, htr w w.2 hw]
  have := congrFun (WeilDeligneTheory.P.character_par V') (w : G)
  rw [hV', ch, subgroupExtendByZero_coe] at this
  exact this

theorem weilDeligneTraceCharacter_holds : WeilDeligneTraceCharacter := by
  intro l m _ x ι r hrep hl hn g hg
  have := x.fd; have := x.max
  have hr : AutomorphicRepresentationsGL.IsRepQ x.D (gen r) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep).mono inf_le_right
  have aw := ((AutomorphicRepresentationsGL.Wf.wd_spec hl hr).awd).map ι.toRingHom
  have N0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.N_iff _).2 hn
  have e1 : ((gen r g).val).map ι.toRingHom = _ := AutomorphicRepresentationsGL.Wf.eq_N0 aw N0 ⟨g, hg⟩
  show _ = chP x ((wd x.k x.P fun g => (gen r g).val).map ι.toRingHom).par g
  rw [WeilDeligneTheory.P.character_par, ch, subgroupExtendByZero_of_mem₂ _ hg, ← e1, tr_map]
  rfl

end AutomorphyLifting.TrivialMonodromyCompatibility

end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility.IrreducibleTrivialRestriction
theorem irrTriv {x : Pt} (c : BoundedIrreducibleWeilCharacter x.k x.P) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N → c.1 g = c.1 1 := by
  obtain ⟨n, ρ, ⟨N, fd, hN⟩, -, -, e⟩ := c.2
  refine ⟨N, fd, fun g hg hn => ?_⟩
  have m : g ∈ x.W := (weil.le x).1 hg
  have t : ρ ⟨g, m⟩ = 1 := hN ⟨g, m⟩ hg hn
  rw [e, ch, subgroupExtendByZero_of_mem₂ _ m, subgroupExtendByZero_of_mem₂ _ (one_mem _), t]
  exact congrArg Matrix.trace (map_one ρ).symm
end AutomorphyLifting.TrivialMonodromyCompatibility.IrreducibleTrivialRestriction
namespace AutomorphyLifting.TrivialMonodromyCompatibility
theorem trivialMonodromyPotentiallyUnramified_holds : TrivialMonodromyPotentiallyUnramified := by
  intro x φ hN
  choose Nf fdf hf using fun c : BoundedIrreducibleWeilCharacter x.k x.P => IrreducibleTrivialRestriction.irrTriv c
  obtain ⟨M, fM, -, hM⟩ := exists_big (fun e : φ.toFinset => Nf e.1.1.1) fun e => fdf _
  have := x.fd
  have : FiniteDimensional ℚ ↥(x.k ⊔ M) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨N, h1, h2, h3⟩ := exists_normal (x.k ⊔ M)
  refine ⟨N, h1, ⟨le_sup_left.trans h2, fun g _ h hh => h3 g h hh⟩, fun y hP hk hI => ?_⟩
  have o : Ov x y 1 := ⟨hk, one_mem _, by rw [one_smul, hP]⟩
  intro e he
  obtain ⟨b, hb, c, hc, rfl⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.res_mem he
  refine ⟨hN b hb, ?_⟩
  obtain ⟨n, -, B⟩ := b.1.1.isB (b := True)
  refine ClassFieldsTheory.G.unr_all (o.res weil B) (fun g hg => ?_) c hc
  have i1 : g ∈ Ine x.P := hP ▸ hg.1
  have m1 : g ∈ LocalInertiaGroup x.k x.P := ⟨i1, Gal_anti hk hg.2⟩
  have m2 : g ∈ Gal (Nf b.1.1) := hM ⟨b, Multiset.mem_toFinset.2 hb⟩
    (Gal_anti (le_sup_right.trans h2) (hI ⟨i1, hg.2⟩))
  rw [restrictConjCharacter_of_mem ((weil.le y).1 hg), inv_one, one_mul, mul_one, hf _ g m1 m2, B.one]
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
namespace NormalClosureGaloisOverSubfield

theorem galOver_normalClosure₂ {k N : Fld} (h : k ≤ N) : GalOver k (IntermediateField.normalClosure ℚ N Qb) := by
  have : Normal ℚ (IntermediateField.normalClosure ℚ N Qb) := normalClosure.normal ℚ N Qb
  have hm : ∀ (σ : G) (y : Qb), y ∈ IntermediateField.normalClosure ℚ N Qb →
      σ y ∈ IntermediateField.normalClosure ℚ N Qb := fun σ y hy => by
    rw [show σ y = algebraMap (IntermediateField.normalClosure ℚ N Qb) Qb
      (σ.restrictNormal (IntermediateField.normalClosure ℚ N Qb) (⟨y, hy⟩ : IntermediateField.normalClosure ℚ N Qb)) from
        (AlgEquiv.restrictNormal_commutes σ _ (⟨y, hy⟩ : IntermediateField.normalClosure ℚ N Qb)).symm]
    exact SetLike.coe_mem _
  refine ⟨h.trans (IntermediateField.le_normalClosure N), fun s _ t ht => mem_Gal.2 fun x hx => ?_⟩
  show s (t (s⁻¹ x)) = x
  rw [mem_Gal.1 ht _ (hm _ _ hx)]
  show (s * s⁻¹) x = x
  rw [mul_inv_cancel]; rfl

end NormalClosureGaloisOverSubfield

open NormalClosureGaloisOverSubfield in
theorem existsCMFieldWithFrobenius_holds : ExistsCMFieldWithFrobenius := by
  intro k _ _ P g N d hP hgk hg fN gN d0
  have := hP
  set kp := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k with hkp
  have kpk : kp ≤ k := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k
  set N' := IntermediateField.normalClosure ℚ N Qb with hN'
  have fN' : FiniteDimensional ℚ N' := inferInstance
  have gN' : GalOver kp N' := galOver_normalClosure₂ (kpk.trans gN.1)
  have NN' : Gal N' ≤ Gal N := Gal_anti (IntermediateField.le_normalClosure N)
  have e1 := PolarisedDeformation.b6b.residueCard_eq_pow_fd kpk hP
  set f := AutomorphicTensorProduct.fd kpk (PolarisedDeformation.pt k P hP).v with hf
  have q2 : 2 ≤ GaloisComparison.qq k P := GaloisComparison.two_le_residueCard₄ inferInstance hP
  have f0 : f ≠ 0 := by
    intro h0; rw [h0, pow_zero] at e1; omega
  have hg' : ∀ x : Zb, g • x - x ^ (GaloisComparison.qq kp P ^ (f * d)) ∈ P := by
    intro x; rw [pow_mul, ← e1]; exact hg x
  have d0' : 0 < f * d := Nat.mul_pos (Nat.pos_of_ne_zero f0) d0
  obtain ⟨Kp, preservesValuationOver, fKp, tKp, frKp, qKp, iKp⟩ :=
    TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds kp P g N' (f * d) hP (Gal_anti kpk hgk) hg' fN' gN' d0'
  rw [pow_mul, ← e1] at qKp
  have : FiniteDimensional ℚ Kp := fKp
  have : FiniteDimensional ℚ (Kp ⊔ k : Fld) := inferInstance
  have : NumberField (Kp ⊔ k : Fld) := nf _
  have cm : IsCMField (Kp ⊔ k : Fld) :=
    LocalLanglandsCorrespondence.fx.isCM_sup_real Kp k fun c hc => PolarisedDeformation.hf.tr_conj ⟨fKp, tKp⟩ hc
  have gK : g ∈ Gal (Kp ⊔ k : Fld) := mem_Gal_sup.2 ⟨frKp.1, hgk⟩
  have Q1 : 1 < GaloisComparison.qq k P ^ d := Nat.one_lt_pow d0.ne' (by omega)
  have qle : GaloisComparison.qq (Kp ⊔ k : Fld) P ≤ GaloisComparison.qq k P ^ d := PolarisedDeformation.ke.qq_le_of_smul_sub_pow_mem gK hg Q1
  have e2 := PolarisedDeformation.b6b.residueCard_eq_pow_fd (le_sup_left : Kp ≤ (Kp ⊔ k : Fld)) hP
  have q2K : 2 ≤ GaloisComparison.qq (Kp ⊔ k : Fld) P := GaloisComparison.two_le_residueCard₄ inferInstance hP
  have qge : GaloisComparison.qq Kp P ≤ GaloisComparison.qq (Kp ⊔ k : Fld) P := by
    rw [e2]
    refine Nat.le_self_pow (fun h0 => ?_) _
    rw [e2, h0, pow_zero] at q2K; omega
  have qe : GaloisComparison.qq (Kp ⊔ k : Fld) P = GaloisComparison.qq k P ^ d := le_antisymm qle (qKp ▸ qge)
  refine ⟨Kp ⊔ k, inferInstance, le_sup_right, cm, ⟨gK, fun x => ?_⟩, fun σ hσ => ?_⟩
  · show g • x - x ^ GaloisComparison.qq (Kp ⊔ k : Fld) P ∈ P
    rw [qe]; exact hg x
  · exact NN' (iKp ⟨hσ.1, (mem_Gal_sup.1 hσ.2).1⟩)

end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
theorem localGlobalTotallyReal_holds : LocalGlobalTrivialMonodromyTotallyReal := LocalGlobalTotallyRealAssembly.localGlobalTotallyReal_of_unramifiedCompatibility localParameterFromTraces_holds weilDeligneTraceCharacter_holds trivialMonodromyPotentiallyUnramified_holds resPt selfDualIsUnitary_holds unramifiedCompatibilityTotallyReal_holds
theorem localGlobalCMCuspidalBaseChange_holds : LocalGlobalTrivialMonodromyCMCuspidalBC := LocalGlobalCMAssembly.localGlobalCMCuspidalBaseChange_of_traceCharacter localParameterFromTraces_holds weilDeligneTraceCharacter_holds trivialMonodromyPotentiallyUnramified_holds existsCMFieldWithFrobenius_holds unramifiedCompatibilityCM_holds
end AutomorphyLifting.TrivialMonodromyCompatibility
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
set_option linter.unusedSimpArgs false
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace GlobalDeterminantCharacter
variable {n l : ℕ} [Fact l.Prime]
theorem loc_det {ι : Ql l ≃+* ℂ} {π : AutomorphicRepresentationsGL.FC n} {ω : AutomorphicRepresentationsGL.Hecke π.k} (c : π.π.IsCC ω) {r : Rep n (Ol l)}
    (hr : IsRep (Gal π.k) r) {P : Ideal Zb} {hP : P.IsMaximal} (hl : (l : Zb) ∉ P)
    (ne : WeilDeligneTheory.wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP) (w : (π.pt P hP).W) :
    ι (gen r w).val.det = (LocalCoefficients.twistByAbsTriangularPower π ω).loc (π.pt P hP).v (WeilDeligneTheory.weilReciprocityMap (π.pt P hP) w) := by
  obtain ⟨t, e⟩ := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wd_spec (x := π.pt P hP) hl (AutomorphicRepresentationsGL.isRep_genericFibre (hr.mono inf_le_right))).awd.w w
  have := LocalCoefficients.Det.det_weilDeligne_of_parT LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal π c P hP _ ne w
  beta_reduce at e ⊢
  rw [e, Matrix.det_mul, LocalCoefficients.Det.det_exp ((WeilDeligneTheory.WeilDeligneRep₂.nil _).smul t), mul_one]
  exact (RingHom.map_det ι.toRingHom _).trans this
theorem w_gal (x : WeilDeligneTheory.Pt) {g : G} (h : g ∈ x.W) : g ∈ Gal x.k := by
  have := x.fd; have := x.max
  exact (inf_le_right : AutomorphyLiftingStatement.loc x.k x.P ≤ Gal x.k) (WeilDeligneTheory.weilGroup_le_loc h)
theorem det_glob {ι : Ql l ≃+* ℂ} {π : AutomorphicRepresentationsGL.FC n} (hR : π.π.IsRegularAlgebraic) {ω : AutomorphicRepresentationsGL.Hecke π.k} (c : π.π.IsCC ω)
    {r : Rep n (Ol l)} (hr : IsRep (Gal π.k) r)
    (hA : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal, WeilDeligneTheory.wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP)
    (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (w : (π.pt P hP).W) :
    ι (gen r w).val.det = (LocalCoefficients.twistByAbsTriangularPower π ω).loc (π.pt P hP).v (WeilDeligneTheory.weilReciprocityMap (π.pt P hP) w) := by
  obtain ⟨a, wt⟩ := hR
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar _ _ (LocalCoefficients.Det.alg_twistByAbsTriangularPower wt c) ι
  have q := AutomorphicRepresentationsGL.isRep_genericFibre hr
  have key : ∀ g ∈ Gal π.k, ((ν g : Ol l) : Ql l) = (gen r g).val.det := fun g hg =>
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob ka.cheb π.fd hν.rc.1.2.2 (continuous_id.matrix_det.comp_continuousOn q.2)
      (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and hA (AutomorphicRepresentationsGL.ae_off l Fact.out)) fun Q m H φ hφ => by
        have m' : φ⁻¹ ∈ (π.pt Q m).W := inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
        exact ι.injective ((hν.rc.2 Q m H.2 ⟨_, m'⟩).trans (loc_det c hr H.2 (H.1 m) ⟨_, m'⟩).symm)) hg
  rw [← key _ (w_gal _ w.2)]
  exact hν.rc.2 P hP hl w
end GlobalDeterminantCharacter
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
theorem detEq : GaloisSquareCharacter.DetEq := by
  intro l _ ι π r hR hAt _ P hP hlP a b u v ea eb g hg
  obtain ⟨ω, c⟩ := π.π.exists_cc
  have hr : IsRep (Gal π.k) r := hAt.1.1
  have hA : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal,
      WeilDeligneTheory.wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP :=
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (LocalCoefficients.Det.ae_unr LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal π) (AutomorphicRepresentationsGL.ae_off l Fact.out)) fun Q _ H hQ =>
      AutomorphyLifting.TrivialMonodromyCompatibility.localGlobalTotallyReal_holds 3 π l ι r Nat.prime_three hR hAt Q hQ H.2 fun e he => ((H.1 hQ).2 e he).1
  let w : (π.pt P hP).W := ⟨g, hg⟩
  have G1 := GlobalDeterminantCharacter.det_glob hR.2.1 c hr hA P hP hlP w
  obtain ⟨t, e⟩ := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wd_spec (x := π.pt P hP) hlP (AutomorphicRepresentationsGL.isRep_genericFibre (hr.mono inf_le_right))).awd.w w
  have G2 : ι (gen r w).val.det =
      (((WeilDeligneTheory.wd (π.pt P hP).k (π.pt P hP).P fun g => (gen r g).val).map ι.toRingHom).ρ w).det := by
    beta_reduce at e ⊢
    rw [e, Matrix.det_mul, LocalCoefficients.Det.det_exp ((WeilDeligneTheory.WeilDeligneRep₂.nil _).smul t), mul_one]
    exact RingHom.map_det ι.toRingHom _
  have G3 := GlobalDeterminantCharacter.det_single _ a u _ ea w
  obtain ⟨V, eV⟩ := LocalCoefficients.Det.ex_wd (π.normalizedTwistParameter P hP) (LocalCoefficients.Det.dimP_parT LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal π P hP)
  have A1 := LocalCoefficients.Det.det_weilDeligne_of_parT LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal π c P hP V eV w
  have A2 := GlobalDeterminantCharacter.det_single _ b v V (eV.trans eb) w
  exact G3.symm.trans (G2.symm.trans (G1.trans (A1.symm.trans A2)))
end AutomorphyLifting.MonodromyCompatibility
end
end
