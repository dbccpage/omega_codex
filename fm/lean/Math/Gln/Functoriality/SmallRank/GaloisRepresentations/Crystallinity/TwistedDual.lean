import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.DefiniteGroupCongruences
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.PadicCharacter
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TransposeSemisimple
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.InvolutionAction
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.TwistedDualForm
theorem tw_val {m : ℕ} {A : Type} [CommRing A] (R : Rep m A) (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.tw R θ g).val = (θ g : A) • (R g).val := by
  have : ∀ M, (TensorProductLifting.dg (n := m) (fun _ => θ) g).val * M = (θ g : A) • M := fun M => by
    ext i j; simp [TensorProductLifting.diagonalCharacters_val₂]
  simp [TensorProductLifting.tw, this]
theorem irr_dual {F : Type} [Field F] {m : ℕ} {H : Subgroup G} {R R' : Rep m F} (hR : IsHom H R) (c : G → F)
    (hc : ∀ g, c g ≠ 0) (h : ∀ g, (R' g).val = c g • ((R g)⁻¹).valᵀ) (i : Irr H R) : Irr H R' := by
  intro V hV
  have st : ∀ g ∈ H, ∀ v ∈ V, (R g).valᵀ *ᵥ v ∈ V := fun g hg v hv => by
    have a := V.smul_mem (c g⁻¹)⁻¹ (hV g⁻¹ (inv_mem hg) v hv)
    rw [h, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ (hc _), one_smul, hR.inv hg, inv_inv] at a
    exact a
  let W : Submodule F (Fin m → F) :=
    { carrier := {x | ∀ v ∈ V, x ⬝ᵥ v = 0}
      add_mem' := fun {a b} ha hb v hv => by rw [add_dotProduct, ha v hv, hb v hv, add_zero]
      zero_mem' := fun v _ => zero_dotProduct v
      smul_mem' := fun c x hx v hv => by rw [smul_dotProduct, hx v hv, smul_zero] }
  have hW : ∀ g ∈ H, ∀ x ∈ W, (R g).val *ᵥ x ∈ W := fun g hg x hx v hv => by
    have := hx _ (st g hg v hv)
    rwa [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this
  rcases i W hW with e | e
  · right
    by_contra hne
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.2 hne)
    let x : Fin m → F := fun i => f fun j => if i = j then 1 else 0
    have key : ∀ v, f v = x ⬝ᵥ v := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ f v, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by simp [x, mul_comm]
    have xW : x ∈ W := fun v hv => by rw [← key]; exact hf hv
    rw [e] at xW
    have x0 : x = 0 := (Submodule.mem_bot F).1 xW
    exact f0 (LinearMap.ext fun v => by rw [key, x0]; simp)
  · left
    refine (Submodule.eq_bot_iff V).2 fun v hv => funext fun i => ?_
    have m : (Pi.single i 1 : Fin m → F) ∈ W := e ▸ Submodule.mem_top
    have := m v hv
    simpa using this
variable {N : ℕ} {p : ℕ} [Fact p.Prime]
theorem reduction_twistedDual (θ : G → (Ol p)ˣ) (r : Rep N (Ol p)) (g : G) :
    (red (UnitarySimilitudeShimura.SemisimpleMatrixFamilies.rd θ r) g).val = IsLocalRing.residue (Ol p) (θ g : Ol p) • ((red r g)⁻¹).valᵀ := by
  have e : (red r g)⁻¹ = Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) (r g)⁻¹ := (map_inv _ _).symm
  rw [e]
  ext i j
  simp only [red, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.rd, Matrix.GeneralLinearGroup.map_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, tw_val]
  rw [map_mul]
  rfl
theorem irreducible_reduction_twistedDual {H : Subgroup G} {θ : G → (Ol p)ˣ} {r : Rep N (Ol p)} (hr : IsRep H r) (h : Irr H (red r)) :
    Irr H (red (UnitarySimilitudeShimura.SemisimpleMatrixFamilies.rd θ r)) :=
  irr_dual hr.1.red _ (fun g => ((θ g).isUnit.map (IsLocalRing.residue (Ol p))).ne_zero) (reduction_twistedDual θ r) h
theorem natCast_qw_eq_ofReal_qv {k : Fld} [NumberField k] (w : Pl k) : ((UnitarySimilitudeShimura.qw w : ℕ) : ℂ) = ((SymplecticTransfer.qv w : ℝ) : ℂ) := by
  have : (UnitarySimilitudeShimura.qw w : ℕ) = Ideal.absNorm w.asIdeal := by
    rw [UnitarySimilitudeShimura.qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [this]
  simp [SymplecticTransfer.qv]
theorem dual_heckePoly {k : Fld} [NumberField k] [IsCMField k] (hN : 0 < N) (w : Pl k) (s : Multiset ℂ) :
    UnitarySimilitudeShimura.dualHeckePolynomial N (UnitarySimilitudeShimura.qw w) (NormalizedHeckePolynomial N w s) = NormalizedHeckePolynomial N w (s.map (·⁻¹)) := by
  have e : NormalizedHeckePolynomial N w s = ((s.map ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * ·)).map fun a => X - C a).prod := by
    rw [Multiset.map_map]; rfl
  have q0 : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  have sq : ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((N : ℂ) - 1) / 2) * ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((N : ℂ) - 1) / 2) =
      ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (N - 1) := by
    rw [← Complex.cpow_add _ _ q0, ← Complex.cpow_natCast, Nat.cast_sub hN]
    congr 1
    push_cast; ring
  have c0 : ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((N : ℂ) - 1) / 2) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, q0]
  rw [UnitarySimilitudeShimura.dualHeckePolynomial, e, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map, UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp, natCast_qw_eq_ofReal_qv]
  rw [← sq]
  congr 2
  by_cases a0 : a = 0
  · simp [a0]
  · field_simp
end Crystallinity.TwistedDualForm
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.TwistedDualForm
variable {k : Fld} [NumberField k] [IsCMField k] {N p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}
theorem frobenius_twistedDual {θ : G → (Ol p)ˣ} (hθ : ∀ g, eps p g ^ (N - 1) * ((θ g : Ol p) : Ql p) = 1) (hN : 0 < N)
    {r : Rep N (Ol p)} {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hl : (p : Zb) ∉ v.P) {s : Multiset ℂ}
    (F : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N w s)) : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P (UnitarySimilitudeShimura.SemisimpleMatrixFamilies.rd θ r) (UnitaryTraceFormula.NormalizedHeckePolynomial N w (s.map (·⁻¹))) := by
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have hθ1 := UnitarySimilitudeShimura.SemisimpleMatrixFamilies.theta_one hθ (LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia v.max hl hg.1)
    refine Units.ext ?_
    rw [UnitarySimilitudeShimura.SemisimpleMatrixFamilies.rd, AutomorphicRepresentationsGL.tw_val, hθ1]
    simp [LocalLiftingRing.dual, F.1 g hg]
  · have t : ι ((θ φ⁻¹ : Ol p) : Ql p) = ((UnitarySimilitudeShimura.qw w : ℕ) : ℂ) ^ (N - 1) := by
      rw [UnitarySimilitudeShimura.SemisimpleMatrixFamilies.theta_frob hθ, LocalLiftingRing.B.eps_frob v.max hl hφ, map_pow, map_natCast]
      simp only [GaloisComparison.qq, UnitarySimilitudeShimura.qw, v.ov]
    rw [UnitarySimilitudeShimura.SemisimpleMatrixFamilies.generic_twistedDual_val, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.charpoly_smul_inv_transpose_eq_dual ι _ _ (UnitarySimilitudeShimura.qw w) t, F.2 φ hφ, dual_heckePoly hN]
theorem coh_dual {P : Cusp k (Fin N)} (h : Coh 0 P) : Coh 0 P.dual := by
  refine ⟨h.1.dual, ?_, fun τ => ⟨fun a b _ => le_rfl, ?_⟩⟩
  · have e : P.cj (IsCMField.complexConj k).toRingEquiv = P.dual := h.2.1
    show P.dual.cj (IsCMField.complexConj k).toRingEquiv = P.dual.dual
    rw [Cusp.dual_dual, ← e]
    exact LatticeDatumTwistedDual.cuspConj_cuspConj P _ (fun a => IsCMField.complexConj_apply_apply _ a)
  · rw [CyclicBaseChange.A.UnitaryCuspFormDual.inf_dual, (h.2.2 τ).2, Multiset.map_map]
    have := TwistInfinitesimalCharacter.map_neg_rev_add_rho_eq (N := N) 0
    simpa [Function.comp] using this.symm
theorem ex_nu (ι : Ql p ≃+* ℂ) {μ : AutomorphicRepresentationsGL.Hecke k} (hμ : IsSplittingCharacter μ) : ∃ ν a, LocalCoefficients.IsRChar ι (AttachedGaloisRepresentation.kap μ) a ν := by
  have h := AttachedGaloisRepresentation.hasInfinityType_kappa hμ
  let a : (k →+* ℂ) → ℤ := AutomorphicRepresentationsGL.embeddingCases (fun _ => 0) (fun i => -(0 : AutomorphicRepresentationsGL.CP k → ℤ) i) (fun i => -(-1 : AutomorphicRepresentationsGL.CP k → ℤ) i)
  have al : LocalCoefficients.Alg (AttachedGaloisRepresentation.kap μ) a := LocalCoefficients.Gal.alg_of_loc (fun w => isEmptyElim w) fun w z => by
    have e1 : a w.1.embedding = -(0 : AutomorphicRepresentationsGL.CP k → ℤ) w := AutomorphicRepresentationsGL.embeddingCases_complex _ _ _ w
    have e2 : a (ComplexEmbedding.conjugate w.1.embedding) = -(-1 : AutomorphicRepresentationsGL.CP k → ℤ) w := AutomorphicRepresentationsGL.embeddingCases_conj _ _ _ w
    rw [e1, e2, neg_neg, neg_neg]
    exact (h w z)
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar _ a al ι
  exact ⟨ν, a, hν⟩
theorem sqrt_cpow (w : Pl k) : ((√(SymplecticTransfer.qv w : ℝ) : ℝ) : ℂ) = ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ w).le]
  norm_num
theorem attached_char_inv_mul_norm_half {μ : AutomorphicRepresentationsGL.Hecke k} {ν a} {E₀ : Fld} (hν : LocalCoefficients.IsRChar ι (AttachedGaloisRepresentation.kap μ) a ν) {S : Set (Pl k)} (hs : ovP k p ⊆ S)
    {R : Finset (Pl k)} (hR : (R : Set (Pl k)) ⊆ S) (hμ : UnrOff μ R) :
    AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν) := by
  refine AttachedGaloisRepresentation.attached_character (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hν.ch) (fun w v hw hu => ?_) hs fun w hw _ =>
    ⟨AttachedGaloisRepresentation.kap_unr (hμ w fun h => hw (hR h)), ?_⟩
  · refine CMHeckeCharacter.frob_w ι ν hν.rc v.max (fun c => hw ?_) v.ov hu
    show (p : 𝓞 k) ∈ w.asIdeal
    rw [v.ov, Ideal.mem_comap]
    simpa using c
  · rw [AttachedGaloisRepresentation.kap_unif, sqrt_cpow]
theorem nu_cris {μ : AutomorphicRepresentationsGL.Hecke k} {ν a} (hν : LocalCoefficients.IsRChar ι (AttachedGaloisRepresentation.kap μ) a ν) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w)
    (hp : (p : Zb) ∈ v.P) (hu : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((AttachedGaloisRepresentation.kap μ).loc w)) : PadicHodge.cris 1 p k v.P (r1 ν) := by
  have e : w = (AutomorphicRepresentationsGL.ptk k v.P v.max).v := IsDedekindDomain.HeightOneSpectrum.ext (v.ov.trans (AutomorphicRepresentationsGL.ptk k v.P v.max).ov.symm)
  have hu' : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((AttachedGaloisRepresentation.kap μ).loc (AutomorphicRepresentationsGL.ptk k v.P v.max).v) := e ▸ hu
  refine ((LocalCoefficients.rChar_at_l hν v.P v.max hp).2.2 fun u hu2 => hu' u ?_).2
  have n1 := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ u)
  have z := WeilDeligneTheory.E.F.mem_localUnits_iff_ord.1 hu2
  exact n1.trans (by rw [z]; simp)
end Crystallinity.TwistedDualForm
end
end
