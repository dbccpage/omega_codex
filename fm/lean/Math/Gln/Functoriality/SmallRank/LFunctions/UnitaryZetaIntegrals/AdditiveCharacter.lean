import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.ArtinMap
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.StandardCharacter
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
open NumberField IsDedekindDomain WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.PsiA
open AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k]
theorem conjPlace_eq_conjPlace (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (w : AdelicSymplecticBasics.Pl k) : AutomorphicTensorProduct.cv w = cP w := by
  rw [AutomorphicTensorProduct.cv, AutomorphicTensorProduct.below_eq_iff]; rfl

theorem unif (hU : AutomorphicTensorProduct.IsUnramifiedCMField k) (u : AdelicSymplecticBasics.Pl k) : ∃ π : 𝓞 k, star (π : k) = π ∧ u.valuation k (π : k) = exp (-1 : ℤ) := by
  let R := 𝓞 (maximalRealSubfield k)
  let q := u.asIdeal
  have hq : q.IsPrime := u.isPrime
  let p := q.under R
  have hp : p ≠ ⊥ := Ideal.under_ne_bot R u.ne_bot
  have _ := hU u
  have e1 : q.ramificationIdx R = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx p q hp] at e1
  have hle : Ideal.map (algebraMap R (𝓞 k)) p ≤ q := Ideal.map_comap_le
  have h2 : ¬ Ideal.map (algebraMap R (𝓞 k)) p ≤ q ^ 2 := fun h => (Ideal.ramificationIdx'_ne_one_iff hle).2 h e1
  obtain ⟨x, hx, hx2⟩ : ∃ x ∈ p, algebraMap R (𝓞 k) x ∉ q ^ 2 := by
    by_contra! H
    exact h2 (Ideal.map_le_iff_le_comap.2 fun x hx => H x hx)
  refine ⟨algebraMap R (𝓞 k) x, ?_, ?_⟩
  · exact IsCMField.complexConj_apply_eq_self k (x : maximalRealSubfield k)
  · rw [HeightOneSpectrum.valuation_of_algebraMap]
    have a : u.intValuation (algebraMap R (𝓞 k) x) ≤ exp (-(1 : ℕ) : ℤ) :=
      (u.intValuation_le_pow_iff_mem _ 1).2 (by rw [pow_one]; exact hx)
    have b : ¬ u.intValuation (algebraMap R (𝓞 k) x) ≤ exp (-(2 : ℕ) : ℤ) :=
      fun h => hx2 ((u.intValuation_le_pow_iff_mem _ 2).1 h)
    have h0 : u.intValuation (algebraMap R (𝓞 k) x) ≠ 0 := fun h => b (by simp [h])
    rw [← exp_log h0] at a b ⊢
    rw [exp_le_exp] at a b
    push_cast at a b
    congr 1; omega

theorem unr (hU : AutomorphicTensorProduct.IsUnramifiedCMField k) : Unr k := fun w hw => by
  let C := cA k
  let _ := placeCompletionStarRing C hw
  obtain ⟨π, hs, hp⟩ := unif hU w
  have hp0 := hp
  rw [← v_alg] at hp
  have hv : ∀ x : Ew k w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers k)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  have hst : star (algebraMap k (Ew k w) π) = algebraMap k (Ew k w) π := by
    change cw C hw _ = _
    rw [cw_algebraMap_eq_algebraMap_star C hw, hs]
  obtain ⟨a, ha, ha'⟩ := exists_moved C hw
  obtain ⟨b, hb, hb'⟩ := res_ne hv hst hp hf ha ha'
  have p0 : algebraMap k (Ew k w) π ≠ 0 := by rintro h; rw [h, map_zero] at hp; exact exp_ne_zero hp.symm
  obtain ⟨q, q1, q2⟩ := exists_ap (v := w) (b / algebraMap k (Ew k w) π)
  have l : Valued.v (b - algebraMap k (Ew k w) (π * q)) < 1 := by
    rw [map_mul, show b - algebraMap k (Ew k w) π * algebraMap k (Ew k w) q =
      algebraMap k (Ew k w) π * (b / algebraMap k (Ew k w) π - algebraMap k (Ew k w) q) by field_simp, map_mul, hp]
    exact (mul_le_of_le_one_right' q1).trans_lt (exp_lt_exp.2 (by norm_num))
  obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k (π * q) fun u => by
    by_cases e : u = w
    · rw [e, ← v_alg, ← sub_sub_cancel b (algebraMap _ _ _)]
      exact Valuation.map_sub_le _ hb l.le
    · rw [map_mul]; exact mul_le_one' (u.valuation_le_one π) (q2 u e)
  refine ⟨c, ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap, hc, ← v_alg, map_sub (algebraMap k _), ← cw_algebraMap_eq_algebraMap_star C hw]
  generalize algebraMap k (Ew k w) (π * q) = x at l
  change Valued.v (star x - x) = 1
  rw [show star x - x = (star b - b) + ((b - x) - star (b - x)) by rw [star_sub]; ring,
    Valuation.map_add_eq_of_lt_left, hb']
  rw [hb']
  exact Valuation.map_sub_lt _ l ((hv _).trans_lt l)

theorem tUnrE : UnramifiedCMComparison := fun k _ _ => ⟨unr, conjPlace_eq_conjPlace k⟩
end UnitaryLift.PsiA
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.PsiM
open SymplecticTransfer AdelicSymplecticBasics
open LocalHarmonicAnalysis.WeilRepresentationPresentation (eT norm_toV_le_one_iff)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct)
theorem std_eq (x : WeilDeligneTheory.Pt) : WeilDeligneTheory.psi x = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v := by
  have e : ∀ a : x.k, eT (-a) = Circle.exp (-(2 * Real.pi * (Algebra.trace ℚ x.k a : ℚ))) := fun a => by
    change Circle.exp _ = _
    congr 1; simp
  have h : WeilDeligneTheory.IsStd x (WeilDeligneTheory.psi x) := Classical.epsilon_spec ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v,
    fun y hy => LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv _ _ ((mem_int_iff _).1 hy), fun a ha => by
      rw [← e]; exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_eq ⟨by simp [toV], fun w hw => (norm_toV_le_one_iff w a).2 (ha w hw)⟩⟩
  ext y
  obtain ⟨q, hq⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.exists_ap x.v y
  have a := h.1 (y - toV x.v q) ((mem_int_iff _).2 (by rw [norm_sub_rev]; exact hq.1))
  have b := h.2 q fun w hw => (norm_toV_le_one_iff w q).1 (hq.2 w hw)
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_eq hq, e, ← b, show y = (y - toV x.v q) + toV x.v q by ring, AddChar.map_add_eq_mul, a, one_mul]; rfl
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k]
theorem trace_star (x : k) : Algebra.trace ℚ k (star x) = Algebra.trace ℚ k x :=
  Algebra.trace_eq_of_algEquiv ((IsCMField.complexConj k).restrictScalars ℚ) x
theorem eT_star (q : k) : eT (star q) = eT q := by
  show Circle.exp _ = Circle.exp _
  rw [trace_star]
theorem archimedeanTrace_star (r : ArchimedeanCompletionProduct k) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI (star r) = LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI r := by
  simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI]
theorem finiteAddChar_star (a : AutomorphicRepresentationsGL.FiniteAdeles₄ k) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleAddChar (star a) = LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleAddChar a := by
  obtain ⟨q, hq⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.ex_f a
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleCharacter_eq_of_norm_sub_le hq, LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleCharacter_eq_of_norm_sub_le (q := star q) fun v => ?_]
  · rw [← star_neg, eT_star]
  · have e1 : AutomorphicRepresentationsGL.ev v (star a) = cL (conjPlace_conjPlace₆ v) (AutomorphicRepresentationsGL.ev (cP v) a) := DefiniteUnitaryGroup.c_apply (cA k) (AutomorphyLiftingStatement.cPl_cPl v) a
    have e2 : toV v (star q) = cL (conjPlace_conjPlace₆ v) (toV (cP v) q) := (completionConj_embedding (conjPlace_conjPlace₆ v) q).symm
    rw [e1, e2, ← map_sub, norm_cL]; exact hq (cP v)
theorem χK_star (x : AdeleRingProduct k) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK k (star x) = LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK k x := by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, Prod.fst_star, Prod.snd_star, archimedeanTrace_star, finiteAddChar_star]
variable (k) in
def traceAdditiveCharacter : UnramifiedTraceCharacter k where
  χ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK k
  ps := LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK
  cj := χK_star
  loc := LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi
  loc_eq w x := by rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap]; simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI, LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update]
  triv := LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv
  unram := LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram
open Classical in
theorem re_eq (n : ℕ) (w : AutomorphicRepresentationsGL.CP k) : (traceAdditiveCharacter k).re (n := n) w = UnitaryWhittaker.unitaryGenericCharacter n 2 2 := by
  funext g
  have t : LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI ((0, Pi.single w (whittakerArgument (A := ℂ) g)) : ArchimedeanCompletionProduct k) = 2 * (whittakerArgument (A := ℂ) g).re := by
    simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI, Pi.single_apply]
    rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]; simp
  show LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK k _ = _
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, t, AddChar.map_zero_eq_one, Circle.coe_one, mul_one, Circle.coe_exp]
  unfold UnitaryWhittaker.unitaryGenericCharacter
  rw [← mul_add]
  change _ = Complex.exp (2 * Real.pi * Complex.I * ((2 : ℂ) * whittakerArgument (A := ℂ) g).re)
  congr 1
  rw [show ((2 : ℂ) * whittakerArgument (A := ℂ) g).re = 2 * (whittakerArgument (A := ℂ) g).re by simp]
  push_cast; ring
end UnitaryLift.PsiM
namespace UnitaryLift
theorem tPsi : StandardAdditiveCharacterExists := fun k _ _ => ⟨PsiM.traceAdditiveCharacter k, fun w => (PsiM.std_eq (WeilDeligneTheory.ptV k w)).symm,
  fun n w => ⟨2, two_ne_zero, PsiM.re_eq n w⟩⟩
theorem tUnrE : UnramifiedCMComparison := PsiA.tUnrE
end UnitaryLift
end
end
