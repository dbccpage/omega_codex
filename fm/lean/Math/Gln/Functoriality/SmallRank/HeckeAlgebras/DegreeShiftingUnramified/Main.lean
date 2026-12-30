import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Defs
import Gln.Functoriality.SmallRank.NumberFields.CMFields.LargeDecompositionPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.CyclotomicCharacterReduction
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.EmbeddingIntegrality
import Gln.Functoriality.SmallRank.PadicGroups.FintzenShin.ParahoricBruhatDecomposition
import Gln.Functoriality.SmallRank.ClassFieldTheory.ChevalleyCongruence.DegreeOneModuli
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.SkewHermitianLattice
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.LocalLevels
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.LevelDescent
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.ShapeExistence
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.OperatorExistence
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.SubquotientExistence
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.AuxiliaryPlaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.PieceExistence
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Pointwise
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2 StablePlaceSetExists LargePrimeSplits
namespace UnramifiedResidueDegree
open _root_.ArithmeticGroupCohomology.LargeDecompositionPlaces (p0 p0_max p0_ne p0_norm lies e_iff conjPlace_mem_placesOver₇)
variable {C l : ℕ} {F : Fld} [NumberField F]
theorem card_pow (hl : l.Prime) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) :
    Nat.card (𝓞 F ⧸ w.asIdeal) = l ^ (p0 l).inertiaDeg' w.asIdeal := by
  have := lies hl hw
  have e := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal (p0 l) (p0_max hl).isPrime (p0_ne hl)
  rw [p0_norm] at e
  exact e
theorem card_eq (hL : ModularityOverCMFields.LargeUnramifiedSplitPrime C l F) {w w' : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) (hw' : w' ∈ UnitaryTraceFormula.ovP F l) :
    Nat.card (𝓞 F ⧸ w.asIdeal) = Nat.card (𝓞 F ⧸ w'.asIdeal) := by
  obtain ⟨P, hm, hu⟩ := WeilDeligneTheory.exists_over F w
  obtain ⟨P', hm', hu'⟩ := WeilDeligneTheory.exists_over F w'
  have := hm
  have := hm'
  have e := hL.deg P P' hm hm' ((CharactersWithLocalConditions.nat_mem_under F P l).1 (hu ▸ hw)) ((CharactersWithLocalConditions.nat_mem_under F P' l).1 (hu' ▸ hw'))
  unfold GaloisComparison.qq at e
  rwa [hu, hu'] at e
theorem deg_ex (hl : l.Prime) (hL : ModularityOverCMFields.LargeUnramifiedSplitPrime C l F) {w₁ : Pl F} (h₁ : w₁ ∈ UnitaryTraceFormula.ovP F l) :
    ∃ f, 0 < f ∧ ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Nat.card (𝓞 F ⧸ w.asIdeal) = l ^ f := by
  have := lies hl h₁
  have := p0_max hl
  exact ⟨_, Ideal.inertiaDeg'_pos (p0 l) w₁.asIdeal, fun w hw => (card_eq hL hw h₁).trans (card_pow hl h₁)⟩
theorem card_residueField_eq_pow_fdeg (hl : l.Prime) (hL : ModularityOverCMFields.LargeUnramifiedSplitPrime C l F) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) :
    Nat.card (𝓞 F ⧸ w.asIdeal) = l ^ commonResidueDegree F l := by
  have h := deg_ex hl hL hw
  unfold commonResidueDegree
  rw [dif_pos h]
  exact h.choose_spec.2 w hw
theorem val_one (hl : l.Prime) (hL : ModularityOverCMFields.LargeUnramifiedSplitPrime C l F) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) (P : Ideal Zb)
    (hm : P.IsMaximal) (hu : P.under (𝓞 F) = w.asIdeal) : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ) := by
  have := hm
  have e1 := (unramAt_iff F P).1 (hL.unr P hm ((CharactersWithLocalConditions.nat_mem_under F P l).1 (hu ▸ hw)))
  rw [hu] at e1
  have := lies hl hw
  have := p0_max hl
  have := w.isMaximal
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (p0 l) _ (p0_ne hl)] at e1
  exact (e_iff hl hw).1 e1
theorem conj_ne [IsCMField F] {w : Pl F} (P : Ideal Zb) (hm : P.IsMaximal)
    (hu : P.under (𝓞 F) = w.asIdeal) (hS : _root_.PolarisedDeformation.Spl F P) : cP (E := F) w ≠ w := by
  intro e
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have h1 : (c⁻¹ • P).under (𝓞 F) = w.asIdeal := by
    rw [UnitarySimilitudeShimura.SemisimpleMatrixFamilies.under_c hc hu]; exact congrArg _ e
  have := LocalLiftingRing.smul_max c⁻¹ hm
  have := hm
  obtain ⟨g, hg, e2⟩ := CharactersWithLocalConditions.trans_primes F P (c⁻¹ • P) (hu.trans h1.symm)
  have h3 : g⁻¹ * c⁻¹ ∈ Dec P := CharactersWithLocalConditions.mem_Dec.2 (by rw [mul_smul, e2, inv_smul_smul])
  have hK : c ∈ Gal (_root_.PolarisedDeformation.kp F) := CharactersWithLocalConditions.mem_Gal.2 fun x hx =>
    (IntermediateField.mem_fixedField_iff _ _).1 hx.2 c (Subgroup.subset_closure hc)
  have hF : Gal F ≤ Gal (_root_.PolarisedDeformation.kp F) := IntermediateField.fixingSubgroup_le inf_le_left
  have h4 : g⁻¹ * c⁻¹ ∈ Gal F := hS (Subgroup.mem_inf.2 ⟨h3, mul_mem (inv_mem (hF hg)) (inv_mem hK)⟩)
  have hcF : c ∈ Gal F := by
    have := mul_mem hg h4
    simpa using this
  refine IsCMField.complexConj_ne_one F (AlgEquiv.ext fun x => Subtype.ext ?_)
  exact (AutomorphicRepresentationsGL.La.cc_eq hc x).trans (CharactersWithLocalConditions.mem_Gal.1 hcF x x.2)
theorem split_all (C l : ℕ) (F : Fld) [NumberField F] [IsCMField F] (hl : l.Prime) (hL : LargeUnramifiedPrimes.Lrg C l F)
    (w : Pl F) (hw : w ∈ UnitaryTraceFormula.ovP F l) : DegOne l w ∧ cP (E := F) w ≠ w := by
  have h : ModularityOverCMFields.LargeUnramifiedSplitPrime 0 l F := hL.2
  obtain ⟨P, hm, hu⟩ := WeilDeligneTheory.exists_over F w
  have := hm
  exact ⟨⟨hw, card_residueField_eq_pow_fdeg hl h hw, val_one hl h hw P hm hu⟩,
    conj_ne P hm hu (h.spl P hm ((CharactersWithLocalConditions.nat_mem_under F P l).1 (hu ▸ hw)))⟩
theorem pair_odd {α : Type} (c : α → α) (hc : ∀ x, c (c x) = x) (A : Finset α)
    (hA : ∀ x ∈ A, c x ∈ A ∧ c x ≠ x) (j : ℕ) (hj : 2 * j ≤ A.card + 1) :
    ∃ J ⊆ A, J.card = 2 * j ∧ ∀ x ∈ J, c x ∈ J := by
  induction j with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨J, h1, h2, h3⟩ := ih (by omega)
    obtain ⟨x, hx, hxJ⟩ : ∃ x ∈ A, x ∉ J := by
      by_contra! h
      have := Finset.card_le_card (show A ⊆ J from h)
      omega
    have hcJ : c x ∉ J := fun m => hxJ (hc x ▸ h3 _ m)
    have hne : x ≠ c x := (hA x hx).2.symm
    refine ⟨insert x (insert (c x) J), ?_, ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact hx
      · exact (hA x hx).1
      · exact h1 hy
    · rw [Finset.card_insert_of_notMem (by simp [hne, hxJ]), Finset.card_insert_of_notMem hcJ, h2]
      ring
    · intro y hy
      simp only [Finset.mem_insert] at hy ⊢
      rcases hy with rfl | rfl | hy
      · exact .inr (.inl rfl)
      · exact .inl (hc x)
      · exact .inr (.inr (h3 _ hy))
theorem exists_finset_places_over (hl : l.Prime) : ∃ T : Finset (Pl F), ∀ w, w ∈ T ↔ w ∈ UnitaryTraceFormula.ovP F l := by
  have := p0_max hl
  have toS : ∀ w ∈ UnitaryTraceFormula.ovP F l, w.asIdeal ∈ IsDedekindDomain.primesOverFinset (p0 l) (𝓞 F) := fun w hw =>
    (IsDedekindDomain.mem_primesOverFinset_iff (p0_ne hl) (𝓞 F)).2 ⟨w.isPrime, lies hl hw⟩
  have inj : Function.Injective (fun w : Pl F => w.asIdeal) := fun a b e =>
    IsDedekindDomain.HeightOneSpectrum.ext e
  have fin : (UnitaryTraceFormula.ovP F l).Finite := Set.Finite.of_finite_image
    ((IsDedekindDomain.primesOverFinset (p0 l) (𝓞 F)).finite_toSet.subset
      (by rintro _ ⟨w, hw, rfl⟩; exact toS w hw)) inj.injOn
  exact ⟨fin.toFinset, fun w => by simp⟩
theorem unramified_degreeOne_all (hN : NrmGl) (l : ℕ) (F : Fld) [NumberField F] [IsCMField F] (w₀ : Pl F) (n : ℕ) (hl : l.Prime)
    (H : ∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w ∧ cP (E := F) w ≠ w) (h₀ : w₀ ∈ UnitaryTraceFormula.ovP F l)
    (hn : n ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F)) :
    ∃ (Js : Finset (Pl F)) (b : ℕ), b < 4 * commonResidueDegree F l ∧
      2 * commonResidueDegree F l * Js.card + b + n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧
      ∀ w ∈ Js, w ∈ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∈ Js ∧ w ≠ w₀ := by
  obtain ⟨T, hT⟩ := exists_finset_places_over (F := F) hl
  have hc := ((hN F l 0 hl fun w hw => (H w hw).1).2 T hT).2
  set d := Fintype.card (AutomorphicRepresentationsGL.CP F) with hd
  set f := commonResidueDegree F l with hf
  have fpos : 0 < f := commonResidueDegree_pos l
  have hfr : Module.finrank ℚ F = 2 * d := by
    rw [IsTotallyComplex.finrank, hd, InfinitePlace.nrComplexPlaces]
    congr 1
    exact congrArg (fun i => @Fintype.card _ i) (Subsingleton.elim _ _)
  have pos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have cc : ∀ x : Pl F, cP (E := F) (cP (E := F) x) = x := AutomorphyLiftingStatement.cPl_cPl
  have m₀ : w₀ ∈ T := (hT _).2 h₀
  have m₁ : cP (E := F) w₀ ∈ T := (hT _).2 (conjPlace_mem_placesOver₇ h₀)
  have ne₀ : cP (E := F) w₀ ≠ w₀ := (H _ h₀).2
  set A := (T.erase w₀).erase (cP (E := F) w₀) with hA
  have cA : A.card + 2 = T.card := by
    have c1 : A.card + 1 = (T.erase w₀).card := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨ne₀, m₁⟩)
    have c2 := Finset.card_erase_add_one m₀
    omega
  have sA : ∀ x ∈ A, cP (E := F) x ∈ A ∧ cP (E := F) x ≠ x := fun x hx => by
    simp only [hA, Finset.mem_erase] at hx
    obtain ⟨a, b, m⟩ := hx
    have mo := (hT _).1 m
    refine ⟨?_, (H x mo).2⟩
    simp only [hA, Finset.mem_erase]
    refine ⟨fun e => b ?_, fun e => a ?_, (hT _).2 (conjPlace_mem_placesOver₇ mo)⟩
    · rw [← cc x, e, cc]
    · rw [← cc x, e]
  have dv := Nat.div_add_mod (4 * d - n - 1) (4 * f)
  set j := (4 * d - n - 1) / (4 * f) with hj
  have lt : 2 * j < T.card := by
    refine Nat.lt_of_mul_lt_mul_left (a := f) ?_
    have e1 : f * (2 * j) * 2 = 4 * f * j := by ring
    have e2 : f * T.card = T.card * f := mul_comm _ _
    omega
  obtain ⟨J, j1, j2, j3⟩ := pair_odd (cP (E := F)) cc A sA j (by omega)
  refine ⟨J, (4 * d - n - 1) % (4 * f), Nat.mod_lt _ (by omega), ?_, fun w hw => ?_⟩
  · rw [j2, show 2 * f * (2 * j) = 4 * f * j by ring]
    omega
  have hwA := j1 hw
  simp only [hA, Finset.mem_erase] at hwA
  exact ⟨(hT _).1 hwA.2.2, j3 w hw, hwA.2.1⟩
end UnramifiedResidueDegree
end VH
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
theorem lrgSplit : MiddleDegreeVanishing.VH.LargePrimePlacesUnramified := fun C l F _ _ hl hL w hw => UnramifiedResidueDegree.split_all C l F hl hL w hw
theorem stablePlaceSetExists_of_global_norm (hN : NrmGl) : MiddleDegreeVanishing.VH.StablePlaceSetExistsUnramified := fun l F _ _ w₀ n hl H h₀ hn => UnramifiedResidueDegree.unramified_degreeOne_all hN l F w₀ n hl H h₀ hn
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
namespace LocalNormTransport
variable {F : Type} [Field F] [NumberField F] {l : ℕ} {w : Pl F}

theorem eq_zero_of_small {x : Fv w} (h : ∀ k : ℕ, Valued.v x ≤ WithZero.exp (-(k : ℤ))) : x = 0 := by
  by_contra hx
  have h0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have e := WithZero.exp_log h0
  have := h (1 - WithZero.log (Valued.v x)).toNat
  rw [← e, WithZero.exp_le_exp] at this
  have t := Int.self_le_toNat (1 - WithZero.log (Valued.v x))
  simp only [WithZero.log_exp] at *
  omega

theorem val_pow_le (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (k : ℕ) :
    Valued.v ((l : Fv w) ^ k) = WithZero.exp (-(k : ℤ)) := by
  rw [map_pow, hv, ← WithZero.exp_nsmul]; simp

theorem ring_uniq [Fact l.Prime] (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (g g' : ℤ_[l] →+* LocalIntegers w) : g = g' := by
  refine RingHom.ext fun x => Subtype.ext (sub_eq_zero.1 (eq_zero_of_small (w := w) fun k => ?_))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec k x)
  have ex : x = (x.appr k : ℤ_[l]) + y * (l : ℤ_[l]) ^ k := by rw [hy]; ring
  have e2 : g x - g' x = (g y - g' y) * (l : LocalIntegers w) ^ k := by
    rw [ex]; simp only [map_add, map_mul, map_pow, map_natCast]; ring
  have e3 : ((g x : LocalIntegers w) : Fv w) - ((g' x : LocalIntegers w) : Fv w) = (((g y - g' y : LocalIntegers w)) : Fv w) * (l : Fv w) ^ k := by
    have := congrArg (fun t : LocalIntegers w => (t : Fv w)) e2
    simpa using this
  rw [e3, map_mul, val_pow_le hv]
  exact mul_le_of_le_one_left' (show Valued.v ((g y - g' y : LocalIntegers w) : Fv w) ≤ 1 from (g y - g' y).2)

theorem localNormPadicInt_eq_norm [Fact l.Prime] (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (g : ℤ_[l] →+* LocalIntegers w) (x : LocalIntegers w) :
    localNormPadicInt l w x = (letI := g.toAlgebra; Algebra.norm ℤ_[l] x) := by
  have h : Nonempty (ℤ_[l] →+* LocalIntegers w) := ⟨g⟩
  rw [localNormPadicInt, dif_pos h, ring_uniq hv h.some g]

section conj
variable [IsCMField F]
theorem v_cL {w u : Pl F} (h : cP (E := F) w = u) (x : Fv w) : Valued.v (UnitaryLift.cL h x) = Valued.v x := DefiniteUnitaryGroup.valuation_localConj _ h x

theorem v_conj (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) :
    Valued.v (l : Fv (cP (E := F) w)) = WithZero.exp (-1 : ℤ) := by
  have := v_cL (rfl : cP (E := F) w = cP (E := F) w) (l : Fv w)
  rw [map_natCast] at this
  rw [this, hv]

def conjInt (w : Pl F) : LocalIntegers w ≃+* LocalIntegers (cP (E := F) w) where
  toFun x := ⟨UnitaryLift.cL rfl (x : Fv w), by
    have := (v_cL (rfl : cP (E := F) w = _) (x : Fv w)).trans_le x.2; exact this⟩
  invFun x := ⟨UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ w) (x : Fv (cP (E := F) w)), by
    have := (v_cL (UnitaryLift.conjPlace_conjPlace₆ w) (x : Fv (cP (E := F) w))).trans_le x.2; exact this⟩
  left_inv x := Subtype.ext (UnitaryLift.cL_cL' _ _ _)
  right_inv x := Subtype.ext (UnitaryLift.cL_cL' _ _ _)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem coe_conjInt (x : LocalIntegers w) : ((conjInt w x : LocalIntegers _) : Fv (cP (E := F) w)) = UnitaryLift.cL rfl (x : Fv w) := rfl

theorem localNormPadicInt_conj [Fact l.Prime] (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (x : LocalIntegers w) :
    localNormPadicInt l (cP (E := F) w) (conjInt w x) = localNormPadicInt l w x := by
  by_cases h : Nonempty (ℤ_[l] →+* LocalIntegers w)
  · obtain ⟨g⟩ := h
    set g' : ℤ_[l] →+* LocalIntegers (cP (E := F) w) := (conjInt w : LocalIntegers w →+* LocalIntegers (cP (E := F) w)).comp g with hg
    rw [localNormPadicInt_eq_norm hv g, localNormPadicInt_eq_norm (v_conj hv) g']
    let := g.toAlgebra; let := g'.toAlgebra
    exact (Algebra.norm_eq_of_equiv_equiv (RingEquiv.refl ℤ_[l]) (conjInt w) (by ext; rfl) x).symm
  · have h' : ¬ Nonempty (ℤ_[l] →+* LocalIntegers (cP (E := F) w)) := fun ⟨g⟩ =>
      h ⟨((conjInt w).symm : LocalIntegers (cP (E := F) w) →+* LocalIntegers w).comp g⟩
    rw [localNormPadicInt, localNormPadicInt, dif_neg h, dif_neg h']; rfl

theorem isNormCongruent_conj_iff (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (m : ℕ) (y : Fv w) (n : ℤ) :
    IsNormCongruent l w m y n ↔ IsNormCongruent l (cP (E := F) w) m (UnitaryLift.cL (E := F) rfl y) n := by
  constructor
  · rintro ⟨_, y₀, rfl, e⟩
    exact ⟨‹_›, conjInt w y₀, rfl, by rw [localNormPadicInt_conj hv, e]⟩
  · rintro ⟨_, y₀, e', e⟩
    refine ⟨‹_›, (conjInt w).symm y₀, ?_, ?_⟩
    · have i : Function.Injective (UnitaryLift.cL (E := F) (w := w) rfl) := RingHom.injective _
      apply i
      rw [← e', ← coe_conjInt, RingEquiv.apply_symm_apply]
    · rw [← localNormPadicInt_conj hv, RingEquiv.apply_symm_apply, e]
end conj
section normLoc
variable [Fact l.Prime]

theorem int_of_cont (f : ℚ_[l] →+* Fv w) (hf : Continuous f) (x : ℤ_[l]) : Valued.v (f x) ≤ 1 := by
  have hc : IsClosed {y : ℤ_[l] | f y ∈ (Valued.v : Valuation (Fv w) _).integer} :=
    (Valued.isClosed_integer (Fv w)).preimage (hf.comp continuous_subtype_val)
  refine PadicInt.denseRange_natCast.induction_on (p := fun y : ℤ_[l] => f y ∈ (Valued.v : Valuation (Fv w) _).integer) x hc fun n => ?_
  have h : ((n : ℤ_[l]) : ℚ_[l]) = (n : ℚ_[l]) := by simp
  show Valued.v (f ((n : ℤ_[l]) : ℚ_[l])) ≤ 1
  rw [h, map_natCast]
  have h3 : Valued.v (((n : LocalIntegers w)) : Fv w) ≤ 1 := (n : LocalIntegers w).2
  rwa [show (((n : LocalIntegers w)) : Fv w) = (n : Fv w) from map_natCast (algebraMap (LocalIntegers w) (Fv w)) n] at h3

def phiInt (f : ℚ_[l] →+* Fv w) (hf : Continuous f) : ℤ_[l] →+* LocalIntegers w where
  toFun x := ⟨f x, int_of_cont f hf x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem isLoc (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (f : ℚ_[l] →+* Fv w) (φ : ℤ_[l] →+* LocalIntegers w)
    (hφ : ∀ x : ℤ_[l], f x = (φ x : Fv w)) :
    letI := φ.toAlgebra; IsLocalization (Algebra.algebraMapSubmonoid (LocalIntegers w) (nonZeroDivisors ℤ_[l])) (Fv w) := by
  let := φ.toAlgebra
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨_, r, hr, rfl⟩
    refine isUnit_iff_ne_zero.2 ?_
    show (φ r : Fv w) ≠ 0
    rw [← hφ]
    exact (map_ne_zero f).2 (by simpa using nonZeroDivisors.ne_zero hr)
  · intro z
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Valued.v (z * (l : Fv w) ^ k) ≤ 1 := by
      by_cases hz : z = 0
      · exact ⟨0, by simp [hz]⟩
      · have h0 : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
        obtain ⟨a, ha⟩ : ∃ a : ℤ, Valued.v z = WithZero.exp a := ⟨_, (WithZero.exp_log h0).symm⟩
        refine ⟨a.toNat, ?_⟩
        rw [map_mul, val_pow_le hv, ha, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega
    have hl0 : ((l : ℤ_[l]) ^ k) ∈ nonZeroDivisors ℤ_[l] :=
      mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))
    refine ⟨(⟨_, hk⟩, ⟨algebraMap ℤ_[l] (LocalIntegers w) ((l : ℤ_[l]) ^ k), _, hl0, rfl⟩), ?_⟩
    show z * (φ ((l : ℤ_[l]) ^ k) : Fv w) = z * (l : Fv w) ^ k
    simp
  · intro x y h
    exact ⟨1, by rw [Subtype.ext h]⟩

theorem norm_of (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (f : ℚ_[l] →+* Fv w) (φ : ℤ_[l] →+* LocalIntegers w)
    (hφ : ∀ x : ℤ_[l], f x = (φ x : Fv w)) (h1 : letI := φ.toAlgebra; Module.Free ℤ_[l] (LocalIntegers w))
    (h2 : letI := φ.toAlgebra; Module.Finite ℤ_[l] (LocalIntegers w)) (x : LocalIntegers w) :
    (letI := f.toAlgebra; Algebra.norm ℚ_[l] (x : Fv w)) =
      ((letI := φ.toAlgebra; Algebra.norm ℤ_[l] x : ℤ_[l]) : ℚ_[l]) := by
  let := f.toAlgebra; let := φ.toAlgebra
  let : Algebra ℤ_[l] (Fv w) := (f.comp (algebraMap ℤ_[l] ℚ_[l])).toAlgebra
  have := isLoc hv f φ hφ
  have : IsScalarTower ℤ_[l] ℚ_[l] (Fv w) := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[l] (LocalIntegers w) (Fv w) := .of_algebraMap_eq fun x => hφ x
  exact Algebra.norm_localization ℤ_[l] (Sₘ := Fv w) (Rₘ := ℚ_[l]) (nonZeroDivisors ℤ_[l]) x

theorem norm_tr {K : Type} [Field K] (ι : ℚ_[l] ≃+* K) (ex : K →+* Fv w) (x : Fv w) :
    ι (letI := (ex.comp (ι : ℚ_[l] →+* K)).toAlgebra; Algebra.norm ℚ_[l] x) = (letI := ex.toAlgebra; Algebra.norm K x) := by
  let := (ex.comp (ι : ℚ_[l] →+* K)).toAlgebra; let := ex.toAlgebra
  exact Algebra.norm_eq_of_ringEquiv ι rfl x
end normLoc
end LocalNormTransport
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
open WeilDeligneTheory.F (FinitePlaceCompletion PlacesOverHom exT isContinuousExtension_placesOverHom mem_placesOverHom)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
namespace UnramifiedPlaceCount
open _root_.ArithmeticGroupCohomology.DegreeOneReductionModPower (vOf mem_vOf ov_iff_mem_asIdeal)
open _root_.ArithmeticGroupCohomology.LargeDecompositionPlaces (p0 p0_max p0_ne p0_norm)
variable {F : Type} [Field F] [NumberField F] {l : ℕ}

theorem lies (hl : l.Prime) {w : Pl F} (hw : (l : 𝓞 F) ∈ w.asIdeal) : w.asIdeal.LiesOver (p0 l) := by
  have := p0_max hl
  refine ⟨(p0_max hl).eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under _ _)) ?_⟩
  rw [p0, Ideal.span_singleton_le_iff_mem, Ideal.under_def, Ideal.mem_comap, map_natCast]
  exact hw

theorem e_one {w : Pl F} (hw : (l : 𝓞 F) ∈ w.asIdeal) (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) :
    (p0 l).ramificationIdx' w.asIdeal = 1 := by
  have mp : (p0 l).map (algebraMap (𝓞 ℚ) (𝓞 F)) = Ideal.span {(l : 𝓞 F)} := by
    rw [p0, Ideal.map_span, Set.image_singleton, map_natCast]
  have hle : (p0 l).map (algebraMap (𝓞 ℚ) (𝓞 F)) ≤ w.asIdeal := by
    rw [mp, Ideal.span_singleton_le_iff_mem]; exact hw
  have hv' : Valued.v (l : Fv w) = w.intValuation (l : 𝓞 F) := by
    have e2 : Valued.v (algebraMap F (Fv w) (((l : 𝓞 F)) : F)) = w.intValuation (l : 𝓞 F) :=
      (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (((l : 𝓞 F)) : F)).trans
        (w.valuation_of_algebraMap (l : 𝓞 F))
    rwa [show algebraMap F (Fv w) (((l : 𝓞 F)) : F) = (l : Fv w) by simp] at e2
  by_contra c0
  have c : (p0 l).ramificationIdx' w.asIdeal ≠ 1 := c0
  rw [Ideal.ramificationIdx'_ne_one_iff hle, mp, Ideal.span_singleton_le_iff_mem, ← w.intValuation_le_pow_iff_mem, ← hv', hv,
    WithZero.exp_le_exp] at c
  omega

abbrev placeQ (hl : l.Prime) : Pl ℚ := Rat.HeightOneSpectrum.primesEquiv.symm (⟨l, hl⟩ : Nat.Primes)

theorem placeQ_eq (hl : l.Prime) : placeQ hl = vOf hl := by
  refine (Equiv.symm_apply_eq _).2 (Subtype.ext ?_)
  have hm : (l : 𝓞 ℚ) ∈ (vOf hl).asIdeal := (mem_vOf hl).2 (by simp)
  have h : Rat.HeightOneSpectrum.natGenerator (vOf hl) ∣ l := by
    have := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hm
    rw [map_natCast] at this
    exact (Rat.HeightOneSpectrum.natGenerator_dvd_iff _).2 this
  exact ((Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator _) hl).1 h).symm

theorem mem_T (hl : l.Prime) (w : Pl F) : w ∈ PlacesOverHom (algebraMap ℚ F) (placeQ hl) ↔ (l : 𝓞 F) ∈ w.asIdeal := by
  rw [mem_placesOverHom, placeQ_eq, ov_iff_mem_asIdeal]

variable [Fact l.Prime]
def padicEquivCompletion (hl : l.Prime) : ℚ_[l] ≃+* FinitePlaceCompletion (placeQ hl) :=
  RingEquivClass.toRingEquiv (Padic.adicCompletionEquiv (𝓞 ℚ) (⟨l, hl⟩ : Nat.Primes))

theorem continuous_padicEquivCompletion (hl : l.Prime) : Continuous (padicEquivCompletion hl) :=
  map_continuous (Padic.adicCompletionEquiv (𝓞 ℚ) (⟨l, hl⟩ : Nat.Primes))

theorem padicEquivCompletion_intCast (hl : l.Prime) (n : ℤ) : padicEquivCompletion hl ((n : ℤ_[l]) : ℚ_[l]) = algebraMap ℚ (FinitePlaceCompletion (placeQ hl)) (n : ℚ) := by
  simp

theorem prod_nrm (hl : l.Prime) (hv : ∀ u : PlacesOverHom (algebraMap ℚ F) (placeQ hl), Valued.v (l : Fv u.1) = WithZero.exp (-1 : ℤ))
    (hFF : ∀ (u : PlacesOverHom (algebraMap ℚ F) (placeQ hl)) (φ : ℤ_[l] →+* LocalIntegers u.1), (letI := φ.toAlgebra; Module.Free ℤ_[l] (LocalIntegers u.1)) ∧
      (letI := φ.toAlgebra; Module.Finite ℤ_[l] (LocalIntegers u.1)))
    (a : 𝓞 F) (y : ∀ u : PlacesOverHom (algebraMap ℚ F) (placeQ hl), LocalIntegers u.1) (hy : ∀ u, (y u : Fv u.1) = algebraMap (𝓞 F) (Fv u.1) a) :
    ∏ u, localNormPadicInt l u.1 (y u) = ((Algebra.norm ℤ a : ℤ) : ℤ_[l]) := by
  set ι : ℚ_[l] →+* FinitePlaceCompletion (placeQ hl) := (padicEquivCompletion hl : ℚ_[l] →+* FinitePlaceCompletion (placeQ hl)) with hι
  have hc : ∀ u : PlacesOverHom (algebraMap ℚ F) (placeQ hl), Continuous ((exT u).comp ι) := fun u =>
    (isContinuousExtension_placesOverHom u).1.comp (continuous_padicEquivCompletion hl)
  have loc : ∀ u : PlacesOverHom (algebraMap ℚ F) (placeQ hl), padicEquivCompletion hl ((localNormPadicInt l u.1 (y u) : ℤ_[l]) : ℚ_[l]) =
      (letI := (exT u).toAlgebra; Algebra.norm (FinitePlaceCompletion (placeQ hl)) (algebraMap F (FinitePlaceCompletion u.1) (a : F))) := fun u => by
    have h := hFF u (LocalNormTransport.phiInt _ (hc u))
    rw [LocalNormTransport.localNormPadicInt_eq_norm (hv u) (LocalNormTransport.phiInt _ (hc u)),
      ← LocalNormTransport.norm_of (hv u) _ _ (fun _ => rfl) h.1 h.2, LocalNormTransport.norm_tr (padicEquivCompletion hl) (exT u), hy u]
    rfl
  have h2 := WeilDeligneTheory.F.norm_prod (c := algebraMap ℚ F) (placeQ hl) (a : F)
  rw [Finset.prod_congr rfl fun u _ => (loc u).symm] at h2
  have ei : (algebraMap ℚ F).toAlgebra = (inferInstance : Algebra ℚ F) := Subsingleton.elim _ _
  have gen : ∀ (g g' : ℚ →+* FinitePlaceCompletion (placeQ hl)) (x x' : ℚ), x = x' → g x = g' x' := fun g g' x x' e => by
    rw [e, Subsingleton.elim g g']
  have inj : Function.Injective (fun t : ℤ_[l] => padicEquivCompletion hl (t : ℚ_[l])) := fun s t e =>
    Subtype.ext ((padicEquivCompletion hl).injective e)
  refine inj ?_
  show padicEquivCompletion hl (((∏ u, localNormPadicInt l u.1 (y u) : ℤ_[l])) : ℚ_[l]) = padicEquivCompletion hl (((Algebra.norm ℤ a : ℤ) : ℤ_[l]) : ℚ_[l])
  have cp : ((∏ u, localNormPadicInt l u.1 (y u) : ℤ_[l]) : ℚ_[l]) = ∏ u, ((localNormPadicInt l u.1 (y u) : ℤ_[l]) : ℚ_[l]) :=
    map_prod PadicInt.Coe.ringHom _ _
  rw [padicEquivCompletion_intCast, cp, map_prod, ← h2]
  refine gen _ _ _ _ ?_
  rw [ei]
  exact (Algebra.coe_norm_int a).symm

theorem prod_dvd (hl : l.Prime) (H : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → DegOne l w)
    (hFF : ∀ (w : Pl F), DegOne l w → ∀ φ : ℤ_[l] →+* LocalIntegers w, (letI := φ.toAlgebra; Module.Free ℤ_[l] (LocalIntegers w)) ∧
      (letI := φ.toAlgebra; Module.Finite ℤ_[l] (LocalIntegers w)))
    (m : ℕ) (S : Finset (Pl F)) (hS : ∀ w, w ∈ S ↔ (l : 𝓞 F) ∈ w.asIdeal) (a : 𝓞 F) (n : Pl F → ℤ)
    (hn : ∀ w ∈ S, IsNormCongruent l w m (algebraMap (𝓞 F) (Fv w) a) (n w)) : (l : ℤ) ^ m ∣ ∏ w ∈ S, n w - Algebra.norm ℤ a := by
  have hT : S = PlacesOverHom (algebraMap ℚ F) (placeQ hl) := Finset.ext fun w => by rw [hS, mem_T]
  subst hT
  have ex : ∀ u : PlacesOverHom (algebraMap ℚ F) (placeQ hl), ∃ y : LocalIntegers u.1, (y : Fv u.1) = algebraMap (𝓞 F) (Fv u.1) a ∧
      PadicInt.toZModPow m (localNormPadicInt l u.1 y) = (n u.1 : ZMod (l ^ m)) := fun u => by
    obtain ⟨_, y₀, e1, e2⟩ := hn u.1 u.2
    exact ⟨y₀, e1, e2⟩
  choose y hy1 hy2 using ex
  have d : ∀ u : PlacesOverHom (algebraMap ℚ F) (placeQ hl), DegOne l u.1 := fun u => H _ ((mem_T hl _).1 u.2)
  have P := prod_nrm hl (fun u => (d u).2.2) (fun u => hFF _ (d u)) a y hy1
  have Q := congrArg (PadicInt.toZModPow m) P
  rw [map_prod, map_intCast, Finset.prod_congr rfl fun u _ => hy2 u] at Q
  rw [← Finset.prod_coe_sort]
  have Z : ((∏ u : PlacesOverHom (algebraMap ℚ F) (placeQ hl), n u.1 - Algebra.norm ℤ a : ℤ) : ZMod (l ^ m)) = 0 := by
    push_cast; rw [Q, sub_self]
  have := (CharP.intCast_eq_zero_iff (ZMod (l ^ m)) (l ^ m) _).1 Z
  simpa using this

omit [Fact l.Prime] in
theorem card_mul (hl : l.Prime) (H : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → DegOne l w) (S : Finset (Pl F))
    (hS : ∀ w, w ∈ S ↔ (l : 𝓞 F) ∈ w.asIdeal) : S.card * commonResidueDegree F l = Module.finrank ℚ F := by
  have := p0_max hl
  have s := Ideal.sum_ramification_inertia (𝓞 F) ℚ F (p0_ne hl)
  set P := IsDedekindDomain.primesOverFinset (p0 l) (𝓞 F) with hP
  have mem : ∀ Q, Q ∈ P ↔ Q ∈ (p0 l).primesOver (𝓞 F) := fun Q =>
    IsDedekindDomain.mem_primesOverFinset_iff (p0_ne hl) (𝓞 F)
  have toW : ∀ Q ∈ P, ∃ w ∈ S, w.asIdeal = Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := (mem Q).1 hQ
    have hlQ : (l : 𝓞 F) ∈ Q := by
      have : (l : 𝓞 ℚ) ∈ Q.under (𝓞 ℚ) := by
        rw [← h2.over]; exact Ideal.mem_span_singleton_self _
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at this
      exact this
    have n0 : Q ≠ ⊥ := fun e => (Nat.cast_ne_zero.2 hl.ne_zero : (l : 𝓞 F) ≠ 0) (by simpa [e] using hlQ)
    exact ⟨⟨Q, h1, n0⟩, (hS _).2 hlQ, rfl⟩
  have toP : ∀ w ∈ S, w.asIdeal ∈ P := fun w hw => by
    exact (mem _).2 ⟨w.isPrime, lies hl ((hS w).1 hw)⟩
  have inj : Function.Injective (fun w : Pl F => w.asIdeal) := fun a b e =>
    IsDedekindDomain.HeightOneSpectrum.ext e
  have im : S.image (fun w : Pl F => w.asIdeal) = P := by
    ext Q
    simp only [Finset.mem_image]
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact toP w hw, fun hQ => toW Q hQ⟩
  have one : ∀ Q ∈ P, (p0 l).ramificationIdx' Q * (p0 l).inertiaDeg' Q = commonResidueDegree F l := fun Q hQ => by
    obtain ⟨w, hw, rfl⟩ := toW Q hQ
    have hw' := (hS w).1 hw
    have d := H w hw'
    have := lies hl hw'
    have e := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal (p0 l) (p0_max hl).isPrime (p0_ne hl)
    rw [p0_norm] at e
    have e' : Nat.card (𝓞 F ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := rfl
    rw [e_one hw' d.2.2, one_mul]
    exact Nat.pow_right_injective hl.two_le (show l ^ _ = l ^ _ from e.symm.trans (e'.symm.trans d.2.1))
  rw [Finset.sum_congr rfl one] at s
  simp only [Finset.sum_const, smul_eq_mul] at s
  rw [← s, ← im, Finset.card_image_of_injective _ inj]
end UnramifiedPlaceCount

theorem nrmGl (_hR : ResMap) : NrmGl := by
  intro F _ _ _ l m hl H
  have := Fact.mk hl
  refine ⟨fun w y n hw => LocalNormTransport.isNormCongruent_conj_iff (H w hw).2.2 m y n, fun S hS => ⟨fun a n hn => ?_, UnramifiedPlaceCount.card_mul hl H S hS⟩⟩
  refine UnramifiedPlaceCount.prod_dvd hl H (fun w d φ => ?_) m S hS a n hn
  let := φ.toAlgebra
  exact ⟨PadicRankOfLocalIntegers.free_localIntegers d, PadicRankOfLocalIntegers.finite_localIntegers d⟩
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
open _root_.ArithmeticGroupCohomology.SiegelIntegralityBlocks
namespace MatrixCocycleComponents
variable {F : Type} [Field F] [NumberField F] {l m : ℕ} [NeZero (l ^ m)] {Λ : Type} [CommRing Λ]
  (hΛ : ((l ^ m : ℕ) : Λ) = 0) {k f : ℕ} {wl : Fin (k + 1) → Pl F} (τ : ∀ i, Fin f → (localIntegerSubring₂ (wl i) →+* Λ))
variable {Pa R : Type} [Group Pa] [Group R] (K : Subgroup Pa) (pr : K →* R) (s : R →* Pa)
  (cm : ∀ i, Pa →* GL (Fin 4) (Fv (wl i))) (c : Fin f → Fin 4 → TameTaylorWilesSystems.Gv (wl 0) 4 → ZMod (l ^ m))
  (hs : ∀ i, i ≠ 0 → ∀ r, cm i (s r) ∈ Qb (localIntegerSubring₂ (wl i)))
def integralSubringHom {w : Pl F} (φ : LocalIntegers w →+* Λ) : localIntegerSubring₂ w →+* Λ :=
  φ.comp ((localIntegerSubring₂ w).subtype.codRestrict (w.adicCompletionIntegers F) fun x => x.2)
theorem integralSubringHom_apply {w : Pl F} (φ : LocalIntegers w →+* Λ) (x : localIntegerSubring₂ w) : integralSubringHom φ x = φ ⟨x.1, x.2⟩ := rfl
def upperBlockComponent (p : Fin (k + 1) × Fin f) : R →* GL (Fin 2) Λ :=
  if h : p.1 = 0 then 1 else (aHom (τ p.1 p.2)).comp (((cm p.1).comp s).codRestrict (Qb (localIntegerSubring₂ (wl p.1))) (hs p.1 h))
def lowerBlockComponent (p : Fin (k + 1) × Fin f) : R →* GL (Fin 2) Λ :=
  if h : p.1 = 0 then 1 else (dHom (τ p.1 p.2)).comp (((cm p.1).comp s).codRestrict (Qb (localIntegerSubring₂ (wl p.1))) (hs p.1 h))
def upperBlockFamily : R →* (Fin (k + 1) × Fin f → GL (Fin 2) Λ) := MonoidHom.pi (upperBlockComponent τ s cm hs)
def allD : R →* (Fin (k + 1) × Fin f → GL (Fin 2) Λ) := MonoidHom.pi (lowerBlockComponent τ s cm hs)
theorem upperBlockFamily_zero (r : R) (t : Fin f) : upperBlockFamily τ s cm hs r (0, t) = 1 := by
  show upperBlockComponent τ s cm hs (0, t) r = 1
  simp [upperBlockComponent]
theorem lower_block_family_zero (r : R) (t : Fin f) : allD τ s cm hs r (0, t) = 1 := by
  show lowerBlockComponent τ s cm hs (0, t) r = 1
  simp [lowerBlockComponent]
theorem upperBlockFamily_val_of_ne {p : Fin (k + 1) × Fin f} (h : p.1 ≠ 0) (r : R) :
    (upperBlockFamily τ s cm hs r p).val = rM _ (τ p.1 p.2) (ulB (cm p.1 (s r)).val) := by
  show (upperBlockComponent τ s cm hs p r).val = _
  simp only [upperBlockComponent, dif_neg h]; rfl
theorem lower_block_family_val_of_ne {p : Fin (k + 1) × Fin f} (h : p.1 ≠ 0) (r : R) :
    (allD τ s cm hs r p).val = rM _ (τ p.1 p.2) (lowerRightBlock₂ (cm p.1 (s r)).val) := by
  show (lowerBlockComponent τ s cm hs p r).val = _
  simp only [lowerBlockComponent, dif_neg h]; rfl
theorem lower_block_family_inv_val_of_ne {p : Fin (k + 1) × Fin f} (h : p.1 ≠ 0) (r : R) :
    (((allD τ s cm hs r p)⁻¹ : GL (Fin 2) Λ)).val = rM _ (τ p.1 p.2) (lowerRightBlock₂ ((cm p.1 (s r))⁻¹).val) := by
  show (((lowerBlockComponent τ s cm hs p r)⁻¹ : GL (Fin 2) Λ)).val = _
  simp only [lowerBlockComponent, dif_neg h]; rfl
def componentCocycle (g : Pa) : Fin (k + 1) × Fin f → Matrix (Fin 2) (Fin 2) Λ := fun p =>
  if p.1 = 0 then x0 hΛ (c p.2) (cm 0 g) else xf (τ p.1 p.2) (cm p.1 g)
theorem componentCocycle_dep {g g' : Pa} (h : ∀ i, cm i g = cm i g') : componentCocycle hΛ τ cm c g = componentCocycle hΛ τ cm c g' := by
  funext p; simp only [componentCocycle, h]
theorem componentCocycle_mul (hq : ∀ i, i ≠ 0 → ∀ k : K, cm i k ∈ Qb (localIntegerSubring₂ (wl i)))
    (hsa : ∀ i, i ≠ 0 → ∀ k : K, ulB (cm i (s (pr k))).val = ulB (cm i k).val ∧
      lowerRightBlock₂ (cm i (s (pr k))).val = lowerRightBlock₂ (cm i k).val)
    (hc : ∀ t j (a b : K), c t j (cm 0 a * cm 0 b) = c t j (cm 0 a) + c t j (cm 0 b)) (a b : K)
    (p : Fin (k + 1) × Fin f) :
    componentCocycle hΛ τ cm c (a * b) p = componentCocycle hΛ τ cm c a p +
      (upperBlockFamily τ s cm hs (pr a) p).val * componentCocycle hΛ τ cm c b p * (((allD τ s cm hs (pr a) p)⁻¹ : GL (Fin 2) Λ)).val := by
  obtain ⟨i, t⟩ := p
  by_cases h : i = 0
  · subst h
    simp only [componentCocycle, if_true, upperBlockFamily_zero, lower_block_family_zero, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, map_mul]
    ext p q
    fin_cases p <;> fin_cases q <;> simp [x0, hc]
  · have e1 := parabolicCocycle_mul (τ i t) ⟨cm i a, hq i h a⟩ ⟨cm i b, hq i h b⟩
    simp only [componentCocycle, if_neg h, map_mul]
    have e2 : (upperBlockFamily τ s cm hs (pr a) (i, t)).val = (aHom (τ i t) ⟨cm i a, hq i h a⟩).val := by
      rw [upperBlockFamily_val_of_ne τ s cm hs h, (hsa i h a).1]; rfl
    have e3 : (((allD τ s cm hs (pr a) (i, t))⁻¹ : GL (Fin 2) Λ)).val =
        (((dHom (τ i t) ⟨cm i a, hq i h a⟩)⁻¹ : GL (Fin 2) Λ)).val := by
      rw [lower_block_family_inv_val_of_ne τ s cm hs h]
      have := (hsa i h a⁻¹).2
      simp only [map_inv, InvMemClass.coe_inv] at this
      rw [this]; rfl
    rw [e2, e3]
    exact e1
end MatrixCocycleComponents
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
open _root_.ArithmeticGroupCohomology.SiegelIntegralityBlocks
namespace FrameBasisCoordinates
section basis
variable {Λ : Type} [CommRing Λ] {k f r : ℕ} (e : Fin r ≃ (Fin (k + 1) × Fin f) × Fin 2 × Fin 2)
  (β : Fin (k + 1) → Matrix (Fin f) (Fin f) Λ) (hβ : ∀ i, IsUnit (β i).det)
def frmEquiv : (Fin r → Λ) ≃ₗ[Λ] (Fin (k + 1) × Fin f → Matrix (Fin 2) (Fin 2) Λ) where
  toFun z p := Matrix.of fun a b => ∑ t, z (e.symm ((p.1, t), a, b.rev)) * β p.1 t p.2
  invFun v j := ∑ t, v ((e j).1.1, t) (e j).2.1 (e j).2.2.rev * (β (e j).1.1)⁻¹ t (e j).1.2
  map_add' x y := by
    funext p
    refine Matrix.ext fun a b => ?_
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext p
    refine Matrix.ext fun a b => ?_
    simp [Finset.mul_sum, mul_assoc]
  left_inv z := by
    funext j
    obtain ⟨⟨⟨i, s⟩, a, b⟩, rfl⟩ := e.symm.surjective j
    simp only [Matrix.of_apply, Fin.rev_rev, Equiv.apply_symm_apply]
    have h1 : (β i) * (β i)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (hβ i)
    have h2 := congrArg (fun v => v s) (Matrix.vecMul_vecMul (fun t => z (e.symm ((i, t), a, b))) (β i) (β i)⁻¹)
    simp only [h1, Matrix.vecMul_one] at h2
    rw [← h2]
    simp [Matrix.vecMul, dotProduct]
  right_inv v := by
    funext p
    refine Matrix.ext fun a b => ?_
    obtain ⟨i, s⟩ := p
    simp only [Equiv.apply_symm_apply, Matrix.of_apply, Fin.rev_rev]
    have h1 : (β i)⁻¹ * (β i) = 1 := Matrix.nonsing_inv_mul _ (hβ i)
    have h2 := congrArg (fun u => u s) (Matrix.vecMul_vecMul (fun t => v (i, t) a b) (β i)⁻¹ (β i))
    simp only [h1, Matrix.vecMul_one] at h2
    rw [← h2]
    simp [Matrix.vecMul, dotProduct]
def frmBasis : Module.Basis (Fin r) Λ (Fin (k + 1) × Fin f → Matrix (Fin 2) (Fin 2) Λ) :=
  (Pi.basisFun Λ (Fin r)).map (frmEquiv e β hβ)
theorem sum_frmBasis (z : Fin r → Λ) (i : Fin (k + 1)) (s : Fin f) (a b : Fin 2) :
    (∑ j, z j • frmBasis e β hβ j) (i, s) a b = ∑ t, z (e.symm ((i, t), a, b.rev)) * β i t s := by
  have h : ∑ j, z j • frmBasis e β hβ j = frmEquiv e β hβ z := by
    have : z = ∑ j, z j • Pi.basisFun Λ (Fin r) j := ((Pi.basisFun Λ (Fin r)).sum_repr z).symm.trans (by simp)
    conv_rhs => rw [this]
    rw [map_sum]
    simp [frmBasis]
  rw [h]
  rfl
end basis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def basePlaceCoordinates {w : Pl F} {N f : ℕ} (c : Fin f → Fin 4 → TameTaylorWilesSystems.Gv w 4 → ZMod N) (B : Matrix (Fin 2) (Fin 2) (Fv w)) :
    Fin f → Matrix (Fin 2) (Fin 2) (ZMod N) := fun s => unipotentCoordinateMatrix (c s) B
theorem isBasePlaceLevelData_of_coordinates {w : Pl F} {l m f : ℕ} {J : Subgroup (TameTaylorWilesSystems.Gv w 4)} (hJ : J ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 4))
    {c : Fin f → Fin 4 → TameTaylorWilesSystems.Gv w 4 → ZMod (l ^ m)}
    (h2 : ∀ i j k k', k ∈ J → k' ∈ J → lowerLeftBlock k.val = 0 → lowerLeftBlock k'.val = 0 → c i j (k * k') = c i j k + c i j k')
    (h3 : ∀ t : Fin f → Fin 4 → ZMod (l ^ m), ∃ B, blockUnipotent B ∈ J ∧ ∀ i j, c i j (blockUnipotent B) = t i j)
    (h4 : ∀ B, blockUnipotent B ∈ J → ((∀ i j, c i j (blockUnipotent B) = 0) ↔ blockUnipotent (((l : Fv w) ^ m)⁻¹ • B) ∈ J))
    (h5 : ∀ B, (∀ i j, Valued.v (B i j) ≤ WithZero.exp (-(2 * m + 1 : ℤ))) → blockUnipotent B ∈ J ∧ ∀ i j, c i j (blockUnipotent B) = 0) :
    UnramifiedIntegralLevel.IsBasePlaceLevelData w l m f (uZero J) (basePlaceCoordinates c) := by
  refine ⟨fun B hB i j => ?_, fun B hB B' hB' => ?_, fun t => ?_, fun B hB => ?_, fun B hB => ?_⟩
  · have h := (integral_of_mem_integralGL (hJ hB)).1
    have e : B i j = upperRightBlock₂ (blockUnipotent (tw B)).val i j.rev := by rw [upperRightBlock_blockUnipotent]; simp [tw]
    rw [e]
    exact mem_localIntegerSubring₂.1 (h _ _)
  · funext s
    refine Matrix.ext fun a b => ?_
    show c s _ (blockUnipotent (tw (B + B'))) = c s _ (blockUnipotent (tw B)) + c s _ (blockUnipotent (tw B'))
    rw [tw_add, blockUnipotent_add]
    exact h2 _ _ _ _ hB hB' (lowerLeftBlock_blockUnipotent _) (lowerLeftBlock_blockUnipotent _)
  · obtain ⟨B, hB, ht⟩ := h3 fun s => ![t s 0 1, t s 0 0, t s 1 1, t s 1 0]
    refine ⟨tw B, ?_, ?_⟩
    · show blockUnipotent (tw (tw B)) ∈ J
      rwa [tw_tw]
    · funext s
      refine Matrix.ext fun a b => ?_
      show c s _ (blockUnipotent (tw (tw B))) = _
      rw [tw_tw, ht]
      fin_cases a <;> fin_cases b <;> rfl
  · have e : (∀ i j, c i j (blockUnipotent (tw B)) = 0) ↔ basePlaceCoordinates c B = 0 := by
      constructor
      · intro h
        funext s
        refine Matrix.ext fun a b => ?_
        exact h _ _
      · intro h s j
        have e0 := fun a b => congrFun (congrFun (congrFun h s) a) b
        fin_cases j
        · exact e0 0 1
        · exact e0 0 0
        · exact e0 1 1
        · exact e0 1 0
    rw [← e, h4 _ hB]
    rfl
  · have := h5 (tw B) (fun i j => hB _ _)
    refine ⟨this.1, ?_⟩
    funext s
    exact Matrix.ext fun a b => this.2 _ _
end FrameBasisCoordinates
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
open _root_.ArithmeticGroupCohomology.SiegelIntegralityBlocks
namespace SiegelCocycleLattice
open UnramifiedIntegralLevel MatrixCocycleComponents FrameBasisCoordinates
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {l m : ℕ} [NeZero (l ^ m)] {Λ : Type} [CommRing Λ] (hΛ : ((l ^ m : ℕ) : Λ) = 0) {k f : ℕ}
  {wl : Fin (k + 1) → Pl F} (τ : ∀ i, Fin f → (localIntegerSubring₂ (wl i) →+* Λ))
  (κ : ∀ i, LocalIntegers (wl i) →+ (Fin f → ZMod (l ^ m)))
  (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (Sq : SiegelLeviProjection₃ F) (ιP : siegel F →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
  (hι : ∀ γ, (ιP γ).1 = unitaryRationalToAdelic F γ.1) (M : GLa F 2) (cc : Fin f → Fin 4 → TameTaylorWilesSystems.Gv (wl 0) 4 → ZMod (l ^ m))
  (β : Fin (k + 1) → Matrix (Fin f) (Fin f) Λ)
  (hτ : ∀ i, i ≠ 0 → ∀ s (x : localIntegerSubring₂ (wl i)), τ i s x = ∑ t, ((κ i ⟨x.1, x.2⟩ t).val : Λ) * β i t s) (hβ0 : β 0 = 1)
abbrev siegelComponentCocycle (g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : Fin (k + 1) × Fin f → Matrix (Fin 2) (Fin 2) Λ :=
  componentCocycle hΛ τ (fun i => cmS (wl i)) cc g
include hι hτ hβ0 in
theorem siegelComponentCocycle_kc_eq_sum (c : Matrix (Fin 2) (Fin 2) F) (hc : cᴴ = -c) (hint : ∀ w i j, Valued.v (localTMatrix w M c i j) ≤ 1)
    (i : Fin (k + 1)) (s : Fin f) (a b : Fin 2) : siegelComponentCocycle hΛ τ cc (kc Sa ιP M c hc) (i, s) a b =
      ∑ t, zc hΛ (skewLatticeCoords wl κ (basePlaceCoordinates cc) M c (i, t) a b.rev) * β i t s := by
  have e : ∀ i, cmS (wl i) (kc Sa ιP M c hc) = blockUnipotent (tw (localTMatrix (wl i) M c)) := fun i =>
    unitaryComponent_conjUnipotent Sa ιP hι M (wl i) c hc
  by_cases h : i = 0
  · subst h
    rw [hβ0]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [componentCocycle, skewLatticeCoords, basePlaceCoordinates, if_true, e]
    fin_cases a <;> fin_cases b <;> rfl
  · simp only [componentCocycle, skewLatticeCoords, if_neg h, e]
    have hT : EntriesInSubring₂ (localIntegerSubring₂ (wl i)) (localTMatrix (wl i) M c) := fun p q => mem_localIntegerSubring₂.2 (hint _ p q)
    have hT' : EntriesInSubring₂ (localIntegerSubring₂ (wl i)) (tw (localTMatrix (wl i) M c)) := fun p q => hT p q.rev
    unfold xf
    rw [upperRightBlock_blockUnipotent, lowerRightBlock_blockUnipotent_inv, Matrix.mul_one, reduceMatrix_apply _ hT', hτ i h]
    refine Finset.sum_congr rfl fun t _ => ?_
    have e2 : toIntW (localTMatrix (wl i) M c a b.rev) = ⟨localTMatrix (wl i) M c a b.rev, hT _ _⟩ :=
      Subtype.ext (toIntW_coe (hint _ _ _))
    simp only [Matrix.of_apply, e2, zc_apply_eq_natCast_val]
    rfl
variable (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)) (K : Subgroup (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))
  (hK : ∀ g, g ∈ K ↔ ∀ w, unitaryComponent w g.1 ∈ J w)
  (hJw : ∀ w, w ≠ wl 0 → ∀ B, blockUnipotent B ∈ J w ↔ ∀ i j, Valued.v (B i j) ≤ 1)
  (hJ0 : ∀ B ∈ uZero (J (wl 0)), ∀ i j, Valued.v (B i j) ≤ 1)
  (ρK : K →* Module.End Λ (Fin (k + 1) × Fin f → Matrix (Fin 2) (Fin 2) Λ))
include hι hK hJw hJ0 hτ hβ0 in
theorem latt_siegelComponentCocycle (habs : LatticeBasisLift) (hl1 : 1 < l ^ m) (hβ : ∀ i, IsUnit (β i).det)
    (hL : AddGroup.FG (skewLatticeGroup wl M (uZero (J (wl 0)))) ∧
      (∀ t, ∃ c ∈ skewLatticeGroup wl M (uZero (J (wl 0))), skewLatticeCoords wl κ (basePlaceCoordinates cc) M c = t) ∧
      (∀ c ∈ skewLatticeGroup wl M (uZero (J (wl 0))), ∀ c' ∈ skewLatticeGroup wl M (uZero (J (wl 0))),
        skewLatticeCoords wl κ (basePlaceCoordinates cc) M (c + c') = skewLatticeCoords wl κ (basePlaceCoordinates cc) M c + skewLatticeCoords wl κ (basePlaceCoordinates cc) M c') ∧
      ∀ c ∈ skewLatticeGroup wl M (uZero (J (wl 0))), skewLatticeCoords wl κ (basePlaceCoordinates cc) M c = 0 ↔
        ∃ h ∈ skewLatticeGroup wl M (uZero (J (wl 0))), c = (l ^ m : ℕ) • h)
    (hx : ∀ a b : K, siegelComponentCocycle hΛ τ cc (a * b) = siegelComponentCocycle hΛ τ cc a + ρK a (siegelComponentCocycle hΛ τ cc b))
    (hd : ∀ a b : K, piL wl a = piL wl b → siegelComponentCocycle hΛ τ cc a = siegelComponentCocycle hΛ τ cc b)
    (hρ : ∀ a : K, Sa.pr a = 1 → ρK a = 1) :
    IsLatticeSubgroup Λ (stabilizerLeviKernel Sa Sq ιP M K) (fun γ => cocycleAtBetaInverse K (piL wl) (siegelComponentCocycle hΛ τ cc) ((ιP γ.1)⁻¹ * Sa.sec M) -
      cocycleAtBetaInverse K (piL wl) (siegelComponentCocycle hΛ τ cc) (Sa.sec M)) := by
  obtain ⟨hFG, hsu, hadd, hker⟩ := hL
  let e := (Fintype.equivFin ((Fin (k + 1) × Fin f) × Fin 2 × Fin 2)).symm
  let κf : skewLatticeGroup wl M (uZero (J (wl 0))) → (Fin (Fintype.card ((Fin (k + 1) × Fin f) × Fin 2 × Fin 2)) → ZMod (l ^ m)) :=
    fun c j => skewLatticeCoords wl κ (basePlaceCoordinates cc) M c.1 (e j).1 (e j).2.1 (e j).2.2
  have hκ : ∀ a b, κf (a + b) = κf a + κf b := fun a b => by
    funext j
    show skewLatticeCoords wl κ (basePlaceCoordinates cc) M (a.1 + b.1) _ _ _ = _
    rw [hadd a.1 a.2 b.1 b.2]; rfl
  refine latt_of_coordinates habs _ _ _ (l ^ m) (frmBasis e β hβ) (AddMonoidHom.mk' κf hκ)
    (MulEquiv.ofBijective (nHom Sa Sq ιP hι M wl J K hK hJw hJ0) (nHom_bij Sa Sq ιP hι M wl J K hK hJw hJ0))
    hl1 hΛ hFG ?_ ?_ ?_ ?_
  · intro n g hn h
    apply Subtype.ext
    have h1 : n • g.1 = 0 := congrArg Subtype.val h
    refine Matrix.ext fun i j => ?_
    have h2 : n • g.1 i j = 0 := congrFun (congrFun h1 i) j
    rw [nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hn.ne')
  · intro t
    obtain ⟨c, hc, h⟩ := hsu (fun p => Matrix.of fun a b => t (e.symm (p, a, b)))
    refine ⟨⟨c, hc⟩, ?_⟩
    funext j
    show skewLatticeCoords wl κ (basePlaceCoordinates cc) M c (e j).1 (e j).2.1 (e j).2.2 = _
    rw [h]
    simp
  · intro g
    constructor
    · intro h
      have h0 : skewLatticeCoords wl κ (basePlaceCoordinates cc) M g.1 = 0 := by
        funext p
        refine Matrix.ext fun a b => ?_
        have := congrFun h (e.symm (p, a, b))
        simpa [κf] using this
      obtain ⟨h1, h2, h3⟩ := (hker g.1 g.2).1 h0
      exact ⟨⟨h1, h2⟩, Subtype.ext h3⟩
    · rintro ⟨h, rfl⟩
      have h0 := (hker _ ((l ^ m) • h).2).2 ⟨h.1, h.2, rfl⟩
      funext j
      show skewLatticeCoords wl κ (basePlaceCoordinates cc) M ((l ^ m) • h).1 (e j).1 (e j).2.1 (e j).2.2 = 0
      rw [h0]; rfl
  · intro g
    have hc := g.2.1
    have hmem : kc Sa ιP M g.1 hc ∈ K := (mem_G Sa ιP hι M wl J K hK hJw hJ0 g.1 hc).1 g.2
    let kk : K := ⟨(kc Sa ιP M g.1 hc)⁻¹, K.inv_mem hmem⟩
    have e1 : (ιP (nF g.1 hc))⁻¹ * Sa.sec M = Sa.sec M * kk.1 := by
      simp [kk, kc, mul_assoc]
    have hk : ρK kk⁻¹ = 1 := hρ _ (by
      have := pr_kc_eq_one Sa ιP hι M g.1 hc
      simpa [kk] using this)
    have e2 := yfun_mul_sub_of_act_inv_eq_one K (piL wl) ρK (siegelComponentCocycle hΛ τ cc) hx hd (Sa.sec M) kk hk
    have e3 : (ιP (nF g.1 hc))⁻¹ * Sa.sec M = Sa.sec M * kk.1 := e1
    show cocycleAtBetaInverse K (piL wl) (siegelComponentCocycle hΛ τ cc) ((ιP (nF g.1 hc))⁻¹ * Sa.sec M) - _ = _
    rw [e3, e2]
    have e4 : ((kk⁻¹ : K) : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = kc Sa ιP M g.1 hc := by simp [kk]
    rw [e4]
    funext p
    obtain ⟨i, s⟩ := p
    refine Matrix.ext fun a b => ?_
    rw [siegelComponentCocycle_kc_eq_sum hΛ τ κ Sa ιP hι M cc β hτ hβ0 g.1 hc g.2.2.1, sum_frmBasis]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [zc_apply_eq_natCast_val]
    simp [κf, e]
end SiegelCocycleLattice
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
open _root_.ArithmeticGroupCohomology.SiegelIntegralityBlocks
namespace UnramifiedEmbeddingCore
open UnramifiedIntegralLevel MatrixCocycleComponents FrameBasisCoordinates SiegelCocycleLattice
set_option maxHeartbeats 1000000 in
theorem unitary_embedding_of_place_enumeration (h1 : Emb) (h3 : SiegEx) (hBk : BocksteinDataExists) (hAbs : LatticeBasisLift) (hBl : BlocksU)
    {F : Type} [Field F] [NumberField F] [IsCMField F] {l m : ℕ} {S₀ Λ T : Type} [CommRing S₀] [CommRing Λ]
    [CommRing T] [Algebra (GeometricSumRing S₀ (l ^ m)) Λ] [Algebra (GeometricSumRing S₀ (l ^ m)) T] (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4))
    (L : Level (GeometricSumRing S₀ (l ^ m)) (UUa F)) (LM : Level (GeometricSumRing S₀ (l ^ m)) (GLa F 2))
    (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (ιP : siegel F →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) {k f : ℕ} (wl : Fin (k + 1) → Pl F)
    (lam : J (wl 0) →* Multiplicative (ZMod (l ^ m))) (χ₀ : LM.K →* S₀ˣ) (Js : Finset (Pl F))
    (aP : (L.res (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).Act T) (aM : LM.Act T) (b q : ℕ)
    (hl : l.Prime) (h5 : 5 ≤ l) (hm : 0 < m) (hover : ∀ i, (l : 𝓞 F) ∈ (wl i).asIdeal)
    (hcov' : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → ∃ i, w = wl i ∨ w = cP (E := F) (wl i))
    (hinj : Function.Injective wl) (hcc : ∀ i j, wl i ≠ cP (E := F) (wl j))
    (hroot : algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (AdjoinRoot.root _) = 1)
    (honto : ∀ x : Λ, ∃ s : S₀, algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (AdjoinRoot.of _ s) = x)
    (hι : ∀ γ, (ιP γ).1 = unitaryRationalToAdelic F γ.1) (hLev : IsLev J) (hLK : L.K = unitaryProductLevel₃ J)
    (hJl : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → w ≠ wl 0 → J w = TameTaylorWilesSystems.Kx w 4)
    (hprK : ∀ k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F), k.1 ∈ L.K → Sa.pr k ∈ LM.K) (hsecK : ∀ g ∈ LM.K, (Sa.sec g).1 ∈ L.K)
    (hunip : ∀ w, w ≠ wl 0 → ∀ g ∈ TameTaylorWilesSystems.Kx w 4, ulB g.val = 1 → lowerRightBlock₂ g.val = 1 → lowerLeftBlock g.val = 0 → g ∈ J w)
    (hchi : ∀ (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (h : unitaryComponent (wl 0) k.1 ∈ J (wl 0)) (h' : Sa.pr k ∈ LM.K), k.1 ∈ L.K → L.chi k.1 =
      AdjoinRoot.of _ (χ₀ ⟨_, h'⟩ : S₀) * AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨_, h⟩)).val)
    (hJs : ∀ w ∈ Js, (l : 𝓞 F) ∈ w.asIdeal ∧ cP (E := F) w ∈ Js ∧ w ≠ wl 0)
    (hχ : ∀ (g : LM.K) (n : Pl F → ℤ), (∀ w ∈ Js, IsNormCongruent l w m (localComponentGL w g.1).val.det (n w)) →
      algebraMap _ Λ (LM.χ g : GeometricSumRing S₀ (l ^ m)) =
        algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (AdjoinRoot.of _ (χ₀ g : S₀)) * ∏ w ∈ Js, (n w : Λ) ^ 2)
    (hop : ∀ t, aM.op t - MonoidAlgebra.mapDomain Sa.pr (aP.op t) ∈ LM.ideal)
    (hsup : ∀ t, ∀ h ∈ (aP.op t).coeff.support, IsTrivialAbovePrime l h.1) (hb : b < 4 * f) (hf : 0 < f)
    (cc : Fin f → Fin 4 → TameTaylorWilesSystems.Gv (wl 0) 4 → ZMod (l ^ m)) (z₀ : Fin f) (hz₀ : z₀.val = 0)
    (c1 : ∀ k (hk : k ∈ J (wl 0)), lowerLeftBlock k.val = 0 → cc z₀ 0 k = Multiplicative.toAdd (lam ⟨k, hk⟩))
    (c2 : ∀ i j k k', k ∈ J (wl 0) → k' ∈ J (wl 0) → lowerLeftBlock k.val = 0 → lowerLeftBlock k'.val = 0 → cc i j (k * k') = cc i j k + cc i j k')
    (hLev0 : IsBasePlaceLevelData (wl 0) l m f (uZero (J (wl 0))) (basePlaceCoordinates cc))
    (κ : ∀ i, LocalIntegers (wl i) →+ (Fin f → ZMod (l ^ m))) (τ : ∀ i, Fin f → (localIntegerSubring₂ (wl i) →+* Λ))
    (β : Fin (k + 1) → Matrix (Fin f) (Fin f) Λ) (hβ : ∀ i, IsUnit (β i).det) (hβ0 : β 0 = 1)
    (hτ : ∀ i, i ≠ 0 → ∀ s (x : localIntegerSubring₂ (wl i)), τ i s x = ∑ t, ((κ i ⟨x.1, x.2⟩ t).val : Λ) * β i t s)
    (hN : ∀ i, i ≠ 0 → ∀ (y : localIntegerSubring₂ (wl i)) (n : ℤ), IsNormCongruent l (wl i) m y.1 n → ∏ s, τ i s y = n)
    (hex : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → ∀ y : Fv w, Valued.v y ≤ 1 → ∃ n : ℤ, IsNormCongruent l w m y n)
    (hcj : ∀ (w : Pl F) (y : Fv w) (n : ℤ), (l : 𝓞 F) ∈ w.asIdeal →
      (IsNormCongruent l w m y n ↔ IsNormCongruent l (cP (E := F) w) m (UnitaryLift.cL (E := F) rfl y) n))
    (hLatM : ∀ M : GLa F 2, AddGroup.FG (skewLatticeGroup wl M (uZero (J (wl 0)))) ∧
      (∀ t, ∃ c ∈ skewLatticeGroup wl M (uZero (J (wl 0))), skewLatticeCoords wl κ (basePlaceCoordinates cc) M c = t) ∧
      (∀ c ∈ skewLatticeGroup wl M (uZero (J (wl 0))), ∀ c' ∈ skewLatticeGroup wl M (uZero (J (wl 0))),
        skewLatticeCoords wl κ (basePlaceCoordinates cc) M (c + c') = skewLatticeCoords wl κ (basePlaceCoordinates cc) M c + skewLatticeCoords wl κ (basePlaceCoordinates cc) M c') ∧
      ∀ c ∈ skewLatticeGroup wl M (uZero (J (wl 0))), skewLatticeCoords wl κ (basePlaceCoordinates cc) M c = 0 ↔
        ∃ h ∈ skewLatticeGroup wl M (uZero (J (wl 0))), c = (l ^ m : ℕ) • h) :
    ∃ α : coh aM Λ (rationalToAdelicGL₅ F 2) q →ₗ[T] coh aP (RingHom.ker (algebraMap (GeometricSumRing S₀ (l ^ m)) Λ)) ιP (2 * f * Js.card + b + q + 1),
      Function.Injective α := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  obtain rfl : z₀ = 0 := Fin.ext hz₀
  have : NeZero (l ^ m) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hl1 : 1 < l ^ m := Nat.one_lt_pow hm.ne' hl.one_lt
  have hΛ : ((l ^ m : ℕ) : Λ) = 0 := root_sum (S₀ := S₀) (l ^ m) hroot
  let Sq : SiegelLeviProjection₃ F := (h3 F).some
  let LP := L.res (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype
  have hK : ∀ g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F), g ∈ LP.K ↔ ∀ w, unitaryComponent w g.1 ∈ J w := fun g => by
    show g.1 ∈ L.K ↔ _
    rw [hLK]
    simp [unitaryProductLevel₃, Subgroup.mem_iInf]
  have hJJ : ∀ w, J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := fun w => (hLev.1 w).2
  have hJw : ∀ w, w ≠ wl 0 → ∀ B, blockUnipotent B ∈ J w ↔ ∀ i j, Valued.v (B i j) ≤ 1 := fun w hw B =>
    ⟨fun h i j => entry_unip (integral_of_mem_integralGL (hJJ w h)).1 i j,
      fun h => hunip w hw _ (mem_maximalCompact_of_integral (integral_blockUnipotent h) (integral_blockUnipotent_inv h)) (upperLeftBlock_blockUnipotent B) (lowerRightBlock_blockUnipotent B) (lowerLeftBlock_blockUnipotent B)⟩
  have hJ0 := hLev0.int
  let s : LM.K →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := Sa.sec.comp LM.K.subtype
  have hne : ∀ i, i ≠ 0 → J (wl i) = TameTaylorWilesSystems.Kx (wl i) 4 := fun i h =>
    hJl (wl i) (hover i) (fun e => h (hinj e))
  have hqb : ∀ i, i ≠ 0 → ∀ g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F), g ∈ LP.K → cmS (wl i) g ∈ Qb (localIntegerSubring₂ (wl i)) := fun i h g hg => by
    have h2 := (hK g).1 hg (wl i)
    rw [hne i h] at h2
    exact unitaryComponent_siegel_mem_integralParabolic (wl i) g (integral_of_mem_maximalCompact h2).1 (integral_of_mem_maximalCompact h2).2
  have hs : ∀ i, i ≠ 0 → ∀ r, cmS (wl i) (s r) ∈ Qb (localIntegerSubring₂ (wl i)) := fun i h r =>
    hqb i h _ (hsecK r.1 r.2)
  let prK : LP.K →* LM.K := (Sa.pr.comp LP.K.subtype).codRestrict LM.K fun g => hprK g.1 g.2
  let cm := fun i => cmS (wl i)
  let A := upperBlockFamily τ s cm hs
  let D := allD τ s cm hs
  let Js' := Finset.univ.filter fun i => wl i ∈ Js
  have hJs' : ∀ w ∈ Js, (l : 𝓞 F) ∈ w.asIdeal ∧ cP (E := F) w ∈ Js := fun w hw => ⟨(hJs w hw).1, (hJs w hw).2.1⟩
  have hcard : Js.card = 2 * Js'.card := (exists_half_of_conjStable_places (Λ := Λ) Js hJs' hinj hcc hcov' fun _ => 1).1
  obtain ⟨B, B', hρ, hρ', hξ', hξ, hφ⟩ := hBl Λ LM.K k f' b (2 * (f' + 1) * Js.card + b) A D Js' (six_unit hl h5 hΛ) hb
    (by simpa [Js'] using fun h => (hJs _ h).2.2 rfl)
    (fun r i => ⟨upperBlockFamily_zero τ s cm hs r i, lower_block_family_zero τ s cm hs r i⟩) (by rw [hcard]; ring)
  let ρK : LP.K →* Module.End Λ (Fin (k + 1) × Fin (f' + 1) → Matrix (Fin 2) (Fin 2) Λ) := B.ρ.comp prK
  have hxc : ∀ a b' : LP.K, siegelComponentCocycle hΛ τ cc (a * b') = siegelComponentCocycle hΛ τ cc a + ρK a (siegelComponentCocycle hΛ τ cc b') := fun a b' => by
    funext i
    have := componentCocycle_mul hΛ τ LP.K prK s cm cc hs (fun i h g => hqb i h g.1 g.2)
      (fun i _ g => ⟨upperLeftBlock_section_projection Sa (wl i) g.1, lowerRightBlock_section_projection Sa (wl i) g.1⟩)
      (fun t j x y => c2 t j _ _ ((hK x.1).1 x.2 _) ((hK y.1).1 y.2 _) (lowerLeftBlock_unitaryComponent_siegel _ x.1) (lowerLeftBlock_unitaryComponent_siegel _ y.1)) a b' i
    rw [Pi.add_apply]
    show _ = _ + B.ρ (prK a) _ i
    rw [hρ]
    exact this
  have hxd : ∀ a b' : LP.K, piL wl a = piL wl b' → siegelComponentCocycle hΛ τ cc a = siegelComponentCocycle hΛ τ cc b' := fun a b' h =>
    componentCocycle_dep hΛ τ cm cc fun i => congrFun h i
  let lamK : LP.K →* Multiplicative (ZMod (l ^ m)) :=
    lam.comp (((cmS (wl 0)).comp LP.K.subtype).codRestrict (J (wl 0)) fun g => (hK g.1).1 g.2 _)
  have hlk : ∀ a b' : LP.K, piL wl a = piL wl b' → lamK a = lamK b' := fun a b' h =>
    congrArg lam (Subtype.ext (congrFun h 0))
  let ell := ellOfBeta LP.K (piL wl) lamK
  let lv : (Fin (k + 1) × Fin (f' + 1) → Matrix (Fin 2) (Fin 2) Λ) →ₗ[Λ] Λ :=
    { toFun := fun v => -(v (0, 0) 0 0)
      map_add' := fun a b' => by
        show -(a (0, 0) 0 0 + b' (0, 0) 0 0) = _
        ring
      map_smul' := fun c v => by
        show -(c * v (0, 0) 0 0) = c * -(v (0, 0) 0 0)
        ring }
  have hlv : ∀ g : LP.K, lv (siegelComponentCocycle hΛ τ cc g) = -((Multiplicative.toAdd (lamK g)).val : Λ) := fun g => by
    show -(siegelComponentCocycle hΛ τ cc g (0, 0) 0 0) = _
    have h2 : siegelComponentCocycle hΛ τ cc g (0, 0) 0 0 = zc hΛ (cc 0 0 (unitaryComponent (wl 0) g.1.1)) := by
      simp only [siegelComponentCocycle, componentCocycle, if_true]; rfl
    rw [h2, c1 _ ((hK g.1).1 g.2 _) (lowerLeftBlock_unitaryComponent_siegel _ g.1), zc_apply_eq_natCast_val]
    rfl
  have h3n : 3 ≤ l ^ m := by
    have := Nat.le_self_pow hm.ne' l
    omega
  have hodd : Odd (l ^ m) := (hl.odd_of_ne_two (by omega)).pow
  let χ' : LP.K →* S₀ˣ := χ₀.comp prK
  have hfac : ∀ g, (LP.χ g : GeometricSumRing S₀ (l ^ m)) = AdjoinRoot.of _ (χ' g : S₀) * AdjoinRoot.root _ ^
      (Multiplicative.toAdd (lamK g)).val := fun g => by
    have h2 := hchi g.1 ((hK g.1).1 g.2 _) (hprK g.1 g.2) g.2
    rw [Level.chi, dif_pos (show g.1.1 ∈ L.K from g.2)] at h2
    exact h2
  obtain ⟨Z, hZ⟩ := hBk (l ^ m) S₀ Λ (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) LP lamK χ' ell h3n hodd hroot honto hfac
    (fun g k' => ellOfBeta_mul LP.K (piL wl) lamK hlk g k')
  have idet : ∀ {w : Pl F} {X : Matrix (Fin 2) (Fin 2) (Fv w)}, EntriesInSubring₂ (localIntegerSubring₂ w) X → X.det ∈ localIntegerSubring₂ w := fun {w X} h => by
    rw [det_fin_two]
    exact (localIntegerSubring₂ w).sub_mem ((localIntegerSubring₂ w).mul_mem (h _ _) (h _ _)) ((localIntegerSubring₂ w).mul_mem (h _ _) (h _ _))
  have hchr : ∀ g : LP.K, algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (LP.χ g : GeometricSumRing S₀ (l ^ m)) * (B.ξ (prK g) : Λ) =
      algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (LM.χ (prK g) : GeometricSumRing S₀ (l ^ m)) := fun g => by
    have hn : ∀ w ∈ Js, ∃ n : ℤ, IsNormCongruent l w m (localComponentGL w (prK g).1).val.det n := fun w hw => by
      obtain ⟨hlw, _, hne0⟩ := hJs w hw
      have h2 := (hK _).1 (hsecK (prK g).1 (prK g).2) w
      rw [hJl w hlw hne0] at h2
      have hi : EntriesInSubring₂ (localIntegerSubring₂ w) (ulB (cmS w (Sa.sec (prK g).1)).val) := fun a b' => (integral_of_mem_maximalCompact h2).1 _ _
      rw [upperLeftBlock_component_section] at hi
      exact hex w hlw _ (mem_localIntegerSubring₂.1 (idet hi))
    choose! n hnn using hn
    have hξv : (B.ξ (prK g) : Λ) = ∏ w ∈ Js, (n w : Λ) ^ 2 := by
      rw [hξ, (exists_half_of_conjStable_places Js hJs' hinj hcc hcov' fun w => (n w : Λ) ^ 2).2]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hiJ : wl i ∈ Js := (Finset.mem_filter.1 hi).2
      have hi0 : i ≠ 0 := fun h => (hJs _ hiJ).2.2 (by rw [h])
      have hX := intU (hs i hi0 (prK g))
      have hY := entriesInSubring_lowerRightBlock (Subgroup.inv_mem _ (hs i hi0 (prK g)))
      have dA : ∏ j, (A (prK g) (i, j)).val.det = (n (wl i) : Λ) := by
        have hNr : IsNormCongruent l (wl i) m (ulB (cmS (wl i) (s (prK g))).val).det (n (wl i)) := by
          show IsNormCongruent l (wl i) m (ulB (cmS (wl i) (Sa.sec (prK g).1)).val).det _
          rw [upperLeftBlock_component_section]
          exact hnn _ hiJ
        rw [← hN i hi0 ⟨_, idet hX⟩ _ hNr]
        refine Finset.prod_congr rfl fun j _ => ?_
        show (upperBlockFamily τ s cm hs (prK g) (i, j)).val.det = _
        rw [upperBlockFamily_val_of_ne τ s cm hs (p := (i, j)) hi0]
        exact det_reduceMatrix _ hX (idet hX)
      have dD : ∏ j, (((D (prK g) (i, j))⁻¹ : GL (Fin 2) Λ)).val.det = (n (cP (E := F) (wl i)) : Λ) := by
        have hNr : IsNormCongruent l (wl i) m (lowerRightBlock₂ ((cmS (wl i) (s (prK g)))⁻¹).val).det (n (cP (E := F) (wl i))) := by
          show IsNormCongruent l (wl i) m (lowerRightBlock₂ ((cmS (wl i) (Sa.sec (prK g).1))⁻¹).val).det _
          rw [det_lowerRightBlock_component_section_inv, hcj _ _ _ (hover i)]
          have h2 := hnn (cP (E := F) (wl i)) (hJs _ hiJ).2.1
          have e : (localComponentGL (cP (E := F) (wl i)) (prK g).1).val.det = AutomorphicRepresentationsGL.ev (cP (E := F) (wl i)) (prK g).1.val.det :=
            ((AutomorphicRepresentationsGL.ev (cP (E := F) (wl i))).map_det (prK g).1.val).symm
          have e2 : AutomorphicRepresentationsGL.ev (cP (E := F) (wl i)) (star (star (prK g).1.val.det)) =
              UnitaryLift.cL (E := F) rfl (AutomorphicRepresentationsGL.ev (wl i) (star (prK g).1.val.det)) :=
            DefiniteUnitaryGroup.c_apply (UnitaryLift.cA F) rfl (star (prK g).1.val.det)
          rw [star_star] at e2
          rw [e, e2] at h2
          exact h2
        rw [← hN i hi0 ⟨_, idet hY⟩ _ hNr]
        refine Finset.prod_congr rfl fun j _ => ?_
        show (((allD τ s cm hs (prK g) (i, j))⁻¹ : GL (Fin 2) Λ)).val.det = _
        rw [lower_block_family_inv_val_of_ne τ s cm hs (p := (i, j)) hi0]
        exact det_reduceMatrix _ hY (idet hY)
      rw [Finset.prod_pow, Finset.prod_mul_distrib, dA, dD, mul_pow]
    rw [hχ (prK g) n hnn, hfac g, map_mul, map_pow, hroot, one_pow, mul_one, hξv]
    rfl
  let X : Strat ιP (rationalToAdelicGL₅ F 2) LP LM B :=
    { pr := Sa.pr
      sec := Sa.sec
      prq := Sq.pr
      leviSection := Sq.sec
      projectionSection := siegel_projection_section Sa
      proj_leviSection := siegel_projection_section Sq
      stratumProjectionRational := siegel_projection_rational_embedding Sa Sq ιP hι
      sec_rat := fun γ => Subtype.ext (by rw [Sa.sec_val, hι, Sq.sec_val, mH_ratGL_eq_ratUU_mH])
      prK := fun g hg => hprK g hg
      secK := fun g hg => hsecK g hg
      chr := hchr
      y := cocycleAtBetaInverse LP.K (piL wl) (siegelComponentCocycle hΛ τ cc)
      yK := fun g g' k' => act_yfun_mul_sub_yfun_mul LP.K (piL wl) ρK _ hxc hxd g g' k'
      lat := fun M => latt_siegelComponentCocycle hΛ τ κ Sa Sq ιP hι M cc β hτ hβ0 J LP.K hK hJw hJ0 ρK hAbs hl1 hβ (hLatM M) hxc hxd (fun a h => by
        have e : prK a = 1 := Subtype.ext h
        show B.ρ (prK a) = 1
        rw [e, map_one]) }
  exact h1 (GeometricSumRing S₀ (l ^ m)) Λ _ (siegel F) (GLq F 2) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (GLa F 2) T ιP (rationalToAdelicGL₅ F 2) LP LM
    (2 * (f' + 1) * Js.card + b) B B' X aP aM q (l ^ m) Z lv hρ' hξ' (fun v => hφ v)
    (fun g g' => by
      rw [hZ]
      exact lv_yfun_sub_eq_ellOfBeta_sub LP.K (piL wl) (siegelComponentCocycle hΛ τ cc) lamK hΛ lv hlv g g') hop
    (fun t h hh g => yfun_mul_of_proj_eq_one LP.K (piL wl) _ hxd g h (funext fun i => hsup t h hh (wl i) (hover i)))
end UnramifiedEmbeddingCore
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
open _root_.ArithmeticGroupCohomology.SiegelIntegralityBlocks
open UnramifiedIntegralLevel MatrixCocycleComponents FrameBasisCoordinates in
theorem unramifiedUnitaryEmbedding_of_lattice (h1 : Emb) (h3 : SiegEx) (hR : ResMap) (hN : NrmGl) (hL : BasePlaceCoordinatesExist) (hB : BlocksU) (hBk : BocksteinDataExists)
    (hAbs : LatticeBasisLift) (hLat : SkewLatticeUnramified) : UnramifiedUnitaryEmbedding := by
  intro F _ _ _ l m S₀ Λ T _ _ _ _ _ J J' L LM Sa ιP w₀ lam χ₀ Js aP aM b q hl h5 hm hall hroot honto hι hLev hLK hLMK
    hw₀ hFSX hJm hJmc hJl hprK hsecK hunip hchi hJs hχ hop hsup hb hfr
  obtain ⟨k, wl, hw0, hinj, hSw, hcov, hcc⟩ := transversal (finite_over (F := F) hl.ne_zero).toFinset
    (fun w => cP (E := F) w) (fun w hw => by simpa using natCast_mem_conjugatePlace₂ (by simpa using hw))
    (fun w _ => AutomorphyLiftingStatement.cPl_cPl w) (fun w hw => (hall w (by simpa using hw)).2) w₀ (by simpa using hw₀)
  subst hw0
  have hover : ∀ i, (l : 𝓞 F) ∈ (wl i).asIdeal := fun i => by simpa using hSw i
  have hcov' : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → ∃ i, w = wl i ∨ w = cP (E := F) (wl i) := fun w hw =>
    hcov w (by simpa using hw)
  obtain ⟨cc, c1, c2, c3, c4, c5⟩ := hL F (wl 0) l m (J (wl 0)) lam hl h5 hm (hall _ hw₀).1 hFSX
  have hfr' : ∀ i, HasFrm l (wl i) m Λ := fun i => hfr _ (hover i)
  unfold HasFrm at hfr'
  choose κ τ bb hκ hbu hτ hnm using hfr'
  let β : Fin (k + 1) → Matrix (Fin (commonResidueDegree F l)) (Fin (commonResidueDegree F l)) Λ := fun i => if i = 0 then 1 else bb i
  have hβ : ∀ i, IsUnit (β i).det := fun i => by
    by_cases h : i = 0
    · simp [β, h]
    · simpa [β, h] using hbu i
  have hLev0 := isBasePlaceLevelData_of_coordinates (fun B h => (hLev.1 (wl 0)).2 h) c2 c3 c4 c5
  refine UnramifiedEmbeddingCore.unitary_embedding_of_place_enumeration h1 h3 hBk hAbs hB J L LM Sa ιP wl lam χ₀ Js aP aM b q hl h5 hm hover hcov' hinj hcc hroot honto
    hι hLev hLK (fun w a c => (hJl w a c).1) hprK hsecK hunip hchi hJs hχ hop hsup hb (commonResidueDegree_pos l) cc ⟨0, commonResidueDegree_pos l⟩ rfl
    c1 c2 hLev0 κ (fun i s => integralSubringHom (τ i s)) β hβ (if_pos rfl) ?_ ?_ ?_ ?_ ?_
  · intro i hi s x
    simp only [β, if_neg hi]
    exact hτ i ⟨x.1, x.2⟩ s
  · intro i _ y n h
    exact hnm i ⟨y.1, y.2⟩ n h
  · intro w hw y hy
    exact (hR F w l m hl (hall w hw).1).2.2.2.1 y hy
  · intro w y n hw
    exact (hN F l m hl fun w hw => (hall w hw).1).1 w y n hw
  · intro M
    exact hLat F l m k wl M _ (basePlaceCoordinates cc) κ hl h5 hm hall hover hcov' hinj hcc hκ hLev0
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2 StablePlaceSetExists LargePrimeSplits
open _root_.ArithmeticGroupCohomology.FintzenShinCharacter
namespace CuspidalityReduction
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {l m : ℕ}

variable (l w m) in
def extendedZModMap (z : Fv w) : ZMod (l ^ m) :=
  if h : Valued.v z ≤ 1 then localZModSurjection l w m ⟨z, h⟩ else 0

theorem extendedZModMap_eq (x : LocalIntegers w) {z : Fv w} (h : (x : Fv w) = z) : extendedZModMap w l m z = localZModSurjection l w m x := by
  subst h
  have hx : Valued.v (x : Fv w) ≤ 1 := x.2
  rw [extendedZModMap, dif_pos hx]

theorem extendedZModMap_eq_zero_of_valuation_le (hz : ∀ e : LocalIntegers w, Valued.v (e : Fv w) ≤ WithZero.exp (-(m : ℤ)) → localZModSurjection l w m e = 0) {e : Fv w}
    (he : Valued.v e ≤ WithZero.exp (-(m : ℤ))) : extendedZModMap w l m e = 0 := by
  have h1 : Valued.v e ≤ 1 := he.trans exp_s_le
  rw [extendedZModMap_eq (z := e) (⟨e, h1⟩ : LocalIntegers w) rfl]
  exact hz _ he

theorem extendedZModMap_add (hz : ∀ e : LocalIntegers w, Valued.v (e : Fv w) ≤ WithZero.exp (-(m : ℤ)) → localZModSurjection l w m e = 0) {a b e : Fv w}
    (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) (he : Valued.v e ≤ WithZero.exp (-(m : ℤ))) :
    extendedZModMap w l m (a + b + e) = extendedZModMap w l m a + extendedZModMap w l m b := by
  have h1 : Valued.v e ≤ 1 := he.trans exp_s_le
  have hc : (((⟨a, ha⟩ : LocalIntegers w) + ⟨b, hb⟩ + ⟨e, h1⟩ : LocalIntegers w) : Fv w) = a + b + e := rfl
  rw [extendedZModMap_eq _ hc, extendedZModMap_eq (z := a) (⟨a, ha⟩ : LocalIntegers w) rfl,
    extendedZModMap_eq (z := b) (⟨b, hb⟩ : LocalIntegers w) rfl, map_add, map_add, hz ⟨e, h1⟩ he, add_zero]

def fintzenShinCharacter₂ (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ))
    (hz : ∀ e : LocalIntegers w, Valued.v (e : Fv w) ≤ WithZero.exp (-(m : ℤ)) → localZModSurjection l w m e = 0) (hm : 0 < m) :
    FintzenShinGroup w m hm →* Multiplicative (ZMod (l ^ m)) where
  toFun k := Multiplicative.ofAdd (extendedZModMap w l m (fintzenShinLinearForm w l m k.1.val))
  map_one' := by
    have h : extendedZModMap w l m (fintzenShinLinearForm w l m (1 : FintzenShinGroup w m hm).1.val) = 0 :=
      extendedZModMap_eq_zero_of_valuation_le hz (by simp [phi_one])
    rw [h]; rfl
  map_mul' a b := by
    have ha : InP w (4 * (m : ℤ)) (a.1.val - 1) := a.2
    have hb : InP w (4 * (m : ℤ)) (b.1.val - 1) := b.2
    have e : (a * b).1.val = a.1.val + b.1.val + ((a.1.val - 1) * (b.1.val - 1) - 1) := by
      simp only [Subgroup.coe_mul, Units.val_mul]; noncomm_ring
    rw [← ofAdd_add, e, phi_add, phi_add, phi_sub, phi_one, sub_zero]
    congr 1
    exact extendedZModMap_add hz (phi_val hv a) (phi_val hv b) (phi_le hv (InP.filtration_mul ha hb))

theorem ker_open_u (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ))
    (hz : ∀ e : LocalIntegers w, Valued.v (e : Fv w) ≤ WithZero.exp (-(m : ℤ)) → localZModSurjection l w m e = 0) (hm : 0 < m) :
    IsOpen (((fintzenShinCharacter₂ hv hz hm).ker.map (FintzenShinGroup w m hm).subtype : Subgroup (TameTaylorWilesSystems.Gv w 4)) : Set (TameTaylorWilesSystems.Gv w 4)) := by
  refine Subgroup.isOpen_mono (H₁ := TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w 4 (2 * m + 1)) ?_ (TameTaylorWilesSystems.UnitaryDatumConstruction₂.isOpen_principalCongruenceSubgroup₂ w 4 (2 * m + 1))
  refine (Subgroup.closure_le _).2 fun g hg => ?_
  have h2 : InP w (4 * ((2 * m : ℕ) : ℤ)) (g.val - 1) := mem_filtration_of_valued_le hg.2
  have hJ : g ∈ FintzenShinGroup w m hm := InP.mono h2 (by push_cast; omega)
  refine ⟨⟨g, hJ⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  have h3 : InP w (4 * (m : ℤ) + 4 * (m : ℤ)) (g.val - 1) := InP.mono h2 (by push_cast; omega)
  have h4 : Valued.v (fintzenShinLinearForm w l m g.val) ≤ WithZero.exp (-(m : ℤ)) := by
    have := phi_le hv h3
    rwa [phi_sub, phi_one, sub_zero] at this
  have h5 : extendedZModMap w l m (fintzenShinLinearForm w l m g.val) = 0 := extendedZModMap_eq_zero_of_valuation_le hz h4
  show Multiplicative.ofAdd (extendedZModMap w l m (fintzenShinLinearForm w l m g.val)) = 1
  rw [h5]; rfl

theorem inP_single_cyclicSucc (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (a : Fin 4) {s : Fv w} (hs : Valued.v s ≤ 1) :
    InP w (4 * (m : ℤ)) (Matrix.single a (cyclicSucc a) ((l : Fv w) ^ (m + tExp a) * s)) := by
  refine single_mem_filtration a _ ?_
  have h1 : Valued.v ((l : Fv w) ^ (m + tExp a)) ≤ WithZero.exp (-((4 * (m : ℤ) + fsPos a - fsPos (cyclicSucc a) + 3) / 4)) := by
    rw [v_pow hv, WithZero.exp_le_exp]
    have := tExp_spec a
    push_cast; omega
  rw [map_mul]
  exact (mul_le_of_le_one_right' hs).trans h1

theorem cusp_u (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (hp : l.Prime)
    (hz : ∀ e : LocalIntegers w, Valued.v (e : Fv w) ≤ WithZero.exp (-(m : ℤ)) → localZModSurjection l w m e = 0)
    (ht : Function.Surjective (localZModSurjection l w m)) (hm : 0 < m) (y : Multiplicative (ZMod (l ^ m)) →* ℂˣ)
    (hy : y ≠ 1) (g : TameTaylorWilesSystems.Gv w 4) (c : ℕ) (h0 : 0 < c) (h4 : c < 4) :
    ∃ u : FintzenShinGroup w m hm, (∀ a b : Fin 4, ¬ (a.val < c ∧ c ≤ b.val) →
      (g⁻¹ * u * g).val a b = (1 : Matrix (Fin 4) (Fin 4) (Fv w)) a b) ∧ y (fintzenShinCharacter₂ hv hz hm u) ≠ 1 := by
  obtain ⟨L, hL, a, hX⟩ := ex_pair g c h0 h4
  obtain ⟨s₀, hs₀⟩ := ht 1
  set c₀ := fintzenShinLinearForm w l m ((L⁻¹).val * Matrix.single a (cyclicSucc a) ((l : Fv w) ^ (m + tExp a)) * L.val) with hc₀
  have hc : Valued.v c₀ = 1 := val_X hv (inv_mem hL) hL a
  have hcne : c₀ ≠ 0 := fun e => by rw [e, map_zero] at hc; exact zero_ne_one hc
  set s : Fv w := (s₀ : Fv w) / c₀ with hsd
  have hsv : Valued.v s ≤ 1 := by
    rw [hsd, map_div₀, hc, div_one]; exact s₀.2
  set Y := Matrix.single a (cyclicSucc a) ((l : Fv w) ^ (m + tExp a) * s) with hY
  set X := (L⁻¹).val * Y * L.val with hXd
  have hXP : InP w (4 * (m : ℤ)) X :=
    InP.mono (InP.filtration_mul (InP.filtration_mul (mem_filtration_zero_of_mem_cyclicIwahori (inv_mem hL)) (inP_single_cyclicSucc hv a hsv)) (mem_filtration_zero_of_mem_cyclicIwahori hL)) (by omega)
  have hphi : fintzenShinLinearForm w l m X = (s₀ : Fv w) := by
    have e : fintzenShinLinearForm w l m X = s * c₀ := by
      rw [hXd, hY, hc₀, phi_X, phi_X]; ring
    rw [e, hsd, div_mul_cancel₀ _ hcne]
  have hYY : Y * Y = 0 := by
    rw [hY, Matrix.single_mul_single_of_ne _ _ _ _ (cyclicSucc_ne a)]
  have hLL : L.val * (L⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; simp
  have hXX : X * X = 0 := by
    have : X * X = (L⁻¹).val * Y * (L.val * (L⁻¹).val) * Y * L.val := by simp only [hXd, Matrix.mul_assoc]
    rw [this, hLL, Matrix.mul_one, Matrix.mul_assoc ((L⁻¹).val), hYY]; simp
  let u : GL (Fin 4) (Fv w) := ⟨1 + X, 1 - X, by
    rw [show (1 + X) * (1 - X) = 1 - X * X by noncomm_ring, hXX, sub_zero], by
    rw [show (1 - X) * (1 + X) = 1 - X * X by noncomm_ring, hXX, sub_zero]⟩
  have huv : u.val = 1 + X := rfl
  have huJ : u ∈ FintzenShinGroup w m hm := by
    rw [mem_Jfs, huv, add_sub_cancel_left]; exact hXP
  refine ⟨⟨u, huJ⟩, fun p q hpq => ?_, ?_⟩
  · have e : (g⁻¹ * u * g).val = 1 + (g⁻¹).val * X * g.val := by
      rw [Units.val_mul, Units.val_mul, huv, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        ← Units.val_mul, inv_mul_cancel]; simp
    rw [e, Matrix.add_apply, hX _ p q hpq, add_zero]
  · have : NeZero (l ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
    show y (Multiplicative.ofAdd (extendedZModMap w l m (fintzenShinLinearForm w l m u.val))) ≠ 1
    have e : extendedZModMap w l m (fintzenShinLinearForm w l m u.val) = 1 := by
      rw [huv, phi_add, phi_one, zero_add, extendedZModMap_eq s₀ hphi.symm, hs₀]
    rw [e]
    exact psi_ne y hy isUnit_one
end CuspidalityReduction

theorem fsEx (hR : ResMap) : FintzenShinPairExists := by
  intro F _ _ w l m hp hm hd
  obtain ⟨⟨κ, hκ, hκ0⟩, ht, -⟩ := hR F w l m hp hd
  have hv := hd.2.2
  have hz : ∀ e : LocalIntegers w, Valued.v (e : Fv w) ≤ WithZero.exp (-(m : ℤ)) → localZModSurjection l w m e = 0 := fun e he => by
    rw [← hκ0 e, (hκ.2 e).2 he]; rfl
  refine ⟨⟨FintzenShinGroup w m hm, CuspidalityReduction.fintzenShinCharacter₂ hv hz hm, fun k => Iff.rfl, fun k n h => ?_, ?_⟩,
    SmallCongruenceGroup w m hm, isJm_smallCongruenceGroup hm, Jsm_open hm, Jsm_le hm, Jsm_normal hm⟩
  · obtain ⟨x, hx, hn⟩ := h
    exact (CuspidalityReduction.extendedZModMap_eq x hx).trans hn
  · exact ⟨⟨Jfs_open hm, Jfs_le hm, CuspidalityReduction.ker_open_u hv hz hm⟩,
      fun y hy g c h0 h4 => CuspidalityReduction.cusp_u hv hp hz ht hm y hy g c h0 h4⟩
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlaceLiesOverAlong₂ PlacesOverHom exT mem_placesOverHom od CompletionUnits PrincipalUnits₅ mem_completionUnits_iff_valued completion_ord_mul completion_ord_eq_iff)
open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (evJ coe_ideleComponent UnitIdeles₂ mem_unitIdeles_iff₃ isOpen_unitIdeles io continuous_ideleComponent)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2 StablePlaceSetExists LargePrimeSplits psiEx2
open _root_.ArithmeticGroupCohomology.DegreeOneReductionModPower
namespace LocalCyclotomicNormData

variable {F : Type} [Field F] [NumberField F] {l m : ℕ} {w : Pl F}

structure NrmData (l m : ℕ) (w : Pl F) : Prop where
  prime : l.Prime
  val : Valued.v (l : FinitePlaceCompletion w) = exp (-1 : ℤ)
  ex : ∀ y : FinitePlaceCompletion w, Valued.v y ≤ 1 → ∃ n : ℤ, IsNormCongruent l w m y n
  uniq : ∀ y n n', IsNormCongruent l w m y n → IsNormCongruent l w m y n' → (l : ℤ) ^ m ∣ n - n'
  mul : ∀ y y' n n', IsNormCongruent l w m y n → IsNormCongruent l w m y' n' → IsNormCongruent l w m (y * y') (n * n')
  one : IsNormCongruent l w m 1 1
  near : ∀ y y' n, IsNormCongruent l w m y n → Valued.v (y' - y) ≤ exp (-(m : ℤ)) → IsNormCongruent l w m y' n

theorem nrmData (hR : ResMap) (hl : l.Prime) (h : DegOne l w) : NrmData l m w := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, -⟩ := hR F w l m hl h
  exact ⟨hl, h.2.2, h1, h2, h3, h4, h5⟩

theorem nrm_int {y : FinitePlaceCompletion w} {n : ℤ} (hn : IsNormCongruent l w m y n) : Valued.v y ≤ 1 := by
  obtain ⟨_, y₀, rfl, -⟩ := hn
  exact y₀.2

def nrmRes (h : NrmData l m w) (y : FinitePlaceCompletion w) : ZMod (l ^ m) :=
  if hy : Valued.v y ≤ 1 then ((h.ex y hy).choose : ZMod (l ^ m)) else 0

theorem nrmRes_eq (h : NrmData l m w) {y : FinitePlaceCompletion w} {n : ℤ} (hn : IsNormCongruent l w m y n) : nrmRes h y = n := by
  have hy := nrm_int hn
  rw [nrmRes, dif_pos hy]
  have h0 := (h.ex y hy).choose_spec
  set n₀ := (h.ex y hy).choose
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact_mod_cast h.uniq y n n₀ hn h0

def nrmResM (h : NrmData l m w) : CompletionUnits w →* ZMod (l ^ m) where
  toFun a := nrmRes h ((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)
  map_one' := by
    show nrmRes h ((1 : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = 1
    rw [← Int.cast_one (R := ZMod (l ^ m))]
    exact nrmRes_eq h (by simpa using h.one)
  map_mul' a b := by
    obtain ⟨na, ha⟩ := h.ex _ (mem_completionUnits_iff_valued.1 a.2).le
    obtain ⟨nb, hb⟩ := h.ex _ (mem_completionUnits_iff_valued.1 b.2).le
    show nrmRes h (((a : (FinitePlaceCompletion w)ˣ) * (b : (FinitePlaceCompletion w)ˣ) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) =
      nrmRes h ((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) * nrmRes h ((b : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)
    rw [nrmRes_eq h ha, nrmRes_eq h hb, ← Int.cast_mul]
    exact nrmRes_eq h (by simpa using h.mul _ _ _ _ ha hb)

def nrmResU (h : NrmData l m w) : CompletionUnits w →* (ZMod (l ^ m))ˣ := (nrmResM h).toHomUnits

theorem l_ne (h : NrmData l m w) : (l : FinitePlaceCompletion w) ≠ 0 := fun e => by
  have := h.val; rw [e, map_zero] at this; exact exp_ne_zero this.symm

def lUnit (h : NrmData l m w) : (FinitePlaceCompletion w)ˣ := Units.mk0 (l : FinitePlaceCompletion w) (l_ne h)
theorem od_lUnit_eq_one (h : NrmData l m w) : od (lUnit h) = 1 := completion_ord_eq_iff.2 (by simpa [lUnit] using h.val)

def unitPart (h : NrmData l m w) : (FinitePlaceCompletion w)ˣ →* CompletionUnits w where
  toFun a := ⟨a * lUnit h ^ (-od a), WeilDeligneTheory.F.split (od_lUnit_eq_one h) a⟩
  map_one' := Subtype.ext (by show (1 : (FinitePlaceCompletion w)ˣ) * lUnit h ^ (-od 1) = 1; simp [od])
  map_mul' a b := Subtype.ext (by
    show a * b * lUnit h ^ (-od (a * b)) = a * lUnit h ^ (-od a) * (b * lUnit h ^ (-od b))
    rw [completion_ord_mul, neg_add, zpow_add]; exact mul_mul_mul_comm _ _ _ _)

def inverseNormUnitChar (h : NrmData l m w) : (FinitePlaceCompletion w)ˣ →* (ZMod (l ^ m))ˣ := ((nrmResU h).comp (unitPart h))⁻¹

theorem unitPart_of (h : NrmData l m w) {y : (FinitePlaceCompletion w)ˣ} (hy : Valued.v (y : FinitePlaceCompletion w) = 1) :
    ((unitPart h y : CompletionUnits w) : (FinitePlaceCompletion w)ˣ) = y := by
  have : od y = 0 := completion_ord_eq_iff.2 (by simpa using hy)
  show y * lUnit h ^ (-od y) = y
  rw [this]; simp

theorem inverseNormUnitChar_mul_eq_one (h : NrmData l m w) {y : (FinitePlaceCompletion w)ˣ} (hy : Valued.v (y : FinitePlaceCompletion w) = 1) {n : ℤ}
    (hn : IsNormCongruent l w m (y : FinitePlaceCompletion w) n) : ((inverseNormUnitChar h y : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) * n = 1 := by
  have e : ((nrmResU h (unitPart h y) : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) = n := by
    show nrmRes h (((unitPart h y : CompletionUnits w) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = n
    rw [unitPart_of h hy]; exact nrmRes_eq h hn
  show (((nrmResU h (unitPart h y))⁻¹ : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) * n = 1
  rw [← e, Units.inv_mul]

theorem inverseNormUnitChar_eq_one (h : NrmData l m w) {y : (FinitePlaceCompletion w)ˣ} (hy : Valued.v (y : FinitePlaceCompletion w) = 1)
    (h1 : Valued.v ((y : FinitePlaceCompletion w) - 1) ≤ exp (-(m : ℤ))) : inverseNormUnitChar h y = 1 := by
  have := inverseNormUnitChar_mul_eq_one h hy (n := 1) (by simpa using h.near 1 _ 1 h.one h1)
  ext; simpa using this

variable (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → NrmData l m w)

def locCyc (w : Pl F) : (FinitePlaceCompletion w)ˣ →* (ZMod (l ^ m))ˣ :=
  if h : (l : 𝓞 F) ∈ w.asIdeal then inverseNormUnitChar (hS w h) else cq hl h m

theorem locCyc_pos {w : Pl F} (h : (l : 𝓞 F) ∈ w.asIdeal) : locCyc hl hS w = inverseNormUnitChar (hS w h) := dif_pos h
theorem locCyc_neg {w : Pl F} (h : (l : 𝓞 F) ∉ w.asIdeal) : locCyc hl hS w = cq hl h m := dif_neg h

theorem supp_fin (x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : (Function.mulSupport fun w : Pl F => locCyc hl hS w (evJ w x)).Finite := by
  refine ((finite_places_above_prime hl).union (Filter.eventually_cofinite.1
    (FiniteAdeleRing.isUnit_iff.1 x.isUnit).2)).subset fun w hw => ?_
  by_contra hn
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hn
  apply hw
  show locCyc hl hS w (evJ w x) = 1
  rw [locCyc_neg hl hS hn.1]
  exact cq_eq_one_of_valued_eq_one hl hn.1 m (by rw [coe_ideleComponent]; exact hn.2)

def cyclotomicIdeleChar : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (ZMod (l ^ m))ˣ where
  toFun x := ∏ᶠ w, locCyc hl hS w (evJ w x)
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul]
    exact finprod_mul_distrib (supp_fin hl hS x) (supp_fin hl hS y)

theorem cyclotomicIdeleChar_local (w : Pl F) (y : (FinitePlaceCompletion w)ˣ) : cyclotomicIdeleChar hl hS (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = locCyc hl hS w y := by
  show ∏ᶠ u, locCyc hl hS u (evJ u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2) = _
  rw [finprod_eq_single _ w fun u hu => by rw [evJ_jI_of_ne hu, map_one], ideleEval_localInclusion_self]

theorem locCyc_eq_one_of_mem_Bo {x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (hx : x ∈ CongruenceUnitIdeles₂ (PlacesOverHom (algebraMap ℚ F) (vOf hl)) (-(m : ℤ))) (w : Pl F) :
    locCyc hl hS w (evJ w x) = 1 := by
  obtain ⟨h1, h2⟩ := valued_of_mem_congruenceUnitIdeles hx
  by_cases h : (l : 𝓞 F) ∈ w.asIdeal
  · rw [locCyc_pos hl hS h]
    exact inverseNormUnitChar_eq_one _ (by rw [coe_ideleComponent]; exact h1 w)
      (by rw [coe_ideleComponent]; exact h2 w (mem_placesOverHom.2 ((ov_iff_mem_asIdeal hl).2 h)))
  · rw [locCyc_neg hl hS h]
    exact cq_eq_one_of_valued_eq_one hl h m (by rw [coe_ideleComponent]; exact h1 w)

theorem cyclotomicIdeleChar_eq_one_of_mem_Bo {x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (hx : x ∈ CongruenceUnitIdeles₂ (PlacesOverHom (algebraMap ℚ F) (vOf hl)) (-(m : ℤ))) : cyclotomicIdeleChar hl hS x = 1 :=
  finprod_eq_one_of_forall_eq_one fun w => locCyc_eq_one_of_mem_Bo hl hS hx w
end LocalCyclotomicNormData
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlaceLiesOverAlong₂ PlacesOverHom exT mem_placesOverHom od CompletionUnits PrincipalUnits₅ mem_completionUnits_iff_valued completion_ord_mul completion_ord_eq_iff)
open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (evJ coe_ideleComponent UnitIdeles₂ mem_unitIdeles_iff₃ isOpen_unitIdeles io continuous_ideleComponent)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2 StablePlaceSetExists LargePrimeSplits psiEx2
open _root_.ArithmeticGroupCohomology.DegreeOneReductionModPower
open LocalCyclotomicNormData
namespace CyclotomicIdeleCharacterTriviality

variable {F : Type} [Field F] [NumberField F] {l m : ℕ}

theorem loc_den {w : Pl F} {b c : 𝓞 F} (c0 : c ≠ 0) (hv : w.intValuation b = w.intValuation c) :
    ∃ d : 𝓞 F, d ∉ w.asIdeal ∧ c ∣ b * d := by
  have fm : FiniteMultiplicity w.asIdeal (Ideal.span {c}) :=
    FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact w.isPrime.ne_top) (span_ne c0)
  obtain ⟨Q, hQ, hn⟩ := fm.exists_eq_pow_mul_and_not_dvd
  generalize multiplicity w.asIdeal (Ideal.span {c}) = k at hQ
  have hc : c ∈ w.asIdeal ^ k := by
    have : c ∈ Ideal.span {c} := Ideal.mem_span_singleton_self c
    rw [hQ] at this
    exact (Ideal.mul_le_inf.trans inf_le_left : w.asIdeal ^ k * Q ≤ w.asIdeal ^ k) this
  have hb : b ∈ w.asIdeal ^ k :=
    (w.intValuation_le_pow_iff_mem b k).1 (hv ▸ (w.intValuation_le_pow_iff_mem c k).2 hc)
  obtain ⟨d, hd, hdw⟩ := SetLike.not_le_iff_exists.1 (fun h => hn (Ideal.dvd_iff_le.2 h))
  refine ⟨d, hdw, Ideal.mem_span_singleton.1 ?_⟩
  rw [hQ]
  exact Ideal.mul_mem_mul hb hd

theorem val_one {w : Pl F} {b : 𝓞 F} (h : b ∉ w.asIdeal) : w.valuation F (b : F) = 1 :=
  le_antisymm (w.valuation_le_one b) (not_lt.1 fun h' => h ((w.valuation_lt_one_iff_mem (K := F) b).1 h'))

theorem cnt_zero {w : Pl F} {b : 𝓞 F} (hb : b ≠ 0) (h : b ∉ w.asIdeal) : cnt w b = 0 := by
  have h1 := v_b (w := w) hb
  rw [WeilDeligneTheory.F.val_alg, val_one h, ← exp_zero, exp_inj] at h1
  omega

theorem natAbs_norm_eq_Qn {b : 𝓞 F} (hb : b ≠ 0) (hp : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → cnt w b = 0) :
    (Algebra.norm ℤ b).natAbs = PrimeToLNorm l b := by
  rw [abs_norm_eq hb, PrimeToLNorm]
  exact finprod_congr fun w => by
    by_cases h : (l : 𝓞 F) ∈ w.asIdeal
    · simp [h, hp w h]
    · simp [h]

variable (hl : l.Prime)
include hl

theorem glob_den {a : F} (a0 : a ≠ 0) (ha : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → w.valuation F a = 1) :
    ∃ b d : 𝓞 F, (∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → b ∉ w.asIdeal ∧ d ∉ w.asIdeal) ∧ a * (d : F) = b := by
  obtain ⟨b, c, hc, e⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
  have c0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have cc : (c : F) ≠ 0 := by simpa using c0
  have bb : (b : F) ≠ 0 := fun z => a0 (by rw [← e]; show (b : F) / (c : F) = 0; rw [z, zero_div])
  have e' : a * (c : F) = b := by rw [← e]; exact div_mul_cancel₀ _ cc
  let I : Ideal (𝓞 F) := Submodule.comap (LinearMap.mulLeft (𝓞 F) b) (Ideal.span {c})
  have memI : ∀ d, d ∈ I ↔ c ∣ b * d := fun d => Ideal.mem_span_singleton (x := b * d)
  have l0 : (l : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have htop : I ⊔ Ideal.span {(l : 𝓞 F)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have hlP : (l : 𝓞 F) ∈ P := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    let w : Pl F := ⟨P, hP.isPrime, fun z => l0 (by rw [z] at hlP; simpa using hlP)⟩
    have hv : w.intValuation b = w.intValuation c := by
      have h1 : w.valuation F (b : F) = w.valuation F (c : F) := by
        rw [← e', map_mul, ha w hlP, one_mul]
      rwa [show (b : F) = algebraMap (𝓞 F) F b from rfl, show (c : F) = algebraMap (𝓞 F) F c from rfl,
        HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap] at h1
    obtain ⟨d, hd, hdc⟩ := loc_den c0 hv
    exact hd (hle (Ideal.mem_sup_left ((memI d).2 hdc)))
  obtain ⟨d, hd, t, ht, hdt⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop)
  have hdw : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → d ∉ w.asIdeal := fun w hw hdw => by
    have h2 : t ∈ w.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hw ht
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (hdt ▸ w.asIdeal.add_mem hdw h2))
  obtain ⟨q, hq⟩ := (memI d).1 hd
  have hq' : a * (d : F) = q := by
    have h3 : (b : F) * d = c * q := by exact_mod_cast congrArg (algebraMap (𝓞 F) F) hq
    apply mul_left_cancel₀ cc
    rw [← h3, ← e']; ring
  refine ⟨q, d, fun w hw => ⟨fun hqw => ?_, hdw w hw⟩, hq'⟩
  have h4 : w.valuation F (q : F) < 1 := (w.valuation_lt_one_iff_mem (K := F) q).2 hqw
  rw [← hq', map_mul, ha w hw, val_one (hdw w hw), one_mul] at h4
  exact lt_irrefl _ h4

variable (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → NrmData l m w)

theorem cyclotomicIdeleChar_integer_eq_one [IsCMField F] (hN : NrmGl) (hD : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → DegOne l w) {b : 𝓞 F} (hb : b ≠ 0)
    (b0 : (b : F) ≠ 0) (hp : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → b ∉ w.asIdeal) :
    cyclotomicIdeleChar hl hS (io F (Units.mk0 (b : F) b0)) = 1 := by
  have hSm : ∀ w : Pl F, w ∈ PlacesOverHom (algebraMap ℚ F) (vOf hl) ↔ (l : 𝓞 F) ∈ w.asIdeal := fun w => by
    rw [mem_placesOverHom, ov_iff_mem_asIdeal hl]
  have hev : ∀ w : Pl F, ((evJ w (io F (Units.mk0 (b : F) b0)) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = algebraMap F (FinitePlaceCompletion w) b := fun w => by
    rw [coe_ideleComponent]; rfl
  have hod : ∀ w : Pl F, od (evJ w (io F (Units.mk0 (b : F) b0))) = cnt w b := fun w =>
    completion_ord_eq_iff.2 (by rw [hev]; exact v_b hb)
  have hv1 : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Valued.v (algebraMap F (FinitePlaceCompletion w) (b : F)) = 1 := fun w h => by
    rw [WeilDeligneTheory.F.val_alg]; exact val_one (hp w h)
  have hn : ∀ w : Pl F, ∃ k : ℤ, (l : 𝓞 F) ∈ w.asIdeal → IsNormCongruent l w m (algebraMap F (FinitePlaceCompletion w) (b : F)) k := fun w => by
    by_cases h : (l : 𝓞 F) ∈ w.asIdeal
    · obtain ⟨k, hk⟩ := (hS w h).ex _ (hv1 w h).le
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun e => absurd e h⟩
  choose n hn using hn
  have hd := ((hN F l m hl hD).2 _ hSm).1 b n fun w hw => hn w ((hSm w).1 hw)
  have hpos : 0 < Algebra.norm ℤ b := by
    have := norm_pos' (F := F) (a := (b : F)) b0
    rw [← Algebra.coe_norm_int] at this
    exact_mod_cast this
  have hq : Algebra.norm ℤ b = (PrimeToLNorm l b : ℤ) := by
    rw [← natAbs_norm_eq_Qn hb fun w h => cnt_zero hb (hp w h)]
    exact (Int.natAbs_of_nonneg hpos.le).symm
  have f1 : (Function.mulSupport fun w : Pl F => ((if (l : 𝓞 F) ∈ w.asIdeal then 1 else
      Ideal.absNorm w.asIdeal ^ cnt w b : ℕ))).Finite := (cnt_fin hb).subset fun w hw => by
    intro e; apply hw; simp [show cnt w b = 0 from e]
  let x := io F (Units.mk0 (b : F) b0)
  let Gw : Pl F → ZMod (l ^ m) := fun w => ((locCyc hl hS w (evJ w x) : (ZMod (l ^ m))ˣ) : ZMod (l ^ m))
  let aw : Pl F → ZMod (l ^ m) := fun w => (((if (l : 𝓞 F) ∈ w.asIdeal then 1 else
      Ideal.absNorm w.asIdeal ^ cnt w b : ℕ)) : ZMod (l ^ m))
  let bw : Pl F → ZMod (l ^ m) := fun w => if (l : 𝓞 F) ∈ w.asIdeal then Gw w else 1
  have hG : ∀ w, Gw w = aw w * bw w := fun w => by
    by_cases h : (l : 𝓞 F) ∈ w.asIdeal
    · simp [aw, bw, h]
    · have e1 : Gw w = ((qU hl h m ^ od (evJ w x) : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) := by
        simp only [Gw, locCyc_neg hl hS h]; rfl
      have e2 : aw w = ((Ideal.absNorm w.asIdeal ^ cnt w b : ℕ) : ZMod (l ^ m)) := by simp [aw, h]
      have e3 : bw w = 1 := by simp [bw, h]
      rw [e1, e2, e3, mul_one, hod, zpow_natCast, Units.val_pow_eq_pow_val, Nat.cast_pow]
      rfl
  have hV : ((cyclotomicIdeleChar hl hS x : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) = ∏ᶠ w, Gw w :=
    map_finprod (Units.coeHom (ZMod (l ^ m))) (supp_fin hl hS x)
  have fa : (Function.mulSupport aw).Finite := f1.subset fun w hw e => hw
    ((congrArg (Nat.cast : ℕ → ZMod (l ^ m)) e).trans Nat.cast_one)
  have sS : Function.mulSupport bw ⊆ (PlacesOverHom (algebraMap ℚ F) (vOf hl) : Set (Pl F)) := fun w hw => by
    rw [Finset.mem_coe, hSm]
    by_contra h; exact hw (by simp [bw, h])
  have fb : (Function.mulSupport bw).Finite := (Finset.finite_toSet _).subset sS
  have hA : ∏ᶠ w, aw w = (PrimeToLNorm l b : ZMod (l ^ m)) := (map_finprod (Nat.castRingHom (ZMod (l ^ m))) f1).symm
  have hB : ∏ᶠ w, bw w = ∏ w ∈ PlacesOverHom (algebraMap ℚ F) (vOf hl), Gw w := by
    rw [finprod_eq_prod_of_mulSupport_subset _ sS]
    exact Finset.prod_congr rfl fun w hw => by simp [bw, (hSm w).1 hw]
  have hQ : (PrimeToLNorm l b : ZMod (l ^ m)) = ((∏ w ∈ PlacesOverHom (algebraMap ℚ F) (vOf hl), n w : ℤ) : ZMod (l ^ m)) := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (Algebra.norm ℤ b) (∏ w ∈ PlacesOverHom (algebraMap ℚ F) (vOf hl), n w) (l ^ m)).2
      (by exact_mod_cast hd)
    rw [← this, hq]; simp
  apply Units.ext
  rw [Units.val_one, hV, finprod_congr hG, finprod_mul_distrib fa fb, hA, hB, hQ, Int.cast_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w hw => ?_
  have h := (hSm w).1 hw
  have := inverseNormUnitChar_mul_eq_one (hS w h) (y := evJ w x) (by rw [hev]; exact hv1 w h) (n := n w) (by rw [hev]; exact hn w h)
  rw [mul_comm]
  simp only [Gw, locCyc_pos hl hS h]
  exact this

theorem cyclotomicIdeleChar_unit_eq_one [IsCMField F] (hN : NrmGl) (hD : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → DegOne l w) (a : Fˣ)
    (ha : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → w.valuation F (a : F) = 1) : cyclotomicIdeleChar hl hS (io F a) = 1 := by
  obtain ⟨b, d, hbd, e⟩ := glob_den hl a.ne_zero ha
  obtain ⟨w₀, h₀⟩ := QuaternionJacquetLanglands.HeckeCharacterExtension₃.exists_place_liesOver₃ (F := ℚ) (L := F) (vOf hl)
  have hw₀ := (ov_iff_mem_asIdeal hl).1 h₀
  have b0 : b ≠ 0 := fun z => (hbd w₀ hw₀).1 (z ▸ w₀.asIdeal.zero_mem)
  have d0 : d ≠ 0 := fun z => (hbd w₀ hw₀).2 (z ▸ w₀.asIdeal.zero_mem)
  have bb : (b : F) ≠ 0 := by simpa using b0
  have dd : (d : F) ≠ 0 := by simpa using d0
  have h : a = Units.mk0 (b : F) bb * (Units.mk0 (d : F) dd)⁻¹ := Units.ext (by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, ← e, mul_inv_cancel_right₀ dd])
  rw [h, map_mul, map_inv, map_mul, map_inv, cyclotomicIdeleChar_integer_eq_one hl hS hN hD b0 bb fun w hw => (hbd w hw).1,
    cyclotomicIdeleChar_integer_eq_one hl hS hN hD d0 dd fun w hw => (hbd w hw).2]
  simp
end CyclotomicIdeleCharacterTriviality
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlaceLiesOverAlong₂ PlacesOverHom exT mem_placesOverHom od CompletionUnits PrincipalUnits₅ mem_completionUnits_iff_valued completion_ord_mul completion_ord_eq_iff)
open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (evJ coe_ideleComponent UnitIdeles₂ mem_unitIdeles_iff₃ isOpen_unitIdeles io continuous_ideleComponent)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2 StablePlaceSetExists LargePrimeSplits psiEx2
open _root_.ArithmeticGroupCohomology.DegreeOneReductionModPower
open LocalCyclotomicNormData CyclotomicIdeleCharacterTriviality
namespace CyclotomicIdeleCharacterExtension

variable {F : Type} [Field F] [NumberField F] {l m : ℕ}

structure IsCharacterExtension [Fact l.Prime] (χ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (ZMod (l ^ m))ˣ) (H : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)
    (μ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (IntegralClosureModPow l m)ˣ) : Prop where
  one : ∀ a, μ (io F a) = 1
  onH : ∀ u ∈ H, μ u = zmodUnitsToIntegralClosureModPow l m (χ u)
  opn : IsOpen (μ.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)
  fin : Finite μ.range

theorem ex_ext [Fact l.Prime] (χ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (ZMod (l ^ m))ˣ) {H B : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ}
    (hk : ∀ (a : Fˣ), ∀ u ∈ H, io F a * u = 1 → χ u = 1) (hBo : IsOpen (B : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)) (hBH : B ≤ H)
    (hB : ∀ b ∈ B, χ b = 1) : ∃ μ, IsCharacterExtension χ H μ := by
  obtain ⟨μ, hμ⟩ := WeilDeligneTheory.B.extend_div (M := (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (K := Fˣ × H) (A := (IntegralClosureModPow l m)ˣ)
    (fun n hn => pow_surjective_units_integralClosureModPow (l := l) m n hn)
    ((io F).coprod H.subtype)
    (((zmodUnitsToIntegralClosureModPow l m).comp χ).comp (H.subtype.comp (MonoidHom.snd Fˣ H))) (by
      rintro ⟨a, u⟩ hz
      have : χ u = 1 := hk a u u.2 (MonoidHom.mem_ker.1 hz)
      rw [MonoidHom.mem_ker]
      show zmodUnitsToIntegralClosureModPow l m (χ (u : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)) = 1
      rw [this, map_one])
  have h1 : ∀ a, μ (io F a) = 1 := fun a => by simpa using hμ (a, 1)
  have h2 : ∀ u ∈ H, μ u = zmodUnitsToIntegralClosureModPow l m (χ u) := fun u hu' => by
    simpa using hμ (1, ⟨u, hu'⟩)
  have h3 : ∀ b ∈ B, μ b = 1 := fun b hb => by rw [h2 b (hBH hb), hB b hb, map_one]
  exact ⟨μ, h1, h2, Subgroup.isOpen_mono (fun b hb => MonoidHom.mem_ker.2 (h3 b hb)) hBo, fin_range μ hBo h3 h1⟩

def UnitsAt (T : Finset (Pl F)) : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ := ⨅ w : T, (CompletionUnits w.1).comap (evJ w.1)

theorem mem_UnitsAt {T : Finset (Pl F)} {x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} : x ∈ UnitsAt T ↔ ∀ w ∈ T, Valued.v (x.val w) = 1 := by
  constructor
  · intro h w hw
    have := mem_completionUnits_iff_valued.1 (Subgroup.mem_iInf.1 h ⟨w, hw⟩)
    rwa [coe_ideleComponent] at this
  · exact fun h => Subgroup.mem_iInf.2 fun w => mem_completionUnits_iff_valued.2 (by rw [coe_ideleComponent]; exact h w.1 w.2)

theorem j_UnitsAt {T : Finset (Pl F)} {w : Pl F} {y : (FinitePlaceCompletion w)ˣ} (h : w ∈ T → Valued.v (y : FinitePlaceCompletion w) = 1) :
    (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 ∈ UnitsAt T := mem_UnitsAt.2 fun u hu => by
  rw [← coe_ideleComponent]
  by_cases e : u = w
  · subst e; rw [ideleEval_localInclusion_self]; exact h hu
  · rw [evJ_jI_of_ne e]; simp

variable (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → NrmData l m w)

theorem ex_cyc [Fact l.Prime] [IsCMField F] (hN : NrmGl) (hD : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → DegOne l w) :
    ∃ μ, IsCharacterExtension (cyclotomicIdeleChar hl hS) (UnitsAt (PlacesOverHom (algebraMap ℚ F) (vOf hl))) μ := by
  refine ex_ext _ (B := CongruenceUnitIdeles₂ (PlacesOverHom (algebraMap ℚ F) (vOf hl)) (-(m : ℤ))) (fun a u hu e => ?_) (isOpen_congruenceUnitIdeles _ _)
    (fun b hb => mem_UnitsAt.2 fun w hw => (valued_of_mem_congruenceUnitIdeles hb).1 w) (fun b hb => cyclotomicIdeleChar_eq_one_of_mem_Bo hl hS hb)
  have hv : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → w.valuation F (a : F) = 1 := fun w h => by
    have h1 := congrArg (fun t : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ => Valued.v ((evJ w t : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)) e
    simp only [map_mul, Units.val_mul, map_one, Units.val_one, coe_ideleComponent] at h1
    rw [mem_UnitsAt.1 hu w (mem_placesOverHom.2 ((ov_iff_mem_asIdeal hl).2 h)), mul_one] at h1
    rw [← WeilDeligneTheory.F.val_alg]; exact h1
  rw [(inv_eq_of_mul_eq_one_right e).symm, map_inv, cyclotomicIdeleChar_unit_eq_one hl hS hN hD a hv, inv_one]

def squareLocalCharProduct (T : Finset (Pl F)) : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (ZMod (l ^ m))ˣ where
  toFun x := ∏ w ∈ T, locCyc hl hS w (evJ w x) ^ 2
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, mul_pow]; exact Finset.prod_mul_distrib

theorem chi_ker (T X : Finset (Pl F))
    (hu : ∀ u : (𝓞 F)ˣ, (∀ w ∈ X, (u : 𝓞 F) - 1 ∈ w.asIdeal) → ∃ y : (𝓞 F)ˣ, u = y ^ (l ^ m * (l - 1)))
    (a : Fˣ) {u : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (hU : u ∈ CongruenceUnitIdeles₂ X (-1)) (e : io F a * u = 1) : squareLocalCharProduct hl hS T u = 1 := by
  obtain ⟨h1, h2⟩ := valued_of_mem_congruenceUnitIdeles hU
  have hc : ∀ w : Pl F, algebraMap F (FinitePlaceCompletion w) (a : F) * u.val w = 1 := fun w => by
    have := congrArg (fun t : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ => ((evJ w t : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)) e
    simp only [map_mul, Units.val_mul, map_one, Units.val_one, coe_ideleComponent] at this
    exact this
  have hv : ∀ w : Pl F, w.valuation F (a : F) = 1 := fun w => by
    rw [← WeilDeligneTheory.F.val_alg]
    have := congrArg Valued.v (hc w)
    rwa [map_mul, h1 w, mul_one, map_one] at this
  obtain ⟨ε, hε⟩ := unit_of_val hv
  obtain ⟨y, hy⟩ := hu ε fun w hw => by
    rw [← w.valuation_lt_one_iff_mem (K := F), ← WeilDeligneTheory.F.val_alg, lt_one_iff]
    have e1 : algebraMap F (FinitePlaceCompletion w) (algebraMap (𝓞 F) F ((ε : 𝓞 F) - 1)) =
        algebraMap F (FinitePlaceCompletion w) (a : F) * (1 - u.val w) := by
      rw [mul_sub, hc w, mul_one, map_sub, map_one, map_sub, map_one]
      congr 1
      exact congrArg _ hε
    rw [e1, map_mul, WeilDeligneTheory.F.val_alg, hv w, one_mul, Valuation.map_sub_swap]
    exact h2 w hw
  let Y : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom y
  have ha : a = Y ^ (l ^ m * (l - 1)) := Units.ext (by
    rw [← hε, hy]; simp [Y])
  have hu' : u = (io F a)⁻¹ := (inv_eq_of_mul_eq_one_right e).symm
  rw [hu', ha, map_inv, map_pow, map_pow, pow_K hl, inv_one]

theorem ex_chi [Fact l.Prime] (T X : Finset (Pl F))
    (hu : ∀ u : (𝓞 F)ˣ, (∀ w ∈ X, (u : 𝓞 F) - 1 ∈ w.asIdeal) → ∃ y : (𝓞 F)ˣ, u = y ^ (l ^ m * (l - 1))) :
    ∃ μ, IsCharacterExtension (squareLocalCharProduct hl hS T) (CongruenceUnitIdeles₂ X (-1)) μ := by
  refine ex_ext _ (B := CongruenceUnitIdeles₂ (X ∪ T) (-((m : ℤ) + 1))) (fun a u hU e => chi_ker hl hS T X hu a hU e) (isOpen_congruenceUnitIdeles _ _)
    (fun b hb => mem_Bo_of_valued (valued_of_mem_congruenceUnitIdeles hb).1 fun w hw =>
      ((valued_of_mem_congruenceUnitIdeles hb).2 w (Finset.mem_union_left _ hw)).trans (exp_le_exp.2 (by omega))) fun b hb => ?_
  obtain ⟨b1, b2⟩ := valued_of_mem_congruenceUnitIdeles hb
  refine Finset.prod_eq_one fun w hw => ?_
  have : locCyc hl hS w (evJ w b) = 1 := by
    by_cases h : (l : 𝓞 F) ∈ w.asIdeal
    · rw [locCyc_pos hl hS h]
      exact inverseNormUnitChar_eq_one _ (by rw [coe_ideleComponent]; exact b1 w) (by
        rw [coe_ideleComponent]; exact (b2 w (Finset.mem_union_right _ hw)).trans (exp_le_exp.2 (by omega)))
    · rw [locCyc_neg hl hS h]
      exact cq_eq_one_of_valued_eq_one hl h m (by rw [coe_ideleComponent]; exact b1 w)
  rw [this, one_pow]

theorem chi_j_ne {T : Finset (Pl F)} {w : Pl F} (hw : w ∉ T) (y : (FinitePlaceCompletion w)ˣ) : squareLocalCharProduct hl hS T (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = 1 :=
  Finset.prod_eq_one fun u hu => by rw [evJ_jI_of_ne (ne_of_mem_of_not_mem hu hw), map_one, one_pow]

theorem chi_j_in {T : Finset (Pl F)} {w : Pl F} (hw : w ∈ T) (y : (FinitePlaceCompletion w)ˣ) :
    squareLocalCharProduct hl hS T (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = locCyc hl hS w y ^ 2 := by
  show ∏ u ∈ T, locCyc hl hS u (evJ u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2) ^ 2 = _
  rw [Finset.prod_eq_single w (fun u _ hu => by rw [evJ_jI_of_ne hu, map_one, one_pow])
    (fun h => absurd hw h), ideleEval_localInclusion_self]
end CyclotomicIdeleCharacterExtension
end VH
end MiddleDegreeVanishing
end
end
section
open NumberField IsDedekindDomain WithZero LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlaceLiesOverAlong₂ PlacesOverHom exT mem_placesOverHom od CompletionUnits PrincipalUnits₅ mem_completionUnits_iff_valued completion_ord_mul completion_ord_eq_iff)
open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (evJ coe_ideleComponent UnitIdeles₂ mem_unitIdeles_iff₃ isOpen_unitIdeles io continuous_ideleComponent)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2 StablePlaceSetExists LargePrimeSplits psiEx2
open _root_.ArithmeticGroupCohomology.DegreeOneReductionModPower
open LocalCyclotomicNormData CyclotomicIdeleCharacterTriviality CyclotomicIdeleCharacterExtension
namespace CyclotomicCharacterClauses

variable {l m : ℕ} {F : CharactersWithLocalConditions.Fld} [NumberField F]

theorem rc_val [Fact l.Prime] {A : Type} [CommRing A] (hA : (l : A) ^ m = 0) {μ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (IntegralClosureModPow l m)ˣ} {ψ : LocalGlobalTorsion.RC F A}
    (h3 : ∀ x (k : ℤ), ((μ x : (IntegralClosureModPow l m)ˣ) : IntegralClosureModPow l m) = (k : IntegralClosureModPow l m) → (ψ.η x : A) = k) {x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ}
    {c : (ZMod (l ^ m))ˣ} (e : μ x = zmodUnitsToIntegralClosureModPow l m c) : (ψ.η x : A) = zHom hA (c : ZMod (l ^ m)) := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (c : ZMod (l ^ m))
  rw [← hk, map_intCast]
  refine h3 x k ?_
  rw [e]
  show zHom (prime_pow_eq_zero_integralClosureModPow m) (c : ZMod (l ^ m)) = _
  rw [← hk, map_intCast]

theorem y_ne {w : Pl F} {y : FinitePlaceCompletion w} (hy : Valued.v y = 1) : y ≠ 0 := fun e => by
  rw [e, map_zero] at hy; exact zero_ne_one hy

theorem cyc_clauses [Fact l.Prime] [IsCMField F] (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → NrmData l m w)
    {A : Type} [CommRing A] (hA : (l : A) ^ m = 0) {μ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (IntegralClosureModPow l m)ˣ}
    (hμ : IsCharacterExtension (cyclotomicIdeleChar hl hS) (UnitsAt (PlacesOverHom (algebraMap ℚ F) (vOf hl))) μ) {ψ : LocalGlobalTorsion.RC F A}
    (h2 : ∀ x, μ x = 1 → ψ.η x = 1)
    (h3 : ∀ x (k : ℤ), ((μ x : (IntegralClosureModPow l m)ˣ) : IntegralClosureModPow l m) = (k : IntegralClosureModPow l m) → (ψ.η x : A) = k) :
    (∀ w ∉ UnitaryTraceFormula.ovP F l, ψ.Unr w ∧ ∀ ϖ, TameTaylorWilesSystems.Unif ϖ → (ψ.loc w ϖ.val : A) = LocalGlobalTorsion.qw w) ∧
      ∀ w ∈ UnitaryTraceFormula.ovP F l, ∀ y (n : ℤ), Valued.v y = 1 → IsNormCongruent l w m y n → (ψ.loc w y : A) * n = 1 := by
  have hj : ∀ (w : Pl F) (y : (FinitePlaceCompletion w)ˣ), (w ∈ PlacesOverHom (algebraMap ℚ F) (vOf hl) → Valued.v (y : FinitePlaceCompletion w) = 1) →
      μ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = zmodUnitsToIntegralClosureModPow l m (locCyc hl hS w y) := fun w y h => by
    rw [hμ.onH _ (j_UnitsAt h), cyclotomicIdeleChar_local]
  have hn : ∀ w : Pl F, w ∉ UnitaryTraceFormula.ovP F l → w ∉ PlacesOverHom (algebraMap ℚ F) (vOf hl) := fun w hw h =>
    hw ((ov_iff_mem_asIdeal hl).1 (mem_placesOverHom.1 h))
  refine ⟨fun w hw => ⟨fun y hy => ?_, fun ϖ hϖ => ?_⟩, fun w hw y n hy hn' => ?_⟩
  · have y0 := y_ne hy
    rw [LocalGlobalTorsion.RC.loc, dif_neg y0]
    refine h2 _ ?_
    rw [hj w _ fun h => absurd h (hn w hw), locCyc_neg hl hS hw, cq_eq_one_of_valued_eq_one hl hw m (by simpa using hy), map_one]
  · have y0 : ϖ.val ≠ 0 := ϖ.ne_zero
    have e : Units.mk0 ϖ.val y0 = ϖ := Units.ext rfl
    rw [LocalGlobalTorsion.RC.loc, dif_neg y0, rc_val hA h3 (hj w _ fun h => absurd h (hn w hw)), e, locCyc_neg hl hS hw,
      cq_eq_absNorm_of_od_eq_one hl hw m (completion_ord_eq_iff.2 hϖ), map_natCast]
  · have y0 := y_ne hy
    have hu : Valued.v ((Units.mk0 y y0 : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = 1 := by simpa using hy
    have e1 := congrArg (zHom hA) (inverseNormUnitChar_mul_eq_one (hS w hw) hu (n := n) (by simpa using hn'))
    rw [map_mul, map_intCast, map_one] at e1
    rw [LocalGlobalTorsion.RC.loc, dif_neg y0, rc_val hA h3 (hj w _ fun _ => hu), locCyc_pos hl hS hw]
    exact e1
end CyclotomicCharacterClauses
end VH
end MiddleDegreeVanishing

namespace MiddleDegreeVanishing
namespace VH
open LocalCyclotomicNormData CyclotomicIdeleCharacterExtension CyclotomicCharacterClauses _root_.ArithmeticGroupCohomology.DegreeOneReductionModPower
theorem psiEx2 (hR : ResMap) (hN : NrmGl) (hT : TauEx) : PsiEx2 := by
  intro l _ F _ _ E₁ m X fd hsp hX hu
  have hl : l.Prime := Fact.out
  have hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → NrmData l m w := fun w h => nrmData hR hl (hsp w h)
  obtain ⟨E₂, h12, fd₂, hE₂⟩ := hT l F E₁ fd
  choose μ hμ using fun T : Finset (Pl F) => ex_chi hl hS T X hu
  obtain ⟨μc, hμc⟩ := ex_cyc hl hS hN hsp
  let S := PlacesOverHom (algebraMap ℚ F) (vOf hl)
  let St : Set (IntegralClosureModPow l m)ˣ := (μc.range : Set (IntegralClosureModPow l m)ˣ) ∪ ⋃ T ∈ S.powerset, ((μ T).range : Set (IntegralClosureModPow l m)ˣ)
  have hfin : St.Finite := (have := hμc.fin; Set.toFinite _).union (S.powerset.finite_toSet.biUnion fun T _ =>
    have := (hμ T).fin
    Set.toFinite _)
  let Lf : Set (Ql l) := (fun d => ((lf d : Ol l) : Ql l)) '' St
  have hLf : Lf.Finite := hfin.image _
  have fdA : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] Lf) :=
    have : Finite Lf := hLf
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hL : ∀ d ∈ St, ((lf d : Ol l) : Ql l) ∈ E₂ ⊔ IntermediateField.adjoin ℚ_[l] Lf := fun d hd =>
    (le_sup_right : IntermediateField.adjoin ℚ_[l] Lf ≤ _) (IntermediateField.subset_adjoin _ _ ⟨d, hd, rfl⟩)
  refine ⟨E₂ ⊔ IntermediateField.adjoin ℚ_[l] Lf, h12.trans le_sup_left, inferInstance, fun A _ _ hA =>
    ⟨fun w hw => hE₂ (E₂ ⊔ IntermediateField.adjoin ℚ_[l] Lf) le_sup_left m A hA w (hsp w hw), ?_, fun Js hJs => ?_⟩⟩
  · obtain ⟨cy, h1, h2, h3⟩ := rc_of hA μc hμc.opn hμc.one fun x => hL _ (Or.inl ⟨x, rfl⟩)
    exact ⟨cy, h1, cyc_clauses hl hS hA hμc h2 h3⟩
  let T := S.filter (· ∈ Js)
  have hT' : T ∈ S.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
  have memT : ∀ w, w ∈ T ↔ w ∈ Js := fun w => by
    simp only [T, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => mem_placesOverHom.2 ((ov_iff_mem_asIdeal hl).2 (hJs h))
  obtain ⟨ψ, h1, h2, h3⟩ := rc_of hA (μ T) (hμ T).opn (hμ T).one fun x =>
    hL _ (Or.inr (Set.mem_biUnion hT' ⟨x, rfl⟩))
  have hone : ∀ (w : Pl F) (y : FinitePlaceCompletion w) (y0 : y ≠ 0), w ∉ T → Valued.v y = 1 →
      (w ∈ X → Valued.v (y - 1) ≤ WithZero.exp (-1 : ℤ)) → ψ.loc w y = 1 := fun w y y0 hw hy hx => by
    rw [LocalGlobalTorsion.RC.loc, dif_neg y0]
    apply h2
    rw [(hμ T).onH _ (jI_mem_congruenceUnitIdeles (by simpa using hy) (by simpa using hx)), chi_j_ne hl hS hw, map_one]
  refine ⟨ψ, h1, fun w hwX hwJ y hy => ?_, fun w hw y hy => ?_, fun w hw y n hy hn => ?_⟩
  · exact hone w y (y_ne hy) (fun h => hwJ ((memT w).1 h)) hy fun h => absurd h hwX
  · have hy1 := v_one_of hy
    exact hone w y (y_ne hy1) (fun h => hX w hw (hJs ((memT w).1 h))) hy1 fun _ => lt_one_iff.1 hy
  · have y0 := y_ne hy
    have hlw : (l : 𝓞 F) ∈ w.asIdeal := hJs hw
    have hu' : Valued.v ((Units.mk0 y y0 : (WeilDeligneTheory.F.FinitePlaceCompletion w)ˣ) : WeilDeligneTheory.F.FinitePlaceCompletion w) = 1 := by simpa using hy
    have e1 := (hμ T).onH _ (jI_mem_congruenceUnitIdeles hu' fun hx => absurd hlw (hX w hx))
    rw [chi_j_in hl hS ((memT w).2 hw)] at e1
    have e2 := inverseNormUnitChar_mul_eq_one (hS w hlw) hu' (n := n) (by simpa using hn)
    rw [← locCyc_pos hl hS hlw] at e2
    have e3 := congrArg (zHom hA) (congrArg (· ^ 2) e2)
    simp only [mul_pow, one_pow, map_mul, map_pow, map_intCast, map_one] at e3
    rw [LocalGlobalTorsion.RC.loc, dif_neg y0, rc_val hA h3 e1, Units.val_pow_eq_pow_val, map_pow]
    exact e3
end VH
end MiddleDegreeVanishing
end
end
section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding SiegelStratumEmbedding₂ RunEx2 PGLCohomologyFinite PGLLevelDescent siegelStratumEmbedding_of_embedding parabolicLocalCoordinates_of_residueMap blocksU psiEx2 fsEx stablePlaceSetExists_holds lrgSplit runEx2_of shapeEx_of opsEx'_of subEx_of
  satAlg pglDescent_of_levelDescent degreeShiftingUniform_of
theorem unramifiedUnitaryEmbedding_holds : UnramifiedUnitaryEmbedding :=
  unramifiedUnitaryEmbedding_of_lattice emb_holds siegEx resMap (nrmGl resMap) (basePlaceCoordinatesExist_of_resMap resMap) blocksU bocksteinDataExists_holds latticeBasisLift_holds (lattSkewU resMap additiveStrongApproximation_holds fractional_finitelyGenerated_holds)
theorem runEx2_unr : RunEx2 :=
  runEx2_of (shapeEx_of (fsEx resMap) _root_.LocallySymmetricDeRham.localUnitaryEmbedding_holds (unitarySystemExists_of_local actMk locGlob locComm locStr) locStr)
    (opsEx'_of locComm (locSat locComm) locStr siegEx actMk locGlob (beta semiMap compTest resInj))
    (subEx_of (beta semiMap compTest resInj) unramifiedUnitaryEmbedding_holds resLev2 actMk) satAlg
theorem finiteAndVanishingAboveDim_holds : FiniteAndVanishingAboveDim := MiddleDegreeVanishing.UnramifiedAuxiliaryPlaces.finP_of_topFin_geo_neat topFin geoP neatLevelPGL₂ compTest
theorem levelCoefficientDescent_holds : LevelCoefficientDescent := levelCoefficientDescent_of_level_injective actMk locGlob locComm siegelSystemExists_holds levDesc levInj finiteAndVanishingAboveDim_holds semiMap
theorem degreeShifting_unramified_of_vanishing (hV : Van) : LocalGlobalTorsion.DegreeShiftingUniformUnramified :=
  degreeShiftingUniformUnramified_of (MiddleDegreeVanishing.UnramifiedPieceExistence.pieceEx_of runEx2_unr (midU3_of_van hV) localHeckeRingExists_holds lrgSplit resMap) levelCoefficientDescent_holds siegelSystemExists_holds finiteAndVanishingAboveDim_holds
    (chevalleySplitModuli_of_chebotarev (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) (psiEx2 resMap (nrmGl resMap) (tauEx resMap)) lamEx lrgSplit (fsEx resMap)
    (stablePlaceSetExists_of_global_norm (nrmGl resMap))
end VH
end MiddleDegreeVanishing
end
