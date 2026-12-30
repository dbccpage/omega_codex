import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Relrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.CharP.Algebra
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib.RingTheory.Unramified.Field
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.FieldTheory.Separable
import Mathlib
section
namespace FermatProofs.S_AlgebraicCurve_finrank_frobeniusSubfield_eq_of_transcendental

set_option autoImplicit false

noncomputable section

namespace AlgebraicCurve
namespace PthPowerIndex

open IntermediateField Polynomial

private def frobeniusSubfield (M : Type*) [Field M] (p : ℕ) [ExpChar M p] : Subfield M :=
  (frobenius M p).fieldRange

private theorem mem_frobeniusSubfield_iff {M : Type*} [Field M] (p : ℕ) [ExpChar M p] {a : M} :
    a ∈ frobeniusSubfield M p ↔ ∃ b : M, b ^ p = a := by
  simp only [frobeniusSubfield, RingHom.mem_fieldRange, frobenius_def]

private theorem pow_mem_frobeniusSubfield {M : Type*} [Field M] (p : ℕ) [ExpChar M p] (a : M) :
    a ^ p ∈ frobeniusSubfield M p := (mem_frobeniusSubfield_iff p).mpr ⟨a, rfl⟩

private def frobeniusRingEquivRange (M : Type*) [Field M] (p : ℕ) [ExpChar M p] :
    M ≃+* frobeniusSubfield M p :=
  RingEquiv.ofBijective (frobenius M p).rangeRestrict
    ⟨fun _ _ h ↦ (frobenius M p).injective (Subtype.ext_iff.mp h),
      (frobenius M p).rangeRestrict_surjective⟩

private theorem frobeniusRingEquivRange_apply (M : Type*) [Field M] (p : ℕ) [ExpChar M p]
    (a : M) : ((frobeniusRingEquivRange M p a : frobeniusSubfield M p) : M) = a ^ p := rfl

section Transport

variable {E M : Type*} [Field E] [Field M] [Algebra E M] (p : ℕ) [ExpChar E p] [ExpChar M p]

private abbrev frobeniusSubfieldImageInM : Subfield M :=
  (frobeniusSubfield E p).map (algebraMap E M)

omit [ExpChar M p] in
private theorem frobeniusSubfieldImageInM_le_algebraMapRange :
    frobeniusSubfieldImageInM (E := E) (M := M) p ≤ (algebraMap E M).fieldRange :=
  fun _ ⟨a, _, ha⟩ ↦ ⟨a, ha⟩

private theorem frobeniusSubfieldImageInM_le_frobeniusSubfield :
    frobeniusSubfieldImageInM (E := E) (M := M) p ≤ frobeniusSubfield M p := by
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  exact ⟨algebraMap E M b, by simp only [frobenius_def, map_pow]⟩

private theorem comap_frobenius_frobeniusSubfield :
    (frobeniusSubfield M p).comap (frobenius M p) = ⊤ := by
  ext x; constructor
  · intro _; trivial
  · intro _; exact ⟨x, rfl⟩

private theorem comap_frobenius_frobeniusSubfieldImageInM :
    (frobeniusSubfieldImageInM (E := E) (M := M) p).comap (frobenius M p) =
      (algebraMap E M).fieldRange := by
  ext x; constructor
  · rintro ⟨_, ⟨b, rfl⟩, hb⟩
    exact ⟨b, (frobenius M p).injective (by simpa only [frobenius_def, map_pow] using hb)⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e ^ p, ⟨e, rfl⟩, by simp only [frobenius_def, map_pow]⟩

private theorem finrank_algebraMapRange_eq :
    Module.finrank (↥(algebraMap E M).fieldRange) M = Module.finrank E M := by
  have h := lift_rank_eq_of_equiv_equiv (M := M) (M' := M)
    (R := E) (R' := ↥(algebraMap E M).fieldRange)
    (fun e ↦ (algebraMap E M).rangeRestrictFieldEquiv e) (AddEquiv.refl M)
    (algebraMap E M).rangeRestrictFieldEquiv.bijective
    (fun e m ↦ by
      show e • m = ((algebraMap E M).rangeRestrictFieldEquiv e) • m
      rw [Algebra.smul_def, Subfield.smul_def]
      rfl)
  simp only [Cardinal.lift_id] at h
  exact congrArg Cardinal.toNat h.symm

private theorem finrank_frobeniusSubfield_eq [FiniteDimensional E M]
    [FiniteDimensional (frobeniusSubfield E p) E] :
    Module.finrank (frobeniusSubfield M p) M = Module.finrank (frobeniusSubfield E p) E := by
  set Mp : Subfield M := frobeniusSubfield M p with hMp
  set Ep' : Subfield M := frobeniusSubfieldImageInM (E := E) (M := M) p with hEp'
  set E' : Subfield M := (algebraMap E M).fieldRange with hE'

  have hfrob : Subfield.relfinrank Ep' Mp = Subfield.relfinrank E' (⊤ : Subfield M) := by
    have h1 := Subfield.relfinrank_comap_comap_eq_relfinrank_of_le (A := Ep') (B := Mp)
      (frobenius M p) (by rw [hMp]; exact le_refl _)
    rw [comap_frobenius_frobeniusSubfield, comap_frobenius_frobeniusSubfieldImageInM] at h1
    exact h1.symm

  have htowerE : Subfield.relfinrank Ep' E' * Subfield.relfinrank E' (⊤ : Subfield M) =
      Subfield.relfinrank Ep' (⊤ : Subfield M) :=
    Subfield.relfinrank_mul_relfinrank
      (frobeniusSubfieldImageInM_le_algebraMapRange p) le_top

  have htowerM : Subfield.relfinrank Ep' Mp * Subfield.relfinrank Mp (⊤ : Subfield M) =
      Subfield.relfinrank Ep' (⊤ : Subfield M) :=
    Subfield.relfinrank_mul_relfinrank
      (frobeniusSubfieldImageInM_le_frobeniusSubfield p) le_top

  have hEp'E' : Subfield.relfinrank Ep' E' = Module.finrank (frobeniusSubfield E p) E := by
    have h1 : E' = (⊤ : Subfield E).map (algebraMap E M) := by
      rw [hE', ← RingHom.fieldRange_eq_map]
    rw [hEp', h1, Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]

  have hMpTop : Subfield.relfinrank Mp (⊤ : Subfield M) = Module.finrank (frobeniusSubfield M p) M :=
    Subfield.relfinrank_top_right _

  have hE'pos : 0 < Subfield.relfinrank E' (⊤ : Subfield M) := by
    rw [Subfield.relfinrank_top_right, hE', finrank_algebraMapRange_eq (E := E) (M := M)]
    exact Module.finrank_pos

  have hcancel : Subfield.relfinrank Ep' E' = Subfield.relfinrank Mp (⊤ : Subfield M) := by
    have h := htowerE.trans htowerM.symm
    rw [hfrob, mul_comm (Subfield.relfinrank E' _)] at h
    exact Nat.eq_of_mul_eq_mul_right hE'pos h
  rw [← hMpTop, ← hcancel, hEp'E']

end Transport

section LinearIndependence

variable {M : Type*} [Field M] (p : ℕ) [hp : Fact p.Prime] [CharP M p]

private theorem pDigits_linearIndependent {t : M} (htp : ∀ a : M, a ^ p ≠ t) :
    haveI : ExpChar M p := ExpChar.prime hp.out
    LinearIndependent (frobeniusSubfield M p)
      (fun i : Fin p ↦ (t ^ (i : ℕ) : M)) := by
  haveI : ExpChar M p := ExpChar.prime hp.out

  have htp' : ∀ c : frobeniusSubfield M p, c ^ p ≠
      (⟨t ^ p, pow_mem_frobeniusSubfield p t⟩ : frobeniusSubfield M p) := by
    rintro ⟨_, b, rfl⟩ hcp
    refine htp b ((frobenius M p).injective ?_)
    have hcp' := congrArg (fun z : frobeniusSubfield M p ↦ (z : M)) hcp
    push_cast at hcp'
    simpa only [frobenius_def] using hcp'

  have hirr : Irreducible (X ^ p - C (⟨t ^ p, pow_mem_frobeniusSubfield p t⟩ :
      frobeniusSubfield M p)) :=
    X_pow_sub_C_irreducible_of_prime hp.out htp'

  have hroot : (aeval (R := ↥(frobeniusSubfield M p)) t)
      (X ^ p - C (⟨t ^ p, pow_mem_frobeniusSubfield p t⟩ : frobeniusSubfield M p)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _

  have hmon : (X ^ p - C (⟨t ^ p, pow_mem_frobeniusSubfield p t⟩ :
      frobeniusSubfield M p)).Monic := monic_X_pow_sub_C _ hp.out.ne_zero

  have hmp : X ^ p - C (⟨t ^ p, pow_mem_frobeniusSubfield p t⟩ : frobeniusSubfield M p) =
      minpoly (↥(frobeniusSubfield M p)) t :=
    minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  have hdeg : (minpoly (↥(frobeniusSubfield M p)) t).natDegree = p := by
    rw [← hmp, natDegree_X_pow_sub_C]
  have hli := linearIndependent_pow (K := ↥(frobeniusSubfield M p)) t
  rw [hdeg] at hli
  exact hli

end LinearIndependence

section AdjoinIndex

open scoped IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]
  (p : ℕ) [hp : Fact p.Prime] [CharP K p]

private abbrev genT (t : M) : ↥K⟮t⟯ := IntermediateField.AdjoinSimple.gen K t

omit [CharP K p] in
private theorem genT_not_pow (t : M) (htr : Transcendental K t) (a : ↥K⟮t⟯) :
    a ^ p ≠ genT t := by
  intro ha
  have ht0 : t ≠ 0 := fun h ↦ htr (h ▸ isAlgebraic_zero)

  have ha' : t = (↑a : M) ^ p := by
    have := congrArg (fun z : ↥K⟮t⟯ ↦ (z : M)) ha
    push_cast at this; simpa using this.symm
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp a.2

  have hkey : aeval t (X * s ^ p - r ^ p) = 0 := by
    simp only [map_sub, map_mul, aeval_X, map_pow]
    rw [hrs, div_pow] at ha'
    by_cases hs0 : aeval t s = 0
    · rw [hs0, zero_pow hp.out.ne_zero, div_zero] at ha'
      exact absurd ha' ht0
    · rw [eq_div_iff (pow_ne_zero _ hs0)] at ha'
      rw [sub_eq_zero]; exact ha'

  have hinj : X * s ^ p - r ^ p = (0 : K[X]) := by
    have := htr
    rw [Transcendental, isAlgebraic_iff_not_injective, not_not] at this
    exact this (by simpa using hkey)

  have hs0 : s ≠ 0 := by
    intro h0; rw [h0] at hrs
    simp only [map_zero, div_zero] at hrs
    exact ht0 (ha'.trans (by rw [hrs, zero_pow hp.out.ne_zero]))
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.out.ne_zero, sub_zero, mul_eq_zero] at hinj
    exact hs0 (pow_eq_zero_iff hp.out.ne_zero |>.mp (hinj.resolve_left X_ne_zero))
  have hdeg : (X * s ^ p).natDegree = (r ^ p : K[X]).natDegree := by
    have := sub_eq_zero.mp hinj; rw [this]
  rw [natDegree_mul X_ne_zero (pow_ne_zero _ hs0), natDegree_X, natDegree_pow,
    natDegree_pow] at hdeg

  have hpdvd : p ∣ 1 := by
    have h1 : p * r.natDegree - p * s.natDegree = 1 := by omega
    exact ⟨r.natDegree - s.natDegree, by rw [Nat.mul_sub, h1]⟩
  exact absurd (Nat.le_of_dvd Nat.one_pos hpdvd) hp.out.one_lt.not_ge

private theorem adjoin_genT_over_frobeniusSubfield [PerfectField K] (t : M) :
    haveI : ExpChar (↥K⟮t⟯) p :=
      expChar_of_injective_algebraMap (algebraMap K _).injective p
    (IntermediateField.adjoin (↥(frobeniusSubfield (↥K⟮t⟯) p)) {genT t} :
        IntermediateField _ (↥K⟮t⟯)) = ⊤ := by
  haveI : ExpChar (↥K⟮t⟯) p :=
    expChar_of_injective_algebraMap (algebraMap K _).injective p
  rw [eq_top_iff]
  intro x _

  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp x.2
  have hrs' : x = aeval (genT t) r / aeval (genT t) s := by
    apply Subtype.ext
    rw [hrs]
    push_cast
    exact congrArg₂ _
      (IntermediateField.AdjoinSimple.coe_aeval_gen_apply (F := K) (α := t) r).symm
      (IntermediateField.AdjoinSimple.coe_aeval_gen_apply (F := K) (α := t) s).symm
  rw [hrs']

  have hK : ∀ c : K, (algebraMap K (↥K⟮t⟯)) c ∈ (frobeniusSubfield (↥K⟮t⟯) p : Subfield _) := by
    intro c
    obtain ⟨c', hc'⟩ := (frobeniusEquiv K p).surjective c
    exact ⟨algebraMap K _ c', by
      rw [← hc']; simp only [frobenius_def, map_pow, frobeniusEquiv_apply, frobenius_def]⟩
  have haeval : ∀ q : K[X], aeval (genT t) q ∈
      (IntermediateField.adjoin (↥(frobeniusSubfield (↥K⟮t⟯) p)) {genT t} :
        IntermediateField _ (↥K⟮t⟯)) := by
    intro q
    induction q using Polynomial.induction_on with
    | C c =>
      simp only [aeval_C]
      exact IntermediateField.algebraMap_mem _ (⟨_, hK c⟩ : ↥(frobeniusSubfield (↥K⟮t⟯) p))
    | add f g hf hg => simpa only [map_add] using add_mem hf hg
    | monomial n c _ =>
      simp only [map_mul, aeval_C, map_pow, aeval_X]
      exact mul_mem (IntermediateField.algebraMap_mem _
          (⟨_, hK c⟩ : ↥(frobeniusSubfield (↥K⟮t⟯) p)))
        (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)
  exact div_mem (haeval r) (haeval s)

private theorem finrank_frobeniusSubfield_adjoin_transcendental [PerfectField K]
    {t : M} (htr : Transcendental K t) :
    haveI : ExpChar (↥(IntermediateField.adjoin K ({t} : Set M))) p :=
      expChar_of_injective_algebraMap (algebraMap K _).injective p
    Module.finrank
      (frobeniusSubfield (↥(IntermediateField.adjoin K ({t} : Set M))) p)
      (↥(IntermediateField.adjoin K ({t} : Set M))) = p := by
  haveI : ExpChar (↥K⟮t⟯) p :=
    expChar_of_injective_algebraMap (algebraMap K _).injective p
  haveI : CharP (↥K⟮t⟯) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p

  let t' : ↥K⟮t⟯ := genT t
  let tp : ↥(frobeniusSubfield (↥K⟮t⟯) p) := ⟨t' ^ p, pow_mem_frobeniusSubfield p t'⟩
  have hint : IsIntegral (↥(frobeniusSubfield (↥K⟮t⟯) p)) t' := by
    refine ⟨X ^ p - C tp, monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    exact sub_eq_zero.mpr rfl
  haveI hfd : FiniteDimensional (↥(frobeniusSubfield (↥K⟮t⟯) p)) (↥K⟮t⟯) := by
    have h1 := adjoin_genT_over_frobeniusSubfield (K := K) (M := M) p t
    have h2 := IntermediateField.adjoin.finiteDimensional hint
    rw [show t' = genT t from rfl, h1] at h2
    exact (IntermediateField.topEquiv (F := ↥(frobeniusSubfield (↥K⟮t⟯) p))
      (E := ↥K⟮t⟯)).toLinearEquiv.finiteDimensional

  have hli := pDigits_linearIndependent (M := ↥K⟮t⟯) p (t := t') (genT_not_pow p t htr)

  refine le_antisymm ?_
    (by simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank)

  have htop := adjoin_genT_over_frobeniusSubfield (K := K) (M := M) p t
  calc Module.finrank _ (↥K⟮t⟯)
      = Module.finrank (↥(frobeniusSubfield (↥K⟮t⟯) p))
          (↥(IntermediateField.adjoin (↥(frobeniusSubfield (↥K⟮t⟯) p)) {t'} :
            IntermediateField _ (↥K⟮t⟯))) := by
        rw [show t' = genT t from rfl, htop, IntermediateField.finrank_top']
    _ = (minpoly (↥(frobeniusSubfield (↥K⟮t⟯) p)) t').natDegree :=
        IntermediateField.adjoin.finrank hint
    _ ≤ (X ^ p - C tp).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ (by
          simp only [map_sub, map_pow, aeval_X, aeval_C]; exact sub_eq_zero.mpr rfl))
          (monic_X_pow_sub_C _ hp.out.ne_zero).ne_zero
    _ = p := natDegree_X_pow_sub_C

end AdjoinIndex

private theorem finrank_frobeniusSubfield_eq_of_transcendental {K M : Type*} [Field K] [Field M]
    [Algebra K M] [PerfectField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (t : M) (htr : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set M)) M] :
    haveI : ExpChar M p := expChar_of_injective_algebraMap (algebraMap K M).injective p
    Module.finrank (frobeniusSubfield M p) M = p := by
  haveI : ExpChar M p := expChar_of_injective_algebraMap (algebraMap K M).injective p
  haveI : ExpChar (↥(IntermediateField.adjoin K ({t} : Set M))) p :=
    expChar_of_injective_algebraMap (algebraMap K _).injective p
  haveI : FiniteDimensional
      (frobeniusSubfield (↥(IntermediateField.adjoin K ({t} : Set M))) p)
      (↥(IntermediateField.adjoin K ({t} : Set M))) :=
    FiniteDimensional.of_finrank_pos (by
      rw [finrank_frobeniusSubfield_adjoin_transcendental p htr]; exact hp.out.pos)
  rw [finrank_frobeniusSubfield_eq (E := ↥(IntermediateField.adjoin K ({t} : Set M))) p,
    finrank_frobeniusSubfield_adjoin_transcendental p htr]

section PDigitsExists

variable {M : Type*} [Field M] (p : ℕ) [hp : Fact p.Prime] [CharP M p]

private theorem pDigits_exists_of_finrank_eq
    (hfr : haveI : ExpChar M p := ExpChar.prime hp.out
      Module.finrank (frobeniusSubfield M p) M = p)
    {t : M} (htp : ∀ a : M, a ^ p ≠ t) (g : M) :
    ∃ a : Fin p → M, g = ∑ i : Fin p, a i ^ p * t ^ (i : ℕ) := by
  haveI : ExpChar M p := ExpChar.prime hp.out
  have hlin := pDigits_linearIndependent p htp
  let b : Module.Basis (Fin p) (frobeniusSubfield M p) M :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by rw [hfr, Fintype.card_fin])
  have hbapply : ∀ i : Fin p, (b i : M) = t ^ (i : ℕ) := fun i ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin
      (by rw [hfr, Fintype.card_fin])) i
  refine ⟨fun i ↦ (frobeniusRingEquivRange M p).symm (b.repr g i), ?_⟩
  conv_lhs => rw [← b.sum_repr g]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hbapply i, ← frobeniusRingEquivRange_apply M p, RingEquiv.apply_symm_apply]
  rfl

end PDigitsExists

private theorem pDigits_existsUnique_of_transcendental {K M : Type*} [Field K] [Field M]
    [Algebra K M] [PerfectField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (t : M) (htr : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set M)) M]
    (htp : ∀ a : M, a ^ p ≠ t) (g : M) :
    ∃! a : Fin p → M, g = ∑ i : Fin p, a i ^ p * t ^ (i : ℕ) := by
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  haveI : ExpChar M p := ExpChar.prime hp.out

  have hlin := pDigits_linearIndependent p htp
  have hfr := finrank_frobeniusSubfield_eq_of_transcendental p t htr
  let b : Module.Basis (Fin p) (frobeniusSubfield M p) M :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by rw [hfr, Fintype.card_fin])
  have hbapply : ∀ i : Fin p, (b i : M) = t ^ (i : ℕ) := fun i ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin
      (by rw [hfr, Fintype.card_fin])) i

  have hexpand : ∀ (c : Fin p → M),
      ∑ i : Fin p, c i ^ p * t ^ (i : ℕ) =
        ∑ i : Fin p, (frobeniusRingEquivRange M p (c i) : frobeniusSubfield M p) • b i := by
    intro c
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbapply i, Subfield.smul_def, frobeniusRingEquivRange_apply, smul_eq_mul]
  obtain ⟨a, ha⟩ := pDigits_exists_of_finrank_eq p hfr htp g
  refine ⟨a, ha, ?_⟩
  intro a' ha'

  have key : ∀ i, frobeniusRingEquivRange M p (a i) = frobeniusRingEquivRange M p (a' i) := by
    intro i
    have hga : g = ∑ j : Fin p, (frobeniusRingEquivRange M p (a j) :
        frobeniusSubfield M p) • b j := ha.trans (hexpand a)
    have hga' : g = ∑ j : Fin p, (frobeniusRingEquivRange M p (a' j) :
        frobeniusSubfield M p) • b j := ha'.trans (hexpand a')
    have hra := b.repr_sum_self
      (c := fun j ↦ (frobeniusRingEquivRange M p (a j) : frobeniusSubfield M p))
    have hra' := b.repr_sum_self
      (c := fun j ↦ (frobeniusRingEquivRange M p (a' j) : frobeniusSubfield M p))
    rw [← hga] at hra
    rw [← hga'] at hra'
    exact congrFun (hra.symm.trans hra') i
  funext i
  exact (frobeniusRingEquivRange M p).injective (key i).symm

end AlgebraicCurve.PthPowerIndex

theorem solution {K M : Type*} [Field K] [Field M] [Algebra K M]
    [PerfectField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (t : M) (htr : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set M)) M] :
    haveI : ExpChar M p := expChar_of_injective_algebraMap (algebraMap K M).injective p
    Module.finrank ↥(frobenius M p).fieldRange M = p :=
  AlgebraicCurve.PthPowerIndex.finrank_frobeniusSubfield_eq_of_transcendental p t htr

end
end S_AlgebraicCurve_finrank_frobeniusSubfield_eq_of_transcendental
end FermatProofs
end
section

theorem AlgebraicCurve.finrank_frobeniusSubfield_eq_of_transcendental {K M : Type*} [Field K] [Field M] [Algebra K M]
    [PerfectField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (t : M) (htr : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set M)) M] :
    haveI : ExpChar M p := expChar_of_injective_algebraMap (algebraMap K M).injective p
    Module.finrank ↥(frobenius M p).fieldRange M = p := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_finrank_frobeniusSubfield_eq_of_transcendental.solution
end
section
namespace FermatProofs.S_Algebra_IsSeparable_of_finrank_fieldRange_frobenius_eq

set_option autoImplicit false

theorem solution
    {E F : Type*} [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hdeg : Module.finrank (frobenius F p).fieldRange F = p)
    (y : E) (hy : algebraMap E F y ∉ (frobenius F p).fieldRange) :
    Algebra.IsSeparable E F := by
  set S : Subfield F := (frobenius F p).fieldRange with hS
  haveI : IsSimpleOrder (IntermediateField S F) :=
    IntermediateField.isSimpleOrder_of_finrank_prime S F (by rw [hdeg]; exact Fact.out)

  set D := KaehlerDifferential.D E F with hD
  have hDS : ∀ s : F, s ∈ S → D s = 0 := by
    intro s hs
    obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.mp hs
    rw [frobenius_def, D.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
  have hDy : D (algebraMap E F y) = 0 := D.map_algebraMap y

  let Z : IntermediateField S F :=
    { carrier := {z | D z = 0}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := D.map_one_eq_zero
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero D
      algebraMap_mem' := fun s => hDS _ s.2
      inv_mem' := by
        intro z hz
        simp only [Set.mem_setOf_eq] at hz ⊢
        rw [D.leibniz_inv, hz, smul_zero] }
  have hyZ : IntermediateField.adjoin S {algebraMap E F y} ≤ Z :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hDy)
  have hZ : Z = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top (IntermediateField.adjoin S {algebraMap E F y})
      with h | h
    · exfalso
      apply hy
      have hmem : algebraMap E F y ∈ (⊥ : IntermediateField S F) :=
        h ▸ IntermediateField.mem_adjoin_simple_self S (algebraMap E F y)
      obtain ⟨s, hs⟩ := IntermediateField.mem_bot.mp hmem
      rw [← hs]
      exact s.2
    · rw [h] at hyZ
      exact top_le_iff.mp hyZ
  have hD0 : ∀ z : F, D z = 0 := fun z => by
    have hz : z ∈ Z := hZ ▸ IntermediateField.mem_top
    exact hz

  haveI : Subsingleton (KaehlerDifferential E F) := by
    refine subsingleton_of_forall_eq 0 fun ω => ?_
    have hω : ω ∈ Submodule.span F (Set.range D) := by
      rw [hD, KaehlerDifferential.span_range_derivation]
      trivial
    have hle : Submodule.span F (Set.range D) ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨z, rfl⟩
      exact (Submodule.mem_bot F).mpr (hD0 z)
    exact (Submodule.mem_bot F).mp (hle hω)
  haveI : Algebra.FormallyUnramified E F := ⟨inferInstance⟩
  exact Algebra.FormallyUnramified.isSeparable E F
end S_Algebra_IsSeparable_of_finrank_fieldRange_frobenius_eq
end FermatProofs
end
section

theorem Algebra.IsSeparable.of_finrank_fieldRange_frobenius_eq {E F : Type*} [Field E] [Field F] [Algebra E F] [FiniteDimensional E F] (p : ℕ) [Fact p.Prime] [CharP F p] (hdeg : Module.finrank (frobenius F p).fieldRange F = p) (y : E) (hy : algebraMap E F y ∉ (frobenius F p).fieldRange) : Algebra.IsSeparable E F := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_IsSeparable_of_finrank_fieldRange_frobenius_eq.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_exists_separating_transcendental_of_perfectField

open IntermediateField

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "finrank_frobeniusSubfield_eq_of_transcendental"
namespace SeparatingTranscendentalOfPerfectField
p2m_open "AlgebraicCurve"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem isTranscendenceBasis_of_transcendental {x : F} (hx : Transcendental K x)
    (hfd : FiniteDimensional K⟮x⟯ F) : IsTranscendenceBasis K (fun _ : Fin 1 => x) := by
  have hind : AlgebraicIndependent K (fun _ : Fin 1 => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  have hr : Set.range (fun _ : Fin 1 => x) = ({x} : Set F) := by
    ext y
    simp [eq_comm]
  rw [hr, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := hfd
  exact Algebra.IsAlgebraic.of_finite K⟮x⟯ F

theorem isAlgebraic_adjoin_of_transcendental {x : F} (hx : Transcendental K x)
    (hfd : FiniteDimensional K⟮x⟯ F) {t : F} (ht : Transcendental K t) :
    Algebra.IsAlgebraic K⟮t⟯ F := by
  classical
  have htind : AlgebraicIndepOn K id ({t} : Set F) := by
    refine algebraicIndependent_unique_type_iff.mpr ?_
    simpa using ht
  obtain ⟨s, hts, hbasis⟩ := exists_isTranscendenceBasis_superset htind
  have hcard := hbasis.lift_cardinalMk_eq (isTranscendenceBasis_of_transcendental hx hfd)
  simp only [Cardinal.mk_fin, Nat.cast_one, Cardinal.lift_one, Cardinal.lift_eq_one] at hcard
  have hsub : s.Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp hcard.le
  have hseq : s = {t} := hsub.eq_singleton_of_mem (hts rfl)
  subst hseq
  have h := hbasis.isAlgebraic_field
  rwa [Subtype.range_coe] at h

theorem finiteDimensional_adjoin_of_transcendental {x : F} (hx : Transcendental K x)
    (hfd : FiniteDimensional K⟮x⟯ F) {t : F} (ht : Transcendental K t) :
    FiniteDimensional K⟮t⟯ F := by
  classical
  haveI := hfd
  have halg : Algebra.IsAlgebraic K⟮t⟯ F := isAlgebraic_adjoin_of_transcendental hx hfd ht

  obtain ⟨s, hs⟩ := Module.finite_def.mp hfd
  set E : IntermediateField K⟮t⟯ F :=
    IntermediateField.adjoin K⟮t⟯ (insert x (↑s : Set F)) with hE
  have hxE : x ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)

  have hrange : ∀ r : K⟮x⟯, (r : F) ∈ E := by
    intro r
    have hle : K⟮x⟯ ≤ E.restrictScalars K :=
      IntermediateField.adjoin_simple_le_iff.mpr
        ((IntermediateField.mem_restrictScalars K).mpr hxE)
    exact (IntermediateField.mem_restrictScalars K).mp (hle r.2)

  have hmem : ∀ y : F, y ∈ E := by
    intro y
    have hy : y ∈ Submodule.span K⟮x⟯ (↑s : Set F) := by
      rw [hs]; exact Submodule.mem_top
    refine Submodule.span_induction (fun z hz => ?_) ?_ (fun z w _ _ hz hw => ?_)
      (fun r z _ hz => ?_) hy
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hz)
    · exact zero_mem E
    · exact add_mem hz hw
    · rw [Algebra.smul_def]
      exact mul_mem (hrange r) hz
  have htop : E = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact hmem y

  haveI : Finite ↥(insert x (↑s : Set F)) :=
    Set.Finite.to_subtype ((s.finite_toSet).insert x)
  have hfdE : FiniteDimensional K⟮t⟯ ↥E := by
    rw [hE]
    exact IntermediateField.finiteDimensional_adjoin
      (fun z _ => (halg.isAlgebraic z).isIntegral)
  rw [htop] at hfdE
  haveI := hfdE
  exact LinearEquiv.finiteDimensional
    (IntermediateField.topEquiv (F := K⟮t⟯) (E := F)).toLinearEquiv

theorem transcendental_of_not_mem_fieldRange_frobenius [PerfectField K] (p : ℕ)
    [Fact p.Prime] [CharP K p] [CharP F p] {t : F} (ht : t ∉ (frobenius F p).fieldRange) :
    Transcendental K t := by
  intro halg
  apply ht
  haveI : Algebra.IsAlgebraic K K⟮t⟯ :=
    IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  haveI : PerfectField K⟮t⟯ := Algebra.IsAlgebraic.perfectField (K := K)
  haveI : CharP K⟮t⟯ p := charP_of_injective_algebraMap (algebraMap K K⟮t⟯).injective p
  obtain ⟨s, hs⟩ := surjective_frobenius K⟮t⟯ p ⟨t, mem_adjoin_simple_self K t⟩
  refine RingHom.mem_fieldRange.mpr ⟨(s : F), ?_⟩
  have h := congrArg (fun u : K⟮t⟯ => (u : F)) hs
  simpa [frobenius_def] using h

theorem exists_separating [PerfectField K] {x : F} (hx : Transcendental K x)
    (hfd : FiniteDimensional K⟮x⟯ F) :
    ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F ∧ Algebra.IsSeparable K⟮t⟯ F := by
  classical
  haveI := hfd
  obtain h0 | ⟨p, hp, hchar⟩ := CharP.exists' K
  ·
    haveI : CharZero K⟮x⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮x⟯).injective
    haveI : Algebra.IsAlgebraic K⟮x⟯ F := Algebra.IsAlgebraic.of_finite K⟮x⟯ F
    exact ⟨x, hx, hfd, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩
  ·
    haveI := hp
    haveI := hchar
    haveI : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p

    have hdeg : Module.finrank (frobenius F p).fieldRange F = p :=
      AlgebraicCurve.finrank_frobeniusSubfield_eq_of_transcendental p x hx

    have hnle : ¬ ((⊤ : Subfield F) ≤ (frobenius F p).fieldRange) := by
      intro hle
      have h1 : Module.finrank (frobenius F p).fieldRange F = 1 := by
        rw [← Subfield.relfinrank_top_right, Subfield.relfinrank_eq_one_iff]
        exact hle
      exact hp.out.one_lt.ne (h1.symm.trans hdeg)
    obtain ⟨t, -, ht⟩ := SetLike.not_le_iff_exists.mp hnle

    have httr : Transcendental K t := transcendental_of_not_mem_fieldRange_frobenius p ht
    have htfd : FiniteDimensional K⟮t⟯ F :=
      finiteDimensional_adjoin_of_transcendental hx hfd httr
    haveI := htfd
    have hsep : Algebra.IsSeparable K⟮t⟯ F :=
      Algebra.IsSeparable.of_finrank_fieldRange_frobenius_eq p hdeg
        (⟨t, mem_adjoin_simple_self K t⟩ : K⟮t⟯) ht
    exact ⟨t, httr, htfd, hsep⟩

end AlgebraicCurve.SeparatingTranscendentalOfPerfectField

theorem solution
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) :
    ∃ t : F, Transcendental K t ∧
      FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F ∧
      Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F :=
  AlgebraicCurve.SeparatingTranscendentalOfPerfectField.exists_separating htr hfd
end S_AlgebraicCurve_exists_separating_transcendental_of_perfectField
end FermatProofs
end
section

theorem AlgebraicCurve.exists_separating_transcendental_of_perfectField
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) :
    ∃ t : F, Transcendental K t ∧
      FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F ∧
      Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_exists_separating_transcendental_of_perfectField.solution
end
