import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.SpecializationOfPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyLifting
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionResidueCardAbsNorm
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace SpecialisationMapLemmas

theorem card_Rw {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) [NeZero D.N] :
    Nat.card (CompletionResidueField w) = qw w := by
  have hv : Valued.v ((ϖ l : w.adicCompletionIntegers k) : w.adicCompletion k) = Multiplicative.ofAdd (-1 : ℤ) :=
    valuation_uniformiser₂
  have h := HeightOneSpectrum.natCard_adicCompletionIntegers_quot_span_eq_absNorm k w (ϖ l) hv
  rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (ϖ_irr (l := l))] at h
  rw [qw]
  exact h.trans (by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply])

theorem s_unit {c : Ctx} (B : c.B) : IsUnit (B.s₀ c.D.dis) := by
  by_contra hn
  exact c.l.dis_notMem (mem_of_s_mem c.l B.s₀ (lies_over_base_structure_map c B) hn)

def sκ (c : Ctx) : 𝓞 c.k →+* c.κ := (residue c.𝒪).comp c.s

theorem kottwitzCondition_specialFibre₂ (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) {c : Ctx} {B : c.B} {p : c.P} (M : c.M B p) :
    KottwitzCondition₂ c.D (sκ c) M.v.X M.v.i := by
  have h := ((moduliObjectBaseChange_of_homBaseChange bc bh c.k c.D _ _ ((residue c.𝒪).comp B.inc)).2.2 M.u.X M.v.X M.gv M.u.i M.v.i M.bcv.1
    M.bcv.2.1).1 B.s₀ (s_unit B) M.kott
  have e : ((residue c.𝒪).comp B.inc).comp B.s₀ = sκ c := by
    rw [RingHom.comp_assoc, B.s_eq]; rfl
  rwa [e] at h

theorem lies_over_residue_structure_map (c : Ctx) : c.l.LiesOverPlace₃ (sκ c) := by
  intro x hx
  have h1 := c.ov x hx
  have h2 : sκ c x = 0 := (residue_eq_zero_iff _).2 h1
  rw [h2]
  exact Ideal.zero_mem _

end SpecialisationMapLemmas

theorem wSpec_of_ordCalc_of_zDim (oc : OrdCalc) (zd : TorsionToLieMapDimensionBound) : SpecialisationMapProperties := by
  intro c B p M
  have bc := bcEx_holds
  have bh := bcHom_holds
  haveI : IsAlgClosed c.κ := ValuationSubring.isAlgClosed_residueField c.𝒪
  haveI hfin : Finite (𝓞 c.k ⧸ c.w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ c.w.ne_bot
  haveI : Finite (SpecialisationMapLemmas.CompletionResidueField c.w) :=
    HeightOneSpectrum.finite_residueField_adicCompletionIntegers (R := 𝓞 c.k) c.k c.w
  let S : SpecialisationMapLemmas.SpecialisationProperties c.l (M.v.X.P c.κ) :=
    { act := fun b => Hom.app (End.h (M.v.i b)) _
      sp := M.sp
      lin := SpecialisationMapLemmas.specialization_smul M
      mem := SpecialisationMapLemmas.specialization_eq_zero_of_mem_lattice M
      tor := fun x h1 h2 => SpecialisationMapLemmas.exists_sp_eq_of_tor_one M oc x ⟨by simpa using h1, by simpa using h2⟩
      tors := SpecialisationMapLemmas.exists_specialization_eq_of_torsion₂ M
      inj := fun c₀ y hc hy h0 => SpecialisationMapLemmas.mem_lattice_of_specialization_eq_zero M c₀ hc y hy h0 }
  obtain ⟨W, hW1, hW2, hcard⟩ := SpecialisationMapLemmas.div_main S
  have hWeq : M.W c.l = W := by
    ext y
    rw [hW1]
    rfl
  have hle : Module.finrank (Kw c.w) W ≤ c.D.N := by
    have := Submodule.finrank_le W
    rwa [Module.finrank_fin_fun] at this
  have hcnt := SpecialisationMapLemmas.count S (h := Module.finrank (Kw c.w) W) hcard hle
  rw [SpecialisationMapLemmas.card_Rw c.l] at hcnt
  have hT : Nat.card {x : M.v.X.P c.κ // Loc.Tor c.l M.v.i 1 x} =
      Nat.card {x : M.v.X.P c.κ // S.act (c.l.b₀ : c.D.O) x = 0 ∧ c.l.p • x = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [Loc.Tor, S])
  rw [← hT] at hcnt
  refine ⟨SpecialisationMapLemmas.specialization_smul M, SpecialisationMapLemmas.specialization_eq_zero_of_mem_lattice M, ?_, ?_, ?_, ?_⟩
  · intro x hx hv
    exact SpecialisationMapLemmas.exists_visible_specialisation_eq S locAlg_holds x hx hv
  · intro y Y hy
    rw [hWeq]
    exact SpecialisationMapLemmas.et_iff S hW1 hW2 y Y hy
  · rw [hWeq]
    intro hbot
    obtain ⟨d, Dv, hD, -, -⟩ := SpecialisationMapLemmas.kottwitzCondition_specialFibre₂ bc bh M
    have h2 := (zd c.k c.D c.w c.l c.κ (SpecialisationMapLemmas.sκ c) M.v.X M.v.i d Dv (SpecialisationMapLemmas.lies_over_residue_structure_map c) (SpecialisationMapLemmas.kottwitzCondition_specialFibre₂ bc bh M) hD).2.1
    rw [hcnt, hbot, finrank_bot, Nat.sub_zero, pow_two] at h2
    exact lt_irrefl _ h2
  · rw [hWeq]
    exact hcnt

end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace SpecialisationMapLemmas

theorem nat_ne {k : Type} [Field k] [NumberField k] (w : FinitePlace₂ k) {m : ℕ} (hm : 0 < m) : (m : Kw w) ≠ 0 := by
  have h : algebraMap k (Kw w) (m : k) ≠ 0 :=
    (map_ne_zero _).2 (Nat.cast_ne_zero.2 hm.ne')
  simpa using h

theorem ker_count (c : Ctx) (p q : c.P) (φ : Hom p.X q.X) (δ : c.D.G) (m : ℕ) (hm : 0 < m)
    (hd : ∀ y ∈ c.D.Λ, m • δ⁻¹ • y ∈ c.D.Λ)
    (hφ : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = q.μ.η (m • y)) :
    ∃ e : ℕ, ∀ j ≥ e, ∀ d : ℤ, Valued.v ((m : Kw c.w) • c.l.cw δ⁻¹).det = WithZero.exp (-d) →
      Nat.card {x : p.X.P c.Ω // KernelPrimaryTorsion c.l p.i φ j c.Ω x} = qw c.w ^ (d.toNat * c.D.N) := by
  haveI hfin : Finite (𝓞 c.k ⧸ c.w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ c.w.ne_bot
  haveI : Finite (CompletionResidueField c.w) :=
    HeightOneSpectrum.finite_residueField_adicCompletionIntegers (R := 𝓞 c.k) c.k c.w
  let l := c.l
  let A : Matrix (Fin c.D.N) (Fin c.D.N) (Kw c.w) := (m : Kw c.w) • c.l.cw δ⁻¹
  let B₀ : Matrix (Fin c.D.N) (Fin c.D.N) (Kw c.w) := (m : Kw c.w)⁻¹ • c.l.cw δ
  have hmE := nat_ne c.w hm
  have hc1 : c.l.cw δ⁻¹ * c.l.cw δ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hc2 : c.l.cw δ * c.l.cw δ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hAB : A * B₀ = 1 := by
    simp only [A, B₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hmE, inv_mul_cancel₀ hmE, hc1, one_smul]
  have hBA : B₀ * A = 1 := by
    simp only [A, B₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hmE, inv_mul_cancel₀ hmE, hc2, one_smul]
  have hmul : ∀ Y, m • δ⁻¹ • l.ι Y = l.ι (A * Y) := fun Y => by
    rw [l.smul_embedding_eq_localMatrix_mul, ← map_nsmul, Matrix.smul_mul, Nat.cast_smul_eq_nsmul]
  have hint1 : IsIntegralMatrix₅ (1 : Matrix (Fin c.D.N) (Fin c.D.N) (Kw c.w)) := by
    have := isIntegralMatrix_smul_one (D := c.D) (w := c.w) (c := 1) (by simp)
    simpa using this
  have hA : IsIntegralMatrix₅ A := by
    have h1 := hd _ ((l.ι_mem 1).2 hint1)
    rw [hmul, mul_one] at h1
    exact (l.ι_mem _).1 h1
  obtain ⟨e, he⟩ := bound B₀
  refine ⟨e, fun j hj d hv => ?_⟩
  have hdet1 : Valued.v A.det ≤ 1 := det_int A hA
  have hd0 : 0 ≤ d := by
    have h1 : WithZero.exp (-d) ≤ WithZero.exp (0 : ℤ) := by
      rw [WithZero.exp_zero]
      exact hv ▸ hdet1
    have h2 := WithZero.exp_le_exp.1 h1
    omega
  have hn : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg hd0
  have hcnt := count_lat l p.μ.η p.μ.ker A B₀ hA hAB hBA d.toNat (by rw [hn]; exact hv)
    (fun x => KernelPrimaryTorsion c.l p.i φ j c.Ω x) ?_ ?_
  · rw [card_Rw l] at hcnt
    exact hcnt
  · intro Y hY
    have hYb : ∀ a b, Valued.v (Y a b) ≤ WithZero.exp (j : ℤ) := fun a b => by
      have h1 : Y = B₀ * (A * Y) := by rw [← mul_assoc, hBA, one_mul]
      rw [h1, Matrix.mul_apply]
      refine Valuation.map_sum_le _ fun i _ => ?_
      rw [map_mul]
      calc _ ≤ WithZero.exp (e : ℤ) * 1 := mul_le_mul' (he _ _) (hY _ _)
        _ ≤ _ := by rw [mul_one]; exact WithZero.exp_le_exp.2 (by exact_mod_cast hj)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hφ (δ⁻¹ • l.ι Y)
      rw [smul_inv_smul, hmul] at h1
      rw [h1]
      exact (q.μ.ker _).2 ((l.ι_mem _).2 hY)
    · rw [← p.μ.lin]
      exact (p.μ.ker _).2 (kill l Y j hYb _ ⟨1, 0, by simp [l]⟩)
    · rw [← map_nsmul]
      refine (p.μ.ker _).2 ?_
      have h2 := kill l Y j hYb ((l.p : c.D.O) ^ j) ⟨0, 1, by simp⟩
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h2
      exact h2
  · rintro x ⟨hx1, hx2, hx3⟩
    obtain ⟨y, rfl⟩ := p.μ.surj x (l.p ^ j) (pow_pos l.prime.pos j) hx3
    have hy1 : (l.b₀ : c.D.O) ^ j • y ∈ c.D.Λ := (p.μ.ker _).1 (by rw [p.μ.lin]; exact hx2)
    have hy2 : l.p ^ j • y ∈ c.D.Λ := (p.μ.ker _).1 (by rw [map_nsmul]; exact hx3)
    obtain ⟨Y, hY⟩ := l.ι_range y ⟨j, hy1, hy2⟩
    have hηY : p.μ.η (l.ι Y) = p.μ.η y := by
      have := (p.μ.ker _).2 hY
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
    refine ⟨Y, ?_, hηY⟩
    have h1 := hφ (δ⁻¹ • l.ι Y)
    rw [smul_inv_smul, hmul, hηY, hx1] at h1
    exact (l.ι_mem _).1 ((q.μ.ker _).1 h1.symm)

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
