import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Main
import Gln.ArtinConjecture.AllFields.EveryField.RamifiedScalars
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent.DescentTheorem₂
open ArtinSoluble ArtinSoluble.CA IsLocalRing
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (𝔫 : Sh.Num F) {Q : F.Lev} {A O : Type} [CommRing A] [Algebra ℤ_[p] A] {P : Rep p n A}

theorem map_padic [CommRing O] [IsCNL O] [PComplete p O] [Algebra ℤ_[p] O] (g : A →+* O) (x) : g (algebraMap ℤ_[p] A x) = algebraMap ℤ_[p] O x := by
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal O) Ideal.IsPrime.ne_top', Ideal.mem_iInf]
  intro k
  obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k x)
  rw [sub_eq_iff_eq_add.1 e]
  simpa [mul_sub] using Ideal.mul_mem_right (g (algebraMap _ A y) - algebraMap _ O y) _ (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p O) k)

theorem mapH_toH (T : F.Lev) (a) : T.mapH (Gal.wildLev F) le_rfl (𝔫.toH T a) = 𝔫.lim _ fun _ => a := by
  refine (𝔫.map_lim_eq_lim_part T _ fun _ => Cx.part (Cx.wild p 𝔫.K) a).trans (div_eq_one.1 ((MonoidHom.map_div ..).symm.trans (𝔫.lim_one _ _ fun v h => .of_forall fun m => ?_)))
  have w : (𝔫.gen v m).w ∈ Cx.wild p 𝔫.K := (𝔫.stagePlace_wild v m).1.2 ((Gal.wildLev F).mem_primes.1 h)
  rw [Pi.div_apply, MonoidHom.map_div, Cx.part_part, Set.singleton_inter_of_mem ((𝔫.isLev T m).2 w), Cx.part_part, Set.singleton_inter_of_mem w, div_self']

variable [IsCNL A] [PComplete p A]

theorem isRep (h : IsTuple Q P) : (P.rep F).IsRep A Q.set := by
  refine ⟨PComplete.mem_maximalIdeal p A, fun i k => ?_, fun g ⟨w, a, b⟩ => ?_⟩
  · simp only [h.rep_apply]; exact (IsCont.const _).mul (h.cont i k)
  · rw [h.rep_apply, h.unr w a g ⟨b, g.2⟩, Gal.toMat_one]

variable [IsDomain A] [IsDiscreteValuationRing A] [CharZero A] [Module.Finite ℤ_[p] A] (j : A →ₐ[ℤ_[p]] PadicAlgCl p) (le : ∀ x, ‖j x‖ ≤ 1)
include le

theorem exists_scal (W : Type) [CommRing W] [IsCoef p W] [Algebra ℤ_[p] W] : ∃ (R : Type) (_ : CommRing R) (_ : IsScal p R) (_ : Algebra W R) (f : A →+* R), IsLocalHom f := by
  obtain ⟨L, _, m⟩ : ∃ L : ArtinSoluble.L.PField p, FiniteDimensional ℚ_[p] L ∧ ∀ x, j x ∈ L := by
    obtain ⟨k, s, e⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := A)
    refine ⟨.adjoin ℚ_[p] (.range (j ∘ s)), IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun x => ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (e.ge (Submodule.mem_top (x := x)))
    simp only [map_sum, Algebra.smul_def, map_mul, j.commutes]
    exact sum_mem fun i _ => mul_mem (IntermediateField.algebraMap_mem _ (c i).1) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  obtain ⟨s⟩ := Scalars.nonempty W L
  have f := s.j.comp (j.toRingHom.codRestrict (An.NormalClosureIntegers L) fun x => An.WeightCharacter.mem_OK_iff.2 ⟨IntermediateField.le_normalClosure L (m x), le x⟩)
  obtain ⟨k, e⟩ := exists_maximalIdeal_pow_eq_of_principal A (IsPrincipalIdealRing.principal _) (.span {(p : A)}) (mt Ideal.span_singleton_eq_bot.1 (NeZero.ne _))
  refine ⟨s.W, _, s.scal, s.alg₀, f, ⟨fun a u => notMem_maximalIdeal.1 fun m => IsScal.p_mem (O := s.W) (isUnit_of_dvd_unit ?_ (u.pow k))⟩⟩
  simpa using map_dvd f (Ideal.mem_span_singleton.1 (e.ge (Ideal.pow_mem_pow m k)))

theorem exists_isDeep_rich (inp : Inputs) (hn : 0 < n) (h : IsTuple (Gal.wildLev F) P) (r : Reached P (maximalIdeal A) F) {δ} (nb : Numbers δ P) :
    ∃ T : F.Lev, T.IsDeep ∧ 𝔫.MultiplicityLowerBound (TupleFiniteness.eigOf T P δ) ⊥ := by
  obtain ⟨R, _, _, _, f, _⟩ :=
    have : IsCoef p (Witt p) := by apply ArtinAllFields.Zeta.ZetaKatzMeasure.witt_coef
    have := (padicIntHom p (Witt p)).toAlgebra
    exists_scal j le (Witt p)
  have : PComplete p R := .of_mem (maximalIdeal R) IsScal.p_mem
  exact TupleFiniteness.exists_isDeep_rich_eigOf inp hn h Ideal.IsPrime.ne_top' r nb f

end ArtinAllFields.EF.MC.TupleDescent.DescentTheorem₂
