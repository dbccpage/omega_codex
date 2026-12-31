import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEulerProduct.Lemmas
set_option autoImplicit false
open NumberField Matrix Filter MeasureTheory ArtinSoluble ArtinSoluble.Z Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EulerProductReduction
open ArtinGalois.Z ArtinGalois.HeckeEigenStandardLevel

theorem local_series_finite_sum : LocalSeriesFiniteSum := by
  intro K _ _ N w J J₀ κ f e h hJJ₀ hJ₀ hfi hmul hone hf hh s
  have : (J.subgroupOf J₀).FiniteIndex := ⟨hfi⟩
  let _ : Fintype (J₀ ⧸ J.subgroupOf J₀) := Fintype.ofFinite _
  let g : J₀ ⧸ J.subgroupOf J₀ → GL (Fin N) (w.adicCompletion K) ⧸ J :=
    Quotient.map' (fun x : J₀ => (x : GL (Fin N) (w.adicCompletion K))) (fun x y hxy => by
      rw [QuotientGroup.leftRel_apply] at hxy ⊢
      simpa [Subgroup.mem_subgroupOf] using hxy)
  have hg : ∀ x : J₀, g (QuotientGroup.mk x) = QuotientGroup.mk (x : GL (Fin N) (w.adicCompletion K)) := fun _ => rfl
  have hinj : Function.Injective g := by
    intro q₁ q₂ hq
    induction q₁ using QuotientGroup.induction_on with | H x => ?_
    induction q₂ using QuotientGroup.induction_on with | H y => ?_
    rw [hg, hg, QuotientGroup.eq] at hq
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simpa using hq
  have hrange : ∀ q : GL (Fin N) (w.adicCompletion K) ⧸ J, q ∈ Set.range g ↔ q.out ∈ J₀ := by
    intro q
    constructor
    · rintro ⟨q', rfl⟩
      induction q' using QuotientGroup.induction_on with | H x => ?_
      rw [hg]
      obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J (x : GL (Fin N) (w.adicCompletion K))
      rw [hj]
      exact J₀.mul_mem x.2 (hJJ₀ j.2)
    · intro hq
      exact ⟨QuotientGroup.mk ⟨q.out, hq⟩, by rw [hg]; exact QuotientGroup.out_eq' q⟩
  have hone' : ∀ q : GL (Fin N) (w.adicCompletion K) ⧸ J, q.out ∈ J₀ → ser w J f e h s q = h 1 := by
    intro q hq
    have h1 := (hf q.out.val).1 q.out hq rfl
    have h2 := norm_det_of_mem_integralGL₃ (hJ₀ hq)
    have hne : (κ q.out : ℂ) ≠ 0 := Units.ne_zero _
    simp only [ser, trm, h1, h2, hh q.out hq, Real.one_rpow, Complex.ofReal_one, Complex.one_cpow, mul_one]
    field_simp
  have hzero : ∀ q : GL (Fin N) (w.adicCompletion K) ⧸ J, q ∉ Set.range g → ser w J f e h s q = 0 := by
    intro q hq
    rw [hrange] at hq
    have : f q.out.val = 0 := (hf q.out.val).2 fun g' hg' he => hq (by
      have : g' = q.out := Units.ext he
      rw [← this]; exact hg')
    simp [ser, trm, this]
  have hcomp : ser w J f e h s ∘ g = fun _ => h 1 := by
    funext q
    exact hone' _ ((hrange _).1 ⟨q, rfl⟩)
  refine ⟨?_, ?_⟩
  · refine (hinj.summable_iff (fun q hq => by simp [hzero q hq])).mp ?_
    exact Summable.of_finite
  · refine (hinj.hasSum_iff hzero).mp ?_
    rw [hcomp]
    convert hasSum_fintype (fun _ : J₀ ⧸ J.subgroupOf J₀ => h 1) using 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.relIndex, Subgroup.index,
      Nat.card_eq_fintype_card]

end ArtinGaloisProofs.EulerProductReduction
