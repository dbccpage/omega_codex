import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.EtaleLifting
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.BaseMap
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.LimitTransfer
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F9_germ
open ArtinGalois.Fam ArtinSoluble ArtinSoluble.Iwasawa
open DworkFamily.St (Fld Qb Zb Ql)

set_option maxHeartbeats 800000
variable {B : Base} {D : Datum B} {c : Coef B}

theorem char_pt (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hd : FinOrderCharsZariskiDense) {h : Iwasawa c.O (Dg D)} (hh : h ≠ 0) :
    ∃ (χ : Arith D) (e : Iwasawa c.O (Dg D) →+* Ql B.p), χ.μ = 1 ∧ e h ≠ 0 ∧
      EvSr χ (e.comp (push c.O (ContinuousMonoidHom.snd (WeightGroup D) (Dg D))).toRingHom) := by
  haveI := coefficientRing_padicComplete hO c
  obtain ⟨e, heO, heg, heh⟩ := (hd B c D.r).1 h hh
  have hfo : ∀ g, ∃ k : ℕ, 0 < k ∧ e (of c.O g) ^ k = 1 := fun g => isOfFinOrder_iff_pow_eq_one.1 (heg g)
  obtain ⟨N, hN⟩ := ker_open (isUnit_natCast_coef_of_not_dvd hO c) e hfo
  let δ : Dg D →* (Ql B.p)ˣ := (e.toMonoidHom.comp (of c.O)).toHomUnits
  have hδ : IsOfFinOrder δ := isOfFinOrder_iff_pow_eq_one.2 ⟨B.p ^ N, pow_pos B.fp.out.pos _, MonoidHom.ext fun g => Units.ext (by
    show (e (of c.O g)) ^ (B.p ^ N) = 1
    rw [← map_pow, ← map_pow, show g ^ B.p ^ N = Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ N • Multiplicative.toAdd g) by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ofAdd_nsmul]; rfl]
    exact hN _)⟩
  obtain ⟨χ, hμ, hχδ, -⟩ := (hS B D c).2.2.2.1 1 δ IsOfFinOrder.one hδ
  let S0 : Subgroup (Dg D) :=
    ((powMonoidHom (B.p ^ N) : Dg D →* Dg D)).range
  have hopen : IsOpen (S0 : Set (Dg D)) := by
    have : (S0 : Set (Dg D)) = Multiplicative.toAdd ⁻¹' ⋂ i, {v | ‖v i‖ ≤ (B.p : ℝ) ^ (-(N : ℤ))} := by
      ext g
      simp only [S0, MonoidHom.coe_range, Set.mem_range, powMonoidHom_apply, Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq]
      simp only [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨y, rfl⟩ i
        exact ⟨Multiplicative.toAdd y i, by simp [nsmul_eq_mul]⟩
      · intro hg
        choose u hu using hg
        refine ⟨Multiplicative.ofAdd u, Multiplicative.toAdd.injective (funext fun i => ?_)⟩
        simp [nsmul_eq_mul, hu i]
    rw [this]
    refine IsOpen.preimage continuous_toAdd (isOpen_iInter_of_finite fun i => ?_)
    show IsOpen ((fun v : Fin D.r → ℤ_[B.p] => v i) ⁻¹' {x : ℤ_[B.p] | ‖x‖ ≤ (B.p : ℝ) ^ (-(N : ℤ))})
    refine IsOpen.preimage (continuous_apply i) ?_
    have := IsUltrametricDist.isOpen_closedBall (0 : ℤ_[B.p]) (r := (B.p : ℝ) ^ (-(N : ℤ)))
      (zpow_ne_zero _ (Nat.cast_ne_zero.2 B.fp.out.ne_zero))
    simpa [Metric.closedBall, dist_zero_right] using this
  let U0 : OpenSubgroup (Dg D) := ⟨S0, hopen⟩
  have hker : augIdeal c.O (U0 : Set (Dg D)) ≤ RingHom.ker e := augIdeal_le.2 (by
    rintro _ ⟨v, rfl⟩
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    have := hN (Multiplicative.toAdd v)
    rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ofAdd_nsmul] at this)
  refine ⟨χ, e, hμ, heh, fun o => ?_, fun g => ?_, fun k => ?_⟩
  · show e (push c.O _ (algebraMap c.O _ o)) = _
    rw [AlgHom.commutes]
    exact heO o
  · show e (push c.O _ (of c.O g)) = _
    rw [push_of, hμ, hχδ]
    simp [δ]
  · obtain ⟨U, hU⟩ := push_zero (A := c.O) (ContinuousMonoidHom.snd (WeightGroup D) (Dg D)) U0
    refine ⟨U, fun x hx => ?_⟩
    have hmem : push c.O (ContinuousMonoidHom.snd (WeightGroup D) (Dg D)) x ∈ augIdeal c.O (U0 : Set (Dg D)) := by
      refine mem_augIdeal_iff.2 fun V hV => ?_
      rw [← transition_proj (U := U0) (V := V) hV, hU x hx, map_zero]
    have h0 : e (push c.O (ContinuousMonoidHom.snd (WeightGroup D) (Dg D)) x) = 0 := hker hmem
    show ‖e (push c.O (ContinuousMonoidHom.snd (WeightGroup D) (Dg D)) x)‖ ≤ _
    rw [h0, norm_zero]
    positivity

end ArtinGaloisProofs.F9_germ
