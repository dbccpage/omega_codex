import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.SectionLift
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
set_option autoImplicit false
open Filter IsLocalRing ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_S
variable {B : Base} {D : Datum B} {c : Coef B}

theorem mem_Oof {x : Ql B.p} : x ∈ Oof B c.Ep ↔ x ∈ c.Ep ∧ ‖x‖ ≤ 1 := by
  refine and_congr Iff.rfl ?_
  exact (Valuation.mem_valuationSubring_iff _ _).trans NNReal.coe_le_coe.symm

theorem norm_p : ‖(B.p : Ql B.p)‖ = (B.p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap', Padic.norm_p]

theorem dvd_O {a b : c.O} (ha : a ≠ 0) (h : ‖(b : Ql B.p)‖ ≤ ‖(a : Ql B.p)‖) : a ∣ b := by
  have ha' : (a : Ql B.p) ≠ 0 := fun e => ha (Subtype.ext e)
  refine ⟨⟨(a : Ql B.p)⁻¹ * b, mem_Oof.2 ⟨mul_mem (inv_mem (mem_Oof.1 a.2).1) (mem_Oof.1 b.2).1, ?_⟩⟩, Subtype.ext ?_⟩
  · rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ha'), mul_one]; exact h
  · show (b : Ql B.p) = (a : Ql B.p) * ((a : Ql B.p)⁻¹ * b)
    rw [mul_inv_cancel_left₀ ha']

theorem coe_p {c : Coef B} : ((B.p : c.O) : Ql B.p) = (B.p : Ql B.p) := map_natCast (Subring.subtype (Oof B c.Ep)) _

theorem p_ne_zero {c : Coef B} : (B.p : c.O) ≠ 0 := fun e => by
  have := congrArg (fun o : c.O => ‖(o : Ql B.p)‖) e
  simp [coe_p, norm_p, B.fp.out.ne_zero] at this

structure CoefficientRingFacts (c : Coef B) : Prop where
  fin : IsPCompleteWithFiniteQuotients B.p c.O
  loc : ∃ J : Ideal c.O, IsAdicComplete J c.O ∧ (B.p : c.O) ∈ J ∧ (∀ o : c.O, ‖(o : Ql B.p)‖ < 1 → o ∈ J) ∧
    ∃ e, J ^ e ≤ Ideal.span {(B.p : c.O)}

theorem ok_of_coefficientRingProperties (h : CoefficientRingProperties) (c : Coef B) : CoefficientRingFacts c := by
  obtain ⟨⟨hd, hv, hc, hf, hu, -⟩, -⟩ := h B c
  have hsm : ∀ o : c.O, ‖(o : Ql B.p)‖ < 1 → o ∈ maximalIdeal c.O := fun o ho hu' => ne_of_lt ho ((hu o).1 hu')
  have hpm : (B.p : c.O) ∈ maximalIdeal c.O := hsm _ (by
    rw [coe_p, norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible c.O
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (s := Ideal.span {(B.p : c.O)})
    (mt Ideal.span_singleton_eq_bot.1 p_ne_zero) hϖ
  have hme : maximalIdeal c.O ^ e = Ideal.span {(B.p : c.O)} := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, he]
  refine ⟨⟨ArtinSoluble.PComplete.of_mem _ hpm, fun k => ?_⟩, maximalIdeal c.O, hc, hpm, hsm, e, hme.le⟩
  have : Finite (c.O ⧸ maximalIdeal c.O) := hf
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal c.O)) (e * k)
  rwa [pow_mul, hme, Ideal.span_singleton_pow] at this

variable (D) in
def diamondReduction (n : ℕ) : Dg D →* DiamondGroupModPow D n where
  toFun g := Multiplicative.ofAdd fun i => PadicInt.toZModPow n (Multiplicative.toAdd g i)
  map_one' := Multiplicative.toAdd.injective (funext fun _ => map_zero (PadicInt.toZModPow n))
  map_mul' g g' := Multiplicative.toAdd.injective (funext fun i =>
    map_add (PadicInt.toZModPow n) (Multiplicative.toAdd g i) (Multiplicative.toAdd g' i))

theorem diamondReduction_diamondLift {n : ℕ} (d : DiamondGroupModPow D n) : diamondReduction D n (diamondRepresentativeLift d) = d :=
  Multiplicative.toAdd.injective (funext fun i => by
    show PadicInt.toZModPow n ((Multiplicative.toAdd d i).val : ℤ_[B.p]) = _
    have : NeZero (B.p ^ n) := ⟨pow_ne_zero _ B.fp.out.ne_zero⟩
    rw [map_natCast, ZMod.natCast_zmod_val])

theorem exists_pow_of_red {n : ℕ} {g : Dg D} (h : diamondReduction D n g = 1) : ∃ g', g = g' ^ B.p ^ n := by
  have h' : ∀ i, ∃ z, Multiplicative.toAdd g i = (B.p : ℤ_[B.p]) ^ n * z := fun i => by
    have : Multiplicative.toAdd g i ∈ RingHom.ker (PadicInt.toZModPow n) := congrFun (congrArg Multiplicative.toAdd h) i
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
    exact this
  choose z hz using h'
  refine ⟨Multiplicative.ofAdd z, Multiplicative.toAdd.injective ?_⟩
  ext i
  rw [toAdd_pow, Pi.smul_apply, hz]
  simp

theorem isOpen_ker_red (n : ℕ) : IsOpen ((diamondReduction D n).ker : Set (Dg D)) := by
  have : ((diamondReduction D n).ker : Set (Dg D)) =
      Multiplicative.toAdd ⁻¹' ⋂ i : Fin D.r, (fun x : Fin D.r → ℤ_[B.p] => x i) ⁻¹' Metric.closedBall 0 ((B.p : ℝ) ^ (-(n : ℤ))) := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_iInter, mem_closedBall_zero_iff,
      PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
    exact ⟨fun h i => congrFun (congrArg Multiplicative.toAdd h) i, fun h => Multiplicative.toAdd.injective (funext h)⟩
  rw [this]
  refine (isOpen_iInter_of_finite fun i => ?_).preimage continuous_toAdd
  exact (IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by exact_mod_cast B.fp.out.pos) _).ne').preimage (continuous_apply i)

theorem levelLift_eq_iwasawaSectionLift {n : ℕ} (s : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) :
    liftLevelToIwasawa D c (s : LevelWeightDiamondAlgebra D c n) = iwasawaSectionLift c.O (WeightGroup D) (diamondRepresentativeLift (D := D)) s :=
  (iwasawaSectionLift_eq_sum (diamondRepresentativeLift (D := D) (n := n)) s).symm

theorem eventually_ker_diamondReduction_mem (U : OpenSubgroup (WeightGroup D × Dg D)) [ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D)] :
    ∀ᶠ n in NatHyperfilter₂, ∀ g : Dg D, diamondReduction D n g = 1 → ((1, g) : WeightGroup D × Dg D) ∈ U := by
  obtain ⟨n₀, hn₀⟩ := ArtinSoluble.IsFiniteZpModule.exists_pow_mem (p := B.p) U
  have : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), n₀ ≤ n := Filter.Eventually.filter_mono hyperfilter_le_cofinite
    (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop n₀)
  refine this.mono fun n hn g hg => ?_
  obtain ⟨g', rfl⟩ := exists_pow_of_red hg
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have := hn₀ ((1, g') ^ B.p ^ k)
  rwa [← pow_mul, ← pow_add, add_comm k, Prod.pow_mk, one_pow] at this

variable [ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D)]

variable (c) in
def weightRingReduction [ArtinSoluble.PComplete B.p c.O] (n : ℕ) : WeightDiamondIwasawaAlgebra D c →+* MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) :=
  iwasawaProductReduction c.O (WeightGroup D) (diamondReduction D n) (isOpen_ker_red n)

variable (c) in
def atS (n : ℕ) : bS D c →+* MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) where
  toFun s := (show ∀ n, LevelWeightDiamondAlgebra D c n from s) n
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem exists_lim (hO : IsPCompleteWithFiniteQuotients B.p c.O) :
    ∃ l : bS D c →+* WeightDiamondIwasawaAlgebra D c, Function.Surjective l ∧ ∀ s x, IsLimS D c s x ↔ l s = x := by
  have := hO.1
  let F : bS D c → ℕ → WeightDiamondIwasawaAlgebra D c := fun s n => liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)
  have hF : ∀ s n, F s n = iwasawaSectionLift c.O (WeightGroup D) diamondRepresentativeLift (atS c n s) := fun s n => levelLift_eq_iwasawaSectionLift (atS c n s)
  obtain ⟨l, hl⟩ := exists_limHom hO F fun U => (eventually_ker_diamondReduction_mem U).mono fun n hn =>
    ⟨(levelSectionLift (diamondReduction D n) diamondRepresentativeLift diamondReduction_diamondLift U hn).comp (atS c n), fun s =>
      (congrArg (ArtinSoluble.Iwasawa.proj U) (hF s n)).trans (proj_iwasawaSectionLift (diamondReduction D n) diamondRepresentativeLift diamondReduction_diamondLift hn (atS c n s))⟩
  refine ⟨l, fun x => ⟨fun n => weightRingReduction c n x, (hl _ _).1 (iwLim_of_eventually fun U => (eventually_ker_diamondReduction_mem U).mono fun n hn => ?_)⟩, hl⟩
  exact (congrArg (ArtinSoluble.Iwasawa.proj U) (levelLift_eq_iwasawaSectionLift (weightRingReduction c n x))).trans (proj_sectionLift_productReduction (diamondReduction D n) diamondRepresentativeLift diamondReduction_diamondLift (isOpen_ker_red n) hn x)

end ArtinGaloisProofs.F8R_S
