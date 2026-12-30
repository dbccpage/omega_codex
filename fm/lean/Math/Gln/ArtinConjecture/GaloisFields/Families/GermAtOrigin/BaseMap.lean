import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.EtaleLifting
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F9_germ
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000
variable {B : Base} {D : Datum B} {c : Coef B}

theorem coefficientRing_padicComplete (hO : CoefficientRingProperties) (c : Coef B) : ArtinSoluble.PComplete B.p c.O := by
  obtain ⟨⟨_, _, hc, -, hu, -⟩, -⟩ := hO B c
  refine ArtinSoluble.PComplete.of_mem (IsLocalRing.maximalIdeal c.O) ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu]
  have h : ‖((B.p : c.O) : Ql B.p)‖ = (B.p : ℝ)⁻¹ := by
    rw [Subring.coe_natCast, ← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap', Padic.norm_p]
  rw [h, inv_eq_one]
  exact_mod_cast B.fp.out.ne_one

theorem isUnit_natCast_coef_of_not_dvd (hO : CoefficientRingProperties) (c : Coef B) (n : ℕ) (hn : ¬ B.p ∣ n) : IsUnit (n : c.O) := by
  obtain ⟨⟨_, _, -, -, hu, -⟩, -⟩ := hO B c
  rw [hu, Subring.coe_natCast, ← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact B.fp.out.coprime_iff_not_dvd.2 hn

theorem zW (hS : WeightRingProperties) (D : Datum B) (c : Coef B) : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) := by
  obtain ⟨m, ⟨e⟩⟩ := (hS B D c).1
  exact ArtinSoluble.IsFiniteZpModule.of_equiv e

def oEp (c : Coef B) : c.O →+* c.Ep where
  toFun o := ⟨o.1, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem oEp_inj (c : Coef B) : Function.Injective (oEp c) := fun a b h => by
  exact Subtype.ext (congrArg (fun z : c.Ep => (z : Ql B.p)) h)

abbrev iE (c : Coef B) : c.Ep →+* Ql B.p := (c.Ep.val : c.Ep →+* Ql B.p)

open ArtinSoluble ArtinSoluble.Iwasawa

section sig
variable [PComplete B.p c.O]

variable (D c) in
def iwasawaToGerm : Iwasawa c.O (Dg D) →+* Germ D c :=
  (MvPowerSeries.map (oEp c)).comp (coords c.O (ContinuousMulEquiv.refl (Dg D))).toAlgHom.toRingHom

variable (D c) in
def sig : WeightDiamondIwasawaAlgebra D c →+* Germ D c :=
  (iwasawaToGerm D c).comp (push c.O (ContinuousMonoidHom.snd (WeightGroup D) (Dg D))).toRingHom

theorem iwasawaToGerm_injective : Function.Injective (iwasawaToGerm D c) := fun a b h =>
  (coords c.O (ContinuousMulEquiv.refl (Dg D))).injective
    (MvPowerSeries.ext fun n => oEp_inj c (by simpa [MvPowerSeries.coeff_map, iwasawaToGerm] using congrArg (MvPowerSeries.coeff n) h))

theorem sig_alg (o : c.O) : sig D c (algebraMap c.O _ o) = MvPowerSeries.C ⟨o.1, o.2.1⟩ := by
  simp [sig, iwasawaToGerm, MvPowerSeries.algebraMap_apply, oEp]

theorem sig_w (w : WeightGroup D) : sig D c (of c.O (w, 1)) = 1 := by
  simp only [sig, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_of]
  rw [show (ContinuousMonoidHom.snd (WeightGroup D) (Dg D)) (w, 1) = 1 from rfl, map_one, map_one]

theorem sig_d (i : Fin D.r) :
    sig D c (of c.O (1, Multiplicative.ofAdd (Pi.single i 1))) = 1 + MvPowerSeries.X i := by
  have h := coords_of_basis (A := c.O) (ContinuousMulEquiv.refl (Dg D)) i
  simp only [sig, iwasawaToGerm, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_of]
  rw [show (ContinuousMonoidHom.snd (WeightGroup D) (Dg D)) (1, Multiplicative.ofAdd (Pi.single i 1)) =
    (ContinuousMulEquiv.refl (Dg D)).symm (Multiplicative.ofAdd (Pi.single i 1)) from rfl]
  simp [h]

theorem sig_cc (y : WeightDiamondIwasawaAlgebra D c) :
    ((MvPowerSeries.constantCoeff (sig D c y) : c.Ep) : Ql B.p) = ((aug c.O _ y : c.O) : Ql B.p) := by
  simp [sig, iwasawaToGerm, MvPowerSeries.constantCoeff_map, constantCoeff_coords, oEp]

variable [IsFiniteZpModule B.p (WeightGroup D)]

theorem sig_unique (F : WeightDiamondIwasawaAlgebra D c →+* Germ D c) (h1 : ∀ o : c.O, F (algebraMap c.O _ o) = MvPowerSeries.C ⟨o.1, o.2.1⟩)
    (h2 : ∀ w : WeightGroup D, F (of c.O (w, 1)) = 1)
    (h3 : ∀ i, F (of c.O (1, Multiplicative.ofAdd (Pi.single i 1))) = 1 + MvPowerSeries.X i) : F = sig D c := by
  let sn := ContinuousMonoidHom.snd (WeightGroup D) (Dg D)
  let ir := ContinuousMonoidHom.inr (WeightGroup D) (Dg D)
  have hk : RingHom.ker (push c.O sn) ≤ RingHom.ker F := by
    rw [ker_push sn]
    refine augIdeal_le.2 ?_
    rintro ⟨w, d⟩ (hd : d = 1)
    subst hd
    rw [RingHom.mem_ker, map_sub, h2, map_one, sub_self]
  have hD : F.comp (push c.O ir).toRingHom = iwasawaToGerm D c := by
    refine ringHom_ext_basis (ContinuousMulEquiv.refl (Dg D)) (PowerSeriesVariableIdeal D.r c.Ep) (fun i => ?_) (fun o => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_of]
      rw [show ir ((ContinuousMulEquiv.refl (Dg D)).symm (Multiplicative.ofAdd (Pi.single i 1))) =
        (1, Multiplicative.ofAdd (Pi.single i 1)) from rfl, h3, add_sub_cancel_left]
      exact Ideal.subset_span ⟨i, rfl⟩
    · simp [iwasawaToGerm, h1, MvPowerSeries.algebraMap_apply, oEp]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_of]
      rw [show ir ((ContinuousMulEquiv.refl (Dg D)).symm (Multiplicative.ofAdd (Pi.single i 1))) =
        (1, Multiplicative.ofAdd (Pi.single i 1)) from rfl, h3]
      simp [iwasawaToGerm, coords_of_basis]
  ext1 y
  have hy : y - push c.O ir (push c.O sn y) ∈ RingHom.ker F := by
    refine hk ?_
    rw [RingHom.mem_ker, map_sub, push_push, sub_eq_zero]
    rw [show sn.comp ir = ContinuousMonoidHom.id (Dg D) from ContinuousMonoidHom.ext fun _ => rfl, push_id]
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hy
  rw [hy]
  exact DFunLike.congr_fun hD _

theorem toGerm_sig {T : Type} [CommRing T] [Algebra (WeightDiamondIwasawaAlgebra D c) T] {x : T →+* Ql B.p} {g : T →+* Germ D c}
    (h : ToGerm x g) : g.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) T) = sig D c :=
  sig_unique _ h.1 h.2.1 h.2.2.1

end sig

theorem toGerm_of {T : Type} [PComplete B.p c.O] [CommRing T] [Algebra (WeightDiamondIwasawaAlgebra D c) T] {x : T →+* Ql B.p}
    {g : T →+* Germ D c} (h : g.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) T) = sig D c)
    (hx : ∀ t, ((MvPowerSeries.constantCoeff (g t) : c.Ep) : Ql B.p) = x t) : ToGerm x g :=
  ⟨fun o => (DFunLike.congr_fun h _).trans (sig_alg o), fun w => (DFunLike.congr_fun h _).trans (sig_w w),
    fun i => (DFunLike.congr_fun h _).trans (sig_d i), hx⟩

theorem aug_evSr (χ : Arith D) (h : χ.IsOrigin) :
    EvSr χ ((Oof B c.Ep).subtype.comp (aug c.O (WeightGroup D × Dg D)).toRingHom) := by
  refine ⟨fun o => by simp, fun g => by simp [h.1, h.2], fun k => ⟨⊤, fun x hx => ?_⟩⟩
  simp [aug_eq ⊤, hx]

theorem norm_eval_le_one_of_finOrder {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} {χ : Arith D} (hμ : IsOfFinOrder χ.μ) (hf : EvSr χ f) (z : WeightDiamondIwasawaAlgebra D c) :
    ‖f z‖ ≤ 1 := by
  obtain ⟨U, hU⟩ := hf.2.2 0
  have key : ∀ y : Level c.O U, ∃ z : WeightDiamondIwasawaAlgebra D c, proj U z = y ∧ ‖f z‖ ≤ 1 := by
    intro y
    induction y using Level.induction with
    | single g o =>
      refine ⟨algebraMap c.O _ o * of c.O g, ?_, ?_⟩
      · simp [proj_algebraMap, proj_of, MonoidAlgebra.single_mul_single]
      · rw [map_mul, hf.1, show f (of c.O g) = _ from hf.2.1 g, norm_mul, norm_mul]
        obtain ⟨a, ha, ha1⟩ := hμ.exists_pow_eq_one
        obtain ⟨b, hb, hb1⟩ := χ.fδ.exists_pow_eq_one
        have n1 : ‖(χ.μ g.1 : Ql B.p)‖ = 1 := by
          refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) ha.ne').1 ?_
          rw [← norm_pow, ← norm_one (α := Ql B.p)]
          exact congrArg norm (by simpa using congrArg (fun u : WeightGroup D →* (Ql B.p)ˣ => (u g.1 : Ql B.p)) ha1)
        have n2 : ‖(χ.δ g.2 : Ql B.p)‖ = 1 := by
          refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hb.ne').1 ?_
          rw [← norm_pow, ← norm_one (α := Ql B.p)]
          exact congrArg norm (by simpa using congrArg (fun u : Dg D →* (Ql B.p)ˣ => (u g.2 : Ql B.p)) hb1)
        rw [n1, n2, mul_one, mul_one]
        exact Valuation.mem_valuationSubring_iff _ _ |>.1 o.2.2
    | add x y hx hy =>
      obtain ⟨a, rfl, ha⟩ := hx
      obtain ⟨b, rfl, hb⟩ := hy
      exact ⟨a + b, map_add _ _ _, by
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)⟩
  obtain ⟨a, ha, ha1⟩ := key (proj U z)
  have h2 := hU (z - a) (by simp [ha])
  rw [pow_zero] at h2
  rw [← sub_add_cancel z a, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 ha1)

theorem tendsto_eval_of_isIwasawaUltralimit {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} {χ : Arith D} (hμ : IsOfFinOrder χ.μ) (hf : EvSr χ f)
    {x : ℕ → WeightDiamondIwasawaAlgebra D c} {y : WeightDiamondIwasawaAlgebra D c} (h : IsIwasawaUltralimit B.p x y) : Tendsto (fun n => f (x n)) ArtinGalois.Fam.NatHyperfilter₂ (𝓝 (f y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : (B.p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp
  obtain ⟨U, hU⟩ := hf.2.2 k
  filter_upwards [h U k] with n hn
  rw [Ideal.mem_span_singleton] at hn
  obtain ⟨w, hw⟩ := hn
  obtain ⟨w, rfl⟩ := proj_surjective U w
  have h1 := hU (x n - y - (B.p : WeightDiamondIwasawaAlgebra D c) ^ k * w) (by simp [hw])
  have h2 : ‖f ((B.p : WeightDiamondIwasawaAlgebra D c) ^ k * w)‖ ≤ (B.p : ℝ)⁻¹ ^ k := by
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, ← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)),
      norm_algebraMap', Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) (norm_eval_le_one_of_finOrder hμ hf w)
  rw [dist_eq_norm, ← map_sub, ← sub_add_cancel (x n - y) ((B.p : WeightDiamondIwasawaAlgebra D c) ^ k * w), map_add]
  exact ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)).trans_lt hk

theorem lim_base (hS : WeightRingProperties) {χ : Arith D} (hμ : IsOfFinOrder χ.μ) {y : bT D c →+* Ql B.p}
    {fn : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (hfn : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, χ.Lev n ∧ EvS χ n ((fn n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) (hy : IsLim y fn)
    {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hf : EvSr χ f) {s : bS D c} {z : WeightDiamondIwasawaAlgebra D c} (hs : IsLimS D c s z) :
    y (levelwiseAlgebraMap D c s) = f z := by
  refine tendsto_nhds_unique (hy (levelwiseAlgebraMap D c s)) ((tendsto_eval_of_isIwasawaUltralimit hμ hf hs).congr' ?_)
  filter_upwards [hfn] with n hn
  exact (((hS B D c).2.2.1 χ).2 n hn.1).2 f _ hf hn.2 _ |>.symm

end ArtinGaloisProofs.F9_germ
