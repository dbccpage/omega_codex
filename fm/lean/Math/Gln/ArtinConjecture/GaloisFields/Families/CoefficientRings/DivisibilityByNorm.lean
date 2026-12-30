import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.FiniteLevelAndLimit
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.UniversalProperty
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.UnitGroupQuotient
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped NNReal
noncomputable section
namespace ArtinGaloisProofs.GroupRingAugmentation₂
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

theorem natCast_mem_asIdeal_iff_of_over₂ {A C : Fld} {w : RamanujanSelberg.Pl C} {v : RamanujanSelberg.Pl A} (h : PlaceLiesAbove w v) (p : ℕ) :
    (p : 𝓞 C) ∈ w.asIdeal ↔ (p : 𝓞 A) ∈ v.asIdeal := by
  obtain ⟨P, _, hC, hA⟩ := h
  rw [← hC, ← hA, Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, map_natCast, map_natCast]

theorem P_p {B : Base} (D : Datum B) {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) : (B.p : 𝓞 D.F) ∈ v.asIdeal := by
  unfold Datum.P at hv
  split_ifs at hv
  · obtain ⟨w, hwv, _, hw⟩ := hv
    exact (natCast_mem_asIdeal_iff_of_over₂ hwv B.p).1 ((natCast_mem_asIdeal_iff_of_over₂ hw B.p).2 D.hvv)
  · exact absurd hv (Set.notMem_empty v)

instance P_finite {B : Base} (D : Datum B) : Finite D.P :=
  (D.S0.finite_toSet.subset fun _ hv => D.hS0 _ (P_p D hv)).to_subtype

section Local
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

instance int_cs : CompactSpace (v.adicCompletionIntegers F) := by
  have e : (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = {x | ‖x‖ ≤ 1} := Set.ext fun x => SymplecticTransfer.mem_int_iff x
  exact isCompact_iff_compactSpace.1 (e ▸ SymplecticTransfer.isCompact_int v)

instance completionIntegers_totallyDisconnected : TotallyDisconnectedSpace (v.adicCompletionIntegers F) := inferInstance

theorem int_good {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 F) ∈ v.asIdeal) : Good p (v.adicCompletionIntegers F) := by
  have h1 : ‖(p : v.adicCompletion F)‖ < 1 := by
    simpa using (NumberField.FinitePlace.norm_lt_one_iff_mem (R := 𝓞 F) (K := F) v (p : 𝓞 F)).2 hv
  have hc : CharZero (v.adicCompletion F) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have h0 : (p : v.adicCompletion F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine ⟨hp, fun x hx => ?_, ?_, ?_⟩
  · have := congrArg Subtype.val hx
    simp only [MulMemClass.coe_mul, SubringClass.coe_natCast, ZeroMemClass.coe_zero] at this
    exact Subtype.ext ((mul_eq_zero.1 this).resolve_left h0)
  · rw [tendsto_subtype_rng]
    simpa using tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1
  · have hb : IsOpen ((fun x : v.adicCompletionIntegers F => (x : v.adicCompletion F)) ⁻¹' Metric.ball 0 ‖(p : v.adicCompletion F)‖) :=
      Metric.isOpen_ball.preimage continuous_subtype_val
    refine AddSubgroup.isOpen_of_mem_nhds (Ideal.span {(p : v.adicCompletionIntegers F)}).toAddSubgroup
      (g := 0) (mem_of_superset (hb.mem_nhds (by simpa using h0)) fun x hx => ?_)
    have hy : (x : v.adicCompletion F) / p ∈ v.adicCompletionIntegers F := by
      rw [SymplecticTransfer.mem_int_iff, norm_div, div_le_one (norm_pos_iff.2 h0)]
      exact (mem_ball_zero_iff.1 hx).le
    exact Ideal.mem_span_singleton.2 ⟨⟨_, hy⟩, Subtype.ext (by
      simp only [MulMemClass.coe_mul, SubringClass.coe_natCast]; field_simp)⟩

end Local

theorem pi_good {ι : Type} [Finite ι] {O : ι → Type} [∀ i, CommRing (O i)] [∀ i, TopologicalSpace (O i)]
    {p : ℕ} (hp : p.Prime) (h : ∀ i, Good p (O i)) : Good p (∀ i, O i) := by
  refine ⟨hp, fun x hx => funext fun i => (h i).reg _ (congrFun hx i), ?_, ?_⟩
  · exact tendsto_pi_nhds.2 fun i => by simpa using (h i).nil
  · have e : (Ideal.span {(p : ∀ i, O i)} : Set (∀ i, O i)) =
        Set.univ.pi fun i => (Ideal.span {(p : O i)} : Set (O i)) := by
      ext x
      simp only [SetLike.mem_coe, Ideal.mem_span_singleton, Set.mem_pi, Set.mem_univ, true_implies]
      refine ⟨fun ⟨y, hy⟩ i => ⟨y i, congrFun hy i⟩, fun hx => ?_⟩
      choose y hy using hx
      exact ⟨y, funext hy⟩
    rw [e]; exact isOpen_set_pi Set.finite_univ fun i _ => (h i).opn

theorem isFiniteZpModule_pi_units_quotient_torsion {ι : Type} [Finite ι] {O : ι → Type} [∀ i, CommRing (O i)] [∀ i, TopologicalSpace (O i)]
    [∀ i, IsTopologicalRing (O i)] [∀ i, CompactSpace (O i)] [∀ i, T2Space (O i)] [∀ i, TotallyDisconnectedSpace (O i)]
    {p : ℕ} (h : Good p (∀ i, O i)) : ArtinSoluble.IsFiniteZpModule p ((∀ i, (O i)ˣ) ⧸ CommGroup.torsion (∀ i, (O i)ˣ)) := by
  let e : (∀ i, O i)ˣ ≃* ∀ i, (O i)ˣ := MulEquiv.piUnits
  have hc : Continuous e := continuous_pi fun v => Units.continuous_iff.2
    ⟨(continuous_apply v).comp Units.continuous_val, (continuous_apply v).comp Units.continuous_coe_inv⟩
  have hf : (CommGroup.torsion (∀ i, (O i)ˣ) : Set (∀ i, (O i)ˣ)).Finite := by
    refine ((tors_finite h).image e).subset fun g hg => ⟨e.symm g, ?_, e.apply_symm_apply g⟩
    exact MonoidHom.isOfFinOrder e.symm.toMonoidHom hg
  have : IsClosed (CommGroup.torsion (∀ i, (O i)ˣ) : Set (∀ i, (O i)ˣ)) := hf.isClosed
  exact isFiniteZpModule_of_surjective_units h ⟨(QuotientGroup.mk' _).comp e.toMonoidHom, QuotientGroup.continuous_mk.comp hc⟩
    ((QuotientGroup.mk'_surjective _).comp e.surjective)
    fun g hg => (QuotientGroup.eq_one_iff _).2 (MonoidHom.isOfFinOrder e.toMonoidHom hg)

variable {B : Base} (D : Datum B)

instance WeightGroup_isFiniteZpModule : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) :=
  isFiniteZpModule_pi_units_quotient_torsion (O := fun v : D.P => v.1.adicCompletionIntegers D.F) (pi_good B.fp.out fun v => int_good v.1 B.fp.out (P_p D v.2))

variable (c : Coef B)

theorem norm_p_lt : ‖(B.p : Ql B.p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem Oof_mem {x : Ql B.p} : x ∈ Oof B c.Ep ↔ x ∈ c.Ep ∧ ‖x‖ ≤ 1 := by
  simp only [Oof, Subring.mem_inf]
  refine and_congr Iff.rfl ?_
  show Valued.v x ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe, PadicAlgCl.valuation_coe, NNReal.coe_one]

theorem O_dvd {n : ℕ} {x : c.O} : x ∈ Ideal.span {(B.p : c.O)} ^ n ↔ ‖(x : Ql B.p)‖ ≤ ‖(B.p : Ql B.p)‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have h0 : (B.p : Ql B.p) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 B.fp.out.ne_zero)
  constructor
  · rintro ⟨y, rfl⟩
    simpa using mul_le_mul_of_nonneg_left ((Oof_mem c).1 y.2).2 (pow_nonneg (norm_nonneg (B.p : Ql B.p)) n)
  · intro h
    have hy : (x : Ql B.p) / (B.p : Ql B.p) ^ n ∈ Oof B c.Ep := by
      refine (Oof_mem c).2 ⟨div_mem ((Oof_mem c).1 x.2).1 (pow_mem (natCast_mem _ _) _), ?_⟩
      rw [norm_div, div_le_one (norm_pos_iff.2 h0), norm_pow]; exact h
    exact ⟨⟨_, hy⟩, Subtype.ext (by simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast]; field_simp)⟩

instance CoefficientRing_pComplete : ArtinSoluble.PComplete B.p c.O := by
  constructor
  refine ArtinSoluble.Iwasawa.Adic.isAdicComplete_of (fun x hx => Subtype.ext ?_) fun f hf => ?_
  · refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (B.p : Ql B.p)) norm_p_lt) ?_)
    exact fun n => (O_dvd c).1 (hx n)
  have hd : ∀ m n, m ≤ n → dist (f m : Ql B.p) (f n) ≤ ‖(B.p : Ql B.p)‖ ^ m := fun m n h => by
    rw [dist_eq_norm]; simpa using (O_dvd c).1 (hf m n h)
  have hC : CauchySeq fun n => (f n : Ql B.p) :=
    cauchySeq_of_le_geometric _ 1 (norm_p_lt (B := B)) fun n => by simpa using hd n (n + 1) n.le_succ
  have := c.fin
  obtain ⟨L, hL, hl⟩ := cauchySeq_tendsto_of_isComplete
    (K := (Subalgebra.toSubmodule c.Ep.toSubalgebra : Set (Ql B.p)))
    (haveI : FiniteDimensional ℚ_[B.p] (Subalgebra.toSubmodule c.Ep.toSubalgebra) := c.fin; Submodule.complete_of_finiteDimensional _)
    (fun n => ((Oof_mem c).1 (f n).2).1) hC
  have h1 : ‖L‖ ≤ 1 := le_of_tendsto' hl.norm fun n => ((Oof_mem c).1 (f n).2).2
  refine ⟨⟨L, (Oof_mem c).2 ⟨hL, h1⟩⟩, fun n => (O_dvd c).2 ?_⟩
  rw [AddSubgroupClass.coe_sub, ← dist_eq_norm]
  exact le_of_tendsto (tendsto_const_nhds.dist hl) (eventually_atTop.2 ⟨n, fun m hm => hd n m hm⟩)

end ArtinGaloisProofs.GroupRingAugmentation₂
