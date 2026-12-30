import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.ShearFixedValues
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.Patterns

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx JetTheory.FiniteVariables Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} (z : CarrierHypotheses v) (J : c.Jets) (E : Ext v)
include z J E
omit [Fact l.Prime] in
theorem shears_condition_of_two_mul_le (hC : 2 * c.h ≤ c.C) : LongMapSecondCondition v := fun e s M N σ _ ν p B i a x x' L d j q m => by
  obtain ⟨α⟩ := ex_at z L
  refine ⟨fun o h => carrier_fixed J E (shearFixedValues_condition _) (rational_of_lattice_point _) z.I hC L.1 L.2.2 (tl z L) α (isCarrier_carrier m) (full_fixed₂ z.H z.I ⟨d, inj j, ?_⟩ z.Mo), fun o o' h => ?_⟩
  · filter_upwards [q, big c fun α => (p α).2] with j q b α
    exact ⟨q α, fun w => (o α ((at_val (b α)).symm.trans w)).elim⟩
  have j' := sum_elim_injective_of_ne j (p1_inj (i := i) (a := a) (x := x)) fun α _ => o' α
  have m' := (rl0 z L).see.cn.box m (mem_domain_and_reading_eq z L (cellPoint_mem₂ z.H z.I sl_one (inj p1_inj)) (con_full (i := i) (a := a) (x := x) z.H z.I z.Mo d)).1
  rw [← (rowCarrier_sum_elim_and_inner_eq_zero z.H z.I j').1] at m' ⊢
  refine carrier_fixed J E (shearFixedValues_condition _) (rational_of_lattice_point _) z.I hC L.1 L.2.2 (tl z L) α (isCarrier_carrier m') (full_fixed₂ z.H z.I ⟨d, inj j', ?_⟩ z.Mo)
  filter_upwards [q, c.J_top.eventually_gt_atTop x] with j q b α
  exact ⟨by cases α; exacts [q _, one_dvd _], fun _ y w => ⟨fun w' => o (w.2.symm.trans w'), .inr ⟨y.1, w.1⟩, ((at_iff (p := (y.1, x)) b y).2 ⟨rfl, w.2⟩).symm, rfl, trivial⟩⟩
theorem highLow_shear_condition (d : Sds v) (H : TwoLevelData v) : H.LongMapFirstCondition := fun b i hi a _ x x' y o f p => by
  have V := H.val z J f
  refine op_fixes_of_flatFrame_shear J E (shearFixedValues_condition {x'}) (rational_of_lattice_point ⟨i, a, x⟩) H.s.mem H.jet.2 V (fixed_by_shears_of_integral_shears (I := x + x' + 1) (fun j => Set.disjoint_left.2 fun r w w' => o (w'.2.symm.trans w))
    (fun h u q => ?_) (fun j r w => ?_) (wt_N H.L'.1)) (h := fun _ j => 1 + BJ.nm _ b i a x x' H.s.e) ?_ (H.jk z d hi o)
  · have := (J.cst _ H.Ψ _ y f.1 (q_both u)).2 _ V
    rw [show o₂ c.S _ _ y = y from p h u q] at this
    exact dist_le_zero.1 ((c.bk.lip _ _ _ _ _ this V).1.trans_eq (dist_self _))
  · rcases w with w | w
    exacts [(show (r.2 : ℕ) = x' from w) ▸ by omega, (show (r.2 : ℕ) = x from w.2) ▸ by omega]
  · filter_upwards [c.J_top.eventually_gt_atTop x, c.J_top.eventually_gt_atTop x'] with j t t'
    refine ⟨by rw [← d.inducedMatrix_linear]; simp only [NodeClassWithJet.bA, BJ.pattern_apply_at], fun _ => ⟨IsNilpotent.isUnit_one_add ⟨2, (sq _).trans (BJ.arrow_mul_arrow_eq_zero t t' o)⟩, fun r r' w => ?_⟩⟩
    rw [add_sub_cancel_left] at w
    have := arrowMatrix_support w
    exact ⟨(of_iff t' _).1 this.2.2.1, this.2.1, (of_iff t _).1 this.2.2.2⟩
omit z J E
theorem long_map_shears : LongMapShearPart := fun k A dg 𝒮 𝒮₁ => (carrier_extension_holds k A dg 𝒮 𝒮₁).mono fun _ X _ _ _ _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ _ v z J d _ =>
  have E := X _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v z.I
  ⟨shears_condition_of_two_mul_le z J E (e₄ ▸ e₅), highLow_shear_condition z J E d⟩

end TranscendenceDegreeOne.E.Ca
