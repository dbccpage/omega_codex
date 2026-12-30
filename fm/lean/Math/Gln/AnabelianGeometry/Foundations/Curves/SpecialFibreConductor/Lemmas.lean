import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.RankBound
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Conductor
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace ZeroSetFiniteness
theorem adj_inv {K L : Type} [Field K] [Field L] [Algebra K L] (y : L) : K⟮y⁻¹⟯ = K⟮y⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K y)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K y⁻¹)))
theorem aeval_mem_adjoin_simple {K L : Type} [Field K] [Field L] [Algebra K L] (x : L) (p : K[X]) : aeval x p ∈ K⟮x⟯ := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun n _ => by
    rw [Algebra.smul_def]; exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self K x) n)
section K
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] {x : L} (hx : Transcendental κ x)
include hx
theorem lift_algebraMap_eq_aeval (p : κ[X]) : PadicSections.V.CPBase_lift hx (algebraMap κ[X] (RatFunc κ) p) = aeval x p := by
  unfold PadicSections.V.CPBase_lift
  rw [← div_one (algebraMap κ[X] (RatFunc κ) p), ← map_one (algebraMap κ[X] (RatFunc κ)), RatFunc.liftAlgHom_apply_div,
    map_one, div_one]
theorem ratFunc_lift_mem_adjoin (r : RatFunc κ) : PadicSections.V.CPBase_lift hx r ∈ κ⟮x⟯ := by
  rw [← RatFunc.num_div_denom r, map_div₀, lift_algebraMap_eq_aeval, lift_algebraMap_eq_aeval]
  exact div_mem (aeval_mem_adjoin_simple x _) (aeval_mem_adjoin_simple x _)
def rlE : RatFunc κ ≃+* κ⟮x⟯ :=
  RingEquiv.ofBijective ((PadicSections.V.CPBase_lift hx).toRingHom.codRestrict κ⟮x⟯ (ratFunc_lift_mem_adjoin hx))
    ⟨fun a c h => (PadicSections.V.CPBase_lift hx).toRingHom.injective (congrArg Subtype.val h), fun y => by
      have hle : κ⟮x⟯ ≤ (PadicSections.V.CPBase_lift hx).fieldRange :=
        adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨RatFunc.X, PadicSections.V.CPBase_lift_X hx⟩)
      obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.1 (hle y.2)
      exact ⟨r, Subtype.ext hr⟩⟩
theorem finrank_ratFunc_eq_finrank_adjoin (inst : Algebra (RatFunc κ) L) (h : algebraMap (RatFunc κ) L = (PadicSections.V.CPBase_lift hx).toRingHom) :
    Module.finrank (RatFunc κ) L = Module.finrank κ⟮x⟯ L :=
  Algebra.finrank_eq_of_equiv_equiv (rlE hx) (RingEquiv.refl L) (RingHom.ext fun r => by
    show ((rlE hx r : κ⟮x⟯) : L) = algebraMap (RatFunc κ) L r
    rw [h]; rfl)
end K
end ZeroSetFiniteness
theorem reductionsSpanComponents_of_noDefect (hND : NoDefect₂) (hM1 : M1) : ReductionsSpanComponents := by
  intro l _ Ω κ F _ _ _ _ b M u hu g
  obtain ⟨N, e, he, -, hind, hN⟩ := ZeroSetFiniteness.rank_le M hM1 hu
  have hx : ∀ i, Transcendental κ (M.red i u) := fun i ⟨p, hp, h⟩ => ZeroSetFiniteness.aeval_red_ne_zero M hu i hp h
  let _ : ∀ i, Algebra (RatFunc κ) (M.Fb i) := fun i => (PadicSections.V.CPBase_lift (hx i)).toRingHom.toAlgebra
  have hfd : ∀ i, FiniteDimensional κ⟮M.red i u⟯ (M.Fb i) := fun i =>
    (PadicSections.G.HR.of_transc (M.rd i).1 (hx i)).2
  have hfr : ∀ i, Module.finrank (RatFunc κ) (M.Fb i) = Module.finrank κ⟮M.red i u⟯ (M.Fb i) := fun i =>
    ZeroSetFiniteness.finrank_ratFunc_eq_finrank_adjoin (hx i) _ rfl
  have hfdK : ∀ i, FiniteDimensional (RatFunc κ) (M.Fb i) := fun i => by
    have := hfd i
    exact Module.finite_of_finrank_pos (by rw [hfr i]; exact Module.finrank_pos)
  have hsum : Module.finrank (RatFunc κ) (∀ i, M.Fb i) = Module.finrank Ω⟮u⟯ F := by
    rw [Module.finrank_pi_fintype]
    rw [Finset.sum_congr rfl fun i _ => hfr i]
    rcases hu with rfl | rfl
    · exact hND l Ω κ F b M
    · have e1 : ∀ i, Module.finrank κ⟮M.red i M.t⁻¹⟯ (M.Fb i) = Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) := fun i => by
        rw [ZeroSetFiniteness.red_t_inv M i, ZeroSetFiniteness.adj_inv]
      rw [Finset.sum_congr rfl fun i _ => e1 i, ZeroSetFiniteness.adj_inv]
      exact hND l Ω κ F b M
  have hco : ∀ (p : κ[X]) (v : ∀ i, M.Fb i) (i : Fin M.n),
      ((algebraMap κ[X] (RatFunc κ) p) • v) i = aeval (M.red i u) p * v i := by
    intro p v i
    rw [Pi.smul_apply, Algebra.smul_def]
    exact congrArg (· * v i) (ZeroSetFiniteness.lift_algebraMap_eq_aeval (hx i) p)
  let eb : Fin N → (∀ i, M.Fb i) := fun s i => M.red i (e s)
  let _ : Module κ[X] (∀ i, M.Fb i) := Module.compHom _ (algebraMap κ[X] (RatFunc κ))
  have _ : IsScalarTower κ[X] (RatFunc κ) (∀ i, M.Fb i) := ⟨fun p k v => by
    show (p • k) • v = (algebraMap κ[X] (RatFunc κ) p) • (k • v)
    rw [Algebra.smul_def p k, mul_smul]⟩
  have hli : LinearIndependent (RatFunc κ) eb := by
    rw [← LinearIndependent.iff_fractionRing κ[X] (RatFunc κ), Fintype.linearIndependent_iff]
    intro P hP
    have h0 := hind P fun i => by
      have h := congrFun hP i
      rw [Finset.sum_apply, Pi.zero_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact (hco (P s) (eb s) i).symm
    exact fun s => congrFun h0 s
  have hcard : Fintype.card (Fin N) = Module.finrank (RatFunc κ) (∀ i, M.Fb i) := by
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at this ⊢
    omega
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (RatFunc κ)).1 (hspan ▸ Submodule.mem_top : g ∈ _)
  set D : κ[X] := ∏ s, (r s).denom
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => RatFunc.denom_ne_zero _
  set Pp : Fin N → κ[X] := fun s => (r s).num * ∏ s' ∈ Finset.univ.erase s, (r s').denom
  have hPr : ∀ s, algebraMap κ[X] (RatFunc κ) D * r s = algebraMap κ[X] (RatFunc κ) (Pp s) := by
    intro s
    have hd : algebraMap κ[X] (RatFunc κ) (r s).denom ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (RatFunc.denom_ne_zero _))
    have key : algebraMap κ[X] (RatFunc κ) (r s).denom * r s = algebraMap κ[X] (RatFunc κ) (r s).num := by
      have h := RatFunc.num_div_denom (r s)
      rw [div_eq_iff hd] at h
      rw [h]; ring
    simp only [D, Pp]
    rw [← Finset.mul_prod_erase Finset.univ (fun s => (r s).denom) (Finset.mem_univ s), map_mul, map_mul,
      mul_right_comm, key]
  choose xs hxs using fun s => ZeroSetFiniteness.lift_poly M hM1 hu (Pp s)
  let a : IntegralClosureSubalgebra.I b u := ∑ s, xs s * ⟨e s, he s⟩
  refine ⟨D, hD0, a.1, a.2, fun i => ?_⟩
  rw [← ZeroSetFiniteness.rh_eq_red M hM1 hu i a, map_sum, ← hco D g i, ← hr, Finset.smul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, hxs s i, smul_smul, hPr s, hco]
  rfl
end PadicSections.G.LocalCurveModels
