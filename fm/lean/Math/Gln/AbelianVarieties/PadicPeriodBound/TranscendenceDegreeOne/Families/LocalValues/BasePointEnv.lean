import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CentralMaps
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ChangeOfCentreEnv
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.Defs

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx MumfordTateTateForms.LU
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
omit [NumberField K] in
theorem coordinateEval_eq_aeval (P : MvPolynomial (Fin n) K) (τ : Φ.T) : MumfordTateTateForms.LU.yK Φ K P τ = MvPolynomial.aeval (Φ.y τ) P :=
  RingHom.congr_fun (f := (Pi.evalRingHom _ τ).comp (MumfordTateTateForms.LU.yK Φ K)) (g := (MvPolynomial.aeval (R := K) (Φ.y τ)).toRingHom)
    (MvPolynomial.ringHom_ext (fun r => by simp [MumfordTateTateForms.LU.yK, MumfordTateTateForms.LG.cst]) fun i => by simp [MumfordTateTateForms.LU.yK, yy]) P
def Cx.rv (c : Cx A Φ K l k δ Ax) : MvPolynomial (Fin n) K →+* MvPolynomial c.V K := (MvPolynomial.rename (R := K) (Sum.inl : Fin n → c.V)).toRingHom
def Cx.yS (c : Cx A Φ K l k δ Ax) (j : ℕ) : MvPolynomial (Fin n) K →+* TranscendenceDegreeOne.E.TowerFunctionSubring (c.X j) := (MumfordTateTateForms.LU.yK Φ K).codRestrict _ (coordinateEval_mem_baseChange_towerRing (c.X j))
theorem Cx.iso_C_coordinate (c : Cx A Φ K l k δ Ax) (j P) : c.iso j (.C (c.yS j P)) = c.cov.y j (c.rv P) :=
  RingHom.congr_fun (f := (c.iso j).toRingHom.comp (MvPolynomial.C.comp (c.yS j))) (g := (c.cov.y j).comp c.rv) (MvPolynomial.ringHom_ext
    (fun r => (((c.iso_eq j).2 (c.yS j (.C r))).2.1 r (MvPolynomial.eval₂Hom_C _ _ r)).trans (congrArg (c.cov.y j) (MvPolynomial.rename_C _ r).symm))
    fun i => (((c.iso_eq j).2 (c.yS j (.X i))).1 i (MvPolynomial.eval₂Hom_X' _ _ i)).trans (congrArg (c.cov.y j) (MvPolynomial.rename_X _ i).symm)) P
theorem Cx.bas (c : Cx A Φ K l k δ Ax) : Bas Φ K c.d₀ := by
  refine ⟨fun P h => ?_, fun f m => ?_⟩
  · obtain ⟨e, G⟩ := Ca.mk_sd (c := c) (V := c.V) (fun j _ => c.τ j ^ 3) ((c.τ_pos.and (c.τ_Q 3 1)).mono fun j b _ => ⟨pow_pos b.1 _,
      le_trans (by have := b.2; beta_reduce at this; omega) (Nat.le_self_pow (by have := c.pos; omega) _)⟩)
    replace G := c.good e (G.mono fun _ b _ => (b _).ge)
    let F : Fin c.d₀ → TranscendenceDegreeOne.E.TowerFunctionSubring (c.X 0) := fun i => Subring.inclusion (fun _ h => Subring.subset_closure (.inl h) : (c.X 0).S ≤ _) (⟨_, (c.X 0).le (pol_le (bd_mem (std_of c)))⟩ ^ (c.C₀ * c.ν 0 ^ 2 + c.C₀) * (c.fr 0).b 1 * ⟨_, (c.X 0).le a_mem⟩ ^ (i : ℕ))
    have hF : ∀ i, c.iso 0 (.C (F i)) = c.cov.fr 0 ((c.eβ 0).symm (1, i)) := fun i => ((c.iso_eq 0).2 _).2.2 _ (by rw [Equiv.apply_symm_apply]; rfl)
    have z : ∑ i, c.yS 0 (P i) * F i = 0 := Subtype.ext (funext fun τ => by
      have := congrFun h τ
      rw [Finset.sum_apply] at this
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((Finset.mul_sum _ _ (bd Φ τ ^ (c.C₀ * c.ν 0 ^ 2 + c.C₀) * ((c.fr 0).b 1).1 τ)).symm.trans
        ((congrArg _ this).trans (mul_zero _)))
      rw [Pi.mul_apply, mul_left_comm]; rfl)
    have := (G.2 0).2.2.2.1 (fun x => if (c.eβ 0 x).1 = 1 then c.rv (P (c.eβ 0 x).2) else 0) (by
      rw [← (c.eβ 0).symm.sum_comp, sum_prod_type, Finset.sum_eq_single 1 (fun σ _ o => Finset.sum_eq_zero fun i _ => by
        rw [Equiv.apply_symm_apply, if_neg o, map_zero, zero_mul]) (by simp)]
      refine .trans ?_ ((congrArg (fun f => c.iso 0 (.C f)) z).trans (by simp))
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Equiv.apply_symm_apply, if_pos rfl, MvPolynomial.C_mul, (c.iso 0).map_mul, hF, c.iso_C_coordinate])
    funext i
    have := congrFun this ((c.eβ 0).symm (1, i))
    rw [Equiv.apply_symm_apply, if_pos rfl] at this
    exact MvPolynomial.rename_injective _ Sum.inl_injective (this.trans c.rv.map_zero.symm)
  · obtain ⟨C₁, C, h⟩ := c.base
    obtain ⟨s, q⟩ := sz_int (std_of c) ((c.X 0).int f ((c.X 0).le m))
    obtain ⟨P, a, -⟩ := h 0 s _ m (q _ _ ((c.X 0).le m))
    exact ⟨_, P, funext fun τ => (a τ).trans (by simp [coordinateEval_eq_aeval, MumfordTateTateForms.LU.aa])⟩

end TranscendenceDegreeOne.E
