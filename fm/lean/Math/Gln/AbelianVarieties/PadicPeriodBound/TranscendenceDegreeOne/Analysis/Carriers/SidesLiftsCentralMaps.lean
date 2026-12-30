import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CentralMaps
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.FixedByProducts

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx
open MumfordTateTateForms.N (mx)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {ι κ μ ν : ExponentialSizeIndexSets c.b} {e e' e'' : BoxSides c.b c.V} {s s' s'' : ℕ → ℕ} {h h' : c.IntegralMapPair}
theorem sides_lifts_central_maps (hT : BasicLawsStatement) (hJ : JetProperty) : CarrierOrthogonalityProperty := fun k A dg 𝒮 𝒮₁ => ((hT k A dg 𝒮 𝒮₁).and (hJ k A dg 𝒮 𝒮₁)).mono
  fun _ a K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ o v i =>
  have T := a.1 K₀ n g Φ K l δ Ax c e₁ e₂ e₃ e₄ o v i
  have J := a.2 K₀ n g Φ K l δ Ax c e₁ e₂ e₃ e₄ o
  have o : 2 * c.h ≤ c.C := e₄ ▸ o
  { side := fun s p => mk_sd (V := c.V) (fun j u => Sum.elim (fun _ => s) 1 u j) (p.mono fun j p u => by
      cases u
      exacts [p, ⟨one_pos, Nat.succ_le_of_lt (p.1.trans_le p.2)⟩])
    cone := fun e _ t => c.bk.cn _ e (th_good i o t)
    lift := fun _ _ _ _ => lift_spec_of_thin i o J
    trans := fun _ _ _ _ _ _ _ _ _ => central_map_trans i o J
    mul := fun _ _ _ u u' => ⟨transport_mul u u', fun _ => transport_congr u⟩
    cen := fun e s M α _ _ _ _ t p => central_map_property i o J (T e s M t p) α t
    conj := fun e s _ _ _ _ _ t => conjugate_move_property (T e s 0 t (.of_forall fun _ => by simp))
    to1 := fun _ w u => op_ind _ (quasiInvertible_of_unit_family u) w
    pm := fun h w => (op_ind h q1 w).trans (congrArg _ (operator_laws.op_one _))
    unit := fun _ _ u => PeriodBoundConeSystems.IsQuasiIsomorphism₂.unit (u.mono fun _ u => S.isUnit_blockSubst _ (isUnit_affineActionMatrix u))
    one := exists_coefficient_ringEquiv
    ind := induced_isometry
    fix := fun _ _ u _ _ m μ _ a d f => fixed_by_product_of_moves u f m μ a d }

end TranscendenceDegreeOne.E.Ca
