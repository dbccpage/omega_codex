import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.ProPSurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightDuality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime]
section
variable {Γ ι κ : Type} [Monoid Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def kroneckerRep (ρ : Γ →* Matrix ι ι ℚ_[p]) (ρ' : Γ →* Matrix κ κ ℚ_[p]) : Γ →* Matrix (ι × κ) (ι × κ) ℚ_[p] :=
  ⟨⟨fun e => ρ e ⊗ₖ ρ' e, by simp⟩, fun x y => by simp only [map_mul, mul_kronecker_mul]⟩
variable [TopologicalSpace Γ]
theorem continuous_kroneckerRep {ρ : Γ →* Matrix ι ι ℚ_[p]} {ρ' : Γ →* Matrix κ κ ℚ_[p]} (a : Continuous ρ) (b : Continuous ρ') : Continuous (kroneckerRep ρ ρ') :=
  continuous_matrix fun i j => (a.matrix_elem i.1 j.1).mul (b.matrix_elem i.2 j.2)
theorem nu_unit_one_eq_zero {χ : Γ → ℤ_[p]ˣ} {w ν} (h : IsNaturalTensorDerivation χ w ν) : ν Unit 1 = 0 := by
  have c : Continuous (1 : Γ →* Matrix Unit Unit ℚ_[p]) := continuous_const
  have := (h.2 _ Unit _ 1 (continuous_kroneckerRep c c) c).1 (of fun _ _ => 1) (.of_forall fun e => by simp [kroneckerRep])
  rw [(h.2 _ _ _ _ c c).2 _ fun _ => rfl] at this
  ext
  simpa [mul_apply, Fintype.sum_prod_type] using congrFun (congrFun this ()) ((), ())
theorem invariantForm_infinitesimal_identity {χ : Γ →* ℤ_[p]ˣ} {w ν} (h : IsNaturalTensorDerivation χ w ν) (x : Continuous χ) {ρ : Γ →* Matrix ι ι ℚ_[p]} (c : Continuous ρ) {B : Matrix ι ι ℚ_[p]}
    (e : ∀ s, ((χ s : ℤ_[p]) : ℚ_[p]) • ((ρ s)ᵀ * B * ρ s) = B) : (ν ι ρ)ᵀ * bc B + bc B * ν ι ρ + w • bc B = 0 := by
  let t : Γ →* Matrix Unit Unit ℚ_[p] := ⟨⟨fun s => of fun _ _ => ((χ s : ℤ_[p]) : ℚ_[p]), by ext; simp⟩, fun _ _ => by ext; simp [mul_apply]⟩
  have k : Continuous t := continuous_matrix fun _ _ => Continuous.comp (f := fun s => (χ s : ℤ_[p])) continuous_subtype_val (Units.continuous_val.comp x)
  have := (h.2 _ Unit (kroneckerRep (kroneckerRep ρ ρ) t) 1 (continuous_kroneckerRep (continuous_kroneckerRep c c) k) continuous_const).1 (of fun _ y => B y.1.1 y.1.2) (.of_forall fun s => by
    ext u ⟨⟨i, j⟩, v⟩
    rw [MonoidHom.one_apply, Matrix.one_mul, of_apply, ← congrFun (congrFun (e s) i) j]
    simp only [kroneckerRep, t, mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [mul_comm, mul_left_comm, mul_assoc])
  rw [(h.2 _ _ _ _ (continuous_kroneckerRep c c) k).2 _ fun _ => rfl, (h.2 _ _ _ _ c c).2 _ fun _ => rfl, nu_unit_one_eq_zero h] at this
  ext i j
  have := congrFun (congrFun this ()) ((i, j), ())
  simpa [mul_apply, Fintype.sum_prod_type, one_apply, h.1 t fun _ => rfl, mul_add, add_mul, Finset.sum_add_distrib, mul_comm, Prod.ext_iff, ite_and] using this
end
variable {X : Fr p}
theorem om_comp_action_eq_character_mul {O : Subgroup X.Q} (s : IsOpenActionStableSubgroup O) : ∃ (g : ℕ) (a b : Fin g → O), SurfSys p O g a b ∧ ∀ e l l', IsHom p O l → IsHom p O l' →
    SecondMomentModules.om p a b (fun x => l (X.κ e x)) (fun x => l' (X.κ e x)) = X.χ e * SecondMomentModules.om p a b l l' := by
  obtain ⟨g, a, b, S, y, y0, h⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_good_all p OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (OpenSubgroupsFreeSurfaceProP.Final.surfaceIndexPStep_holds p) X.pro (surfaceSystem_top_of_isProPSurfaceGroup X.sf) O s.1
  refine ⟨g, a, b, S, fun e l l' u v => ?_⟩
  let f : O →* O := ((X.κ e).toMonoidHom.comp O.subtype).codRestrict O fun x => s.2 e _ x.2
  obtain ⟨z, w⟩ := OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p X.Q O g g a b (f ∘ a) (f ∘ b) S ((ProSigmaSurfaceGroups.map_surfaceRel f a b).symm.trans ((congrArg f S.2.1).trans f.map_one))
  obtain ⟨m, m', k, k', o⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p (surfaceSystem_top_of_isProPSurfaceGroup X.sf)
  have c : Continuous (X.κ e) := X.con.2.2.comp (.prodMk_right e)
  have e1 : SecondMomentModules.om p a b (fun x => m (X.κ e x)) (fun x => m' (X.κ e x)) = _ := w m m' (OpenSubgroupsFreeSurfaceProP.H2.h2_hom_restrict p k) (OpenSubgroupsFreeSurfaceProP.H2.h2_hom_restrict p k')
  have e2 : SecondMomentModules.om p (tp X.a) (tp X.b) (fun x => m (X.κ e x)) (fun x => m' (X.κ e x)) = X.χ e * SecondMomentModules.om p (tp X.a) (tp X.b) m m' :=
    X.h2 e (.mk' (fun x => .ofAdd (m x)) fun x y => k.2 x trivial y trivial) (.mk' (fun x => .ofAdd (m' x)) fun x y => k'.2 x trivial y trivial)
      (continuousOn_univ.1 k.1) (continuousOn_univ.1 k'.1)
  rw [h _ _ (OpenSubgroupsFreeSurfaceProP.H2.h2_hom_comp p c k) (OpenSubgroupsFreeSurfaceProP.H2.h2_hom_comp p c k'), e2, h _ _ k k', o] at e1
  rw [show (X.χ e : ℤ_[p]) = z from mul_left_cancel₀ y0 (by linear_combination e1)]
  exact w l l' u v
theorem exists_integral_hom_smul_of_isZeroExtendedHom {O : Subgroup X.Q} {f : X.Q → ℚ_[p]} (h : IsZeroExtendedHom O f) : ∃ (c : ℚ_[p]) (l : X.Q → ℤ_[p]), IsHom p O l ∧ ∀ x, f x = c * l x := by
  obtain ⟨M, b⟩ := isCompact_univ.exists_bound_of_continuousOn h.1.continuousOn
  obtain ⟨c, k⟩ := NormedField.exists_lt_norm ℚ_[p] M
  have c0 : 0 < ‖c‖ := ((norm_nonneg _).trans (b 1 trivial)).trans_lt k
  have n : ∀ x, ‖f x / c‖ ≤ 1 := fun x => by rw [norm_div]; exact (div_le_one c0).2 ((b x trivial).trans k.le)
  refine ⟨c, fun x => ⟨f x / c, n x⟩, ⟨((h.1.div_const c).subtype_mk n).continuousOn, fun x u y v => Subtype.ext ?_⟩,
    fun x => (mul_div_cancel₀ _ (norm_pos_iff.1 c0)).symm⟩
  exact (congrArg (· / c) (h.2.2 x u y v)).trans (add_div _ _ _)
theorem senTraceDuality_of_layerCohomology (ha : LayerCohomology) : SenTraceDuality := by
  classical
  intro p _ X ι _ _ ρ φ O t m w Θ nt
  obtain ⟨s, -, -, -, -, inj, su, -⟩ := ha.2 p X ι ρ φ O t m
  obtain ⟨g, a, b, S, h⟩ := om_comp_action_eq_character_mul s
  let B : Matrix ι ι ℚ_[p] := of fun i k => ∑ j, (φ i (a j) * φ k (b j) - φ i (b j) * φ k (a j))
  have e := invariantForm_infinitesimal_identity nt X.con.2.1 t.1 (B := B) fun e => Matrix.ext fun i k => by
    obtain ⟨c, l, u, v⟩ := exists_integral_hom_smul_of_isZeroExtendedHom ((m.2.2 _).1 (Submodule.subset_span ⟨i, rfl⟩))
    obtain ⟨c', l', u', v'⟩ := exists_integral_hom_smul_of_isZeroExtendedHom ((m.2.2 _).1 (Submodule.subset_span ⟨k, rfl⟩))
    have z := congrArg (fun x : ℤ_[p] => c * c' * ((X.χ e : ℤ_[p]) * x : ℤ_[p])) (h e⁻¹ l l' u u')
    simp only [map_inv, Units.mul_inv_cancel_left, SecondMomentModules.om] at z
    have : ((ρ e)ᵀ * B * ρ e) i k = ∑ j, (φ i (X.κ e⁻¹ (a j)) * φ k (X.κ e⁻¹ (b j)) - φ i (X.κ e⁻¹ (b j)) * φ k (X.κ e⁻¹ (a j))) := by
      simp only [(t.2 _).2, B, mul_apply, of_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm (γ := Fin g)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm (γ := Fin g)]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [Matrix.smul_apply, this]
    simp only [PadicInt.coe_mul, PadicInt.coe_sum, PadicInt.coe_sub] at z
    simp only [B, of_apply, v, v', smul_eq_mul, map_inv, Finset.mul_sum] at z ⊢
    convert z using 2 <;> ring
  have u : IsUnit (bc B) := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (bc B).mulVecLin).2 fun v z => inj ?_)
  · obtain ⟨u, k⟩ := u
    have := congrArg (fun Y => (u⁻¹.1 * Y).trace) e
    simp only [← k, mul_add, trace_add, Units.inv_mul_cancel_left, Matrix.mul_smul, Units.inv_mul, trace_smul, trace_one, mul_zero, trace_zero, smul_eq_mul] at this
    rw [trace_mul_comm, Units.mul_inv_cancel_right, trace_transpose] at this
    linear_combination this
  have f := (su _).1 ⟨v, rfl⟩
  have := ProcyclicUniformWeights.UniformWeights₂.u0_h2_nondeg p s.1 S ⟨fun x => cb φ v x, f.1.comp continuous_subtype_val, fun x y => f.2.2 _ x.2 _ y.2⟩ fun ψ => by
    refine ((su fun x => if h : x ∈ O then ψ.1 ⟨x, h⟩ else 0).2 ⟨?_, fun x n => dif_neg n, fun x n y o => by
      simp only [dif_pos n, dif_pos o, dif_pos (mul_mem n o)]; exact ψ.2.2 ⟨x, n⟩ ⟨y, o⟩⟩).elim fun c k => ?_
    swap
    · have k : ∀ x : O, ψ.1 x = cb φ c x := fun x => (dif_pos x.2).symm.trans (congrFun k x)
      have z : c ⬝ᵥ bc B *ᵥ v = 0 := by rw [show bc B *ᵥ v = 0 from z, dotProduct_zero]
      rw [ProcyclicUniformWeights.UniformWeights₂.u0_h2_omC_anti, neg_eq_zero]
      refine .trans ?_ z
      simp only [ProcyclicUniformWeights.UniformWeights₂.intersectionFormCp, k, cb, B, dotProduct, mulVec, map_apply, of_apply, map_sum, map_sub, map_mul, Algebra.smul_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm (γ := Fin g), Finset.sum_comm (γ := ι) (α := ι)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm (γ := Fin g)]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun _ _ => by ring
    · refine continuous_of_cover_nhds (s := fun i : Bool => if i then (O : Set X.Q) else Oᶜ) (fun x => (em (x ∈ O)).elim (fun h => ⟨true, s.1.mem_nhds h⟩) fun h =>
        ⟨false, (O.isClosed_of_isOpen s.1).isOpen_compl.mem_nhds h⟩) ?_
      rintro (_ | _)
      · exact continuousOn_const.congr fun x n => dif_neg n
      · exact continuousOn_iff_continuous_restrict.2 (ψ.2.1.congr fun x => (dif_pos (t := fun h => ψ.1 ⟨x, h⟩) x.2).symm)
  funext x
  rw [show cb φ 0 x = 0 by simp [cb]]
  exact (em (x ∈ O)).elim (fun h => congrFun (congrArg Subtype.val this) ⟨x, h⟩) (f.2.1 x)
end ProPGrothendieck.SurfaceGroupOuterActions.C
