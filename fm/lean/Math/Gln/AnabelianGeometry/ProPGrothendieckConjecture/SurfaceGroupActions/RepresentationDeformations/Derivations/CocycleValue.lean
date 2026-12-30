import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.RationalRelations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.TensorProduct

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
theorem cv_comp_mulAut {G A : Type} [Group G] [AddCommGroup A] {g : ℕ} (c : G → G → A) (t : MulAut G) (a b : Fin g → G) :
    cv (fun x y => c (t x) (t y)) a b = cv c (t ∘ a) (t ∘ b) := by
  have e : cm (t ∘ a) (t ∘ b) = t ∘ cm a b := funext fun i => by simp [cm]
  simp only [cv, pf, e, map_list_prod, List.map_take, List.map_ofFn, Function.comp_apply, map_mul]
theorem ka (an : LogarithmConvergenceBounds) (cc : SecondCohomologyAction) : OperatorOnTwoVariableFunctions := by
  intro p _ X w ν T O c κ _ u v nt o oO h
  refine ⟨operator_apply_mul_eq_sum_leibniz an nt o oO h, ?_⟩
  rintro rfl d
  obtain ⟨_, ρ, φ, t, -, e, -⟩ := ((an p X).2 O c oO).2.2
  obtain ⟨c, c1, c2⟩ := exists_tensor_combination_leibniz nt o t fun k => ⟨e _ (h k).1, e _ (h k).2⟩
  have l : ∀ c, cv (kaG φ c) X.a X.b = kaP (fun i => cv (fun x y => φ i.1 x * φ i.2 y) X.a X.b) c := fun c => by
    simp only [cv, kaG, kaP, Finset.sum_smul, add_smul, sub_smul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_comm
  rw [← c2, l, rational_relation_mulVec_of_stable nt (continuous_tensor_square_rep t) (continuous_characterMatrixRep_inv X.con.2.1) (fun c s => IsTrivialActionTwoCocycle (kaG φ c) ∧ cv (kaG φ c) X.a X.b = s ()) (fun e c s m => ?_) _ 1
    (fun c s m => by rw [← l, m.2]; simp [kaP]) (c' := fun _ => cv (kaG φ c) X.a X.b) ⟨c1 ▸ d, rfl⟩]
  · simp [kaP, mulVec, dotProduct, (tensorDerivation_characterMatrixRep nt X.con.2.1).2]
  rw [funext₂ (tensor_combination_mulVec_eq_action t e c)]
  refine ⟨fun x y z => by simpa only [map_mul] using m.1 _ _ _, ?_⟩
  rw [cv_comp_mulAut, cc p X (kaG φ c) (continuous_finsetSum _ fun i _ => (((t.2 i.1).1.comp continuous_fst).mul ((t.2 i.2).1.comp continuous_snd)).smul continuous_const) m.1, m.2, map_inv]
  exact (Fintype.sum_unique fun _ : Unit => _).symm
end ProPGrothendieck.SurfaceGroupOuterActions.B
