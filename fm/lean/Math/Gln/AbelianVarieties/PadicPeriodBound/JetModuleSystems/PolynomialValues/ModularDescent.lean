import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.GenericToModular
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.Rotations

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP MvPolynomial Vl
namespace UltrafilterModuleSystem
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {V : Type} [Fintype V] [DecidableEq V]
  {ι κ ν ν' μ : ExponentialSizeIndexSets b} {e e' r n : BoxSides b V} {ψ : PolynomialModuleFamily R V ν} {ψ' : PolynomialModuleFamily R V ν'} {c : ℝ}
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {u : S.X (ι.mul e.ix)} {F : S.FamilySequence V ι} {θ : PM R V κ ι}
theorem Gd.lay (g : Gd e (u.step c) F) {t : Mat R (ι.mul e'.ix) ((ι.mul e.ix).mul μ)} (q : S.AsymptoticMatrixCondition t) (f : ∀ j, MvPolynomial V (R j) →ₐ[R j] MvPolynomial V (R j))
    (p : ∀ j, μ.ι j → MvPolynomial V (R j)) (m : ∀ j, (ι.ι j × ExponentBox₅ (e.e j)) × μ.ι j → V →₀ ℕ) (h : ∀ j s, f j (monomial (mon s.1.2) 1) * p j s.2 = monomial (m j s) 1)
    (h' : ∀ j y s, t j y s = if y.1 = s.1.1 ∧ mon y.2 = m j s then 1 else 0) : Gd e' ((S.op t (S.cp 1 u)).step c) fun j => (F j).cm (f j) := by
  obtain ⟨w, φ, a, l, k⟩ := g
  have A : ∀ j y s, t j y s = (Matrix.of (fun i s => if i = s.1.1 then monomial (m j s) (1 : R j) else 0) y.1 s).coeff (mon y.2) := fun j y s => by
    by_cases z : y.1 = s.1.1 <;> simp [h', z, coeff_monomial, eq_comm]
  refine ⟨_, φ, cl_op q ((cl_top (negligible_colength_of_zero_columns q fun j => coeffMatrix_eq_zero_of_not_in_box (A j) fun _ _ => rfl)).trans (class_copy_eq_step a)), by rwa [val_op q, UltrafilterModuleSystem.value_step_copy],
    k.mono fun j k => ⟨fun _ _ _ ψ => (value_monomial_layer (A j) (fun _ _ => rfl) inf_le_right).trans_le ((val_mono inf_le_left).trans
      ((Vl.value_copy_le_of_mul (θ := (Vl.gen _ _ _).map (f j)) (p j) fun i s => ?_).trans (k.1 _ (ψ.comp (f j))))), fun _ _ _ _ => k.2 _ _⟩⟩
  by_cases z : i = s.1.1 <;> simp [Vl.gen, z, h]
theorem Gd.up (g : Gd e (u.step c) F) (q : S.AsymptoticMatrixCondition (UltrafilterModuleSystem.bM R ι e' e r)) : Gd e' ((S.op (UltrafilterModuleSystem.bM R ι e' e r) (S.cp 1 u)).step c) F :=
  g.lay q (fun _ => .id _ _) (blk R e r) _ (fun j s => by simp [blk_eq, add_comm]) blockMatrix_apply_ite
theorem Gd.fr (g : Gd e (u.step c) F) (q : S.AsymptoticMatrixCondition (frM R ι e' e r)) : Gd e' ((S.op (frM R ι e' e r) (S.cp 1 u)).step c) fun j => (F j).cm (ex _ (r.e j)) :=
  g.lay q _ (fun _ a => monomial (mon a) 1) (fun j s => mon s.2 + sm (r.e j) (mon s.1.2)) (fun j s => by simp [expand_monomial_one, add_comm]) fun j y s =>
    if_congr (and_congr_right fun _ => ⟨fun h => Finsupp.ext h, fun h v => DFunLike.congr_fun h v⟩) rfl rfl
theorem negligible_colength_vanishing_off_shrunk_box (s : e.HasLittleODegrees θ) : (ι.mul e.ix).Lil fun j => card ((ι.mul e.ix).ι j) - lg (vanishingOnSubmodule (S.M j) fun s : ι.ι j × ExponentBox₅ (e.e j) => ¬∀ v, s.2 v < e.e j v - degreeBoundInVariable θ j v) :=
  ((share (eventually_maxDegree_le_of_small s)).mul ι).2.of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_le_card (S.mass j) _), by
    have := card_le_length_vanishingOnSubmodule (S.mass j) (B := fun s : ι.ι j × ExponentBox₅ (e.e j) => ¬∀ v, s.2 v < e.e j v - degreeBoundInVariable θ j v)
      (f := fun x : ι.ι j × ExponentBox₅ fun v => e.e j v - degreeBoundInVariable θ j v => (x.1, fun v => (x.2 v).castLE (Nat.sub_le _ _))) (fun x y h =>
        Prod.ext (Prod.ext_iff.1 h).1 (_root_.funext fun v => Fin.castLE_injective (Nat.sub_le _ _) (congrFun (Prod.ext_iff.1 h).2 v))) fun a z => z fun v => (a.2 v).2
    simp only [card_prod, card_pi, Fintype.card_fin, Nat.cast_mul] at this ⊢
    linarith⟩)
theorem Gd.op (g : Gd e (u.step c) F) (s : e.HasLittleODegrees θ) (q : S.AsymptoticMatrixCondition (ι := ι.mul e.ix) (κ := κ.mul e.ix) fun j => truncatedMulMatrix _ _ (θ j)) :
    Gd e ((S.op (ι := ι.mul e.ix) (κ := κ.mul e.ix) (fun j => truncatedMulMatrix _ _ (θ j)) u).step c) fun j => (F j).map (θ j) := by
  obtain ⟨w, φ, a, l, k⟩ := g
  refine ⟨_, fun j => φ j * (1 - (card (κ.ι j) - card (ι.ι j)) / card (κ.ι j)), cl_op q ((cl_top (negligible_colength_vanishing_off_shrunk_box s)).trans a), ?_, k.mono fun j k =>
    ⟨fun _ _ _ ψ => (value_map_truncatedMul (degreeOf_le_maxDegree j) inf_le_right).trans_le (Sub.map_mono _ ((val_mono inf_le_left).trans (k.1 _ _))),
      fun _ _ _ _ => (length_map_le₆ _ _).trans ((k.2 _ _).trans_eq ?_)⟩⟩
  · simpa [val_op q] using l.mul (Tendsto.const_sub 1 (sim_of_mul q.sim).symm)
  · have := (κ.pos j).ne'; field_simp; ring
theorem Gd.family_step_rename (g : Gd e (u.step c) F) (γ) : Gd e ((S.ren γ u).step c) fun j => (F j).rn (S.a j) (γ j) :=
  let ⟨_, φ, a, l, k⟩ := g
  ⟨_, φ, cl_rn γ a, l.mono_right (congrArg 𝓝 (LengthPreservingMonotoneMap.hv _ _)).ge, k.mono fun j k => ⟨fun _ _ _ _ => (val_rn _).trans_le (Hom.mono _ (k.1 _ _)),
    fun _ _ _ _ => ((S.a j).lg _ _ _).trans_le (k.2 _ _)⟩⟩
theorem quasiIso_swap₂ : S.AsymptoticMatrixCondition (swM R ι ν μ) := AsymptoticMatrixCondition.equiv (ι := (ι.mul ν).mul μ) (κ := (ι.mul μ).mul ν) fun _ =>
  ⟨fun a => ((a.1.1, a.2), a.1.2), fun a => ((a.1.1, a.2), a.1.2), fun _ => rfl, fun _ => rfl⟩
theorem Gd.cp (g : Gd e (u.step c) F) (ρ : Rg G μ) : Gd (ι := ι.mul μ) e ((S.op (swM R ι e.ix μ) (S.cp ρ u)).step c) fun j =>
    .sup fun m => ((F j).rn (S.a j) (ρ j m)).map ((mx _ fun i => (i, m)).map C) := by
  obtain ⟨w, φ, a, l, k⟩ := g
  refine ⟨_, φ, cl_op quasiIso_swap₂ (class_pi_translate_eq_step_copies ρ a), by rwa [val_op quasiIso_swap₂, UltrafilterModuleSystem.value_step_copy], k.mono fun j k => ⟨fun _ _ _ ψ => (val_mono pi_map_swap_le_iSup).trans (val_iSup fun m =>
    le_iSup_of_le m ((val_cst _).trans_le (Sub.map_mono _ ((val_rn _).trans_le (Hom.mono _ (k.1 _ _)))))), fun _ _ _ ψ => (length_iSup_le_sum _).trans
      ((Finset.sum_le_sum fun m _ => (length_map_le₆ _ _).trans (((S.a j).lg _ _ _).trans_le (k.2 _ ψ))).trans_eq ?_)⟩⟩
  simp; ring
theorem Gd.gr {w : S.SubobjectSequence (ι.mul e.ix)} (a : cl _ w = u.step c) (g : Gd e (u.step c) fun j => .of (w j)) {d} {ρ : Rg G ι} (f : IsConstantOnFibres d ρ) :
    Gd e ((S.gr (ι := ι.mul e.ix) (fun j a => d j a.1) (fun j a => ρ j a.1) u).step c) fun j => .of (gradedTranslateSubmodule (S.a j) (fun a => d j a.1) (fun a => ρ j a.1) (w j)) :=
  let ⟨_, φ, _, l, k⟩ := g
  ⟨_, φ, cl_gr (fun j _ _ => f j _ _) a, l.mono_right (congrArg 𝓝 (LengthPreservingMonotoneMap.hv _ _)).ge, k.mono fun j k => ⟨.rfl,
    fun _ _ _ _ => (sub_length_mono val_gr).trans ((length_graded_over_ring fun _ _ => f j _ _).trans_le (k.2 _ _))⟩⟩
theorem good_constant_family {x : S.X ι} {y} (h : cl ι y = x.step c) : Gd e ((S.cp 1 x).step c) fun j => .cst (y j) :=
  ⟨_, _, class_copy_eq_step h, by rw [UltrafilterModuleSystem.value_step_copy, ← h]; exact cl_val y, .of_forall fun j => ⟨fun _ _ _ ψ => (Vl.value_copy_le_of_mul (θ := 1) (fun a => monomial (mon a) 1) fun i s => by
    simp [Vl.gen, one_apply]).trans_eq (by rw [Val, atM_one, Sub.map_one]; rfl), fun _ _ _ _ => length_copies_eq_card_mul.trans_le (by rw [div_mul_cancel₀ _ (ι.pos j).ne', mul_comm])⟩⟩
theorem mod_of_op (H : Tendsto b.H₀ b.U atTop) (s : e.HasLittleODegrees θ) (q : S.AsymptoticMatrixCondition (ι := ι.mul e.ix) (κ := κ.mul e.ix) fun j => truncatedMulMatrix _ _ (θ j))
    (g : FamilyClassCondition e (S.op (ι := ι.mul e.ix) (κ := κ.mul e.ix) (fun j => truncatedMulMatrix _ _ (θ j)) u)) : S.Mod e u := by
  obtain ⟨r, t⟩ := ex_long (V := V) H
  have h : ∀ j v, (r.mul e).e j v = r.e j v * e.e j v := fun _ _ => rfl
  have q' := quasiIso_mul_matrix (e := r.mul e) (ν := e.ix) (ψ := fun j => Vl.J _ _) (fun ε z => (s ε z).mono fun j a a' i v => (a a' i v).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (r.pos j v))) z.le)) q
  refine ⟨r, _, h, t, fun a v l => fix_of (quasiInvertible_shiftMatrix h t l) fun c => ?_⟩
  obtain ⟨F, g⟩ := g c
  obtain ⟨w, _, p, -, k⟩ := id g
  obtain ⟨y, hy⟩ := cl_surj (u.step c)
  refine ⟨fun j => ((F j).Φ (Vl.J _ _)).comap (atM (Vl.J _ _) (θ j)), (ValLat.eq_of_le_of_val_le ?_ ?_).symm, fun j => Sub.map_le_iff.1 ?_⟩
  · rw [← cl_op (quasiInvertible_blockFamily h) (class_copy_eq_step (cl_comap q ((cl_top (negligible_colength_vanishing_off_shrunk_box s)).trans hy) p.ge)), blockMatrix_eq_cyclic]
    exact cl_mono (k.mono fun j k => (cyc_val _).trans (Sub.map_le_iff.1 ((value_map_truncatedMul (degreeOf_le_maxDegree j) (inf_le_left.trans inf_le_right)).ge.trans
      ((val_mono (Sub.map_le_iff.2 inf_le_right)).trans (k.1 _ _)))))
  · rw [val_op (quasiInvertible_blockFamily h), UltrafilterModuleSystem.value_step_copy, ← val_op q, ← (S.opV _ q').hv, cl, S.op_cls', ← cl_e]
    refine (ValLat.val_mono (cl_mono (.of_forall fun j => ?_))).trans (g.val_Φ (ν := (r.mul e).ix) fun j => Vl.J _ _)
    rw [S.e_mp, OrderIso.apply_symm_apply]; exact Sub.map_le_iff.2 le_rfl
  · have i : ∀ p, Vl.J (R j) ((r.mul e).e j) (MvPolynomial.X v ^ a j) * Vl.J _ _ p = Vl.J _ _ p * Vl.J _ _ (MvPolynomial.X v ^ a j) := fun p => by
      rw [← map_mul, ← map_mul, mul_comm]
    rw [Sub.map_map, ← atM_J (diagonal _), atM_diag, ← atM_hom _ _ i, ← Sub.map_map]
    exact (Sub.map_mono _ (Sub.map_le_iff.2 le_rfl)).trans ((F j).hom _ _ _ i)
theorem mod_of_up (H : Tendsto b.H₀ b.U atTop) (q : S.AsymptoticMatrixCondition (bM R ι e' e r)) (g : FamilyClassCondition e' (S.op (bM R ι e' e r) (S.cp 1 u))) : S.Mod e u := by
  obtain ⟨r₂, t₂⟩ := ex_long (V := V) H
  have h : ∀ j v, ((r₂.mul r).mul e).e j v = (r₂.mul r).e j v * e.e j v := fun _ _ => rfl
  have h₂ : ∀ j v, (r₂.mul r).e j v = r₂.e j v * r.e j v := fun _ _ => rfl
  have t : ∀ v, Tendsto ((r₂.mul r).e · v) b.U atTop := fun v => tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right _ (r.pos j v)) (t₂ v)
  refine ⟨_, _, h, t, fun a v l => fix_of (quasiInvertible_shiftMatrix h t l) fun c => ?_⟩
  obtain ⟨F, g⟩ := g c
  obtain ⟨w, _, p, -, k⟩ := id g
  obtain ⟨y, hy⟩ := cl_surj (u.step c)
  have A : ∀ j y s, bM R ι e' e r j y s = (Matrix.of (fun i s => if i = s.1.1 then monomial (sm (e.e j) (mon s.2) + mon s.1.2) (1 : R j) else 0) y.1 s).coeff (mon y.2) :=
    fun j y s => by by_cases z : y.1 = s.1.1 <;> simp [blockMatrix_apply_ite, z, coeff_monomial, eq_comm]
  have B : (S.op (bM R (ι.mul e.ix) (r₂.mul r) r r₂) (S.cp 1 (S.cp 1 u))) = S.cp 1 u := ext_le fun c => by
    obtain ⟨y, hy⟩ := cl_surj (u.step c)
    refine ⟨?_, by rw [val_op (quasiInvertible_blockFamily h₂), UltrafilterModuleSystem.value_step_copy, UltrafilterModuleSystem.value_step_copy, UltrafilterModuleSystem.value_step_copy]⟩
    rw [← ((good_constant_family hy).bM (quasiInvertible_blockFamily h₂)), ← class_copy_eq_step hy]; exact le_rfl
  refine ⟨_, (ValLat.eq_of_le_of_val_le ?_ ((g.val_Φ (ν := ((r₂.mul r).mul e).ix) fun j => Vl.J _ _).trans_eq ?_)).symm, familyValue_map_shiftMatrix_le F v a⟩
  · rw [← B, ← cl_op (quasiInvertible_blockFamily h) (cl_op (quasiInvertible_blockFamily h₂) (class_copy_eq_step (cl_comap q ((cl_top (negligible_colength_of_zero_columns q fun j => coeffMatrix_eq_zero_of_not_in_box (A j) fun _ _ => rfl)).trans (class_copy_eq_step hy)) p.ge)))]
    refine cl_mono (k.mono fun j k => le_trans ?_ (k.1 _ _))
    generalize hx : (cpS (r.ix.ι j) (y j) ⊓ _) ⊓ Sub.comap (bM R ι e' e r j) (w j) = x
    refine le_trans ?_ (val_mono (x := x.map (bM R ι e' e r j)) (Sub.map_le_iff.2 (hx ▸ inf_le_right)))
    rw [value_monomial_layer (f := fun s => s.1.1) (g := fun s => sm (e.e j) (mon s.2) + mon s.1.2) (A j) (fun _ _ => rfl) (hx ▸ inf_le_left.trans inf_le_right)]
    refine le_trans (le_of_eq ?_) (Sub.map_mono _ (copy_map_oneKronecker_le (wp _ fun c : ExponentBox₅ (r₂.e j) => monomial (sm (e.e j) (sm (r.e j) (mon c))) 1)))
    rw [Sub.map_map, Sub.map_map, blockFamily_eq_functionMatrix h₂]
    refine congrArg (Sub.map · _) (Matrix.ext fun y s => ?_)
    have : sm (e.e j) (mon s.1.2) + mon s.1.1.2 + sm (e.e j) (sm (r.e j) (mon s.2)) = sm (e.e j) (mon (tl (h₂ j) s.1.2 s.2)) + mon s.1.1.2 :=
      Finsupp.ext fun v => by simp [tl]; ring
    rw [mul_functionMatrix, atM_wp, blockMatrix_apply_ite]
    by_cases z : y.1 = s.1.1.1 <;> simp [z, this, coeff_monomial, eq_comm]
  · rw [val_op q, val_op (quasiInvertible_blockFamily h), UltrafilterModuleSystem.value_step_copy, UltrafilterModuleSystem.value_step_copy]
end UltrafilterModuleSystem

end JetModuleSystems
