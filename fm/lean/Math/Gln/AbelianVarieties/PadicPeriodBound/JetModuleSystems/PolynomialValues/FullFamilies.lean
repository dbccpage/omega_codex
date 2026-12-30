import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.ModularToGeneric
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.Rotations
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.BlockInclusion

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
variable {u : S.X (ι.mul e.ix)} {F : S.FamilySequence V ι}
theorem range_rat {L L' : Type} [RkLat L] [RkLat L'] {f : LengthPreservingMonotoneMap L L'} (h : f.Inf) {x : Fil L'} (a : ∀ q : ℚ, ∃ w, f.f w = x.step q) : ∃ y, x = f.fil y := by
  choose g hg using a
  refine fil_of_range h fun c => ⟨⨅ q : {q : ℚ // (q : ℝ) < c}, g q, ?_⟩
  haveI : Nonempty {q : ℚ // (q : ℝ) < c} := let ⟨q, l⟩ := exists_rat_lt c; ⟨⟨q, l⟩⟩
  rw [RkLat.map_iInf_of_directed f.f.monotone (C := 1) (fun x y _ => by rw [f.hv, f.hv, one_mul])
    (Antitone.directed_ge fun q q' l => le_of_map_le_map_of_inf h (by rw [hg, hg]; exact x.anti (Rat.cast_le.2 l)))]
  simp only [hg]
  refine le_antisymm (x.left c ▸ le_iInf₂ fun c' l => ?_) (le_iInf fun q => x.anti q.2.le)
  obtain ⟨q, l, l'⟩ := exists_rat_btwn (show c' < c from l)
  exact (iInf_le _ ⟨q, l'⟩).trans (x.anti l.le)
theorem length_of_map_select {k σ μ : Type} [CommRing k] [Fintype σ] [Fintype μ] {M : FiniteLengthSystem.{0} k} {u U : M.Sub σ} {f : σ × μ → σ} {K : ℝ} (l : card μ ≤ K) (l' : u ≤ U)
    (h : ∀ a, U.map (sel k fun y => f (y, a)) ≤ U) : lg u - lg (u ⊓ (u ⊓ (Sub.pi fun _ : μ => u).comap (sel k f))) ≤ K * (lg U - lg u) := by
  rw [inf_left_idem]
  refine (rel_comap (Z := Sub.pi fun _ : μ => U) fun z hz => ?_).trans ?_
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_selection_iff.1 hz
    exact Sub.mem_pi.2 fun a => h a (Sub.mem_map_selection_iff.2 ⟨x, l' hx, rfl⟩)
  · rw [← Sub.pi_inf, length_pi₂, length_pi₂, inf_eq_right.2 l']
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_sub]
    exact mul_le_mul_of_nonneg_right l (sub_nonneg.2 (sub_length_mono l'))
theorem dn_cl {w : S.SubobjectSequence (ι.mul e.ix)} {k : ℕ → ℕ} (q : S.AsymptoticMatrixCondition (bM R ι e n r))
    (h : (ι.mul e.ix).Lil fun j => k j ^ card V * (lg ((Fm.of (w j)).Φ (CyclicPolynomialModule _ (e.e j))) - lg (w j))) (lr : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, r.e j v ≤ k j) :
    cl _ w ≤ (S.opV _ q).f ((um (S.U _) (S.U _) fun j => S.cpV _ r.ix j ((1 : Rg G r.ix) j)).f (cl (ι.mul n.ix) fun j => (Fm.of (w j)).Φ (J _ _))) := by
  rw [copies_one_class, cl.eq_1 ((ι.mul n.ix).mul r.ix), S.op_cls', ← cl_e]
  simp only [S.e_mp, OrderIso.apply_symm_apply]
  refine le_trans ?_ ((cl_top (negligible_colength_of_zero_rows q fun j a h => h)).ge.trans (cl_mono (.of_forall fun j => dn_le (n.pos j) (blockMatrix_apply_ite j))))
  refine cl_le_iff.2 (h.of_le (lr.mono fun j lr => ⟨sub_nonneg.2 (sub_length_mono inf_le_left), ?_⟩))
  refine length_of_map_select (μ := ExponentBox₅ (r.e j)) ?_ (le_values_cyclicModule (e.pos j)) fun a => (Fm.of (w j)).map_select_rotation_le (e.pos j) (sm (n.e j) (mon a))
  simp only [card_pi, Fintype.card_fin]
  exact_mod_cast Finset.prod_le_pow_card _ _ _ fun v _ => lr v
theorem FamilyClassCondition.down (g : FamilyClassCondition e u) : ∀ᶠ k in Slow b, ∀ e₀ r : BoxSides b V, (∀ᶠ j in (b.U : Filter ℕ), ∀ v, r.e j v ≤ k j) → S.AsymptoticMatrixCondition (bM R ι e e₀ r) →
    ∃ u₀, u = S.op (bM R ι e e₀ r) (S.cp 1 u₀) := by
  choose w p g using fun c : ℚ => (g c).choose_spec.own
  let U : ℚ → S.SubobjectSequence (ι.mul e.ix) := fun c j => (Fm.of (w c j)).Φ (CyclicPolynomialModule _ _)
  have l : ∀ c j, w c j ≤ U c j := fun c j => le_values_cyclicModule (e.pos j)
  have t : ∀ c, (ι.mul e.ix).Lil fun j => lg (U c j) - lg (w c j) := fun c => (cl_le_iff.1 (ValLat.eq_of_le_of_val_le (cl_mono (.of_forall (l c)))
    (((g c).val_Φ (ν := e.ix) fun j => CyclicPolynomialModule _ _).trans_eq (congrArg _ (p c).symm))).ge).congr fun j => by rw [inf_eq_right.2 (l c j)]
  filter_upwards [eventually_countable_forall.2 fun c => slow_lim (C := fun _ _ => Unit)
    (fun k j _ => k ^ card V * (lg (U c j) - lg (w c j)) / card ((ι.mul e.ix).ι j)) fun k _ => Lil.littleO_const_mul (t c) _] with k hk e₀ r lr q
  rw [S.op_eq q]
  refine range_rat (f := (S.opV _ q).comp (um _ _ _)) (fun x y => (congrArg _ (S.cpN_inf x y)).trans (S.op_inf _ _ _ _)) fun c =>
    ⟨cl (ι.mul e₀.ix) fun j => (Fm.of (w c j)).Φ (J _ _), (ValLat.eq_of_le_of_val_le ?_ ((LengthPreservingMonotoneMap.hv _ _).trans_le ((g c).val_Φ (ν := e₀.ix) _))).symm⟩
  exact (p c).ge.trans (dn_cl q (hk c fun _ => ()) lr)
section
variable {ψ : ∀ j, μ.ι j → PolynomialModuleStructure V (R j) (ν.ι j)} {P P' : ∀ j, μ.ι j → (S.M j).Sub (ι.ι j × ν.ι j)}
theorem class_pi_eq_productClass {P : ∀ j, μ.ι j → (S.M j).Sub (ι.ι j)} : cl (ι.mul μ) (fun j => Sub.pi (P j)) = S.pl fun j q => S.e.symm (P j q) := by
  rw [pl, ← cl_e]; simp only [S.e_pi', OrderIso.apply_symm_apply]
theorem Gd.pi_val {a} (g : Gd e a F) (l : ∀ᶠ j in (b.U : Filter ℕ), ∀ q, (F j).IsLeadingTermSubmodule (e.e j) (ψ j q) (P j q)) :
    val (cl ((ι.mul ν).mul μ) fun j => Sub.pi (P j)) ≤ val a := by
  obtain ⟨_, f, _, t, k⟩ := g
  refine val_cl_le t ?_
  filter_upwards [k, l] with j k l
  rw [length_pi₂]
  refine (Finset.sum_le_sum fun q _ => (l q).length_le_of_leadingTerms (S.a j) k.2).trans_eq ?_
  simp; ring
theorem Gd.pi_le {a} (g : Gd e a F) (l : ∀ᶠ j in (b.U : Filter ℕ), ∀ q, (F j).IsLeadingTermSubmodule (e.e j) (ψ j q) (P j q)) (l' : ∀ᶠ j in (b.U : Filter ℕ), ∀ q, (F j).IsLeadingTermSubmodule (e.e j) (ψ j q) (P' j q))
    (h : val a ≤ val (cl ((ι.mul ν).mul μ) fun j => Sub.pi (P j))) : (cl ((ι.mul ν).mul μ) fun j => Sub.pi (P' j)) ≤ cl ((ι.mul ν).mul μ) fun j => Sub.pi (P j) :=
  (cl_mono (y' := fun j => Sub.pi fun q => P j q ⊔ P' j q) (.of_forall fun _ => Sub.pi_mono fun _ => le_sup_right)).trans_eq
    (ValLat.eq_of_le_of_val_le (cl_mono (.of_forall fun _ => Sub.pi_mono fun _ => le_sup_left))
      ((g.pi_val ((l.and l').mono fun _ l q => (l.1 q).sup (l.2 q))).trans h)).symm
theorem FamilyClassCondition.all (h : FamilyClassCondition e u) (g : Gd e (u.step c) F) (ψ : ∀ j, μ.ι j → PolynomialModuleStructure V (R j) (ν.ι j)) : ∃ P : ∀ j, μ.ι j → (S.M j).Sub (ι.ι j × ν.ι j),
    (∀ᶠ j in (b.U : Filter ℕ), ∀ q, (F j).IsLeadingTermSubmodule (e.e j) (ψ j q) (P j q)) ∧ val (u.step c) ≤ val (cl ((ι.mul ν).mul μ) fun j => Sub.pi (P j)) ∧
      ∀ q : ∀ j, μ.ι j, (cl (ι.mul ν) fun j => P j (q j)) = (S.vl e (fun j => ψ j (q j)) u).step c := by
  obtain ⟨w, f, p, t, k⟩ := id g
  have l := k.mono fun j k q => (familyRelation_values (ψ := ψ j q)).mono le_rfl k.1
  have a : ∀ j q, lg (w j) / card ((ι.mul e.ix).ι j) ≤ lg (vlS (ψ j q) (w j)) / card ((ι.mul ν).ι j) := fun j q => by
    rw [div_le_div_iff₀ (ExponentialSizeIndexSets.pos _ j) (ExponentialSizeIndexSets.pos _ j), card_prod, card_prod, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left (card_mul_length_le_card_box_mul_length_values (ψ := ψ j q) (u := w j) (S.a j)) (ι.pos j).le]
  refine ⟨_, l, p ▸ le_of_tendsto_of_tendsto' (cl_val w) (cl_val _) fun j => ?_, fun q => ValLat.eq_of_le_of_val_le
    (h.le g (l.mono fun j l => ⟨_, l _⟩)) (h.vv.trans_le (p ▸ le_of_tendsto_of_tendsto' (cl_val w) (cl_val _) fun j => a j _))⟩
  rw [length_pi₂, card_prod ((ι.mul ν).ι j), Nat.cast_mul, ← div_div, le_div_iff₀' (μ.pos j), Finset.sum_div]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun q _ => a j q
end
theorem pieces_of_steps (hP : S.DirectSumLaws) {x : S.X (ι.mul μ)} {y : (∀ j, μ.ι j) → S.X ι} (h : ∀ c, ∃ P : ∀ j, μ.ι j → (S.M j).Sub (ι.ι j),
    cl (ι.mul μ) (fun j => Sub.pi (P j)) = x.step c ∧ ∀ q : ∀ j, μ.ι j, (cl ι fun j => P j (q j)) = (y q).step c) : S.IsDirectSumOfPieces x y := by
  choose P p k using h
  simp only [class_pi_eq_productClass] at p
  have g : (um (S.U _) (S.U _) (S.gV ι fun j q => equivFin _ q)).fil x = x := Fil.ext (_root_.funext fun c => by
    rw [LengthPreservingMonotoneMap.fil_step, ← p, pl, ultraproductMap_class]; simp only [blockGraded_pi])
  obtain ⟨y', z, ui, rfl, d⟩ := (hP.ex x (fun j q => equivFin _ q) fun j => Fin.val_injective.comp (equivFin _).injective).2 g
  refine ⟨z, ui, rfl, ?_⟩
  have a₁ : ∀ a : ℝ, S.pl (fun j q => (z j q).step a) ≤ S.pl fun j q => S.e.symm (P a j q) := fun a => (cls_le_lim _ ui a).trans (p a).ge
  have a₂ : ∀ a' a : ℝ, a' < a → S.pl (fun j q => S.e.symm (P a j q)) ≤ S.pl fun j q => (z j q).step a' := fun a' a l => (p a).le.trans (lim_le_cls _ ui l)
  filter_upwards [d, most_rat fun a' a l => (productClass_le_iff.1 (a₁ a)).and (productClass_le_iff.1 (a₂ a' a l))] with q d m
  exact ⟨d.1, le_antisymm (le_of_rat (fun _ _ => lim_le_cls _ d.1) fun a' a l => (m a' a l).1.trans ((k a q).le.trans ((y q).anti l.le)))
    (le_of_rat (fun _ _ l => (y q).anti l.le) fun a' a l => (k a q).ge.trans ((m a' a l).2.trans (cls_le_lim _ d.1 _)))⟩
theorem quasiInvertible_associator : S.AsymptoticMatrixCondition (ι := ι.mul (ν.mul μ)) (κ := (ι.mul ν).mul μ) fun _ => mx _ fun a => ((a.1, a.2.1), a.2.2) :=
  AsymptoticMatrixCondition.equiv (ι := ι.mul (ν.mul μ)) (κ := (ι.mul ν).mul μ) fun _ => (Equiv.prodAssoc _ _ _).symm
variable (e ψ) in
def Fu (u : S.X (ι.mul e.ix)) : Prop := FamilyClassCondition e u ∧ ∀ c : ℚ, ∃ F, Gd e (u.step c) F ∧ (cl (ι.mul ν) fun j => (F j).Φ (ψ j)) = (S.vl e ψ u).step c
theorem FamilyClassCondition.fu (h : FamilyClassCondition e u) (k : ∀ c : ℚ, ∃ F, Gd e (u.step c) F ∧ val (u.step c) ≤ val (cl (ι.mul ν) fun j => (F j).Φ (ψ j))) : Fu e ψ u :=
  ⟨h, fun c => let ⟨F, g, l⟩ := k c; ⟨F, g, ValLat.eq_of_le_of_val_le (h.le g (.of_forall fun _ => ⟨0, Fm.familyRelation_self⟩)) (h.vv.trans_le l)⟩⟩
end UltrafilterModuleSystem

end JetModuleSystems
