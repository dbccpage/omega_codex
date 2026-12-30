import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.Families
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FixedRepresentatives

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
variable (S) in
abbrev SubobjectSequence (ι : ExponentialSizeIndexSets b) := ∀ j, (S.M j).Sub (ι.ι j)
variable (ι) in
def cl (y : S.SubobjectSequence ι) : S.N ι := (S.U ι).cls fun j => S.e.symm (y j)
section
variable {y y' : S.SubobjectSequence ι} {x : S.X ι}
theorem cl_e (s) : cl ι (fun j => S.e (s j)) = (S.U ι).cls s := congrArg _ (funext fun _ => S.e.symm_apply_apply _)
theorem cl_surj (a : S.N ι) : ∃ y, cl ι y = a := let ⟨s, h⟩ := (S.U ι).surj a; ⟨_, (cl_e s).trans h⟩
theorem cl_mono (h : ∀ᶠ j in (b.U : Filter ℕ), y j ≤ y' j) : cl ι y ≤ cl ι y' := cls_mono _ (h.mono fun _ a => S.e.symm.monotone a)
theorem cl_inf : cl ι (fun j => y j ⊓ y' j) = cl ι y ⊓ cl ι y' :=
  (congrArg _ (funext fun _ => S.e.symm.map_inf _ _)).trans (InfHomClass.map_inf (S.U ι).cls _ _)
theorem cl_val (y : S.SubobjectSequence ι) : Tendsto (fun j => lg (y j) / card (ι.ι j)) b.U (𝓝 (val (cl ι y))) :=
  ((S.U ι).tendsto_val _).congr fun j => by rw [S.val_e, OrderIso.apply_symm_apply, div_eq_inv_mul]
theorem cl_le_iff : cl ι y ≤ cl ι y' ↔ ι.Lil fun j => lg (y j) - lg (y j ⊓ y' j) := S.cls_le_iff.trans (tendsto_congr fun j => by
  simp only [OrderIso.apply_symm_apply]; congr 1; linarith [length_modular₂ (y j) (y' j)])
theorem cl_op {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (h : cl ι y = x.step c) : cl κ (fun j => (y j).map (θ j)) = (S.op θ x).step c := by
  rw [S.op_step q x h, ← cl_e]; simp only [S.e_mp, OrderIso.apply_symm_apply]
theorem class_pi_translate_eq_step_copies (ρ : Rg G ν) (h : cl ι y = x.step c) : cl (ι.mul ν) (fun j => Sub.pi fun q => rnR (S.a j) (ρ j q) (y j)) = (S.cp ρ x).step c := by
  rw [S.step_copies_eq_class ρ x h, ← cl_e]; simp only [S.copies_apply_eq_pi, OrderIso.apply_symm_apply]
theorem copies_one_class : (um (S.U ι) (S.U _) fun j => S.cpV ι ν j ((1 : Rg G ν) j)).f (cl ι y) = cl (ι.mul ν) fun j => cpS _ (y j) := by
  rw [cl, ultraproductMap_class, ← cl_e]; simp only [S.embed_copies_one_eq_pi, OrderIso.apply_symm_apply]
theorem class_copy_eq_step (h : cl ι y = x.step c) : cl (ι.mul ν) (fun j => cpS _ (y j)) = (S.cp 1 x).step c := copies_one_class.symm.trans (congrArg _ h)
theorem cl_rn (g) (h : cl ι y = x.step c) : cl ι (fun j => rnR (S.a j) (g j) (y j)) = (S.ren g x).step c := by
  rw [S.step_rename_eq_class g x h, ← cl_e]; simp only [S.e_rn, OrderIso.apply_symm_apply]
theorem cl_gr {d ρ} (f : IsConstantOnFibres d ρ) (h : cl ι y = x.step c) : cl ι (fun j => gradedTranslateSubmodule (S.a j) (d j) (ρ j) (y j)) = (S.gr d ρ x).step c := by
  rw [S.gr_step d ρ x h, ← cl_e]; simp only [fun j z => S.e_gr (d j) (ρ j) z (f j), OrderIso.apply_symm_apply]
theorem val_op {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) : val ((S.op θ x).step c) = val (x.step c) := by rw [S.op_eq q]; exact LengthPreservingMonotoneMap.hv _ _
theorem value_step_copy (ρ : Rg G ν) : val ((S.cp ρ x).step c) = val (x.step c) := LengthPreservingMonotoneMap.hv _ _
theorem ext_le {x' : S.X ι} (h : ∀ c, x.step c ≤ x'.step c ∧ val (x'.step c) ≤ val (x.step c)) : x = x' :=
  Fil.ext (funext fun c => ValLat.eq_of_le_of_val_le (h c).1 (h c).2)
theorem cl_top (h : ι.Lil fun j => card (ι.ι j) - lg (y j)) : cl ι (fun j => y' j ⊓ y j) = cl ι y' := le_antisymm (cl_mono (.of_forall fun _ => inf_le_left))
  (cl_le_iff.2 (h.of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_mono inf_le_left), by
    rw [inf_left_idem]; linarith [length_modular₂ (y' j) (y j), sub_length_le_card (S.mass j) (y' j ⊔ y j)]⟩)))
theorem negligible_colength_of_zero_columns {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) {B : ∀ j, ι.ι j → Prop} (h : ∀ j a, B j a → ∀ a', θ j a' a = 0) :
    ι.Lil fun j => card (ι.ι j) - lg (vanishingOnSubmodule (S.M j) (B j)) := (AsymptoticMatrixCondition.iff.1 q).2.of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_le_card (S.mass j) _), by
  classical
  rw [S.rk_eq]
  refine sub_le_sub_left ((sub_length_mono ?_).trans (length_map_le₆ (θ j) _)) _
  rintro _ ⟨z, -, rfl⟩
  exact ⟨fun a => if B j a then 0 else z a, mem_vanishingOnSubmodule.2 fun a l => if_pos l, funext fun a' => Finset.sum_congr rfl fun a _ => by
    by_cases u : B j a <;> simp [u, h j a]⟩⟩)
theorem negligible_colength_of_zero_rows {θ : Mat R ι κ} (q : S.AsymptoticMatrixCondition θ) {B : ∀ j, ι.ι j → Prop} (h : ∀ j a, B j a → ∀ a', θ j a a' = 0) :
    ι.Lil fun j => card (ι.ι j) - lg (vanishingOnSubmodule (S.M j) (B j)) := (q.sim.symm.isNegligibleSize q).of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_le_card (S.mass j) _), by
  have : S.rk (θ j) ≤ lg (vanishingOnSubmodule (S.M j) (B j)) := (S.rk_eq (θ j)).trans_le <| sub_length_mono (by
    rintro _ ⟨z, -, rfl⟩; exact mem_vanishingOnSubmodule.2 fun a l => Finset.sum_eq_zero fun _ _ => by rw [h j a l, _root_.zero_smul])
  linarith [(S.rk_le (θ j)).1]⟩)
theorem cl_comap {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (h : cl ι y = x.step c) {z : S.SubobjectSequence κ} (h' : (S.op θ x).step c ≤ cl κ z) :
    cl ι (fun j => y j ⊓ (z j).comap (θ j)) = x.step c := by
  rw [← cl_op q h] at h'
  refine (le_antisymm (cl_mono (.of_forall fun _ => inf_le_left)) (cl_le_iff.2 ((q.sim.isNegligibleSize (cl_le_iff.1 h')).congr fun j => ?_))).trans h
  have a := length_eq_map_add_ker (θ j) (y j ⊓ (z j).comap (θ j))
  rw [Sub.map_inf_comap, inf_assoc, ← Sub.comap_inf, inf_bot_eq] at a
  rw [inf_left_idem]; linarith [length_eq_map_add_ker (θ j) (y j)]
theorem val_cl_le {f : ℕ → ℝ} (t : Tendsto f b.U (𝓝 c)) (h : ∀ᶠ j in (b.U : Filter ℕ), lg (y j) ≤ f j * card (ι.ι j)) : val (cl ι y) ≤ c :=
  le_of_tendsto_of_tendsto (cl_val y) t (h.mono fun j a => (div_le_iff₀ (ι.pos j)).2 a)
end
variable (S V) in
abbrev FamilySequence (ι : ExponentialSizeIndexSets b) := ∀ j, Fm V (ι.ι j) (S.M j)
variable (e) in
def Gd (a : S.N (ι.mul e.ix)) (F : S.FamilySequence V ι) : Prop := ∃ (w : S.SubobjectSequence (ι.mul e.ix)) (f : ℕ → ℝ), cl _ w = a ∧ Tendsto f b.U (𝓝 (val a)) ∧
  ∀ᶠ j in (b.U : Filter ℕ), (Fm.of (w j)).FamilyLe₂ (F j) ∧ (F j).Rk (f j * card (ι.ι j))
variable (e) in
def FamilyClassCondition (u : S.X (ι.mul e.ix)) : Prop := ∀ c, ∃ F, Gd e (u.step c) F
variable {a : S.N (ι.mul e.ix)} {F : S.FamilySequence V ι} {u : S.X (ι.mul e.ix)} {P : S.SubobjectSequence (ι.mul ν)}
theorem Gd.val_le (h : Gd e a F) (l : ∀ᶠ j in (b.U : Filter ℕ), ∃ m, (F j).IsLeadingTermSubmodule m (ψ j) (P j)) : val (cl _ P) ≤ val a :=
  let ⟨_, _, _, t, k⟩ := h
  val_cl_le t ((k.and l).mono fun j ⟨k, _, l⟩ => (l.length_le_of_leadingTerms (S.a j) k.2).trans_eq (by rw [card_prod, Nat.cast_mul, mul_assoc]))
theorem Gd.val_Φ (h : Gd e a F) (ψ : PolynomialModuleFamily R V ν) : val (cl (ι.mul ν) fun j => (F j).Φ (ψ j)) ≤ val a := h.val_le (.of_forall fun _ => ⟨0, Fm.familyRelation_self⟩)
theorem Gd.own (h : Gd e a F) : ∃ w : S.SubobjectSequence (ι.mul e.ix), cl _ w = a ∧ Gd e a fun j => .of (w j) :=
  let ⟨w, f, p, t, k⟩ := h
  ⟨w, p, w, f, p, t, k.mono fun _ k => ⟨.rfl, fun _ _ _ _ => (sub_length_mono (k.1 _ _)).trans (k.2 _ _)⟩⟩
theorem quasiInvertible_tau : S.AsymptoticMatrixCondition (ι := (ι.mul e.ix).mul ν) (κ := (ι.mul ν).mul e.ix) fun j => tau _ _ (ψ j) :=
  .left (.of_eq (.of_forall fun j => by simp only [card_prod]; ring)) (.of_forall fun _ => tau_left _)
theorem Gd.step (h : Gd e (u.step c) F) : ∃ P : S.SubobjectSequence (ι.mul ν), (∀ᶠ j in (b.U : Filter ℕ), (F j).IsLeadingTermSubmodule (e.e j) (ψ j) (P j)) ∧
    (um (S.U _) (S.U _) fun j => S.cpV _ e.ix j ((1 : Rg G e.ix) j)).f (cl _ P) = (S.gr (ι := (ι.mul ν).mul e.ix) (fun _ a => lex a.2) 1
      (S.op (ι := (ι.mul e.ix).mul ν) (fun j => tau _ _ (ψ j)) (S.cp 1 u))).step c := by
  obtain ⟨w, f, p, t, k⟩ := id h
  have l := k.mono fun j k => (familyRelation_values (ψ := ψ j)).mono le_rfl k.1
  refine ⟨fun j => vlS (ψ j) (w j), l, (ValLat.eq_of_le_of_val_le ?_ ?_).symm⟩
  · rw [← cl_gr (fun _ _ _ _ => rfl) (cl_op quasiInvertible_tau (class_copy_eq_step p)), copies_one_class]; exact cl_mono (.of_forall fun _ => gr_le)
  · exact (LengthPreservingMonotoneMap.hv _ _).trans_le ((h.val_le (l.mono fun _ l => ⟨_, l⟩)).trans_eq ((LengthPreservingMonotoneMap.hv _ _).trans ((val_op quasiInvertible_tau).trans (value_step_copy _))).symm)
theorem FamilyClassCondition.isVal (h : FamilyClassCondition e u) : S.IsVal e ψ u (S.vl e ψ u) := by
  have : ∃ y, S.IsVal e ψ u y := fil_of_range S.cpN_inf fun c => let ⟨_, g⟩ := h c; let ⟨_, _, g⟩ := g.step (ψ := ψ); ⟨_, g⟩
  rw [vl, dif_pos this]; exact this.choose_spec
theorem FamilyClassCondition.vv (h : FamilyClassCondition e u) : val ((S.vl e ψ u).step c) = val (u.step c) :=
  (value_step_copy _).symm.trans ((congrArg (fun x => val (Fil.step x c)) h.isVal).symm.trans ((LengthPreservingMonotoneMap.hv _ _).trans ((val_op quasiInvertible_tau).trans (value_step_copy _))))
theorem FamilyClassCondition.ex (h : FamilyClassCondition e u) (g : Gd e (u.step c) F) (ψ : PolynomialModuleFamily R V ν) :
    ∃ P : S.SubobjectSequence (ι.mul ν), (∀ᶠ j in (b.U : Filter ℕ), (F j).IsLeadingTermSubmodule (e.e j) (ψ j) (P j)) ∧ cl _ P = (S.vl e ψ u).step c :=
  let ⟨P, l, k⟩ := g.step (ψ := ψ); ⟨P, l, inj_of_inf S.cpN_inf (k.trans (congrArg (Fil.step · c) h.isVal))⟩
theorem FamilyClassCondition.le (h : FamilyClassCondition e u) (g : Gd e (u.step c) F) (l : ∀ᶠ j in (b.U : Filter ℕ), ∃ m, (F j).IsLeadingTermSubmodule m (ψ j) (P j)) : cl _ P ≤ (S.vl e ψ u).step c := by
  obtain ⟨P', l', k⟩ := h.ex g ψ
  refine (cl_mono (y' := fun j => P' j ⊔ P j) (.of_forall fun _ => le_sup_right)).trans_eq (Eq.trans (ValLat.eq_of_le_of_val_le
    (cl_mono (.of_forall fun _ => le_sup_left)) ?_).symm k)
  rw [k, h.vv]
  exact g.val_le ((l.and l').mono fun j ⟨⟨m, l⟩, l'⟩ => ⟨e.e j ⊔ m, (l'.le le_sup_left).sup (l.le le_sup_right)⟩)
theorem FamilyClassCondition.eq (h : FamilyClassCondition e u) {y : S.X (ι.mul ν)} (k : ∀ c : ℚ, ValLat.val (u.step c) ≤ ValLat.val (y.step c) ∧ ∃ F P, Gd e (u.step c) F ∧ y.step c ≤ cl _ P ∧
    ∀ᶠ j in (b.U : Filter ℕ), ∃ m, (F j).IsLeadingTermSubmodule m (ψ j) (P j)) : S.vl e ψ u = y := fil_rat fun c =>
  let ⟨v, _, _, g, p, l⟩ := k c
  (ValLat.eq_of_le_of_val_le (p.trans (h.le g l)) (h.vv.trans_le v)).symm
theorem Gd.full (g : Gd e (u.step c) F) {w : Mat R ν μ} (q : S.AsymptoticMatrixCondition (ι := (ι.mul e.ix).mul μ) (κ := ι.mul ν) fun j => cyc _ _ (ψ j) (w j)) :
    (S.op (ι := (ι.mul e.ix).mul μ) (κ := ι.mul ν) (fun j => cyc _ _ (ψ j) (w j)) (S.cp 1 u)).step c = cl (ι.mul ν) fun j => (F j).Φ (ψ j) := by
  refine ValLat.eq_of_le_of_val_le ?_ ((g.val_Φ ψ).trans_eq ((val_op q).trans (value_step_copy _)).symm)
  obtain ⟨_, _, p, _, k⟩ := g
  rw [← cl_op q (class_copy_eq_step p)]
  exact cl_mono (k.mono fun _ k => (cyc_val _).trans (k.1 _ _))
end UltrafilterModuleSystem

end JetModuleSystems
