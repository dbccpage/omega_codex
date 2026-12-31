import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions.Combinatorics
noncomputable section
open scoped Classical TensorProduct
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.DualOperator
open Ch _root_.ArtinAllFields.Cx Lc
attribute [-simp] coe_units_inv
open EndAndLeviPositions
variable {p N N' : ℕ} {K B B' : Type} [CommRing B] [CommRing B'] [Field K] (h : N = N')

def rv : Fin N' ≃ Fin N := (finCongr h.symm).trans Fin.revPerm
@[simp] theorem rv_eq_rev (h : N = N) (i) : rv h i = i.rev := rfl
theorem val_reverseIndex (i) : (rv h i).1 = N - (i + 1) := rfl

def dl : GL (Fin N) B →* GL (Fin N') B := (Units.map (reindexAlgEquiv B B (rv h).symm).toMonoidHom).comp inverseTranspose₇
theorem val_groupDual (g : GL (Fin N) B) (i j) : (dl h g).val i j = g⁻¹.val (rv h j) (rv h i) := rfl
theorem val_groupDual_inv (g : GL (Fin N) B) (i j) : (dl h g)⁻¹.val i j = g.val (rv h j) (rv h i) := rfl
@[simp] theorem groupDual_groupDual (h' : N' = N) (g : GL (Fin N) B) : dl h' (dl h g) = g := by subst h; ext; simp [val_groupDual, val_groupDual_inv]
theorem groupDual_surjective : Surjective (dl (B := B) h) := fun g => ⟨_, groupDual_groupDual h.symm h g⟩
theorem map_groupDual (f : B →+* B') (g : GL (Fin N) B) : GeneralLinearGroup.map f (dl h g) = dl h (g.map f) := Units.ext rfl
theorem dl_invT_comm (g : GL (Fin N) B) : dl h (inverseTranspose₇ g) = inverseTranspose₇ (dl h g) := Units.ext rfl
@[simp] theorem det_groupDual (g : GL (Fin N) B) : GeneralLinearGroup.det (dl h g) = g.det⁻¹ :=
  Eq.trans (b := (inverseTranspose₇ g).det) (Units.ext (det_submatrix_equiv_self (rv h) (inverseTranspose₇ g).val)) (det_inverseTranspose g)
@[fun_prop] theorem continuous_groupDual [TopologicalSpace B] [IsTopologicalRing B] : Continuous (dl (B := B) h) :=
  continuous_of_val (Units.continuous_coe_inv.matrix_transpose.matrix_submatrix (rv h) (rv h))

theorem dotProduct_groupDual_mulVec (g : GL (Fin N) B) (x y) : (dl h g).val *ᵥ x ⬝ᵥ (g.val *ᵥ y) ∘ rv h = x ⬝ᵥ y ∘ rv h := by
  rw [show (dl h g).val = g⁻¹.valᵀ.submatrix (rv h) (rv h) from rfl, submatrix_mulVec_equiv, comp_equiv_dotProduct_comp_equiv, mulVec_transpose,
    ← dotProduct_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec, comp_equiv_symm_dotProduct]

theorem dot_comm (x : _ → B) (y) : x ⬝ᵥ y ∘ rv h = y ⬝ᵥ x ∘ rv h.symm := by subst h; rw [← comp_equiv_symm_dotProduct, dotProduct_comm]; rfl

def perp (F : CoordSubspace K N) : CoordSubspace K N' := ann (F.map (LinearEquiv.funCongrLeft K K (rv h)).toLinearMap)
variable {F G : CoordSubspace K N}
theorem mem_perp {h : N = N'} {x} : x ∈ perp h F ↔ ∀ y ∈ F, x ⬝ᵥ y ∘ rv h = 0 := mem_ann.trans Set.forall_mem_image
theorem finrank_perp (F : CoordSubspace K N) : Module.finrank K F + Module.finrank K (perp h F) = N' := by
  rw [← (LinearEquiv.funCongrLeft K K (rv h)).finrank_map_eq F]; exact finrank_ann _
theorem perp_anti (l : F ≤ G) : perp h G ≤ perp h F := fun _ m => mem_perp.2 fun y k => mem_perp.1 m y (l k)
@[simp] theorem perp_perp (h' : N' = N) (F : CoordSubspace K N) : perp h' (perp h F) = F :=
  (Submodule.eq_of_le_of_finrank_eq (fun x m => mem_perp.2 fun y k => (dot_comm ..).trans (mem_perp.1 k x m))
    (by have := finrank_perp h F; have := finrank_perp h' (perp h F); omega)).symm
theorem perp_inj : Injective (perp (K := K) h) := LeftInverse.injective (perp_perp h h.symm)
theorem perp_surj : Surjective (perp (K := K) h) := fun g => ⟨_, perp_perp h.symm h g⟩
theorem perp_bot : perp h (⊥ : CoordSubspace K N) = ⊤ := top_unique fun _ _ => by simp [mem_perp]
@[simp] theorem perp_eq_top : perp h F = ⊤ ↔ F = ⊥ := (perp_inj h).eq_iff' (perp_bot h)
@[simp] theorem perp_eq_bot : perp h F = ⊥ ↔ F = ⊤ := by rw [← perp_eq_top h.symm, perp_perp]
theorem perp_move (γ : GeneralLinearOver K N) (F) : perp h (CoordSubspace.move γ F) = CoordSubspace.move (dl h γ) (perp h F) := by
  ext x
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 (dl h γ).isUnit x
  refine .trans ?_ (mulVec_injective_iff_isUnit.2 (dl h γ).isUnit).mem_set_image.symm
  simp [mem_perp, dotProduct_groupDual_mulVec]

@[simps] def vx (v : SubspaceFlagVertex K N) : SubspaceFlagVertex K N' :=
  ⟨dl h v.g, perp h '' v.fl, by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ -; exact (v.chain.total hb ha).imp (perp_anti h) (perp_anti h)⟩
@[simp] theorem vx_vx_eq_self (h' : N' = N) (v : SubspaceFlagVertex K N) : vx h' (vx h v) = v := by ext1 <;> simp [Set.image_image]
theorem dualVertex_smul (γ : GeneralLinearOver K N) (v : SubspaceFlagVertex K N) : vx h (γ • v) = dl h γ • vx h v := Vx.ext (map_mul (dl h) γ v.g) (Set.image_comm (perp_move h γ))
theorem shares_map_dualVertex_iff {s} : Shares (List.map (vx h) s) (perp h F) ↔ Shares s F :=
  List.forall_mem_map.trans (forall₂_congr fun _ _ => (perp_inj h).mem_set_image)

variable [NumberField K] (X : Side p K) (S : Set (Pl K)) (a : GA K N)

@[simp] theorem evG_groupDual (v) : evG v (dl h a) = dl h (evG v a) := map_groupDual ..
theorem dl_part_comm : dl h (part S a) = part S (dl h a) := ga_ext fun v => by by_cases m : v ∈ S <;> simp [m]
theorem groupDual_nat : dl h (X.nat a) = X.nat (dl h a) := ga_ext fun v => by by_cases m : v ∈ X.P <;> simp [m, dl_invT_comm]
theorem groupDual_rat (γ : GeneralLinearOver K N) : dl h (rat γ) = rat (dl h γ) := (map_groupDual ..).symm
theorem dl_emb_comm (γ : GeneralLinearOver K N) : dl h (X.emb γ) = X.emb (dl h γ) := (groupDual_nat ..).trans (congrArg X.nat (groupDual_rat ..))
@[simp] theorem cls_groupDual : X.cls (dl h a) = (X.cls a)⁻¹ := by simp [Side.cls, ← groupDual_nat]
theorem groupDual_diag (t : Fin N → (Af K)ˣ) : dl h (Cx.diag t) = Cx.diag fun i => (t (rv h i))⁻¹ := Units.ext <| Matrix.ext fun i j => by
  rw [val_groupDual, ← map_inv, val_diag, val_diag]
  by_cases e : i = j
  · simp [e]
  · simp [e, Ne.symm e]
theorem dl_mem_cong {a : GA K N} (m : a ∈ cong p K N) : dl h a ∈ cong p K N' :=
  mem_cong.2 ⟨fun _ _ => entry_mem_integers_of_mem_cong m _ _, fun i j => by simpa [val_groupDual, Matrix.one_apply, eq_comm] using (mem_cong.1 (inv_mem m)).2 (rv h j) (rv h i)⟩

open Finset

variable (N) in
def co (I : Finset ℕ) : Finset ℕ := {i ∈ range N | N - (i + 1) ∉ I}
theorem mem_co {I i} : i ∈ co N I ↔ i < N ∧ N - (i + 1) ∉ I := by simp [co]
theorem co_subset (I) : co N I ⊆ range N := filter_subset ..
theorem co_co {I} (l : I ⊆ range N) : co N (co N I) = I := by
  ext i
  have := @l i
  simp only [mem_co, mem_range] at *
  by_cases k : i < N
  · rw [show N - (N - (i + 1) + 1) = i by omega]; simp [k, show N - (i + 1) < N by omega]
  · tauto

theorem lo_co {I} (l : I ⊆ range N) (i) : lo (co N I) i + #I = min i N + lo I (N - i) := by
  induction i with
  | zero => simp [lo, inter_eq_left.2 l]
  | succ i e =>
    rw [lo_succ]
    by_cases k : i < N
    · rw [show N - i = N - (i + 1) + 1 by omega, lo_succ] at e
      by_cases m : N - (i + 1) ∈ I <;> simp [mem_co, k, m] at e ⊢ <;> omega
    · rw [if_neg fun m => k (mem_co.1 m).1, show N - (i + 1) = N - i by omega]; omega

theorem card_co {I} (l : I ⊆ range N) : #(co N I) + #I = N := by simpa [lo, inter_eq_left.2 (co_subset I)] using lo_co l N

theorem loc_perp {v x y} (m : x ∈ X.loc (perp h F) v) (k : y ∈ X.loc F v) : x ⬝ᵥ y ∘ rv h = 0 := by
  induction m, k using Submodule.span_induction₂ with
  | mem_mem x y m k =>
    obtain ⟨x, m, rfl⟩ := m
    obtain ⟨y, k, rfl⟩ := k
    refine (RingHom.map_dotProduct _ x (y ∘ rv h)).symm.trans ((map_eq_zero _).2 ?_)
    split_ifs at m k
    exacts [m _ (mem_perp.2 fun z l => (comp_equiv_dotProduct_comp_equiv ..).trans (k z l)), mem_perp.1 m y k]
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ a b | add_right _ _ _ _ _ _ a b => simp [Pi.add_comp, a, b]
  | smul_left _ _ _ _ _ a | smul_right _ _ _ _ _ a => simp [Pi.smul_comp, a]

theorem pos_perp_groupDual : X.pos (perp h F) (dl h a) = fun v => co N (X.pos F a v) := by
  subst h
  ext1 v
  have c : #(X.pos (perp rfl F) (dl rfl a) v) = #(co N (X.pos F a v)) := by
    have x := card_co (pos_subset X F a v)
    have := finrank_perp rfl F
    rw [EndAndLeviPositions.card_pos] at x ⊢; omega
  have j (i : Fin N) : Jump (localSubspaceInFrame X (perp rfl F) (dl rfl a) v) i → ¬ Jump (localSubspaceInFrame X F a v) i.rev := fun ⟨x, m, x0, x1⟩ ⟨y, k, y0, y1⟩ => by
    refine mul_ne_zero x0 y0 (.trans (.symm ?_) ((dotProduct_groupDual_mulVec rfl (evG v a) x y).symm.trans (loc_perp rfl X m k)))
    refine Fintype.sum_eq_single i fun j n => n.lt_or_gt.elim (fun l => ?_) fun l => ?_
    exacts [mul_eq_zero_of_right _ (y1 _ (Fin.rev_lt_rev.2 l)), mul_eq_zero_of_left (x1 _ l) _]
  by_cases k : v ∈ X.P
  · refine (eq_of_subset_of_card_le (fun i => ?_) c.le).symm
    simp only [mem_co, mem_pos, k, not_true, iff_false]
    exact fun ⟨l, n⟩ => ⟨l, fun x => n ⟨by omega, j _ x⟩⟩
  · refine eq_of_subset_of_card_le (fun i => ?_) c.ge
    simp only [mem_co, mem_pos, k, not_false_iff, iff_true]
    exact fun ⟨l, x⟩ => ⟨l, fun ⟨_, y⟩ => j _ x y⟩

variable {X S} in
theorem spec_co {I J : Pos K} (s : X.Spec S I J) (a : ∀ v, I v ⊆ range N) (b : ∀ v, J v ⊆ range N) :
    X.Spec S (fun v => co N (I v)) fun v => co N (J v) := spec_iff.2 fun v m => by
  obtain ⟨c, l⟩ := spec_iff.1 s v m
  refine ⟨by have := card_co (a v); have := card_co (b v); omega, fun i => ?_⟩
  have := lo_co (a v) i
  have := lo_co (b v) i
  specialize l (N - i)
  unfold sl at l ⊢; split_ifs at l ⊢ <;> omega

def Supp (A A' : Set (Pos K)) : Prop := ∀ F a, X.Allows A' (perp h F) (dl h a) ↔ X.Allows A F a

theorem supp_empty : Supp h X ∅ ∅ := by simp [Supp, Side.Allows, or_comm]
theorem supp_univ : Supp h X .univ .univ := by simp [Supp, Side.Allows]

variable {X S} {A A' : Set (Pos K)}
theorem Supp.symm {h : N = N'} (k : Supp h X A A') : Supp h.symm X A' A := fun F a => by rw [← k]; simp
theorem Supp.alive {h : N = N'} (k : Supp h X A A') {s a} : dl h a ∈ X.alive A' (List.map (vx h) s) ↔ a ∈ X.alive A s :=
  (perp_surj h).forall.trans (forall_congr' fun F => imp_congr (shares_map_dualVertex_iff h) (k F a))

variable (N X S A) in
def supp : Set (Pos K) := {I | ∃ J ∈ A, (∀ v, J v ⊆ range N) ∧ X.Spec S (fun v => co N (J v)) I}
theorem isSupp_supp : X.IsSupp S (supp N X S A) := fun _ ⟨J, m, b, s⟩ _ t => ⟨J, m, b, spec_trans s t⟩
theorem supp_mono (l : A ⊆ A') : supp N X S A ⊆ supp N X S A' := fun _ ⟨J, m, k⟩ => ⟨J, l m, k⟩
theorem supp_supp (k : X.IsSupp S A) : Supp h X A (supp N X S A) := fun F a => by
  rw [Side.Allows, perp_eq_bot, perp_eq_top, or_left_comm, pos_perp_groupDual]
  refine or_congr_right (or_congr_right ⟨fun ⟨J, m, b, s⟩ => k J m _ ?_, fun m => ⟨_, m, pos_subset X F a, fun _ _ => ⟨rfl, fun _ => le_rfl⟩⟩⟩)
  simpa only [co_co (b _), co_co (pos_subset X F a _)] using spec_co s (fun _ => co_subset _) fun _ => co_subset _

theorem allows_perp_groupDual {𝓘 𝓙 : Types} [Fact p.Prime] (lev : IsLev p S) (all : ∀ T ∈ 𝓘.all, co N T ∈ 𝓙.all) (std : ∀ T ∈ 𝓘.std, co N T ∈ 𝓙.std)
    (k : X.Allows (X.allow S 𝓘) F a) : X.Allows (X.allow S 𝓙) (perp h F) (dl h a) := by
  rw [Side.Allows, perp_eq_bot, perp_eq_top, or_left_comm, pos_perp_groupDual]
  refine k.imp_right (.imp_right fun ⟨⟨T, m, t⟩, s⟩ => ⟨⟨_, all T m, spec_co t (fun _ => (type_subset lev t).1) (pos_subset X F a)⟩, fun T e => ?_⟩)
  obtain ⟨u, m, -⟩ := sides X lev
  rw [← co_co ((e u m).ge.trans (co_subset _))]
  exact std _ (s _ fun v m => by rw [← e v m, co_co (pos_subset X F a v)])

end ArtinAllFields.EF.Op.DualOperator
