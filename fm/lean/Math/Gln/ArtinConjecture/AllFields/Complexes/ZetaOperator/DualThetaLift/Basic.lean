import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Defs
import Gln.ArtinConjecture.AllFields.Chains.Index
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Flags
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
variable {G E T : Type} [Group G] [TopologicalSpace T] {D : Dat n K R G E T}

theorem mvMat_one (y : Mat K n n) : X.mvMat 1 y = y := by simp [Side.mvMat]

theorem mvMat_mul (g h) (y : Mat K n n) : X.mvMat (g * h) y = X.mvMat g (X.mvMat h y) := by simp [Side.mvMat, mul_assoc, -coe_units_inv]

@[fun_prop] theorem continuous_mvMat (g : GeneralLinearOver K n × GeneralLinearOver K n) : Continuous (X.mvMat g) := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

@[fun_prop] theorem continuous_shift (t τ : Kron.Rat K (Fin n)) : Continuous (shift X t τ) := by unfold shift; fun_prop

theorem act_onW (m : GeneralLinearOver K n × GeneralLinearOver K 1) (w) : Kron.act X.P (AmalgamFibre.onW m) w = (X.emb m.2).val 0 0 • (w ᵥ* (X.emb m.1)⁻¹.val) := by
  have a (m : GeneralLinearOver K n × GeneralLinearOver K 1) : (AmalgamFibre.onW m).val = m.2.val 0 0 • m.1⁻¹.valᵀ := by rw [← det_fin_one m.2.val]; rfl
  have b {N} (γ : GeneralLinearOver K N) (v i j) : ev v ((X.emb γ).val i j) = _ := congrFun₂ (map_emb X v γ) i j
  refine funext fun i => ArtinSoluble.Z.K.Ad.ev_ext fun v => ?_
  rw [Kron.act, ← map_inv, ← map_inv, a, a]
  by_cases h : v ∈ X.P <;>
    simp [vecMul, mulVec, dotProduct, b, ArtinSoluble.Z.K.Ad.ev_idem, h, ev_alg, Finset.mul_sum, -coe_units_inv, -map_inv] <;>
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem pt_onRat (m : GeneralLinearOver K n × GeneralLinearOver K 1) (t) : Kron.pt X.P (AmalgamFibre.onRat m t) = Kron.act X.P (AmalgamFibre.onW m) (Kron.pt X.P t) := (Kron.act_pt ..).symm

theorem shift_add (t t' τ τ' : Kron.Rat K (Fin n)) (y) : shift X (t + t') (τ + τ') y = shift X t τ y + shift X t' τ' y := by
  simp only [shift, Kron.pt_add, add_vecMul]; abel

theorem act_shift (g : Grp n K) (t τ y) :
    Kron.act X.P g.lin (shift X t τ y) = shift X (AmalgamFibre.onRat g.m t) (AmalgamFibre.onRat (g.γ, g.m.2) τ) (X.mvMat (g.γ, g.m.1) y) := by
  simp [shift, pt_onRat, act_onW, add_vecMul, smul_vecMul, Side.mvMat, mul_assoc, -coe_units_inv]

theorem atEnd_move (g : Grp n K) {b r} : AtEnd b (List.map ((big n R X).act g) r) ↔ AtEnd b r := by
  simp only [AtEnd, List.forall_mem_map, big_act, FramedSubspacePoint.move_E, Cut.move_eq]
  cases b <;> simp

theorem Allowed.anti {t s : List (ShearedFramedSubspace n K)} (h : Allowed s) (l : t ⊆ s) : Allowed t := fun x a y b =>
  (h x (l a) y (l b)).imp (.imp_right fun e z m => e z (l m)) (.imp_right fun e z m => e z (l m))

theorem flat_system_ok : (flat n R X).Ok X := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ h _ => h, mvMat_one, mvMat_mul, continuous_mvMat, continuous_id,
  fun _ _ => rfl, by simp, by simp, by simp, by simp⟩

theorem big_system_ok : (big n R X).Ok X where
  act_one e := by simp [FramedSubspacePoint.move, Prod.mk_one_one]
  act_mul g h e := by simp [FramedSubspacePoint.move, ← Prod.mk_mul_mk, mul_assoc, add_assoc, Submodule.map_comp]
  free g e a b := by
    obtain ⟨γ, ⟨m, u⟩, t, τ⟩ := g
    obtain ⟨rfl, rfl⟩ : γ = 1 ∧ m = 1 := Prod.ext_iff.1 a
    obtain rfl : u = 1 := by simpa using congrArg (·.1.u) b
    obtain rfl : t = 0 := by simpa [Prod.mk_one_one] using congrArg (·.2) b
    obtain rfl : τ = 0 := by simpa [Prod.mk_one_one] using congrArg (·.1.τ) b
    rfl
  mv_one y := by simp [Side.mvMat, shift, Prod.mk_one_one]
  mv_mul g h y := by
    have e : X.mvMat ((g * h).γ, (g * h).m.1) y.1 = _ := mvMat_mul (g.γ, g.m.1) (h.γ, h.m.1) _
    simp only [big_mv, e, map_mul, Kron.act_mul, Kron.act_add, act_shift, ← add_assoc, ← shift_add]
    rfl
  cont g := by dsimp only [big]; fun_prop
  continuous_auxiliary := continuous_fst
  map_action_compat _ _ := rfl
  anti _ _ l h := Allowed.anti h l
  allowed_act g s h := by
    refine List.forall_mem_map.2 fun x a => List.forall_mem_map.2 fun y b => (h x a y b).imp (.imp ?_ (atEnd_move g).2) (.imp ?_ (atEnd_move g).2) <;>
      simp +contextual [show ∀ (m : GeneralLinearOver K n × GeneralLinearOver K 1) t, AmalgamFibre.onRat m t = Kron.actRat (AmalgamFibre.onW m) t from fun _ _ => rfl, Kron.actRat]
  mono t s _ l y h b e := (h b fun z m => e z (l m)).imp fun _ => .imp_left (l ·)
  cell_act g s y h b e := by
    obtain ⟨x, m, h⟩ := h b ((atEnd_move g).1 e)
    refine ⟨_, List.mem_map_of_mem m, ?_⟩
    simp only [big_mv, big_act, FramedSubspacePoint.move_τ, shift_add, ← act_shift, add_sub_add_left_eq_sub, ← Kron.act_sub, ← Kron.act_smul, h, Kron.act_zero]

theorem big_ofSmall (g) (x : FramedSubspacePoint n K) : (big n R X).act (Grp.ofSmall g) (x, 0) = ((small n R X).act g x, 0) := by simp

theorem isValidActionData_small : (small n R X).Ok X := by
  have o := big_system_ok (n := n) (R := R) (X := X)
  have e (g) (s : List (FramedSubspacePoint n K)) : (s.map ((small n R X).act g)).map (·, 0) = (s.map (·, 0)).map ((big n R X).act (Grp.ofSmall g)) := by simp
  refine ⟨fun x => congrArg (·.1) (o.act_one (x, 0)), fun g h x => congrArg (·.1) (o.act_mul (Grp.ofSmall g) (Grp.ofSmall h) (x, 0)), fun g x a b => ?_, o.mv_one,
    fun g h y => by simp only [small_mv, map_mul, o.mv_mul], fun _ => o.cont _, o.continuous_auxiliary, fun _ _ => rfl, fun _ _ l => o.anti (List.map_subset _ l),
    fun g s h => by rw [small_allowed, e]; exact o.allowed_act _ _ h, fun _ _ n l => o.mono (by simpa) (List.map_subset _ l),
    fun g s y h => by rw [small_cell, e]; exact o.cell_act _ _ _ h⟩
  have := o.free (Grp.ofSmall g) (x, 0) a (by rw [big_ofSmall, b])
  exact congrArg (fun g : Grp n K => ((⟨g.τ, g.γ, g.m.2⟩ : AmalgamFibre.Aff n K), g.m.1)) this

theorem invOn_mul {y : Mat K n n} (g g' : GA K n) : g.val * y * g'.val ∈ invOn n S ↔ y ∈ invOn n S := by
  have (g : GA K n) (v) : ev v g.val.det ≠ 0 := (g.det.isUnit.map (ev v)).ne_zero
  simp [invOn, this]

theorem Dat.mem_sub {r h} : h ∈ (D.sys X S).sub r ↔
    h = 0 ∨ ((fib K n n).ok (r.map (·.1.1)) ∧ ((fib K n n).bd (r.map (·.1.1)) ∨ D.allowed (r.map Prod.snd))) ∧ IsSch (D.dom p S) h := by
  dsimp only [Dat.sys]
  split_ifs with k
  · exact ⟨fun m => .inr ⟨k, m⟩, fun m => m.elim (· ▸ zero_mem _) (·.2)⟩
  · simp only [k, false_and, or_false, Submodule.mem_bot]

theorem Dat.isSch {r h} (m : h ∈ (D.sys X S).sub r) : IsSch (D.dom p S) h := (mem_sub.1 m).elim (· ▸ .zero) (·.2)

theorem Dat.map_fst (g) (r : List (FlagBorelPoint n K E)) : (r.map (D.move g)).map (·.1.1) = (r.map (·.1.1)).map ((D.q g).1 • ·) := by simp

theorem Dat.map_snd (g) (r : List (FlagBorelPoint n K E)) : (r.map (D.move g)).map Prod.snd = (r.map Prod.snd).map (D.act g) := by simp

namespace Dat.Ok
variable (h : D.Ok X)
include h

def homeo (g : G) : T ≃ₜ T := ⟨⟨D.mv g, D.mv g⁻¹, fun _ => by simp [← h.mv_mul, h.mv_one], fun _ => by simp [← h.mv_mul, h.mv_one]⟩, h.cont g, h.cont _⟩

theorem mvPt_one (z) : D.mvPt X S 1 z = z := by simp [mvPt, h.mv_one]

theorem mvPt_mul (g g' z) : D.mvPt X S (g * g') z = D.mvPt X S g (D.mvPt X S g' z) := by simp [mvPt, h.mv_mul, mul_smul]

theorem mvPt_dom (g z) : D.mvPt X S g z ∈ D.dom p S ↔ z ∈ D.dom p S := by
  simp only [dom, Set.mem_setOf_eq, mvPt, h.map_action_compat, Side.mvMat, invOn_mul]

theorem isSch_ρ (g) {f} (m : IsSch (D.dom p S) f) : IsSch (D.dom p S) ((D.sys X S).ρ g f) :=
  ((m.precomp ((Homeomorph.smul (α := AdelicLatticeSpace p n S) (X.emb (D.q g⁻¹).1)).prodCongr (h.homeo g⁻¹)).isClosedEmbedding).mono
    fun z => (h.mvPt_dom g⁻¹ z).1).const_smul (D.wt g : R)

theorem valid : (D.sys X S).Valid where
  act_one x := by simp [sys, move, h.act_one]
  act_mul g g' x := by simp [sys, move, h.act_mul, mul_smul]
  free g x e := h.free g x.2 (Prod.ext ((Cut.valid_fib (m := n)).free _ _ (congrArg (·.1.1) e)) (Cut.valid_tits.free _ _ (congrArg (·.1.2) e))) (congrArg (·.2) e)
  lin g := ⟨fun _ _ => funext fun _ => mul_add .., fun _ _ => funext fun _ => mul_left_comm ..⟩
  ρ_one f := by simp [sys, h.mvPt_one]
  ρ_mul g g' f := by simp [sys, h.mvPt_mul, mul_assoc]
  sub_anti t s _ l f m := mem_sub.2 ((mem_sub.1 m).imp_right (.imp_left (.imp (Cut.valid_fib.admissibleAnti₂ (List.map_subset _ l))
    (.imp (Cut.valid_fib.bd_anti (List.map_subset _ l)) (h.anti (List.map_subset _ l))))))
  null_anti t s n l f m z k := m z ⟨mt (Cut.valid_fib.bd_anti (List.map_subset _ l)) k.1, h.mono (by simpa) (List.map_subset _ l) k.2⟩
  sub_act g s f m := (mem_sub (r := s.map (D.move g))).2 ((mem_sub.1 m).imp (by rintro rfl; exact funext fun _ => mul_zero _) (.imp (by
    rw [map_fst, map_snd]
    exact .imp (Cut.valid_fib.admissibleAct _ _) (.imp (Cut.valid_fib.bd_act _ _) (h.allowed_act _ _))) (h.isSch_ρ g)))
  null_act g s f m z k := by
    dsimp only [sys] at k
    rw [map_fst, map_snd] at k
    refine mul_eq_zero_of_right _ (m _ ⟨mt (Cut.valid_fib.bd_act _ _) k.1, ?_⟩)
    simpa [Function.comp_def, ← h.act_mul, h.act_one] using h.cell_act g⁻¹ _ _ k.2

theorem valid_cov : (D.cov X S).Valid := h.valid.res _ Subtype.val_injective

end Dat.Ok

theorem sub_up (r) : ((big n R X).sys X S).sub (List.map up r) = ((small n R X).sys X S).sub r := by
  ext; simp only [Dat.mem_sub, small_allowed, List.map_map]; rfl

theorem null_up (r) : ((big n R X).sys X S).null (List.map up r) = ((small n R X).sys X S).null r := by
  simp only [Dat.sys, small_cell, List.map_map]; rfl

theorem isMap_up : ((small n R X).sys X S).IsMap ((big n R X).sys X S) Grp.ofSmall up id :=
  ⟨fun g x => Prod.ext rfl (big_ofSmall (R := R) (X := X) g x.2).symm, fun _ _ => ⟨by simp, by simp⟩, fun g _ _ f _ => by simp only [Dat.sys, ← map_inv]; rfl,
    fun s _ f m => by rwa [sub_up], fun s _ f _ m => by rwa [null_up]⟩

theorem isMap_incl : ((small n R X).cov X S).IsMap ((big n R X).cov X S) (fun g => ⟨Grp.ofSmall g.1, g.2⟩) up id :=
  have h := isMap_up (n := n) (R := R) (X := X) (S := S)
  ⟨fun g => h.act g.1, h.lin, fun g => h.eqv g.1, h.sub, h.null⟩

end ArtinAllFields.Zeta.DualThetaLift
