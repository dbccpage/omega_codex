import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.GaussianSeries.HomSubspaces
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocallyAlgebraicSpan
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cocycle
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorRules
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings complexTwistedRep)
attribute [-simp] coe_units_inv
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  [NeZero N] {S : Set (Pl K)} {𝒱 : Weight N} (w : AllEmbeddings 𝒦 → ℤ) {Y : Set (Mat K N N)}
open ArtinSoluble.L.Vec (coef tf)
open ArtinSoluble.C.Rec (M)
open Kron (IsTest)

theorem mem_wild_iff_exists_place {u} : u ∈ wild p K ↔ ∃ v, 𝔰.X.pl v = u := ((Set.ext_iff.1 𝔰.X.range_place u).trans not_not).symm

theorem exists_wild (a : ∀ v, 𝒦 v) : ∃ b : Af K, ∀ v, 𝔰.X.π v (idem (wild p K) * b) = a v := by
  have this (v) : ∃ b : Af K, ev (𝔰.X.pl v) b = (𝔰.X.iso v).symm (a v) := by
    have h := RestrictedProduct.single_eq_same (fun u : Pl K => u.adicCompletionIntegers K) (𝔰.X.pl v) ((𝔰.X.iso v).symm (a v))
    exact ⟨RestrictedProduct.single (fun u : Pl K => u.adicCompletionIntegers K) (𝔰.X.pl v) ((𝔰.X.iso v).symm (a v)), h⟩
  choose b h using this
  refine ⟨∑ v, idem {𝔰.X.pl v} * b v, fun v => (𝔰.X.π_eq _ _).trans ?_⟩
  have e (x : Af K) : x (𝔰.X.pl v) = ev (𝔰.X.pl v) x := rfl
  rw [e]
  simp only [_root_.map_mul (ev _), map_sum (ev _), ArtinSoluble.Z.K.Ad.ev_idem, (mem_wild_iff_exists_place 𝔰).2 ⟨v, rfl⟩, Set.mem_singleton_iff, 𝔰.X.pl.apply_eq_iff_eq, if_true,
    ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq, h, RingEquiv.apply_symm_apply]

theorem extendByZero_val₄ {A R : Type} [Monoid A] [Zero R] (Φ : Aˣ → R) (x : Aˣ) : ext0 Φ x = Φ x := Units.val_injective.extend_apply ..
theorem extendByZero_of_not_isUnit₅ {A R : Type} [Monoid A] [Zero R] (Φ : Aˣ → R) {x : A} (h : ¬ IsUnit x) : ext0 Φ x = 0 := extend_apply' _ _ _ h

variable (𝒦 𝒱) in
structure WildTestFunctions where
  Φ : ∀ v, GL (Fin N) (𝒦 v) → 𝒱.End (𝒦 v) ℂ_[p]
  cc : ∀ v, IsCc (Φ v)

def fn (Y : Set (Mat K N N)) (W : WildTestFunctions 𝒦 𝒱) : Mat K N N → ℂ_[p] := sliceTimesWildFunctions 𝔰 Y fun v g => mc 𝒱 w v (W.Φ v g) g

theorem fn_apply (W : WildTestFunctions 𝒦 𝒱) (y) :
    fn 𝔰 w Y W y = if sl (wild p K) y ∈ Y then ∏ v, ext0 (fun g => mc 𝒱 w v (W.Φ v g) g) (y.map (𝔰.X.π v)) else 0 := rfl

def vec (W : WildTestFunctions 𝒦 𝒱) : M p (Idx F N) where
  toFun α := ∏ v, tf (F v) 𝒱 𝔰.s (algHom (w ⟨v, ·⟩)) (W.Φ v) (poleAt v α)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    exact (ArtinSoluble.L.Op.ZetaOperatorExistence.null_pi (f := fun v => tf (F v) 𝒱 𝔰.s (algHom (w ⟨v, ·⟩)) (W.Φ v)) fun v => by rw [← cocompact_eq_cofinite]; exact zero_at_infty _).comp
      ArtinSoluble.L.Op.ZetaOperatorExistence.poles.injective.tendsto_cofinite

theorem vec_apply (W : WildTestFunctions 𝒦 𝒱) (α) : vec 𝔰 w W α = ∏ v, tf (F v) 𝒱 𝔰.s (algHom (w ⟨v, ·⟩)) (W.Φ v) (poleAt v α) := rfl

def lg (v : P) : GeneralLinearOver K N →* GL (Fin N) (𝒦 v) := GeneralLinearGroup.map (Tm.lo 𝔰.X v)

theorem rat_map (v) (g : GeneralLinearOver K N) : (rat g).val.map (𝔰.X.π v) = (lg 𝔰 v g).val := rfl

def mv (γ : GeneralLinearOver K N × GeneralLinearOver K N) (W : WildTestFunctions 𝒦 𝒱) : WildTestFunctions 𝒦 𝒱 where
  Φ v g := 𝒱.loc (algHom (w ⟨v, ·⟩)) (lg 𝔰 v γ.2⁻¹) * W.Φ v (lg 𝔰 v γ.2 * g * lg 𝔰 v γ.1⁻¹) * 𝒱.loc (algHom (w ⟨v, ·⟩)) (lg 𝔰 v γ.1)
  cc v :=
    have h := ArtinSoluble.L.Loc.LocalModelProperties.isCc_translate (W.cc v) (lg 𝔰 v γ.2) (lg 𝔰 v γ.1⁻¹)
    ⟨h.1.comp (_ * · * _), h.2.comp_left (g := (_ * · * _)) (by simp)⟩

theorem mc_mv (γ) (W : WildTestFunctions 𝒦 𝒱) (v g) :
    mc 𝒱 w v ((mv 𝔰 w γ W).Φ v g) g = mc 𝒱 w v (W.Φ v (lg 𝔰 v γ.2 * g * lg 𝔰 v γ.1⁻¹)) (lg 𝔰 v γ.2 * g * lg 𝔰 v γ.1⁻¹) := by
  simp only [mc, mv, mul_assoc, _root_.mul_inv_rev, map_inv, inv_inv, _root_.map_mul]
  rw [trace_mul_comm]; simp only [mul_assoc]

theorem mc_eq {v} (Φ : GL (Fin N) (𝒦 v) → 𝒱.End (𝒦 v) ℂ_[p]) (g) : coef 𝒱 Φ g = mc 𝒱 w v (Φ g) g * algHom (w ⟨v, ·⟩) g.det := by
  rw [mul_comm]; simp [mc, ArtinSoluble.L.Vec.coef, Weight.loc, Weight.twist]

theorem fn_move (γ) (W : WildTestFunctions 𝒦 𝒱) : fn 𝔰 w Y W ∘ move .univ γ = fn 𝔰 w (move (wild p K)ᶜ γ ⁻¹' Y) (mv 𝔰 w γ W) := funext fun y => by
  rw [Function.comp_apply, fn_apply, fn_apply, sl_move]
  refine if_congr .rfl (Finset.prod_congr rfl fun v _ => ?_) rfl
  simp only [move, Lc.part_univ, Matrix.map_mul, rat_map]
  generalize y.map (𝔰.X.π v) = x
  by_cases u : IsUnit x
  · obtain ⟨g, rfl⟩ := u
    rw [← Units.val_mul, ← Units.val_mul, extendByZero_val₄, extendByZero_val₄, mc_mv]
  · rw [extendByZero_of_not_isUnit₅ _ u, extendByZero_of_not_isUnit₅ _ (by rwa [Units.isUnit_mul_units, Units.isUnit_units_mul])]

variable {𝔰 w}

theorem posOn (lop : IsCriticalRigidDominant 𝒱 w 𝔰.s) (v) : (F v).PosOn 𝔰.s 𝒱 (algHom (w ⟨v, ·⟩)) := ⟨(ArtinSoluble.L.Loc.isAlg_algHom _).1, fun i => by
  obtain ⟨j, h⟩ := 𝒱.isLeast.1
  rw [(ArtinSoluble.L.Loc.isAlg_algHom _).2, ← h]; exact (lop.crit _ j).2 (by simp)⟩

theorem vec_mv (lop : IsCriticalRigidDominant 𝒱 w 𝔰.s) (γ) (W : WildTestFunctions 𝒦 𝒱) : 𝔈.pull (𝔰.X.mulMat F (rat γ.2) (rat γ.1⁻¹)) (vec 𝔰 w W) = vec 𝔰 w (mv 𝔰 w γ W) := by
  have this (v) : tf (F v) 𝒱 𝔰.s (algHom (w ⟨v, ·⟩)) ((mv 𝔰 w γ W).Φ v) = (F v).pull (lg 𝔰 v γ.2) (lg 𝔰 v γ.1⁻¹) (tf (F v) 𝒱 𝔰.s (algHom (w ⟨v, ·⟩)) (W.Φ v)) := by
    obtain ⟨L, h⟩ := ArtinSoluble.L.Vec.exists_linearMap_boundaryVector (posOn lop v)
    have c := ArtinSoluble.L.Vec.TwoAux.cc_move (W.cc v) (lg 𝔰 v γ.2) (lg 𝔰 v γ.1⁻¹)
    have e := ArtinSoluble.L.Vec.boundaryVector_eq_smul_pull (posOn lop v) (W.cc v) c _ _ (ArtinSoluble.L.Vec.TwoAux.coef_move _ _)
    refine smul_right_injective _ (Units.ne_zero _) (Eq.trans ?_ e)
    beta_reduce
    rw [← h _ c, ← h _ (WildTestFunctions.cc _ v), ← L.map_smul]
    refine congrArg L (funext fun g => ?_)
    rw [Pi.smul_apply, ArtinSoluble.L.Vec.TwoAux.coef_move, mc_eq w, mc_eq w, mc_mv]
    simp only [_root_.map_mul, Units.val_mul, smul_eq_mul]; ring
  refine DFunLike.ext _ _ fun b => ?_
  simp only [vec_apply, this]
  refine ArtinSoluble.L.Op.ZetaOperatorExistence.sum_pi (fun v => ArtinSoluble.L.Loc.LocalModelAction.hasSum_pull 𝔈 ((F v).isUnit_mulMat _ _) _ _)
    (ArtinSoluble.L.Op.ZetaOperatorExistence.poles.hasSum_iff.1 ((ArtinSoluble.L.Loc.LocalModelAction.hasSum_pull 𝔈 (𝔰.X.isUnit_mulMat _ _) _ b).congr_fun fun α => ?_))
  simp only [ArtinSoluble.L.Op.Frame.mulMat, rat_map]
  rw [𝔈.mat_blockDiagonal fun v => (F v).isUnit_mulMat _ _, map_prod, vec_apply, ← Finset.prod_mul_distrib]; rfl

variable (hS : 𝔰.IsModulus S)
include hS

theorem isLev : IsLev p S := ⟨hS.1, fun _ m => hS.2.1 (by rw [MayerVietoris₅.wild_mul]; exact .inl m)⟩

theorem test_dom (h : IsTest (invOn N S) Y) : IsTest (dom p 𝔰.j K N) Y := ⟨h.1, h.2, fun _ m =>
  let ⟨v, a, b⟩ := Set.exists_of_ssubset hS.2
  ⟨fun v e => h.3 m v (hS.2.1 e), v, b, h.3 m v a⟩⟩

theorem alg_ind {C : (Mat K N N → ℂ_[p]) → Prop} (mem : ∀ Y, IsTest (invOn N S) Y → ∀ W : WildTestFunctions 𝒦 𝒱, C (fn 𝔰 w Y W)) (zero : C 0 := by simp)
    (add : ∀ f g, C f → C g → C (f + g) := by simp +contextual [Pi.add_comp]) (smul : ∀ (c : ℂ_[p]) f, C f → C (c • f) := by simp +contextual [Pi.smul_comp]) :
    ∀ h ∈ alg 𝔰 S 𝒱 w, C h := fun h m => by
  rw [alg_eq 𝔰 (isLev hS)] at m
  exact Submodule.span_induction (fun _ ⟨Y, t, Φ, c, e⟩ => e ▸ mem Y t ⟨Φ, c⟩) zero (fun f g _ _ => add f g) (fun c f _ => smul c f) m

theorem rel {I : Type} {s : Finset I} {c : I → ℂ_[p]} {Y : I → Set (Mat K N N)} {W : I → WildTestFunctions 𝒦 𝒱} (h : ∑ i ∈ s, c i • fn 𝔰 w (Y i) (W i) = 0)
    (t : ∀ i, IsTest (invOn N S) (Y i)) {μ : Set (Mat K N N) → Witt p} (d : Kron.IsDist (dom p 𝔰.j K N) μ)
    (z : ∀ U, IsTest (dom p 𝔰.j K N) U → (∀ y ∈ U, idem (wild p K) • (y - 1) ≠ 0) → μ U = 0) (ℓ : ∀ v, (GL (Fin N) (𝒦 v) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) :
    ∑ i ∈ s, c i * μ (Y i) * ∏ v, ℓ v (coef 𝒱 ((W i).Φ v)) = 0 := by
  refine rel_pi ℓ fun x => ?_
  simp only [mc_eq w, Finset.prod_mul_distrib, ← mul_assoc, ← Finset.sum_mul]
  have sc i (_ : i ∈ s) := Lc.IsSch.ite (test_dom hS (t i)) (c i * ∏ v, mc 𝒱 w v ((W i).Φ v (x v)) (x v))
  refine mul_eq_zero_of_left (.trans ?_ (Lc.integ_eq_zero (μ := μ) (.sum sc) fun U u le => z U u fun y m e => le m ?_)) _
  · rw [Lc.integ_sum d sc]
    exact Finset.sum_congr rfl fun i _ => by rw [Lc.integ_ite d.empty, mul_comm (c i), mul_assoc]; rfl
  choose b hb using fun i j => exists_wild 𝔰 fun v => (x v).val i j - 𝔰.X.π v (y i j)
  have e1 : sl (wild p K) (y + idem (wild p K) • of b) = y := by
    rw [sl, add_sub_right_comm, smul_add, smul_smul, mul_comm, idem_mul_compl, Lc.idem_compl, sub_smul, e]; simp
  have e2 (v) : (y + idem (wild p K) • of b).map (𝔰.X.π v) = (x v).val := Matrix.ext fun i j =>
    (_root_.map_add _ _ _).trans ((congrArg _ (hb i j v)).trans (add_sub_cancel _ _))
  simpa only [Finset.sum_apply, Pi.smul_apply, fn_apply, e1, e2, extendByZero_val₄, smul_eq_mul, mul_ite, mul_zero, Pi.zero_apply] using congrFun h (y + idem (wild p K) • of b)

omit hS in
theorem hasSum_val (t : M p (Idx F N)) (D : Dual F N) : HasSum (fun α => (D α : ℂ_[p]) * t α) (Tm.val t D) := ArtinSoluble.L.Op.Ker.hasSum_pair (fun α => (D α).2) t

theorem exists_val (lop : IsCriticalRigidDominant 𝒱 w 𝔰.s) : ∃ T : List (MatrixSiteVertex k K N) → (Mat K N N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
    (∀ r Y, IsTest (invOn N S) Y → ∀ W : WildTestFunctions 𝒦 𝒱, T r (fn 𝔰 w Y W) = Tm.val (vec 𝔰 w W) (𝔰.J N r Y)) ∧
      IsCo S (alg 𝔰 S 𝒱 w) (fun _ => T) ∧ ∀ r, ∀ h ∈ alg 𝔰 S 𝒱 w, cob T r h = 0 := by
  have J := 𝔰.isJ N
  choose L hL using fun v => ArtinSoluble.L.Vec.exists_linearMap_boundaryVector (posOn lop v)
  have this (r) := ArtinSoluble.L.Op.Ker.fac_of_rel (ι := .id ℂ_[p]) (f := fun x : {Y // IsTest (invOn N S) Y} × WildTestFunctions 𝒦 𝒱 => fn 𝔰 w x.1.1 x.2)
    (a := fun x => Tm.val (vec 𝔰 w x.2) (𝔰.J N r x.1.1)) fun s c h => by
      refine (hasSum_sum fun i _ => (hasSum_val _ _).mul_left _).unique (hasSum_zero.congr_fun fun α => ?_)
      refine .trans ?_ (rel hS h (·.1.2) (μ := (𝔰.J N r · α)) (fun U V a b c => congrFun (J.dist r U V a b c) α)
        (fun U u h => congrFun (J.supp r U u fun y m => h y m.1) α) fun v => (⟨⟨(· (poleAt v α)), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : M p _ →ₗ[ℂ_[p]] ℂ_[p]) ∘ₗ L v)
      simp only [LinearMap.comp_apply, hL _ _ (WildTestFunctions.cc _ _), vec_apply, mul_assoc]; rfl
  choose T hT using this
  replace hT r Y (t : IsTest (invOn N S) Y) (W : WildTestFunctions 𝒦 𝒱) : T r (fn 𝔰 w Y W) = Tm.val (vec 𝔰 w W) (𝔰.J N r Y) := hT r (⟨Y, t⟩, W)
  refine ⟨T, hT, ⟨fun _ r d => alg_ind hS fun Y t W => ?_, fun _ _ _ _ _ _ => rfl, fun _ γ r => alg_ind hS fun Y t W => ?_⟩, fun r => alg_ind hS fun Y t W => ?_⟩
  · rw [hT r Y t, J.supp r Y (test_dom hS t) fun y m _ => (d.disjoint 𝔰.prime).ne_of_mem ((test_dom hS t).3 m.1) m.2 rfl, _root_.map_zero]
  · rw [fn_move, hT _ Y t, hT _ _ (test_move γ t), ← vec_mv lop, ← Tm.val_act, ← J.sym _ _ _ (test_dom hS (test_move γ t)), (move_inv γ).2.surjective.image_preimage]
  · refine (ArtinSoluble.Z.K.map_cob (LinearMap.applyₗ (fn 𝔰 w Y W)) T r).trans ?_
    simp only [LinearMap.applyₗ_apply_apply, hT _ Y t]
    rw [← ArtinSoluble.Z.K.map_cob, J.closed r Y (test_dom hS t), _root_.map_zero]

end ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
