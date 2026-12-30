import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.CentralAction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTests
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors.KernelTranslationLemmas
open Loc
open Op hiding Level
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime]

section
variable {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {N : ℕ} {𝒱 : Weight N} (t : EndValuedBanachSpace F 𝒱)
def mv (α : C.Rec.Pole p (F.Idx N)) : 𝒱.End K ℂ_[p] := .of fun x y => t x y α

theorem null_mv : Loc.Null (mv t) := tendsto_pi_nhds.2 fun u => tendsto_pi_nhds.2 fun v => (zero_at_infty (t u v)).mono_left (cocompact_eq_cofinite _).ge

theorem mv_tr (δ g h α) : mv (tr δ g h t) α = 𝒱.loc δ h * F.act g h (mv t) α * 𝒱.loc δ g := by
  let E : C.Rec.M p (F.Idx N) →ₗ[ℂ_[p]] ℂ_[p] := ⟨⟨(· α), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have e (u v) : F.act g h (mv t) α u v = E (F.pull g h (t u v)) :=
    (𝔈.map_op (entryLinearMap (Z2 p) ℂ_[p] u v) (continuous_id.matrix_elem u v) (null_mv t) _ α).trans (congrFun (𝔈.op_eq_pull (F.isUnit_mulMat g h) (t u v)) α)
  rw [mul_assoc]
  refine Matrix.ext fun u v => (?_ : E (tr δ g h t u v) = _)
  simp only [tr, map_sum, E.map_smul, mul_assoc, Matrix.mul_apply, Finset.mul_sum, e, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem tr_one (δ) : tr δ 1 1 t = t := by funext u v; simp [tr, F.pull_one, Matrix.one_apply]

theorem move_eq (δ s g) : move δ s g t = (δ g.det).val⁻¹ • move 1 s g t := by
  have e (g) : 𝒱.loc δ g = (δ g.det).val • 𝒱.loc (R := ℂ_[p]) 1 g := by
    simp [Weight.twist]
  have k (g h) : tr δ g h t = ((δ g.det).val * (δ h.det).val) • tr 1 g h t := by
    have this (α) : mv (tr δ g h t) α = ((δ g.det).val * (δ h.det).val) • mv (tr 1 g h t) α := by
      rw [mv_tr, mv_tr, e g, e h, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
    exact funext₂ fun u v => DFunLike.ext _ _ fun α => congrFun₂ (this α) u v
  cases s
  · exact (k 1 g⁻¹).trans (congrArg (fun c : ℂ_[p] => c • tr 1 1 g⁻¹ t) (by simp))
  · exact (k g⁻¹ 1).trans (congrArg (fun c : ℂ_[p] => c • tr 1 g⁻¹ 1 t) (by simp))
end

variable {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {𝒱 : Weight N} {S : Set (RamanujanSelberg.Pl K)} {𝔠 : Op.Cut p} {f : (FiniteAdeles₈ K)ˣ → ℂ_[p]} {φ : AdelicMatrix K N → ℂ_[p]}

def tv (t : ∀ v, EndValuedBanachSpace (F v) 𝒱) := Op.tprod fun v => mv (t v)
theorem null_tensorVector (t : ∀ v, EndValuedBanachSpace (F v) 𝒱) : Loc.Null (tv t) := null_tprod fun _ => null_mv _

theorem norm_fn (A : Op.Aux p K) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (hU : IsNeat U) {ϰ : U →* ℂ_[p]ˣ} (h : IsLocallyConstant ϰ) (x) : ‖A.fn ϰ x‖ ≤ 1 := by
  refine (C.Rec.padicComplexIntegers₄ p).mul_mem ?_ ?_
  · obtain ⟨u, e⟩ | n := em (∃ u : U, u.1.val = Op.pr A.S x)
    · have : CompactSpace U := isCompact_iff_compactSpace.1 hU.compact
      rw [← e, StandardTests.ext0_nebentypusIndicator_val]
      exact ((Units.coeHom _).isOfFinOrder ((finite_powers (a := ϰ u)).1 (h.range_finite.subset fun _ ⟨n, e⟩ => ⟨u ^ n, (ϰ.map_pow _ _).trans e⟩)).inv).norm_eq_one.le
    · rw [StandardTests.ext0_nebentypusIndicator_eq_zero _ n]; exact zero_mem _
  obtain ⟨q, e⟩ := (StandardTests.isUnit_norm (Witt p) A).exists_right_inv
  have e := congrArg (Witt p).subtype e
  rw [map_mul, map_natCast, map_one] at e
  rw [outside, smoothing, Ring.inverse_eq_inv, inv_eq_of_mul_eq_one_right e]
  split_ifs
  exacts [sum_mem fun i _ => mul_mem (mul_mem (by simp) (pow_mem (Op.Ker.witt_le q.2) _)) (natCast_mem _ _), zero_mem _]

theorem unr (hf : IsFun p S f) {a : FiniteAdelicGeneralLinear₂ K N} (h : ∀ w, ArtinGalois.Z.cpt w a ∈ RamanujanSelberg.KO w N) (e : part (tame p K) a = a) (y) : f (y * part Sᶜ a.det) = f y := by
  rw [← e, AdelicRules.det_part, AdelicRules.part_part, Set.inter_comm]
  refine hf.unr _ _ fun w => ?_
  have l {g} (m : g ∈ RamanujanSelberg.KO w N) : ‖g.det.val‖ ≤ 1 := by
    obtain ⟨g, rfl⟩ := m
    rw [GeneralLinearGroup.map_det]; exact Valued.toNormedField.norm_le_one_iff.2 g.det.val.2
  have k := l (inv_mem (h w))
  rw [MonoidHom.map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (Units.norm_pos _)] at k
  rw [← AdelicRules.ev_apply, AdelicRules.ev_det]; exact (l (h w)).antisymm k

theorem ray_mul (hf : IsRay S f) (c) : IsRay S fun y => f (y * c) := hf.mono fun u h y => (congrArg f (mul_right_comm y (part S u) c)).trans (h _)

section
variable {k : Type} [Field k] [NumberField k] [Algebra k K] {Q : Quad p k 𝔰.𝔈} {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X)

theorem tensorVector_translate (t : ∀ v, EndValuedBanachSpace (F v) 𝒱) (a b : FiniteAdelicGeneralLinear₂ K N) (α) :
    tv (fun v => tr 1 (a.map (X.π v)) (b.map (X.π v)) (t v)) α = X.rep 𝒱 b * X.act a b (tv t) α * X.rep 𝒱 a := by
  have e (a : FiniteAdelicGeneralLinear₂ K N) : ZetaOperatorExistence.sigmaTensorMatrix (fun v => 𝒱.loc 1 (a.map (X.π v))) = X.rep 𝒱 a := (ZetaEigenvalues.tensor_local_eq_character_smul_rep X (χ := 1) a).trans (one_smul _ _)
  refine (congrArg ZetaOperatorExistence.sigmaTensorMatrix (funext fun v => mv_tr (t v) 1 (a.map (X.π v)) (b.map (X.π v)) (subPole (fun i => (⟨v, i⟩ : Op.Idx F N)) α))).trans ?_
  rw [← ZetaOperatorExistence.sigmaTensorMatrix_mul, ← ZetaOperatorExistence.sigmaTensorMatrix_mul, e, e, tv, X.act_tprod fun _ => null_mv _]; rfl

theorem rep_tame {a : FiniteAdelicGeneralLinear₂ K N} (e : part (tame p K) a = a) : X.rep 𝒱 a = 1 := by
  have k (a : FiniteAdelicGeneralLinear₂ K N) : ZetaOperatorExistence.sigmaTensorMatrix (fun v => 𝒱.loc 1 (a.map (X.π v))) = X.rep 𝒱 a := (ZetaEigenvalues.tensor_local_eq_character_smul_rep X (χ := 1) a).trans (one_smul _ _)
  rw [← (X.rep 𝒱).map_one, ← k, ← k, ← e]; simp only [ZetaEigenvalues.map_part, ZetaEigenvalues.pl_not_mem_tame, if_false, MonoidHom.map_one]

theorem norm_coef (h : IsReg 𝔠 S φ) (hf : IsRay S f) {r : ℝ} (hr : ∀ y, ‖f y‖ ≤ r) (l : ∀ x, ‖φ x‖ ≤ 1) (τ a a' α) : ‖Z.coef 𝔠 S f φ τ a a' α‖ ≤ r := by
  let G : AddSubgroup ℂ_[p] := ⟨⟨⟨{x | ‖x‖ ≤ r}, fun a b => C.Rec.Ser.add_le' a b⟩, by simpa using (norm_nonneg _).trans (hr 1)⟩, by simp⟩
  have m (x) : ZetaOperatorConstruction.fn Z S φ f a a' x ∈ G := by rw [ZetaOperatorConstruction.fn, ZetaOperatorConstruction.tw_eq h.unit]; exact (norm_mul_le_of_le (hr _) (l _)).trans (mul_one r).le
  have g := ZetaOperatorConstruction.good_fn Z h hf τ a a'
  rw [ZetaOperatorConstruction.coef_def]
  generalize ZetaOperatorConstruction.fn Z S φ f a a' = ϕ at m g
  obtain ⟨n, ψ, c, gd, e⟩ := (Tm.good_of_map (φ := fun x => ⟨_, m x⟩) G.subtype_injective g).exists_sum (by
    obtain ⟨q, e⟩ := (isUnit_witt fun h => 𝔠.coprime (h.trans 𝔠.dvd)).exists_right_inv
    have e : (𝔠.c : ℂ_[p]) * q = 1 := congrArg Subtype.val e
    refine Function.bijective_iff_has_inverse.2 ⟨fun x => ⟨q * x, (norm_mul_le_of_le (Op.Ker.witt_le q.2) x.2).trans (one_mul r).le⟩, fun x => ?_, fun x => ?_⟩ <;>
      ext <;> simp <;> linear_combination x.1 * e)
  obtain rfl : ϕ = fun x => ∑ i, ψ i x * (c i).1 := funext fun x => by simpa using congrArg G.subtype (e x)
  rw [ZetaOperatorConstruction.ex_eq (Z.isKernel 𝔠).toIsCochain (ZetaOperatorConstruction.unit Z _ _) gd]
  exact G.sum_mem fun i _ => (norm_mul_le_of_le (Op.Ker.witt_le (Subtype.prop _)) (c i).2).trans (one_mul r).le

open ZetaOperatorConstruction in
theorem coef_left (h : IsReg 𝔠 S φ) (hf : IsFun p S f) (γ) (τ : List _) (a a' α) :
    Z.coef 𝔠 S f φ (τ.map (γ * ·)) (iK K N (Prod.fst γ) * a) (iK K N (Prod.snd γ) * a') α = Z.coef 𝔠 S f φ τ a a' α := by
  have e : (τ.map (γ * ·)).map Z.vx = (τ.map Z.vx).map (Z.ρ γ • ·) := by simp only [List.map_map, Function.comp_def, Zeta.vx, map_mul, mul_smul]
  rw [coef_def, coef_def, e, ex_smul (Z.isKernel 𝔠).toIsCochain (ZetaOperatorConstruction.unit Z _ _) _ (e ▸ good_fn Z h hf.ray _ _ _), mul_assoc, Z.chart_mul, ← mul_assoc,
    ← X.mulMat_mul, _root_.mul_inv_rev, inv_mul_cancel_right, inv_mul_cancel_left]
  refine congrArg (ZetaOperatorConstruction.ex _ _ _ _ _ · α) (funext (Z.basis.equivFun.surjective.forall.2 fun l => ?_))
  have r (g : GL (Fin N) K) : rat g.val = (iK K N g).val := rfl
  have one (d) : f ((iK K N γ.2).det * a'.det / ((iK K N γ.1).det * a.det) / d) = f (a'.det / a.det / d) := by
    rw [mul_div_mul_comm, mul_div_assoc, mul_comm, ← MonoidHom.map_div _ (iK K N _), ← (iK K N).map_div, iK, GeneralLinearGroup.map_det]; exact hf.global _ _
  simp only [ZetaOperatorConstruction.fn, Z.ρ_eq, LinearEquiv.symm_apply_apply, ZetaOperatorConstruction.tw_eq h.unit, map_mul, one, r, map_inv, _root_.mul_inv_rev, Units.val_mul,
    mul_assoc, Units.inv_mul_cancel_left]

variable {d : Type} [Fintype d] [DecidableEq d] {t : C.Rec.Pole p (Op.Idx F N) → Matrix d d ℂ_[p]}

theorem ker_tame (h : IsReg 𝔠 S φ) (hf : IsRay S f) (ht : Loc.Null t) {g : FiniteAdelicGeneralLinear₂ K N} (e : part (tame p K) g = g) (τ a a') :
    Z.ker 𝔠 S f φ t τ (a * g⁻¹) a' = Z.ker 𝔠 S (fun y => f (y * part Sᶜ g.det)) (fun x => φ (g.val * x)) t τ a a' ∧
    Z.ker 𝔠 S f φ t τ a (a' * g) = Z.ker 𝔠 S (fun y => f (y * part Sᶜ g.det)) (fun x => φ (x * g.val)) t τ a a' := by
  have z : part (tame p K)ᶜ g = 1 := by rw [← e, AdelicRules.part_part, Set.compl_inter_self, AdelicRules.part_empty]
  have u := Z.ker_translate h hf ht τ a a' g⁻¹ 1
  have v := Z.ker_translate h hf ht τ a a' 1 g
  rw [Frame.act, ← X.mulMat_part] at u v
  simpa only [MonoidHom.map_inv, MonoidHom.map_one, z, inv_one, inv_inv, X.mulMat_one, Curve.op_one, one_div, div_one, Units.val_one, mul_one, one_mul] using And.intro u v

theorem ker_sum {I : Type} (s : Finset I) {φ : I → AdelicMatrix K N → ℂ_[p]} (h : ∀ i, IsReg 𝔠 S (φ i)) (hf : IsRay S f) (ht : Loc.Null t) (τ a a') :
    ∑ i ∈ s, Z.ker 𝔠 S f (φ i) t τ a a' = Z.ker 𝔠 S f (fun x => ∑ i ∈ s, φ i x) t τ a a' := by
  refine (hasSum_sum fun i _ => Z.hasSum_ker (h i) hf ht τ a a').tsum_eq.symm.trans (tsum_congr fun α => ?_)
  have := Z.coef_sum (fun i : s => h i) hf fun _ => 1
  simp only [one_smul, Finset.sum_fn] at this
  simp only [← s.sum_coe_sort, this, Finset.sum_smul]

theorem ker_mul (h : IsReg 𝔠 S φ) (hf : IsRay S f) (c : ℂ_[p]) (τ a a') : Z.ker 𝔠 S f (fun x => c * φ x) t τ a a' = c • Z.ker 𝔠 S f φ t τ a a' := by
  simp only [Zeta.ker, ZetaOperatorConstruction.coef_mul Z h hf (.id _ _) c (f' := f) (φ' := fun x => c * φ x) fun _ _ => mul_left_comm _ _ _, AlgHom.id_apply, mul_smul, tsum_const_smul'']

theorem ker_add {g} (h : IsReg 𝔠 S φ) (hf : IsRay S f) (hg : IsRay S g) (ht : Loc.Null t) (c e : ℂ_[p]) :
    Z.ker 𝔠 S (c • f + e • g) φ t = c • Z.ker 𝔠 S f φ t + e • Z.ker 𝔠 S g φ t := by
  funext τ a a'
  refine (tsum_congr fun α => ?_).trans (((Z.hasSum_ker h hf ht τ a a').const_smul c).add ((Z.hasSum_ker h hg ht τ a a').const_smul e)).tsum_eq
  rw [ZetaOperatorConstruction.coef_comb Z (f := (cond · f g)) (fun _ => h) (Bool.rec hg hf) (.id _ _) (cond · c e) (by simp [add_mul, mul_assoc])]
  simp only [Fintype.sum_bool, cond_true, cond_false, AlgHom.id_apply, add_smul, mul_smul]
end

theorem multi_of_sum {I : Type} {V : P → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ_[p] (V v)] {m : (∀ v, V v) → ℂ_[p]} (c : I → ℂ_[p])
    (l : I → ∀ v, V v →ₗ[ℂ_[p]] ℂ_[p]) (h : ∀ t : ∀ v, V v, HasSum (fun i => c i * ∏ v, l i v (t v)) (m t)) : ∃ M : MultilinearMap ℂ_[p] V ℂ_[p], ∀ t, M t = m t := by
  obtain ⟨L, h⟩ : ∃ L : I → MultilinearMap ℂ_[p] V ℂ_[p], ∀ t, HasSum (L · t) (m t) := ⟨fun i => c i • (MultilinearMap.mkPiAlgebra _ P _).compLinearMap (l i), h⟩
  refine ⟨⟨m, fun _ _ _ _ => (h _).unique ?_, fun _ _ _ _ => (h _).unique ?_⟩, fun _ => rfl⟩ <;> simp
  exacts [(h _).add (h _), (h _).mul_left _]

theorem multi_on {E G : Type} {V : P → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ_[p] (V v)] [AddCommGroup E] [Module ℂ_[p] E] [AddCommGroup G] [Module ℂ_[p] G]
    (R : Submodule ℂ_[p] E) (m : E → (∀ v, V v) → G) (h : ∀ f : R, ∃ M : MultilinearMap ℂ_[p] V G, ∀ t, M t = m f t)
    (l : ∀ (f g : R) t (c e : ℂ_[p]), m (c • f.1 + e • g.1) t = c • m f t + e • m g t) : ∃ M : MultilinearMap ℂ_[p] V (E →ₗ[ℂ_[p]] G), ∀ t, ∀ f ∈ R, M t f = m f t := by
  choose M e using h
  obtain ⟨π, h⟩ := (LinearMap.id : R →ₗ[ℂ_[p]] R).exists_extend
  exact ⟨⟨fun t => ⟨⟨fun f => M (π f) t, fun f g => by simpa [e] using l (π f) (π g) t 1 1⟩, fun c f => by simpa [e] using l (π f) 0 t c 0⟩,
    by intros; ext; simp, by intros; ext; simp⟩, fun t f r => (congrArg (M · t) (LinearMap.congr_fun h ⟨f, r⟩)).trans (e _ _)⟩

variable {X : Frame 𝔰.Q K 𝒦} (Z : Zeta F N 𝔰.𝔭 X) {A : Op.Aux p K} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {ϰ : U →* ℂ_[p]ˣ} {u v : P}

theorem kerOf_eq (t : ∀ v, EndValuedBanachSpace (F v) 𝒱) : kerOf ϰ Z A f t = Z.ker A.cut A.S f (A.fn ϰ) (tv t) := rfl
theorem atP_eq (g : GL (Fin N) _) : atP X v g = finitePlaceInclusion₂ (X.pl v) (g.map (X.iso v).symm.toRingHom) := rfl

theorem map_atP (g : GL (Fin N) _) : (atP X v g).map (X.π v) = g := by
  rw [ZetaEigenvalues.map_π, atP_eq, AdelicRules.component_localEmbedding₃]; exact Units.ext (Matrix.ext fun _ _ => (X.iso v).apply_symm_apply _)
theorem map_atP_ne (h : u ≠ v) (g : GL (Fin N) _) : (atP X v g).map (X.π u) = 1 := by
  rw [ZetaEigenvalues.map_π, atP_eq, AdelicRules.cpt_jF_of_ne (X.pl.injective.ne h), MonoidHom.map_one]
theorem atP_map_eq_part (a : FiniteAdelicGeneralLinear₂ K N) : atP X v (a.map (X.π v)) = part {X.pl v} a := by
  rw [ZetaEigenvalues.map_π, atP_eq, ← AdelicRules.localEmbedding_cpt_eq_part]; exact congrArg _ (Units.ext (Matrix.ext fun _ _ => (X.iso v).symm_apply_apply _))

theorem part_det_atP (h : X.pl v ∈ S) (g : GL (Fin N) _) : part S (atP X v g).det = X.inc v g.det := by
  have := ZetaEigenvalues.prod_inc X (atP X v g)
  rw [Fintype.prod_eq_single v fun u n => by rw [map_atP_ne n, MonoidHom.map_one, map_one], map_atP] at this
  rw [this, ← AdelicRules.det_part, ← AdelicRules.det_part, atP_eq, StandardTests.part_localEmbedding_eq_self h, StandardTests.part_localEmbedding_eq_self (Set.mem_compl (ZetaEigenvalues.pl_not_mem_tame X v))]

theorem kerOf_tr (h : IsReg A.cut A.S (A.fn ϰ)) (hf : IsRay A.S f) (t : ∀ v, EndValuedBanachSpace (F v) 𝒱) (g g' : GL (Fin N) (𝒦 v)) (τ a a') :
    kerOf ϰ Z A f (Function.update t v (tr 1 g⁻¹ g'⁻¹ (t v))) τ a a' =
      X.rep 𝒱 (atP X v g')⁻¹ * kerOf ϰ Z A (fun y => f (y * X.inc v (g * g').det)) t τ (a * atP X v g) (a' * (atP X v g')⁻¹) * X.rep 𝒱 (atP X v g)⁻¹ := by
  have e : Function.update t v (tr 1 g⁻¹ g'⁻¹ (t v)) = fun u => tr 1 ((atP X v g)⁻¹.map (X.π u)) ((atP X v g')⁻¹.map (X.π u)) (t u) :=
    Function.update_eq_iff.2 ⟨by simp only [MonoidHom.map_inv, map_atP], fun u n => by simp only [MonoidHom.map_inv, map_atP_ne n, inv_one, tr_one]⟩
  rw [e, ← part_det_atP (S := A.Sᶜ) fun h => ZetaEigenvalues.pl_not_mem_tame X v (A.sub h), (atP X v).map_mul]
  have o (x) : A.fn ϰ ((atP X v g)⁻¹.val * x * (atP X v g')⁻¹.val) = A.fn ϰ x := by
    have z (g : GL (Fin N) _) : Op.pr (tame p K) (atP X v g)⁻¹.val = 1 := by rw [← (atP X v).map_inv, atP_eq]; exact congrArg Units.val (StandardTests.part_localEmbedding_of_notMem (ZetaEigenvalues.pl_not_mem_tame X v) _)
    rw [← h.off_p, MonoidHom.map_mul, MonoidHom.map_mul, z, z, one_mul, mul_one, h.off_p]
  generalize atP X v g = g, atP X v g' = g' at o ⊢
  rw [kerOf_eq, kerOf_eq, Z.ker_translate h (ray_mul hf _) (null_tensorVector t), ← MonoidHom.map_div, div_eq_mul_inv, ← _root_.mul_inv_rev]
  simp only [MonoidHom.map_inv, inv_mul_cancel_right, o]
  have n : Loc.Null (X.act g⁻¹ g'⁻¹ (tv t)) := 𝔰.𝔈.null_op (X.isUnit_mulMat _ _) (null_tensorVector t)
  refine (tsum_congr fun α => ?_).trans (((Z.hasSum_ker h hf n τ a a').mul_left _).mul_right _).tsum_eq
  simp only [← MonoidHom.map_inv]
  rw [tensorVector_translate, Matrix.mul_smul, Matrix.smul_mul]

theorem prod_nebentypusIndicator₂ {hU Λ} (fit : Fits X 𝒱 hU ϰ S Λ) (a : FiniteAdelicGeneralLinear₂ K N) : ∏ v, nebentypusIndicator (Λ v).J (Λ v).ϰ (a.map (X.π v)) = nebentypusIndicator U ϰ (part (tame p K)ᶜ a) := by
  by_cases m : ∀ v, a.map (X.π v) ∈ (Λ v).J
  swap
  · obtain ⟨v, n⟩ := not_forall.1 m
    rw [ZetaEigenvalues.nebentypusIndicator_of_not_mem (mt (fit.mem a).1 m)]; exact Finset.prod_eq_zero (Finset.mem_univ v) (FarAux.nebentypusIndicator_of_notMem _ _ n)
  rw [← X.range_place, ← Set.image_univ, ← Finset.coe_univ]
  induction (Finset.univ : Finset P) using Finset.induction with
  | empty => simp
  | insert v T n ih =>
    obtain ⟨g, hg⟩ : ∃ g : (Λ v).J, g.1 = a.map (X.π v) := ⟨⟨_, m v⟩, rfl⟩
    obtain ⟨u, e, k⟩ := fit.neb v g
    rw [Finset.prod_insert n, ih, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, AdelicRules.part_union (by simpa), ← atP_map_eq_part, ← hg, ← e, ZetaEigenvalues.nebentypusIndicator_mul₂ (.inl u.2),
      FarAux.nebentypusIndicator_of_mem, ZetaEigenvalues.nebentypusIndicator_of_mem₂ u.2, ← k, Units.val_inv_eq_inv_val]

end ArtinSoluble.L.Multivectors.KernelTranslationLemmas
