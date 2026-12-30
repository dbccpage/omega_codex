import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.AdaptedBasis
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.TameWildProduct
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.ApartmentValue
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2000
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]

namespace Tm
open ArtinSoluble.C.Rec (M)
open ArtinSoluble.L.Loc (ext0 IsCc subPole Q2)
open ArtinSoluble.L.Loc.LocalModelProperties (isCc_extendByZeroFromUnits)
open ArtinSoluble.L.Op (away)
open ArtinSoluble.L.Op.ZetaOperatorConstruction (ex)
attribute [-simp] Module.Basis.equivFun_symm_apply Module.Basis.equivFun_apply mem_co

section
variable {K L I : Type} [Field K] [NumberField K] [Algebra k K]

theorem co_zs_empty_eq_bot {J : Type} (o : J ≃ L ⊕ I ⊕ I) : co k (zs o ∅) = ⊥ := eq_bot_iff.2 fun _ h => funext fun j => h j <| by
  obtain ⟨_ | _ | _, rfl⟩ := o.symm.surjective j <;> simp [zs]

theorem above_ne_top (E : Set (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) : above k E ≠ ⊤ := fun h => by
  obtain ⟨l, -, w, e⟩ := mem_above.1 (Submodule.eq_top_iff'.1 h (blk (.of fun _ _ => 1)))
  exact zero_ne_one (congrFun₂ (blk.injective e) (.inr 0) (.inl 0))

def opn (e : Module.Basis L k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) (T : Set L) : Submodule k (SquareMatrix₁₃ (a + b) K) := if T = ∅ then ⊥ else if T = .univ then ⊤ else above k (e '' T)

theorem openPart_mono (e : Module.Basis L k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) {T T'} (h : T ⊆ T') : opn e T ≤ opn e T' := by
  unfold opn; split_ifs <;> simp_all [above_le, span_le_span]

theorem opn_eq_top_iff_univ (e : Module.Basis L k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) {T} : opn e T = ⊤ ↔ T = .univ := by
  have := e.index_nonempty
  unfold opn; split_ifs <;> simp [*, above_ne_top, Set.empty_ne_univ]

theorem exists_directions₂ [Fintype I] (h : Fintype.card I = Module.finrank k K * (a * b)) :
    ∃ (f : Module.Basis I k (Matrix (Fin a) (Fin b) K)) (δ : Module.Basis (Dir K a b) ℚ (I → k)), ∀ n : ℕ, (∀ d, f.equivFun.symm (n • δ d) = n • dirs K a b d) ∧
      .closure (.range (n • δ ·)) = (lt K a b n).comap f.equivFun.symm.toAddMonoidHom := by
  have f : Module.Basis I k (Matrix (Fin a) (Fin b) K) := (Matrix.stdBasis K _ _ |> (Module.finBasis k K).smulTower).reindex (Fintype.equivOfCardEq (by simp [h]))
  refine ⟨f, (dirs K a b).map (f.equivFun.restrictScalars ℚ), fun n => ⟨fun d => by rw [map_nsmul]; simp, .trans ?_ (AddSubgroup.map_equiv_eq_comap_symm f.equivFun.toAddEquiv _)⟩⟩
  simp only [lt, AddMonoidHom.map_closure, ← Set.range_comp', map_nsmul]; rfl

theorem HasCosetSum.pow {A : Type} [AddCommGroup A] {Λ : AddSubgroup (Matrix (Fin a) (Fin b) K)} {f : _ → A} {y} (h : HasCosetSum (away p Λ) f y) (i : ℕ) :
    HasCosetSum (away p Λ) (fun w => f (p ^ i • w)) y := by
  have := h.comap (nsmulAddMonoidHom (p ^ i)) fun y => ⟨((p ^ i : ℕ) : K)⁻¹ • y, by simp [← Nat.cast_smul_eq_nsmul K, (Fact.out : p.Prime).ne_zero]⟩
  rwa [show (away p Λ).comap (nsmulAddMonoidHom (p ^ i)) = away p Λ from
    le_antisymm (fun w ⟨j, m⟩ => ⟨j + i, by rwa [pow_add, mul_smul]⟩) fun w m => (away p Λ).nsmul_mem m _] at this
end

variable (𝔰 : Stage Q K F)

include 𝔰 in
variable (a b) in
theorem nontrivial_idx : Nontrivial (Idx F a ⊕ Idx F b) := ⟨.inl (nonempty_idx F a 𝔰.X).some, .inr (nonempty_idx F b 𝔰.X).some, Sum.inl_ne_inr⟩

theorem cycle_opened {L : Type} [Fintype L] (e : Module.Basis L k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) (φ n) : cycle (𝔰.opened φ) n e =
    cube (𝔰.flag φ) fun T : Set (Dir K a b ⊕ L) => ((1, rad (∑ d with .inl d ∈ T, n • dirs K a b d)), opn e (Sum.inr ⁻¹' T)) :=
  cube_congr fun s _ _ => by simp only [Stage.opened, List.map_map, comp_def, above_empty, above_univ, opn, dirs_eq_single_integralBasis]

abbrev lo2 (v) (l : SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) := (l.1.map (lo 𝔰.X v), l.2.map (lo 𝔰.X v))

variable (e : Module.Basis (Idx F a ⊕ Idx F b) k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K))

abbrev chart2 := mx (two (cv (N := a) F 𝔰.X) (cv (N := b) F 𝔰.X)) e

theorem isUnit_chart2 : IsUnit (chart2 𝔰 e) := isUnit_two (isUnit_matrixInBasis_coordVector F 𝔰.X (𝔰.basis a)) (isUnit_matrixInBasis_coordVector F 𝔰.X (𝔰.basis b)) e

theorem exists_cc {f : ∀ v, SquareMatrix₁₃ a (𝒦 v) × SquareMatrix₁₃ b (𝒦 v) → ℂ_[p]} (h : ∀ v, IsCc (f v)) :
    ∃ Ψ : (_ → Q2 p) → ℂ_[p], IsCc Ψ ∧ ∀ l, Ψ (Q.e ∘ l) = ∏ v, f v (lo2 𝔰 v (e.equivFun.symm l)) := by
  let m (g : GL (Idx F a ⊕ Idx F b) (Q2 p)) : (_ → Q2 p) ≃ₜ (_ → Q2 p) := ⟨⟨g.val.mulVec, g⁻¹.val.mulVec, fun _ => by simp, fun _ => by simp⟩,
    continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩
  let pr {A B : P → Type} [∀ v, TopologicalSpace (A v)] [∀ v, TopologicalSpace (B v)] : (∀ v, A v) × (∀ v, B v) ≃ₜ ∀ v, A v × B v :=
    ⟨⟨fun x v => (x.1 v, x.2 v), fun x => (fun v => (x v).1, fun v => (x v).2), fun _ => rfl, fun _ => rfl⟩, by fun_prop, by fun_prop⟩
  refine ⟨_, isCc_pi ((m (isUnit_chart2 𝔰 e).unit).trans (Homeomorph.sumArrowHomeomorphProdArrow.trans (((localMatrixHomeomorph F a).prodCongr (localMatrixHomeomorph F b)).trans pr))) h,
    fun l => Fintype.prod_congr _ _ fun v => congrArg (f v) ?_⟩
  rw [Homeomorph.trans_apply, show m (isUnit_chart2 𝔰 e).unit (Q.e ∘ l) = _ from matrixInBasis_mulVec _ e l]
  exact Prod.ext (unv_cv_eq_map_lo 𝔰 (e.equivFun.symm l).1 v) (unv_cv_eq_map_lo 𝔰 (e.equivFun.symm l).2 v)

theorem both_sides {s} {t : ∀ v, Pole p ((F v).Idx (a + b)) → ℂ_[p]} {t' : ∀ v, _} (H : ∀ v, IsTerm (F v) s (t v) (t' v)) (f) :
    ∃ (τ : M p _) (τ' : M p _) (i : ℕ) (B 𝔯 : _) (T : ∀ v, DominantFunction (F v) (a + b)) (x : Dat p _), Adapted (oo F a b) e f (p ^ i : ℕ) B 𝔯 ∧
    (∀ α, τ α = ∏ v, t v (poleAt v α)) ∧ (∀ α, τ' α = ∏ v, t' v (poleAt v (subPole Sum.inl α), poleAt v (subPole Sum.inr α))) ∧ (∀ v, (T v).Inv) ∧
    x.vec 𝔈 s = 𝔈.pull (mx (cv F 𝔰.X) B) τ ∧ DatOn s (em _ _ 𝔰) B x (tΨ 𝔰 T) (tP T) (tR T) ∧
    (∀ v, (∀ w ∈ radicalIntAddSubgroup (𝒦 v) a b, Periodic (ext0 (T v).Ψ) (tri 0 (p ^ i • w))) ∧
      ∀ l, HasCosetSum (radicalIntAddSubgroup (𝒦 v) a b) (fun w => ext0 (T v).Ψ (tri l (p ^ i • w))) (along (p ^ i) (ext0 (T v).Ψ) l)) ∧
    𝔈.pull (chart2 𝔰 e) τ' = vecOf Q s fun l u z => (∏ v, along (p ^ i) (ext0 (T v).Ψ) (lo2 𝔰 v (e.equivFun.symm l))) *
      (x.P.eval (sg Q s ∘ up (oo F a b) u 0) * sg Q s (of fun i => (𝔯.β i)ᵀ *ᵥ u).det *
        (x.R.eval (sg Q (!s) ∘ up (oo F a b) z 0) * sg Q (!s) (of fun i => 𝔯.α i *ᵥ z).det)) := by
  choose T ι _ T₁ T₂ inv et et' key using fun v => exists_along (H v)
  obtain ⟨i, hi⟩ := (eventually_all.2 fun v => eventually_along (isCc_extendByZeroFromUnits (T v).cc)).exists
  have p0 : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have := nontrivial_idx a b 𝔰
  obtain ⟨B, 𝔯, ad⟩ := exists_adapted (oo F a b) e f _ (Nat.cast_ne_zero.2 p0)
  obtain ⟨τ, eτ, r⟩ := exists_tensor 𝔰 s T
  obtain ⟨x, ex, d⟩ := r.dat B (isUnit_matrixInBasis_coordVector ..)
  choose τ₁ e₁ r₁ using fun n : ∀ v, ι v => exists_tensor 𝔰 s fun v => T₁ v (n v)
  choose τ₂ e₂ r₂ using fun n : ∀ v, ι v => exists_tensor 𝔰 s fun v => T₂ v (n v)
  choose τ' e' r' using fun n => (r₁ n).sum (r₂ n)
  choose y ey dy using fun n => (r' n).dat e (isUnit_chart2 𝔰 e)
  refine ⟨τ, ∑ n, τ' n, i, B, 𝔯, T, x, ad, by simp only [eτ, et, implies_true], fun α => ?_, inv, ex, d, hi, ?_⟩
  · refine (map_sum (AddMonoidHom.mk' (fun τ : M p _ => τ α) fun _ _ => rfl) τ' _).trans ?_
    change ∑ n, τ' n α = _
    simp only [et', Fintype.prod_sum, Finset.prod_mul_distrib, e', e₁, e₂]
  simp only [map_sum, chart2, ← ey, ← vecOf_fn Q]
  refine (map_sum ..).symm.trans (congrArg _ (funext₃ fun l u z => ?_))
  have un := isUnit_two (isUnit_em 𝔰 s (𝔰.basis a)) (isUnit_em 𝔰 s (𝔰.basis b)) e
  obtain ⟨U, hU⟩ := vecMul_surjective_iff_isUnit.2 un (sg Q s ∘ u)
  obtain ⟨Z, hZ⟩ : ∃ Z, mx (em2 a b 𝔰 !s) e *ᵥ sg Q (!s) ∘ z = Z := ⟨_, rfl⟩
  have m := Fintype.prod_congr _ _ fun v => key v ((hi v).2 (lo2 𝔰 v (e.equivFun.symm l))) (at2 U v) (at2 Z v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← ad.eval_P_mul_det_eq_prod d hU, ← ad.eval_R_mul_det_eq_prod d hZ, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.prod_sum,
    map_natCast, map_natCast, map_up, map_up, show ∑ v, (F v).a * (a * b) = Fintype.card (LocalVectorIndex F a b) by simp] at m
  have alg {Ψ q D P R S S' : ℂ_[p]} {c : ℕ} (m : Ψ * (q ^ c * D * P) * (q ^ c * R) = (q ^ 2) ^ c * S) (q0 : q ≠ 0) (u : IsUnit D) (e : D * S' = S) : S' = Ψ * (P * R) :=
    u.mul_left_cancel (mul_left_cancel₀ (pow_ne_zero c (pow_ne_zero 2 q0)) (by rw [e, ← m]; ring))
  refine alg m (Nat.cast_ne_zero.2 p0) ((isUnit_iff_isUnit_det _).1 un) ?_
  simp only [Finset.sum_apply, Finset.mul_sum, Finset.prod_mul_distrib]
  refine Fintype.sum_congr _ _ fun n => ?_
  rw [Dat.fn, mul_left_comm, ← mul_assoc (det _), ← hU, (dy n).P, (dy n).R, (dy n).Ψ, hZ, ← mul_assoc]; rfl

set_option maxHeartbeats 800000 in
theorem main {κ} (hκ : Q.IsKernel (J := Idx F a ⊕ Idx F b) 𝔰.cut 𝔰.μ κ) : ∃ ε : ℤˣ, ∀ (e : Module.Basis _ k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) φ, (∀ U ∈ inner k e, Good 𝔰.cut {U} φ) →
    ∀ᶠ n in big p, Const 𝔰.s (cycle (𝔰.opened φ) n e) fun β =>
      (ε : ℤ) * ex 𝔈 𝔰.cut (chart2 𝔰 e) κ (axes k _ 1) (ratTerm p n φ ∘ e.equivFun.symm) ((poleSum ..).symm β) := by
  have := nontrivial_idx a b 𝔰
  have := nonempty_idx F (a + b) 𝔰.X
  obtain ⟨f, δ, hδ⟩ := exists_directions₂ (k := k) (K := K) (a := a) (b := b) (I := LocalVectorIndex F a b) (by simp [finrank_k F 𝔰.X, Finset.sum_mul])
  refine (coord (oo F a b) 𝔰.eis (isK _ 𝔰) hκ δ).imp fun ε co' e φ gφ => ?_
  obtain ⟨U₀, m₀⟩ : (inner k e).Nonempty := ⟨_, {Classical.arbitrary _}, Set.singleton_ne_empty _, Set.singleton_ne_univ _, rfl⟩
  obtain ⟨I, _, ψ, r, gψ, eφ⟩ := exists_int (k := k) (𝔠 := 𝔰.cut) (gφ _ m₀).tame
  replace gψ (j U m) := gψ j _ (gφ U m)
  filter_upwards [big_dvd (Fact.out : p.Prime).not_dvd_one, eventually_all.2 fun j => big_term (gψ j _ m₀).tame] with n cop hn t t' H
  choose iψ pψ ψ' sψ using hn
  obtain ⟨τ, τ', i, B, 𝔯, T, x, ad, eτ, eτ', inv, ex', d, hi, lev⟩ := both_sides 𝔰 e H f
  obtain ⟨ρ, g, hρ, curveCocycle⟩ := curveCocycle_basis 𝔰 B
  replace hρ (w l) : (ρ (1, rad w)).val *ᵥ B.equivFun l = B.equivFun (tri 1 w * l) := by rw [hρ, inv_one, Units.val_one, mul_one]; rfl
  obtain ⟨Ψ', cc, eΨ⟩ := exists_cc 𝔰 e fun v => isCc_along (isCc_extendByZeroFromUnits (T v).cc) (p ^ i)
  have mem (d) : n • dirs K a b d ∈ lt K a b n := AddSubgroup.subset_closure ⟨d, rfl⟩
  have inp {A : Type} {φ : _ → A} (h : ∀ d l, φ (tri 1 (n • dirs K a b d) * l) = φ l) (h' : ∀ d, Periodic φ (tri 0 (p ^ i • n • dirs K a b d))) :
      ConstantTermCoordinateData (oo F a b) (fun m => ρ (1, rad (f.equivFun.symm m))) (n • δ ·) (φ ∘ B.equivFun.symm) :=
    ⟨fun d => B.equivFun.surjective.forall.2 fun l => by simp only [Function.comp_apply, hρ, (hδ n).1, LinearEquiv.symm_apply_apply, h], fun d l => by
      simp only [Function.comp_apply, map_add, ad.up, map_zero, (hδ n).1, Nat.cast_smul_eq_nsmul, h' d _]⟩
  have gψ' (j) := good_term e (gψ j) (sψ j)
  have key (j) := co' 𝔯 (fun m => ρ (1, rad (f.equivFun.symm m))) (fun m => ad.ν (hρ _)) g n (by rintro rfl; simp at cop) (ψ j ∘ B.equivFun.symm) _
    (fun T h h' => by simpa only [Set.image_singleton, ad.sub h] using (gψ j _ ⟨T, h, h', rfl⟩).comp B.equivFun.symm) (gψ' j)
    (inp (iψ j) fun d => pψ j _ (ArtinSoluble.L.Op.Tm.le_away (nsmul_mem (mem d) _))) x Ψ' cc (by
      simp only [d.Ψ]
      refine inp (fun d => tΨ_inv 𝔰 inv (lt_int 𝔰 (mem d))) fun d l => Fintype.prod_congr _ _ fun v => .trans (congrArg _ ?_) ((hi v).1 _ (lt_int 𝔰 (mem d) v) _)
      rw [Matrix.map_add _ (map_add _), tri_map, Matrix.map_smul _ _ (map_nsmul _ _)]
      simp only [Prod.fst_zero, Prod.snd_zero, Matrix.map_zero _ (lo 𝔰.X v).map_zero, Prod.mk_zero_zero])
    (fun m => (d.inv inv (hρ _)).2.1) (fun m => (d.inv inv (hρ _)).2.2) fun l => by
      simp only [(hδ n).2, d.Ψ, eΨ, Function.comp_apply, ad.up, Nat.cast_smul_eq_nsmul, tΨ, tri_map, Matrix.map_smul _ _ (map_nsmul (lo 𝔰.X _) _)]
      exact (hasCosetSum_tame_mul_wild_via_chineseRemainder 𝔰 cop.2 (((sψ j _).pow i).map (Int.castAddHom _)) fun v => (hi v).2 _).comap f.equivFun.symm.toAddMonoidHom fun y => ⟨f.equivFun y, by simp⟩
  simp only [eΨ, ← lev, ex'] at key
  have rt : ratTerm p n φ ∘ e.equivFun.symm = fun l => ∑ j, ((ψ' j ∘ e.equivFun.symm) l : Witt p) * r j := funext fun l => by
    simp only [eφ, ← zsmul_eq_mul]
    exact (HasCosetSum.sum .univ fun j => (sψ j _).map (zmultiplesHom _ (r j))).eq away_lt
  rw [← (poleSum p _ _).tsum_eq]
  simp only [Equiv.symm_apply_apply, Subring.coe_mul, mul_assoc, tsum_mul_left]
  simp only [show ∀ α, poleSum p (Idx F a) (Idx F b) α = (subPole .inl α, subPole .inr α) from fun _ => rfl, ← eτ, ← eτ']
  change val τ (cycle (𝔰.opened φ) n e) = (ε : ℤ) * val τ' (ex 𝔈 𝔰.cut (chart2 𝔰 e) κ (axes k _ 1) (ratTerm p n φ ∘ e.equivFun.symm))
  rw [rt, val_ex hκ.1 (isUnit_chart2 𝔰 e) fun j => by rw [axes, ArtinSoluble.L.Op.Ker.subs_tup_eq_range]; exact gψ' j, cycle_opened, Stage.flag, map_cube_susp]
  have mul {D V : Type} [Fintype D] (z : ℂ_[p]) (top c) (v : Set D → V) : z * cube (susp top c) v = cube (susp top (z * c ·)) v :=
    map_cube_susp (AddMonoidHom.mulLeft z) ..
  simp only [Finset.mul_sum, mul_left_comm ((ε : ℤ) : ℂ_[p]), ← key, cy, mul]
  rw [← cube_susp_sum]
  refine cube_susp (fun T => (opn_eq_top_iff_univ e).trans Set.eq_univ_iff_forall) fun s _ le nt => ?_
  have gd {A : Type} [AddCommGroup A] {φ : _ → A} (h : ∀ U ∈ inner k e, Good 𝔰.cut {U} φ) (γ : _ → GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b)) :
      Good 𝔰.cut (ArtinSoluble.L.Op.subs Prod.snd (s.map fun T => (γ T, opn e (Sum.inr ⁻¹' T)))) φ :=
    good_chain (h _ m₀) (le.map _ fun _ _ l => openPart_mono e (Set.preimage_mono l)) (List.forall_mem_map.2 fun T m ne =>
      have a : Sum.inr ⁻¹' T ≠ ∅ := fun h => ne (if_pos h)
      have b : Sum.inr ⁻¹' T ≠ .univ := mt Set.eq_univ_iff_forall.1 (nt T m)
      h _ ⟨_, a, b, (if_neg a).trans (if_neg b)⟩)
  simp only [zsmul_eq_mul] at eφ
  rw [curveCocycle _ _ (gd gφ _), eφ]
  refine (val_ex (isK _ 𝔰).1 (isUnit_matrixInBasis_coordVector ..) (fun j => good_map_vertex_basis (gd (gψ j) _) B _) r τ).trans ?_
  rw [List.map_map, List.map_map]
  refine congrArg (fun t => ∑ j, r j * M.pair (𝔰.κ _ t (ψ j ∘ B.equivFun.symm)) _) (List.map_congr_left fun T m => ?_)
  simp only [Function.comp_apply, vx, id, map_sum, (hδ n).1, ArtinSoluble.L.Op.FramedVertex.mk.injEq, true_and, opn]
  split_ifs with h h'
  · rw [h, Submodule.map_bot]; exact (co_zs_empty_eq_bot _).symm
  · exact (nt T m (Set.eq_univ_iff_forall.1 h')).elim
  · rw [Submodule.map_equiv_eq_comap_symm, ad.sub h]

end ArtinAllFields.EF.Op.Tm
