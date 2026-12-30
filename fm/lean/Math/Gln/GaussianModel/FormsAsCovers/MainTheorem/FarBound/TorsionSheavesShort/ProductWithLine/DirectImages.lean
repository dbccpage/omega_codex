import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.DefectStability
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.NearlyRegular
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.MapsAndRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.HilbertPolynomial

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Spare
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Tests.Filtration Robustness
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.RegularPairs (IsNearThickComplex₂ IsFirm sp spMap)
open Robustness.Covers (In Cvx)
open Summit.Model (dim)
open Summit.Model.Over (Flat IsSteady Kernels IsPlain spread)
open Products.Rough (HasLengths ex dm)
open Far.Line (IsNear)
open Grand (PolyFun)
open QuaternionForms (Rk)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {M : Y.Mod H}
  {p a b v : Deg H} {K η : ℝ}

theorem reach_twist (s) : Summit.Model.reach (M.twist v) a b s = Summit.Model.reach M (a + v) (b + v) s := congrArg (fun f => (Rk (ModuleCat.Hom.hom f).range ⊥).toReal) (Covers.mul_twist M s)

theorem kernels_twist (h : Kernels M (a + v) b η) : Kernels (M.twist v) a b η := fun s m u => by rw [reach_twist, add_right_comm]; exact h s m u

variable (M p K) in
def IsTight : Prop := ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ c, In K p c → Kernels M c (θ • p) ε

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_rounding [NeZero d] (K : ℕ) : ∃ N ≥ K, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} (M : Y.Mod H) [HasLengths M] {p m η} (am : IsAmple (Y.all.rich H) p),
    0 ≤ η → (∀ c, In N p c → dim M c ≤ m ∧ fault M am.axes.cen p c ≤ η) → IsTight M p N → ∃ Q : Y.Cx H, IsNear (sp (hasRows M)) Q ((K : ℝ) • p) (N * η) (Y.all.rich H) ∧ IsThick Q := by
  obtain ⟨N, h⟩ := RegularPairs.exists_near d K
  have le : (N : ℝ) ≤ (N + K : ℕ) := Nat.cast_le.2 le_self_add
  refine ⟨N + K, le_add_self, fun {P _ X Y H} M _ p m η am η0 good tight => ?_⟩
  obtain ⟨Q, near, thin⟩ := h (Values.own am ⟨∅, ∅, ∅⟩) am.axes (sp (hasRows M)) (m := m) (η := η) rfl fun c k =>
    (good c (In.mono k am.nef le)).imp (len_eq_dim_of_hasRows _).trans_le (Values.flaw_spaces_le_flaw_top am.axes c).trans
  refine ⟨Q, near.mono (fun _ => id) (by gcongr), (isThick_iff am).2 (tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (thin_nonneg ..), fun ε pos => ?_⟩)⟩
  have lim (c : ℝ) := (continuous_const_mul c).tendsto' 0 0 (mul_zero c)
  obtain ⟨δ, δ0, lt⟩ := ((lim (cost d K * N * 2)).eventually_lt_const pos).exists_gt
  have := cost_twist_constant_pos d K
  filter_upwards [tight δ δ0, Icc_mem_nhdsGT one_pos, nhdsWithin_le_nhds ((lim m).eventually_le_const δ0)] with θ tight mθ (small : m * θ ≤ δ)
  refine lt_of_le_of_lt (thin_le_of (by positivity) fun y ⟨g, s, k, unit, e⟩ mem => (thin θ mθ y δ δ0.le fun c i => ?_).trans (by grw [mul_comm θ, small]; exact le_of_eq (by ring))) lt
  have eq : Y.all.value y = s := e ▸ value_of k
  rw [← of_value mem, len_eq_dim_of_hasRows, rank_act _ rfl]
  exact tight c (In.mono i am.nef le) _ (value_mem mem) (eq ▸ unit)

def scalars (𝔸 : Axes (Y.all.deg H) d) (i : Fin (d + 1)) : Subring.center Y.Ring := ⟨_, Frame.value_central (𝔸.central i)⟩

theorem cen_scalars (𝔸 : Axes (Y.all.deg H) d) : (Y.all.cen 𝔸.h <| scalars 𝔸 ·) = 𝔸.cen := funext fun i => Subtype.ext (of_value (𝔸.mem i))

variable (Y) in
abbrev old (dom : H.1 ∘ Prod.fst ∈ Deg H') : Y.all.Map Y.line.all H H' := (Link.raise Y).map dom

variable {dom : H.1 ∘ Prod.fst ∈ Deg H'} {N : Y.line.Mod H'} {c q : Deg H'}

theorem mul_old {s} (m : s ∈ Y.all.sec ↑(b - a)) : Summit.Model.Over.mul (Y := Y) ((old Y dom).res (N.twist c)) a b s =
    Summit.Model.Over.mul N ((old Y dom).deg a + c) ((old Y dom).deg b + c) ((Link.raise Y).ring s) := (Map.res_act _ _ m).trans (Covers.mul_twist N _)

theorem defect_directImage₂ {k} {x : Fin k → Subring.center Y.Ring} (m : ∀ i, (x i).1 ∈ Y.all.sec p) :
    Link.rowKoszulLength (Y := Y) ((old Y dom).res (N.twist c)) x p a ≤ Link.rowKoszulLength N (Link.raised <| x ·) ((old Y dom).deg p) ((old Y dom).deg a + c) := by
  have eq (n : ℕ) : (old Y dom).deg a + c + n • (old Y dom).deg p = (old Y dom).deg (a + n • p) + c := by rw [map_add, map_nsmul, add_right_comm]
  let e := LinearEquiv.piCongrRight fun T : Finset (Fin k) => (eqToIso (congrArg N.obj (eq T.card))).toLinearEquiv
  have key {a b a' b'} (u : a = a') (v : b = b') (s w) : eqToHom (congrArg N.obj v) (Summit.Model.Over.mul N a b s w) = Summit.Model.Over.mul N a' b' s (eqToHom (congrArg N.obj u) w) := by
    subst u v; rfl
  refine (Link.homology_near Rk (D := Link.differential N (Y.line.all.cen ((old Y dom).deg p) <| Link.raised <| x ·) _ _) e.toLinearMap fun v => funext fun U => ?_).trans (by simp; rfl)
  rw [Link.differential_apply (Y := Y) (M := (old Y dom).res (N.twist c))]
  refine (congrArg (eqToHom (congrArg N.obj (eq U.card))) (Link.differential_apply v U)).trans ((map_sum ..).trans (Finset.sum_congr rfl fun i k => ?_))
  rw [mul_old (Link.mem_erase (m i) k), map_zsmul, key (eq _) (eq _)]; rfl

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_slice [NeZero d] {J : ℕ} (J0 : 0 < J) : ∃ K ≥ J, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H'} (dom : H.1 ∘ Prod.fst ∈ Deg H')
    (N : Y.line.Mod H') [HasLengths N] (c) {p m} (am : IsAmple (Y.all.rich H) p) (χ : PolyFun (Deg H)), 0 ≤ p.1 →
    (∀ a, In K p a → letI b := (old Y dom).deg a + c; dim N b = χ a ∧ dim N b ≤ m ∧ Link.rowKoszulLength N (Link.raised <| scalars am.axes ·) ((old Y dom).deg p) b ≤ 0) →
    (∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a, In K p a → Kernels N ((old Y dom).deg a + c) ((old Y dom).deg (θ • p)) ε) → IsNearThickComplex₂ p J 0 ((old Y dom).res (N.twist c)) χ := by
  refine (exists_rounding d J).imp fun K ⟨le, round⟩ => ⟨le, fun {P _ X Y H H'} dom N _ c p m am χ pos good tight => ?_⟩
  let S : Y.Mod H := (old Y dom).res (N.twist c)
  have : HasLengths S := fun _ => ⟨hasRows N _⟩
  obtain ⟨Q, near, thick⟩ := round S (m := m) am le_rfl (fun a k => ⟨(good a k).2.1, ENNReal.ofReal_eq_zero.1 <| le_bot_iff.1 <| by
      rw [← kos_eq_fault (e := p) am.axes.mem, ← cen_scalars]; exact (defect_directImage₂ (p := p) fun i => value_mem (am.axes.mem i)).trans (good a k).2.2⟩)
    fun ε z => (tight ε z).mono fun θ h a k s m u => (h a k _ ((old Y dom).mem m) (u.map _)).trans_eq (by
      rw [add_right_comm, ← map_add]
      exact congrArg (fun f => (Rk (ModuleCat.Hom.hom f).range ⊥).toReal + ε) (mul_old (a := a) (b := a + θ • p) (by rwa [add_sub_cancel_left])).symm)
  rw [mul_zero] at near
  refine ⟨_, Q, near, isSoft_of_thin pos ((isThick_iff am).1 thick), congr(⇑$(polyFun_ext_range (am.smul (Nat.cast_pos.2 J0)) (p := Grand.GradedComplexes.hilbert Q) (q := χ) fun a k => ?_))⟩
  obtain ⟨_, u, v, l⟩ := near
  have x := abs_le.1 (abs_len_sub_le (u.app a)); have y := abs_le.1 (abs_len_sub_le (v.app a)); have z := abs_le.1 (Frame.abs_chi_le Q a)
  rw [show len ((sp (hasRows S)).obj a) = χ a from (len_eq_dim_of_hasRows _).trans (good a (In.mono k am.nef (Nat.cast_le.2 le))).1] at x
  change Q.obj.chi a = _; linarith only [x, y, z, l a k]

section
open Ranks
variable {P P' A A' R : Type} [Ring A] [Ring A'] [Ring R] [BigLength R] {S : Tests.Space P} {S' : Tests.Space P'} {d d' : ℕ} {F : Tests.Filtration S d A} {F' : Tests.Filtration S' d' A'}
  [F'.IsWhole] [F.IsWhole] {H : S.Convex} {H' : S'.Convex}

omit [F'.IsWhole] [F.IsWhole] in
theorem numbers_eq {E : (F.axes H).Mod R} {E' : (F'.axes H').Mod R} {a a'} (e : ∀ j, len ((coh j E').obj a') = len ((coh j E).obj a)) :
    E'.obj.chi a' = E.obj.chi a ∧ irreg E' a' = irreg E a :=
  ⟨let ⟨_, u, v⟩ := ((Frame.chi_eq_sum E' a').and (Frame.chi_eq_sum E a)).exists; by simp only [u, v, e],
    (Frame.hasSum_irreg ..).unique (by simpa only [e] using Frame.hasSum_irreg E a)⟩

set_option maxHeartbeats 800000 in
theorem exists_res {φ : F'.Map F H' H} (proper : φ.IsProper) {M f k k'} {E : (F.axes H).Mod R} (near : IsNear (RegularPairs.sp (M := M) f) E k η (F.rich H))
    (sub : ∀ a, Dom (F'.rich H') k' a → Dom (F.rich H) k (φ.deg a)) : ∃ E' : (F'.axes H').Mod R, IsNear (RegularPairs.sp (M := φ.res M) fun _ => f _) E' k' η (F'.rich H') ∧
      E'.obj.chi = E.obj.chi ∘ φ.deg ∧ ∀ a g, 0 ≤ g.1 → lossAt a (a + g) (F'.of g 1) E' = lossAt (φ.deg a) (φ.deg a + φ.deg g) (F.of (φ.deg g) 1) E := by
  obtain ⟨Z, u, v, near⟩ := near
  obtain ⟨E', e⟩ : ∃ E' : (F'.axes H').Mod R, ∀ j, Nonempty (coh j E' ≅ φ.res (coh j E)) := ⟨_, (Far.Line.coh_direct proper.axes · E)⟩
  have same a j : len ((coh j E').obj a) = len ((coh j E).obj (φ.deg a)) := RegularPairs.len_iso (e j).some a
  let T := GrMod.restrictF (Spaces R) _ _ φ.alg_mem
  have iso : RegularPairs.sp (M := φ.res M) (fun _ => f _) ≅ φ.res (RegularPairs.sp f) := Hom.isoMk' (fun _ => .refl _) fun _ _ _ m => (Category.comp_id _).trans
    (.trans (ObjectProperty.hom_ext _ (congrArg (toQuot R).map (M.restrict_act _ _ φ.alg_mem m))) (((RegularPairs.sp f).restrict_act _ _ φ.alg_mem m).symm.trans (Category.id_comp _).symm))
  refine ⟨E', IsNear.of_iso ⟨_, T.map u, T.map v ≫ (e 0).some.symm.hom, fun c k => ?_⟩ iso.symm, funext fun a => (numbers_eq (same a)).1, fun a g pos => ?_⟩
  · grw [RegularPairs.isoError_iso, (numbers_eq (same c)).2]; exact near _ (sub c k)
  rw [← map_add]
  refine (hasSum_lossAt _ _ _ E').unique ((hasSum_lossAt _ _ _ E).congr_fun fun j => .symm ?_)
  rw [isoError_eq, isoError_eq, same, same, RegularPairs.rank_iso (e j).some, GrMod.restrict_act _ _ _ _ (by simpa using of_mem ..), φ.alg_of (F'.one pos), φ.ring.map_one]

end

theorem value_directImage_of_isNear {f} {E : Y.line.Cx H'} {J} (near : IsNear (sp (M := N) f) E (K • q) η (Y.line.all.rich H')) (thick : IsThick E) (am : IsAmple (Y.line.all.rich H') q) (pos : 0 ≤ p.1)
    (sub : ∀ a, In J p a → In K q ((old Y dom).deg a)) : IsNearThickComplex₂ p J η ((old Y dom).res N) fun a => E.obj.chi ((old Y dom).deg a) := by
  obtain ⟨F, near, chi, same⟩ := exists_res (φ := old Y dom) (k' := J • p) ((Link.raise Y).isProper dom) near sub
  refine ⟨fun _ => f _, F, near, ?_, chi⟩
  simp only [loss_eq_sum]
  refine Finset.sum_const_zero (s := .range (d + 1)) (M := ℝ) |>.subst (motive := fun x => Tendsto _ (𝓝[>] 0) (𝓝 x)) (tendsto_finsetSum _ fun n _ => ?_)
  obtain ⟨k, x⟩ := (am.eventually ((old Y dom).deg (n • p))).exists
  have lim := (Layers.tendsto_along am thick (G := (old Y dom).deg p) (pos ·.1)).const_mul (cost (d + 1) k)
  rw [mul_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => (isSize_lossAt ..).nonneg _) (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => ?_) lim
  rw [same _ (θ • p) (smul_nonneg z.le pos)]
  exact cost_lossAt_le_const_mul_loss am.nef x (θ • (old Y dom).deg p) _ E

end FormsAsCovers.Summit.Far.Spare
