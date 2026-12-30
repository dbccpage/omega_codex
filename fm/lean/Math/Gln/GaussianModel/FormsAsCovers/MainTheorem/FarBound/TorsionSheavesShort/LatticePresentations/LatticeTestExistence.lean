import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticePairs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Tests.Mods (res)
open FormsAsCovers.Language (Rich)
open Transport.Frame (irreg)
open Robustness (Sub Gauged)
open Robustness.Inner (shift)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {r : ℕ} {l : Stage r} {V : Type} [AddCommGroup V] [Module l.c.R V] {ρ : l.B →+* Module.End l.c.R V} {Γ Z : Sub l.𝒜 ρ}

open Infinity.True.Inverse.Down in
theorem koszulDefect_eq_ofReal (fin : Z.IsFinite) (n : ℤ) :
    PartialClassEmbedding.koszulIrregularity (ρ.comp l.𝔸.toSpace.ring) (Z.row ∘ l.𝔸.toSpace.deg) (r + 1 + n) = .ofReal (Robustness.Ranks.koszulHomologyLength₃ l.𝔸 (Z.sp none) (n • l.𝔸.h)) := by
  have mem {a b x} (m : x ∈ spaceDeg r (b - a)) : l.𝔸.toSpace.ring x ∈ l.𝒜 (l.𝔸.toSpace.deg b - l.𝔸.toSpace.deg a) := map_sub l.𝔸.toSpace.deg b a ▸ l.𝔸.toSpace.mem _ _ m
  have k : Keeps (spaceDeg r) (ρ.comp l.𝔸.toSpace.ring) (Z.row ∘ l.𝔸.toSpace.deg) := fun _ _ _ m => Z.stable (mem m)
  have eq (a : ℤ) : Z.row (l.𝔸.toSpace.deg (a + n)) = Z.row (l.𝔸.toSpace.deg a + n • l.𝔸.h) := congrArg _ (map_add ..)
  let f : k.mod.twist n ⟶ (Language.Thick.twistRestrictFunctor₂ l.𝔸 l.c.R (n • l.𝔸.h)).obj (Z.mod none) :=
    GrMod.homMk (fun a => ModuleCat.ofHom (Sub.cls _ ∘ₗ Submodule.inclusion (eq a).le)) fun a b x m => by
      change k.mod.act (a + n) (b + n) x ≫ _ = _
      rw [GrMod.mk'_act (show x ∈ spaceDeg r (b + n - (a + n)) by rwa [add_sub_add_right_eq_sub])]
      refine .trans ?_ (congrArg (_ ≫ ·) (GrMod.restrict_act l.𝔸.toSpace.deg l.𝔸.toSpace.ring l.𝔸.toSpace.mem ((Z.mod none).twist (n • l.𝔸.h)) m).symm)
      ext v
      exact (Sub.act_cls (A := Z) (C := none) (b := l.𝔸.toSpace.deg b + n • l.𝔸.h) (by rw [add_sub_add_right_eq_sub]; exact mem m) ⟨v.1, (eq a).le v.2⟩).symm
  rw [k.koszulIrregularity_eq_total, ← tot_onRay, fin.sp_eq]
  let N := Rate.Fast.toSpaces.obj ⟨_, fin.hasRows none⟩
  have len (a) : elen (((Frame.rowModuleFunctor _ _).obj N).obj a) = elen ((Z.mod none).obj a) := (Frame.length_gradedPoints_obj N a).trans (ENNReal.ofReal_toReal (fin.hasRows none a))
  refine tsum_congr fun j => (kl_twist (n := n)).symm.trans (.trans (congrFun₂ (kl_iso ((HomologicalComplex.singleMapHomologicalComplex (GrMod.twistF _ _ n) _ 0).app k.mod)) _ _)
    (kl_congr (f ≫ (Language.Thick.twistRestrictFunctor₂ l.𝔸 l.c.R (n • l.𝔸.h)).map (Frame.liftToModuleHom (M := Z.mod none) (N := N) (𝟙 _))) (fun _ => (len _).trans_ne (fin.hasRows _ _)) fun a => ?_))
  have : IsIso (f.app a) := (ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (show (v.1 : V) = (0 : V) from (Sub.cls_eq_zero (A := Z) (C := none) (ξ := ⟨v.1, (eq a).le v.2⟩)).1 e),
    (Sub.cls_surjective _).comp fun v => ⟨⟨v.1, (eq a).ge v.2⟩, rfl⟩⟩
  have e := serreQuotientLength_congr ((toQuot _).mapIso (asIso (f.app a)))
  refine ⟨(e.trans (len _).symm).le, le_of_eq ((Frame.length_cokernel_add_erank
    ((Frame.liftToModuleHom (M := Z.mod none) (N := N) (𝟙 _)).app (l.𝔸.toSpace.deg a + n • l.𝔸.h))).symm.trans ?_)⟩
  refine .trans (congrArg₂ (· + ·) (Frame.null_liftToModuleHom (M := Z.mod none) (N := N) (𝟙 _) _) rfl) ((zero_add _).trans (imageLength_epi_comp (f.app a) _).symm)

open FormsAsCovers.Shear (tw) in
def cohTw {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [Ring R] [BigLength R]
    (X : 𝔸.Mod R) (g) : coh 0 ((tw 𝔸 R g).obj X) ≅ (coh 0 X).twist g := Nonempty.some <| by
  obtain ⟨K, h, ⟨i⟩⟩ := X.obj.exists_saturated
  have rows {K} (h : ∀ a, 𝔸.Saturated (R := R) K a) := GrMod.isoMk (fun a => @asIso _ _ _ _ _ (Rate.Roof.isIso_toRows (h a) 0)) ((Rate.Roof.toRows 𝔸 R 0).app K).comm
  let e := (Rate.Roof.Rows 𝔸 R 0).mapIso ((Axes.Model.twist g).on i) ≪≫ (rows fun a => saturated_twist.2 (h (a + g))).symm ≪≫
    (GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).mapIso ((K.sc 0).mapHomologyIso (GrMod.twistF 𝒜 _ g)) ≪≫ (GrMod.twistF 𝒜 _ g).mapIso (rows h ≪≫ (Rate.Roof.Rows 𝔸 R 0).mapIso i.symm)
  exact ⟨GrMod.isoMk (fun a => ObjectProperty.isoMk _ ((GrMod.eval 𝒜 _ a).mapIso e)) fun a b x => ObjectProperty.hom_ext _ (e.hom.comm a b x)⟩

structure Test.Couple (T : Test l.𝔸) (N : ℕ) (Γ Z : Sub l.𝒜 ρ) (a a' : ℝ) (η : ℝ≥0) : Prop where
  finite : Γ.IsFinite
  le : Z ≤ Γ
  top : T.Has ρ N Γ.row η a
  bot : ∃ W ≤ Z, (∀ n ∈ Icc 1 N, 𝔤 (Z.row (n • l.h)) (W.row (n • l.h)) ≤ η) ∧ T.Has ρ N W.row η a'

def Spanned (Δ : Set l.G) (η : ℝ) (M : l.Mod) (Q : l.Cx) : Prop := ∃ (U : _) (u : U ⟶ M) (v : U ⟶ coh 0 Q), ∀ a ∈ Δ, isoError (u.app a) ≤ η ∧ isoError (v.app a) ≤ η ∧ irreg Q a = 0

theorem Spanned.shift {Δ Δ' η Q} (h : Spanned Δ η (Γ.sp Z) Q) (fin : Γ.IsFinite) (g) (sub : ∀ a ∈ Δ', a + g ∈ Δ) :
    Spanned Δ' η ((Robustness.Inner.shift Γ g).sp (Robustness.Inner.shift Z g)) ((Shear.tw _ _ g).obj Q) := by
  have fin' : (Robustness.Inner.shift Γ g).IsFinite := fun _ => fin _
  rw [fin.sp_eq] at h; rw [fin'.sp_eq]
  obtain ⟨U, u, v, h⟩ := h
  let f : (Γ.mod Z).twist g ⟶ (Robustness.Inner.shift Γ g).mod (Robustness.Inner.shift Z g) := GrMod.homMk (fun _ => 𝟙 _) fun a b x m => ModuleCat.hom_ext <| LinearMap.ext <|
    (Sub.cls_surjective (A := Γ) (C := Z) _).forall.2 fun v => (Sub.act_cls (A := Γ) (C := Z) (b := b + g) (by rwa [add_sub_add_right_eq_sub]) v).trans
      (Sub.act_cls (A := Robustness.Inner.shift Γ g) (C := Robustness.Inner.shift Z g) m v).symm
  refine ⟨_, (GrMod.twistF _ _ g).map u ≫ Rate.Fast.toSpaces.map (X := ⟨(Γ.mod Z).twist g, fun _ => fin.hasRows Z _⟩) (Y := ⟨_, fin'.hasRows _⟩) ⟨f⟩, (GrMod.twistF _ _ g).map v ≫ (cohTw Q g).inv, fun a m => ?_⟩
  obtain ⟨x, y, z⟩ := h _ (sub a m)
  exact ⟨le_of_eq_of_le (congrArg isoError (ObjectProperty.hom_ext _ ((congrArg (_ ≫ ·) ((toQuot _).map_id _)).trans (Category.comp_id _)))) x,
    (isoError_comp_le ..).trans (by rwa [isoError_of_isIso ((cohTw Q g).inv.app a), add_zero]), (Frame.irreg_tw ..).trans z⟩

variable (r) [NeZero r]

theorem exists_couple : ∃ (K : ℕ) (C : ℝ≥0), ∀ {l : Stage r} {T : Test l.𝔸} {V : Type} [AddCommGroup V] [Module l.c.R V] {ρ : l.B →+* Module.End l.c.R V} {Γ Z : Sub l.𝒜 ρ} {N η a a'} {ε : ℝ} {Q},
    T.Suits l → T.Couple N Γ Z a a' η → K + r ≤ N → Infinity.Thickness.Thick T.ξ Q → 2 * (r + 1) * η ≤ ε → ∀ {J}, K ≤ J → Near J ε ((shift Γ (r • l.h)).sp (shift Z (r • l.h))) Q →
      |T.back Q - (a - a')| ≤ C * ε := by
  obtain ⟨⟨K, -, upper⟩, c⟩ := And.intro (Far.Line.exists_upper r) (cost_twist_constant_pos r r)
  refine ⟨K, (cost r r * (12 * (K * K)) + 1).toNNReal, fun {l T V _ _ ρ Γ Z N η a a' ε Q} s p le has small J far near => ?_⟩
  obtain ⟨⟨E, f, x, tE, vE⟩, W, sub, gap, F, g, y, tF, vF⟩ := And.intro p.top p.bot
  let κ : Kind l.𝒜 := ⟨(T.ξ · |>.x) '' .Ioi 0, ∅, ∅⟩
  have mem {X : l.Cx} (t : Infinity.Thickness.Thick T.ξ X) : κ.Has l.h X := ⟨squeeze_zero (fun _ => thin_nonneg ..) (fun θ => (s.norm_res X θ).symm ▸
    thin_le_of (loss_nonneg ..) (Set.forall_mem_image.2 fun δ p m => s.unique p m ▸ le_rfl)) t, nofun, nofun⟩
  obtain ⟨u, v, z, exact⟩ := sup_of_le_left (show none ≤ shift Z (r • l.h) from fun _ => bot_le) ▸
    Sub.IsFinite.exists_short (A := shift Γ (r • l.h)) (A₁ := shift Z (r • l.h)) (fun _ => p.finite _) (fun _ => p.le _) none
  have key (o : ℝ) (unit : |o| = 1) : o * (value T.t E - value T.t F - T.back Q) / cost r r ≤ 12 * (K * K) * ε := by
    obtain ⟨σ, -, maps, rows, ext⟩ := upper (l := { l with κ }) (t := (o * T.back · / cost r r)) rfl ⟨nofun, nofun⟩ (fun _ _ _ t _ _ _ => by dsimp only; rw [T.back_add t]; ring)
      fun X k => by
        rw [abs_div, abs_mul, unit, one_mul, abs_of_pos c, div_le_iff₀' c]
        exact (T.bound _ ((s.thick (U := κ.U) (fun δ p => ⟨δ, p, rfl⟩) k.thick).twist l.A.toAmple _)).trans ((s.size_eq _).ge.trans (size_tw l.ample.nef dom_back X))
    have one {M X J e} (n : Near (l := l) J e M X) (far : K ≤ J) (t) (k : e ≤ ε) : |σ M - o * T.back X / cost r r| ≤ 4 * (K * (K * ε)) :=
      (n.abs_le far maps (rows (mem t))).trans (by gcongr)
    have back (X : l.Cx) : T.back ((Shear.tw _ _ (r • l.h)).obj X) = value T.t X := by simp [Test.back, value, Large.chi]
    have i := abs_le.1 (one (x.isNear p.finite le_rfl (by simp) s.h le) le_rfl (tE.twist l.A.toAmple _) small)
    have j := abs_le.1 (one (y.isNear (p.finite.mono p.le) sub gap s.h le) le_rfl (tF.twist l.A.toAmple _) small)
    have k := abs_le.1 (one near far has le_rfl)
    have := ext (η := 0) u v z fun n _ => by
      have e := (GrMod.shortExact_iff _).1 exact (n • l.h)
      have : Mono (u.app (n • l.h)) := e.mono_f; have : Epi (v.app (n • l.h)) := e.epi_g
      have k := len_add _ e
      rw [Far.Line.inexact, rank_of_mono, rank_of_epi]; dsimp at k ⊢; linarith
    simp only [back, mul_zero, mul_sub, sub_div] at i j this ⊢; linarith
  have i := (div_le_iff₀ c).1 (key 1 abs_one); have j := (div_le_iff₀ c).1 (key (-1) (by simp))
  rw [Real.coe_toNNReal _ (by positivity)]; rw [abs_le] at vE vF ⊢
  constructor <;> nlinarith [mul_nonneg r.cast_nonneg η.coe_nonneg]

theorem exists_has_sub (b : ℕ) : ∃ (N : ℕ) (C : ℝ≥0), ∀ {l : Stage r} {T : Test l.𝔸} {V : Type} [AddCommGroup V] [Module l.c.R V] {ρ : l.B →+* Module.End l.c.R V} {Γ Z : Sub l.𝒜 ρ}
    {η : ℝ≥0} {a Q}, T.Suits l → T.Acts ρ → Γ.IsFinite → Z ≤ Γ → T.Has ρ N Γ.row 0 a → Infinity.Thickness.Thick T.ξ Q →
      Spanned ((· • l.h) '' .Iic N) η (Γ.sp Z) Q → T.Has ρ b Z.row (C * η) (a - value T.t Q) := by
  obtain ⟨K, C, main⟩ := exists_couple r
  obtain ⟨A, eA⟩ : ∃ A : ℝ≥0, 2 * weight r ≤ A := ⟨_, Real.le_coe_toNNReal _⟩
  obtain ⟨M, eM⟩ : ∃ M, more r (b + (K + r)) = M := ⟨_, rfl⟩
  refine ⟨M + (K + r), M * A + C * (2 * (r + 1) * (M * A) + 1), fun {l T V _ _ ρ Γ Z η a Q} s acts fin le top has span => ?_⟩
  have fair : IsNearlyRegularLattice l.𝔸 ρ M Z.row (A * η) := ⟨fun _ _ => fin.mono le _, fun i x y => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = r + 1 + n := ⟨(i - (r + 1)).toNat, by omega⟩
    obtain ⟨U, u, v, h⟩ := span
    replace h (k) (o : k < r + 2) := h ((n : ℤ) • l.𝔸.h + k • l.𝔸.h) ⟨n + k, show n + k ≤ _ by omega, by rw [s.h]; module⟩
    obtain ⟨_, _, _, e⟩ := sup_of_le_left (show none ≤ Z from fun _ => bot_le) ▸ fin.exists_short le none
    have z := (top.isNearlyRegularLattice_of_has Γ.stable).flaw _ x (by omega)
    rw [koszulDefect_eq_ofReal fin, mul_zero, ENNReal.coe_zero, le_zero_iff, ENNReal.ofReal_eq_zero] at z
    rw [koszulDefect_eq_ofReal (fin.mono le), ENNReal.ofReal_le_coe, NNReal.coe_mul]
    have : Same l.𝔸 l.𝔸 := have k : l.𝔸.NoZero (.range l.𝔸.x) := fun i => ⟨1, Ideal.subset_span ⟨i, (pow_one _).symm⟩⟩; ⟨k, k⟩
    have := (koszulHomologyLength_shortExact_le (𝔸 := l.𝔸) (c := (n : ℤ) • l.𝔸.h) e).2.2
    linarith [(defect_le_add_of_isoError_le u (h · · |>.1)).2, (defect_le_add_of_isoError_le v (h · · |>.2.1)).1, defect_coh_le_of_irreg_le (h · · |>.2.2.le), mul_le_mul_of_nonneg_right eA η.coe_nonneg]⟩
  obtain ⟨x, bot⟩ := acts.exists_has Z.stable (eM ▸ fair)
  rw [eM] at bot
  obtain ⟨U, u, v, h⟩ := span.shift (Δ' := (· • l.h) '' .Iic K) fin (r • l.h) (Set.forall_mem_image.2 fun n (o : n ≤ K) => ⟨n + r, show n + r ≤ _ by omega, add_nsmul ..⟩)
  have small : (η : ℝ) ≤ 2 * (r + 1) * ↑(M * (A * η)) + η := le_add_of_nonneg_left (by positivity)
  have := main s ⟨fin, le, top.mono le_add_self bot_le, Z, le_rfl, by simp, bot.mono le_add_self le_rfl⟩ le_rfl (has.twist l.A.toAmple (r • l.h)) (le_add_of_nonneg_right η.coe_nonneg) le_rfl
    ⟨U, _, u, v, 𝟙 _, fun n o => have k := h _ ⟨n, (mem_Icc.1 o).2, rfl⟩
      ⟨k.1.trans small, k.2.1.trans small, (isoError_of_isIso _).trans_le (by positivity), k.2.2.trans_le (by positivity)⟩⟩
  rw [show T.back ((Shear.tw _ _ (r • l.h)).obj Q) = value T.t Q by simp [Test.back, value, Large.chi]] at this
  exact (bot.congr (δ := C * (2 * (r + 1) * (M * (A * η)) + η)) (le_of_eq_of_le (congrArg abs (by ring)) this)).mono le_self_add (le_of_eq (by ring))

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
