import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.AmbientLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.ThickAlongDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Quotient

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem exists_rounds_ker {G B S R V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r b : ℕ} {𝔸 : Axes 𝒜 r} [Ring R]
    [BigLength R] [AddCommGroup V] [Module R V] {ρ : B →+* Module.End R V} {Γ M} {η : ℝ≥0} (φ : Γ ⟶ M) (v : Γ ⟶ amb 𝒜 ρ) (i : IsAmbient 𝔸 ρ) (inj : ∀ a, Function.Injective (v.app a))
    (good : ∀ n ≤ b, 𝔸.Good Γ (n • 𝔸.h) ∧ 𝔸.Good M (n • 𝔸.h)) (onto : ∀ n ≤ b, 𝔤 ⊤ (φ.app (n • 𝔸.h)).hom.range ≤ η) (x y) :
    ∃ (E : 𝔸.Mod R) (f : _), Rounds (ρ := ρ) b (fun a => (φ.app a).hom.ker.map (v.app a).hom) η E f ∧ IsExt E ⟨(𝔸.of R).obj Γ, x⟩ ⟨(𝔸.of R).obj M, y⟩ := by
  obtain ⟨K, k, δ, t⟩ := IsTri.cocone ((𝔸.of R).map φ)
  have left := cohomologyLength_eq_hrank_add ⟨_, Pretriangulated.inv_rot_of_distTriang _ t⟩
  have mid := cohomologyLength_eq_hrank_add ⟨δ, t⟩
  have right := cohomologyLength_eq_hrank_add (f := (𝔸.of R).map φ) (g := δ) ⟨_, Pretriangulated.rot_of_distTriang _ t⟩
  have next := cohomologyLength_eq_hrank_add (f := δ) ⟨_, Pretriangulated.rot_of_distTriang _ (Pretriangulated.rot_of_distTriang _ t)⟩
  replace left (a j) : K.hl a j ≤ ((𝔸.of R).obj M).hl a (j + -1) + hrank k a j := (left a j).trans_le (add_le_add ((hrank_le_src ..).trans (cohomologyLength_shift₂ ..).le) le_rfl)
  replace next (a j) : K.hl a (j + 1) ≤ hrank δ a j + ((𝔸.of R).obj Γ).hl a (j + 1) :=
    (cohomologyLength_shift₂ ..).ge.trans ((next a j).trans_le (add_le_add le_rfl ((hrank_le_tgt ..).trans (cohomologyLength_shift₂ ..).le)))
  have zero (n) (l : n ≤ b) (j : ℤ) (a : j ≠ 0) (c : j ≠ 1) : K.hl (n • 𝔸.h) j = 0 := by
    grw [← le_zero_iff, left, hrank_le_tgt, cohomologyLength_of_good₂ (good n l).1, cohomologyLength_of_good₂ (good n l).2]; simp [a, show j + -1 ≠ 0 by lia]
  have natural {Γ M} (φ : Γ ⟶ M) (a) : ((Sec 𝔸 R a).map ((𝔸.of R).map φ)).hom ∘ₗ ((toSec 𝔸 R a).app Γ).hom = ((toSec 𝔸 R a).app M).hom ∘ₗ (φ.app a).hom :=
    congr($((toSec 𝔸 R a).naturality φ).hom).symm
  have rows (a) (g : 𝔸.Good Γ a ∧ 𝔸.Good M a) : letI Z := (φ.app a).hom.ker.map ((toSec 𝔸 R a).app Γ).hom
      𝔤 (rng k a) Z ≤ 0 ∧ 𝔤 Z (rng k a) ≤ 0 := by
    have sub : rng k a ≤ ((Sec 𝔸 R a).map ((𝔸.of R).map φ)).hom.ker := LinearMap.range_le_ker_iff.2 (by
      rw [← ModuleCat.hom_comp, ← Functor.map_comp, show k ≫ (𝔸.of R).map φ = 0 from Pretriangulated.comp_distTriang_mor_zero₁₂ _ t, Functor.map_zero]; rfl)
    have e := (𝔤).map_add_ker ((Sec 𝔸 R a).map ((𝔸.of R).map φ)).hom (rng (𝟙 _) a)
    rw [← rng_comp, Category.id_comp, gauge_rng, gauge_rng, show rng (𝟙 ((𝔸.of R).obj Γ)) a = ⊤ by simp [rng], top_inf_eq, ← (𝔤).add_of_le sub bot_le, gauge_rng, add_left_comm,
      add_comm (hrank ..), ← mid] at e
    constructor
    · grw [sub, (𝔤).triangle (LinearMap.ker _) (((toSec 𝔸 R a).app Γ).hom.range ⊓ ((Sec 𝔸 R a).map ((𝔸.of R).map φ)).hom.ker), (𝔤).inf_self,
        ((𝔤).mono_left le_top).trans (null_toSec g.1).2.le, ← Submodule.map_comap_eq, (𝔤).map_le, ← LinearMap.ker_comp, natural, LinearMap.ker_comp, zero_add]
      exact ((𝔤).comap_le ..).trans (null_toSec g.2).1.le
    · refine ((𝔤).mono_left ?_).trans (ENNReal.le_of_add_le_add_right (cohomologyLength_ne_top₂ x a 0) (e.trans (zero_add _).symm).le)
      rw [Submodule.map_le_iff_le_comap, ← LinearMap.ker_comp, natural]; exact LinearMap.ker_le_ker_comp ..
  have near (n l) := (rows _ (good n l)).imp ((𝔤).map_le ((Sec 𝔸 R _).map ((𝔸.of R).map v)).hom ..).trans ((𝔤).map_le ((Sec 𝔸 R _).map ((𝔸.of R).map v)).hom ..).trans
  simp only [← rng_comp, ← Submodule.map_comp, natural] at near; simp only [Submodule.map_comp] at near
  refine ⟨⟨K, (isFin _).ext_of_isTriangulatedClosed₁ _ t x y⟩, k ≫ (𝔸.of R).map v, ⟨i, fun a j l => ?_, fun n l j z => zero n l j z.ne (by lia), fun n l j z => ?_, fun n l => ?_,
    fun n l => (near n l).1.trans bot_le, fun n l => (near n l).2.trans bot_le⟩, FinPart.isExt_iff.2 ⟨_, _, _, t⟩⟩ <;> dsimp only
  · grw [← le_zero_iff, left, hrank_le_tgt, cohomologyLength_of_obj_eq_zero _ _ (by lia), cohomologyLength_of_obj_eq_zero _ _ (by lia), add_zero]
  · obtain rfl | ne := eq_or_ne j (0 + 1)
    swap; · exact (zero n l j z.ne' ne).trans_le bot_le
    grw [next, cohomologyLength_of_good₂ (good n l).1, ite_eq_right z.ne', add_zero]
    refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (cohomologyLength_ne_top₂ x (n • 𝔸.h) 0) (hrank_le_src ((𝔸.of R).map φ) ..)) ?_
    grw [← right, cohomologyLength_of_good₂ (good n l).2, ite_eq_left rfl, ← imageLength_of_epi (𝟙 _), erank_eq, le_top (a := LinearMap.range _), (𝔤).triangle ⊤, onto n l, add_comm, ← gauge_rng,
      ← gauge_map (null_toSec (good n l).2).1, Submodule.map_bot, ← LinearMap.range_comp, ← natural, LinearMap.range_comp_le_range]; rfl
  · grw [left, cohomologyLength_of_obj_eq_zero _ _ (by simp), zero_add, ← gauge_rng, ← gauge_rng, (𝔤).triangle (rng k _), (rows _ (good n l)).1, zero_add, (𝔤).map_bot, (𝔤).anti_right bot_le,
      ← (𝔤).map_eq (inj (n • 𝔸.h)), Submodule.map_bot]
    exact (i.gauge_bot (a := n • 𝔸.h) _).ge.trans (((𝔤).triangle ..).trans (add_le_of_nonpos_left (near n l).2))

open GaussianFoundations.Laurent Grand.Limit Model Model.Over Tests.Filtration

theorem gauge_eq_Rk {K V : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] (M N : Submodule Kᵐᵒᵖ V) : 𝔤 M N = QuaternionForms.Rk M N := (gauge_eq M N).trans <| by
  change QuaternionForms.Rk (⊤ : Submodule Kᵐᵒᵖ (M.map N.mkQ)) ⊥ = _
  rw [← QuaternionForms.Rk.map_eq (Submodule.injective_subtype _), Submodule.map_subtype_top, Submodule.map_bot, QuaternionForms.Rk.map_bot, N.ker_mkQ]

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} (E : Y.Sheaf H) (A : Native X) (Γ Z : Deg H → A.Sub) (r θ : ℝ) (η : ℝ≥0)

local notation "𝐡" => Tests.Space.polar H

structure Presents : Prop where
  top : A.Lattice Γ
  bot : A.Lattice Z
  le : Z ≤ Γ
  size {a : Deg H} : IsConvex a.1 → 𝔤 (Γ a) ⊥ = .ofReal (r * X.vol a)
  kills {D} {a c : Deg H} : 0 ≤ D → Kills E.M D → a.1 + D ≤ c.1 → Γ a ≤ Z c
  quot {a : Deg H} : IsConvex a.1 → 𝔤 (Γ a) (Z a) ≤ .ofReal (E.size (a + 𝐡))
  onto {t : ℝ} {n : ℕ} : θ ≤ t → t ≤ θ + n → .ofReal (E.size (t • 𝐡 + 𝐡)) ≤ 𝔤 (Γ (t • 𝐡)) (Z (t • 𝐡)) + ↑((d + 1) ^ (d * n) * η)
  has {T : Test (X.self.all.axes H)} {t : ℝ} {b n : ℕ} : T.IsPlain → 0 ≤ T.γ.1 → θ ≤ t → b + t ≤ θ + n → ∃ a, T.Has (A.action H).hom b (fun g => Γ (g + t • 𝐡)) 0 a ∧
    T.Has (A.action H).hom b (fun g => Z (g + t • 𝐡)) ((d + 1) ^ (d * n) * η) (a - ∑ g ∈ T.t.support, T.t g * E.hilbert (g + t • 𝐡 + 𝐡))

variable {E r θ η}

theorem has_ker {T : Test (X.self.all.axes H)} (plain : T.IsPlain) (pos : 0 ≤ T.γ.1) (big : X.IsBig H) {V : Type} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] (y : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V)
    {F : Y.Sheaf H} (φ : F.M ⟶ E.M) (v : F.M ⟶ amb _ (y.comp (Y.fn.comp Y.all.value))) (inj : ∀ a, Function.Injective (v.app a)) {b : ℕ}
    (onto : ∀ n ≤ b, 𝔤 ⊤ (φ.app (n • 𝐡)).hom.range ≤ η) : T.Has (Native.action H ⟨Y.Cᵐᵒᵖ, V, y.comp (groundFn Y).toRingHom⟩).hom b (fun a => (φ.app a).hom.ker.map (v.app a).hom) η
      (PartialClassEmbedding.value T.t F.cx - PartialClassEmbedding.value T.t E.cx) := by
  have eqn {g : Deg H} (p : 0 ≤ g.1) : ((Y.all.cox H).form g).x = Y.all.of g 1 := ite_eq_left p
  obtain ⟨K, f, rounds, ext⟩ := exists_rounds_ker (𝔸 := Y.all.axes H) (b := b) φ v (.of_form ((Y.all.cox H).form 𝐡)
    ((Y.all.rich H).irrelevant 1 one_pos _ (by rw [one_smul]; exact ((Y.all.cox H).form 𝐡).mem)) (by
    rw [eqn (g := 𝐡) big.nonneg, RingHom.comp_apply, RingHom.comp_apply, value_of (Y.all.one big.nonneg), map_one, map_one]; exact Function.bijective_id)) inj (fun n _ => ⟨F.regular _ (nsmul_mem H.2 n), E.regular _ (nsmul_mem H.2 n)⟩) onto F.cx.2 E.cx.2
  obtain ⟨Q, g, rounds, value, res⟩ := (proper_of (isProper_ground Y H) rfl).rounds (Y.all.rich H) rounds
  rw [← IsAction.ext (Native.action H ⟨Y.Cᵐᵒᵖ, V, y.comp (groundFn Y).toRingHom⟩) (f := (y.comp (Y.fn.comp Y.all.value)).comp (groundMap Y H).alg) fun g s m => by
    simp only [RingHom.comp_apply, (groundMap Y H).alg_of m, value_of ((groundMap Y H).mem m)]; exact congrArg y (fn_ground Y s)]
  refine ⟨Q, g, rounds, (Infinity.Thickness.isTriClass_thick.ext₁ ext (F.isThickCx.along pos) (E.isThickCx.along pos)).congr' (eventually_mem_nhdsWithin.mono fun δ p =>
    (res _ _ (T.powers.deg δ) ?_).symm), ?_⟩
  · rw [← of_value (T.ξ δ).mem, (groundMap Y H).alg_of (value_mem (T.ξ δ).mem), plain.2 δ p, map_one, T.powers.deg]; exact (eqn (g := δ • T.γ) (smul_nonneg (le_of_lt p) pos)).symm
  rw [value]; simp only [PartialClassEmbedding.value, show ∀ a, F.cx.obj.chi a = K.obj.chi a + E.cx.obj.chi a from fun a => chi_additive (𝔸 := Y.all.axes H) (R := Y.Cᵐᵒᵖ) a ext, mul_add, Finset.sum_add_distrib]; simp

variable (Y) in
abbrev Native.free (pos : 0 < r) : Native X :=
  ⟨Y.flat.Cᵐᵒᵖ, Free.FreeAmbientModule Y pos, (Module.toModuleEnd (S := Y.flat.Fn) Y.flat.Cᵐᵒᵖ (Free.FreeAmbientModule Y pos)).comp (groundFn Y.flat).toRingHom⟩

set_option maxHeartbeats 800000 in
variable (E) in
theorem exists_presents (big : X.IsBig H) (pos : 0 < r) (z : 0 < θ) (small : E.thin 𝐡 θ + E.size 𝐡 * E.size (𝐡 + θ • 𝐡) / (r * X.vol (θ • H.1)) ≤ η) :
    ∃ Z, Presents E (Native.free Y pos) (Free.rows Y pos ·) Z r θ η := by
  obtain ⟨F, like, cover⟩ := E.exists_cover big
  obtain ⟨φ, first⟩ := cover 𝐡 (θ • 𝐡) H.2 (big.smul z).1 (big.smul z).3 r pos
  let y := Module.toModuleEnd (S := Y.flat.Fn) Y.flat.Cᵐᵒᵖ (Free.FreeAmbientModule Y pos)
  have steps (n : ℕ) {t : ℝ} (x : θ ≤ t) (l : d * (t - θ) ≤ n) : 𝔤 ⊤ (φ.app (t • 𝐡)).hom.range ≤ ↑((d + 1) ^ n * η) := by
    have pd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    have start := ((ENNReal.le_ofReal_iff_toReal_le (Rk_row_ne_top (F.finite _) _ _) η.2).2 (first.trans small)).trans_eq (ENNReal.ofReal_coe_nnreal (p := η))
    rw [gauge_eq_Rk]
    induction n generalizing t with
    | zero => rw [show t = θ by push_cast at l; nlinarith]; simpa using! start
    | succ n i =>
      obtain rfl | lt := x.eq_or_lt
      · exact start.trans (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' (one_le_pow₀ le_add_self)))
      obtain ⟨c, rfl⟩ : ∃ c, t = θ + n * c + c := ⟨(t - θ) / (n + 1), by field_simp; ring⟩
      have q := n.cast_nonneg (α := ℝ)
      have p : 0 < c := by nlinarith
      have one : d * c ≤ 1 := by push_cast at l; nlinarith
      rw [add_smul]
      exact (Free.coker_add_le (v := (θ + n * c) • 𝐡) F.regular φ p
        (isConvex_add (a := 0) convex_zero (c := θ + n * c - d * c + 1) (by nlinarith) (by module))).trans
        ((mul_le_mul_right (i (t := θ + n * c) (by nlinarith) (by nlinarith)) _).trans_eq (by push_cast; ring))
  have onto {t : ℝ} {n : ℕ} (x : θ ≤ t) (l : t ≤ θ + n) := steps (d * n) x (by push_cast; gcongr; linarith)
  have quot (a : Deg H) : 𝔤 (Free.rows Y pos a) ((φ.app a).hom.ker.map (Submodule.subtype _)) = 𝔤 (φ.app a).hom.range ⊥ := by
    rw [QuaternionForms.Gauge.range_left, ← (𝔤).map_eq (Submodule.injective_subtype _) ⊤, Submodule.map_subtype_top]; rfl
  have total {a : Deg H} (c : IsConvex a.1) : ENNReal.ofReal (E.size (a + 𝐡)) = 𝔤 (⊤ : Submodule Y.flat.Cᵐᵒᵖ (F.M.obj (a + 𝐡))) ⊥ :=
    like.size (g := a + 𝐡) (Divisors.add_mem c H.2) ▸ (ENNReal.ofReal_toReal (F.finite _)).trans (gauge_eq_Rk ⊤ ⊥).symm
  have rows (a : Deg H) : 𝔤 (Free.rows Y pos a) ⊥ = elen ((Free.sheaf Y pos H).M.obj a) := by simp; rfl
  have fin (a) := (rows a).trans_ne ((Free.sheaf Y pos H).finite a)
  have sends {a c : Deg H} {s} (m : s ∈ Y.flat.all.sec ↑(c - a)) (v : Free.rows Y pos a) (e : mul F.M (a + 𝐡) (c + 𝐡) s (φ.app a v) = 0) :
      Y.flat.fn s • v.1 ∈ (φ.app c).hom.ker.map (Submodule.subtype _) :=
    ⟨_, congr($(φ.comm a c (Y.flat.all.of (c - a) s)) v).trans (by rwa [← Sheaf.mul_twist] at e), Free.mul_module m v⟩
  refine ⟨fun a => (φ.app a).hom.ker.map (Submodule.subtype _), ⟨fun a c s m v k => ?_, fin⟩,
    ⟨fun a c s m _ ⟨v, k, e⟩ => ?_, fun a => ne_top_of_le_ne_top (fin a) ((𝔤).mono_left (Submodule.map_subtype_le ..))⟩, fun _ => Submodule.map_subtype_le _ _,
    fun {a} c => (rows a).trans (Free.dim_module (Y := Y) (pos := pos) c ▸ (ENNReal.ofReal_toReal ((Free.sheaf Y pos H).finite a)).symm), fun {D a c} p k l v m => ?_,
    fun c => (quot _).trans_le (((𝔤).mono_left le_top).trans (total c).ge), fun x l => ?_, fun {T t b n} plain γ x l => ?_⟩
  · simpa only [fn_ground, Submodule.coe_sub, sub_add_cancel] using! Free.smul_mem_rows (ground_mem Y.flat m) k
  · simpa only [fn_ground, ← e] using! sends (ground_mem Y.flat m) v (by rw [show φ.app a v = 0 from k, map_zero])
  · simpa only [map_one, one_smul] using sends (c := c) (Y.flat.all.one (sub_nonneg.2 ((le_add_of_nonneg_right p).trans l))) ⟨v, m⟩
      (by rw [like.kills p k _ _ ((add_right_comm ..).trans_le (add_le_add l le_rfl))]; rfl)
  · rw [total (big.smul (z.trans_le x)).1, quot, add_comm (𝔤 _ _)]; exact ((𝔤).triangle ..).trans (add_le_add (onto x l) le_rfl)
  have c := (big.smul (z.trans_le x)).1
  let v : ((Free.sheaf Y pos H).twist (t • 𝐡) c).M ⟶ amb _ (y.comp (Y.flat.fn.comp Y.flat.all.value)) := GrMod.homMk (fun _ => ModuleCat.ofHom (Submodule.subtype _)) fun a c x m => by
    rw [GrMod.mk'_act m]; exact (show (Free.module Y pos H).act (a + t • 𝐡) (c + t • 𝐡) x = _ from GrMod.mk'_act (by rwa [add_sub_add_right_eq_sub])) =≫ _
  obtain ⟨O, zero⟩ := F.exists_multiple le_rfl zero_le_one
  have null (a) : O.size a = 0 := (zero.dim a).trans (zero_mul _)
  refine ⟨PartialClassEmbedding.value T.t ((Free.sheaf Y pos H).twist (t • 𝐡) c).cx, ?_, ?_⟩
  · convert has_ker (E := O) (η := 0) (b := b) plain γ big y 0 v (fun _ => Subtype.val_injective)
      fun _ _ => ((𝔤).anti_right bot_le).trans ((gauge_eq_Rk ..).trans ((ENNReal.toReal_eq_zero_iff _).1 (null _) |>.resolve_right (O.finite _))).le using 1
    · exact funext fun _ => ((congrArg _ LinearMap.ker_zero).trans (Submodule.map_subtype_top _)).symm
    simp [PartialClassEmbedding.value, show ∀ g, O.cx.obj.chi g = 0 from fun g => congr($(polyFun_ext (q := 0) fun g c => (O.hilbert_eq c).trans (null g)) g)]
  convert has_ker (E := (F.twist 𝐡 H.2).twist (t • 𝐡) c) (b := b) plain γ big y ((GrMod.twistF _ _ (t • 𝐡)).map φ) v (fun _ => Subtype.val_injective) fun k o => by
    have := onto (t := k + t) (le_add_of_nonneg_of_le k.cast_nonneg x) (le_trans (by gcongr) l)
    rwa [add_smul, Nat.cast_smul_eq_nsmul] at this using 1
  · rfl
  refine congrArg _ (Finset.sum_congr rfl fun g _ => congrArg (T.t g * ·) (?_ : _ = ((F.twist 𝐡 H.2).twist (t • 𝐡) c).hilbert g))
  rw [Sheaf.hilbert_twist, Sheaf.hilbert_twist, like.hilbert]; rfl

end FormsAsCovers.Summit.Diagonal
