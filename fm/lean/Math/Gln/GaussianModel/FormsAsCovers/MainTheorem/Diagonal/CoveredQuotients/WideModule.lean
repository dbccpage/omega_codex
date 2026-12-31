import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.LinkedQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Subquotients

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal.SheafComparison

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Matrix Filter Tests.Filtration
open Weak (Rows ample)
open RamanujanBound (GrMod)
open Products.Rough (ex dm HasLengths ex_map ex_eq ex_of_le ex_mono ex_map_le dim_range_eq_sub_dim_ker)
open Robustness.Values (dim_img_eq_rank)

variable {P S L : Type} [Divisors P] [Ring S] [OpField L] {d : ℕ} {F : Tests.Filtration (convex P) d S} [F.IsWhole] {H : (convex P).Convex} {n : Deg H → ℕ}
  (R : Rows L (ample H) n F.sec) (U : ∀ a, Submodule Lᵐᵒᵖ (Fin (n a) → L)) {a b c : Deg H}

local notation "𝐡" => Tests.Space.polar H

omit [F.IsWhole] in
theorem Rk_mod_le {V : Type} [AddCommGroup V] [Module Lᵐᵒᵖ V] {ρ : _ →+* Module.End Lᵐᵒᵖ V} (A C : Robustness.Sub (F.deg H) ρ) (a) :
    Rk (⊤ : Submodule Lᵐᵒᵖ ((A.mod C).obj a)) ⊥ ≤ Rk (A.row a) ⊥ := by
  rw [← LinearMap.range_eq_top.2 (Robustness.Sub.cls_surjective a), LinearMap.range_eq_map]
  exact (Rk.map_left ..).trans_le ((Rk.anti_right bot_le).trans_eq (Rk.top_bot_subtype _))

variable (F L n) in
def translate : F.Alg H →+* Module.End Lᵐᵒᵖ (∀ c, F.Alg H →+ Fin (n c) → L) where
  toFun x := ⟨⟨fun f c => (f c).comp (.mulRight x), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [mul_add]

def products (a : Deg H) : (Fin (n a) → L) →ₗ[Lᵐᵒᵖ] ∀ c, F.Alg H →+ Fin (n c) → L where
  toFun v c := .mk' (fun x => R.act a c (F.value (DirectSum.decompose (F.deg H) x (c - a)).1) *ᵥ v) fun _ _ => by
    simp [R.add (value_mem (Subtype.prop _)) (value_mem (Subtype.prop _)), add_mulVec]
  map_add' _ _ := funext fun _ => AddMonoidHom.ext fun _ => by simp [mulVec_add]
  map_smul' _ _ := funext fun _ => AddMonoidHom.ext fun _ => (Mx.lin _).map_smul ..

theorem translate_products {x} (m : x ∈ F.deg H (b - a)) (v t) :
    translate L F n x (products R a v) c t = R.act a c (F.value (DirectSum.decompose (F.deg H) t (c - b)).1 * F.value x) *ᵥ v :=
  congrArg (R.act a c · *ᵥ v) (.trans (congrArg F.value (sub_add_sub_cancel c b a ▸ DirectSum.coe_decompose_mul_add_of_right_mem _ m)) (map_mul ..))

def spanned : Robustness.Sub (F.deg H) (translate L F n) :=
  .sum .univ fun a => ⟨PartialClassEmbedding.gen (F.deg H) (translate L F n) ((U a).map (products R a)) a, fun _ _ _ m v => PartialClassEmbedding.keeps_gen m v⟩

variable {R U}

theorem spanned_le {V} (h : ∀ a, ∀ x ∈ F.deg H (b - a), ∀ v ∈ U a, translate L F n x (products R a v) ∈ V) : (spanned R U).row b ≤ V :=
  iSup₂_le fun a _ => PartialClassEmbedding.gen_le fun x m _ ⟨v, k, e⟩ => e ▸ h a x m v k

theorem mem_spanned {v} (m : v ∈ U a) : products R a v ∈ (spanned R U).row a := Submodule.mem_iSup_of_mem a <| Submodule.mem_iSup_of_mem trivial <| by
  exact Set.mem_of_eq_of_mem (LinearMap.congr_fun (translate L F n).map_one (products R a v)).symm <|
    PartialClassEmbedding.mem_gen (𝒜 := F.deg H) (ρ := translate L F n) (a := a) (c := a) (sub_self a ▸ SetLike.one_mem_graded _) (Submodule.mem_map_of_mem (f := products R a) m)

theorem translate_eq (g : ample H b) {x} (m : x ∈ F.deg H (b - a)) (v) : translate L F n x (products R a v) = products R b (R.act a b (F.value x) *ᵥ v) :=
  funext fun c => AddMonoidHom.ext fun t => by rw [translate_products R m, ← R.mul g (value_mem m) (value_mem (Subtype.prop _)), ← mulVec_mulVec]; rfl

theorem exists_back (m : 1 ∈ F.sec ↑(b - a)) (l : R.dim a ≤ Mx.rk (R.act a b 1)) : ∃ T : Matrix _ _ L, T * R.act a b 1 = R.act a a 1 := by
  obtain ⟨T, reg, -⟩ := Mx.regular (R.act a b 1)
  have null : ex (Mx.lin (R.act a b 1)).ker (Mx.lin (R.act a a 1)).ker ≤ 0 := by
    rw [ex_of_le fun v (z : _ *ᵥ v = 0) => show _ *ᵥ v = 0 by rw [← R.mul_one m, ← mulVec_mulVec, z, mulVec_zero]]
    linarith [(dim_img_eq_rank _).symm.trans (dim_range_eq_sub_dim_ker (Mx.lin (R.act a b 1))), show R.dim a = _ from (dim_img_eq_rank _).symm.trans (dim_range_eq_sub_dim_ker (Mx.lin (R.act a a 1)))]
  refine ⟨R.act a a 1 * T, ext_iff_mulVec.2 fun v => ?_⟩
  simpa [mulVec_sub, sub_eq_zero, Matrix.mul_assoc] using (saturated_iff_fg.2 Submodule.fg_bot).comap (Mx.lin (R.act a a 1))
    (le_zero_iff.1 (ENNReal.ofReal_zero ▸ (ENNReal.le_ofReal_iff_toReal_le (Rk.ne_top _ _) le_rfl).2 null)) (x := (T * R.act a b 1) *ᵥ v - v)
      (by simp [mulVec_sub, ← Matrix.mul_assoc, reg])

variable (R U) in
structure Presents (W : GrMod (F.deg H) (ModuleCat.{0} Lᵐᵒᵖ)) (π : ∀ a, (Fin (n a) → L) →ₗ[Lᵐᵒᵖ] W.obj a) : Prop where
  onto {a : Deg H} : ample H a → (Mx.img (R.act a a 1)).map (π a) = ⊤
  ker {a : Deg H} {v} : ample H a → R.act a a 1 *ᵥ v = v → (π a v = 0 ↔ v ∈ U a)
  comm {a b : Deg H} {s} (v) : ample H b → s ∈ F.sec ↑(b - a) → W.act a b (F.of (b - a) s) (π a v) = π b (R.act a b s *ᵥ v)

theorem exists_presents (pos : 0 ≤ H.1) (keeps : R.Keeps U) (free : ∀ a, ample H a → ∀ θ > (0 : ℝ), R.dim a ≤ Mx.rk (R.act a (a + θ • 𝐡) 1)) :
    ∃ W π, HasLengths W ∧ Presents R U W π := by
  have proj (a v) : products R a (R.act a a 1 *ᵥ v) = products R a v := funext fun c => AddMonoidHom.ext fun t =>
    (mulVec_mulVec ..).trans (congrArg (· *ᵥ v) (R.mul_one (value_mem (Subtype.prop _))))
  refine ⟨(spanned R ⊤).mod (spanned R U), fun a => Robustness.Sub.cls a ∘ₗ (products R a).codRestrict _ fun _ => mem_spanned trivial, fun b => ⟨?_⟩,
    fun {a} g => top_unique ((Robustness.Sub.cls_surjective a).forall.2 fun w _ => ?_), fun {a v} g one => (Submodule.Quotient.mk_eq_zero _).trans ⟨fun m => ?_, mem_spanned⟩,
    fun {a b s} v g m => ?_⟩
  · obtain ⟨k, cv⟩ := (Tests.Space.eventually_convex b).exists
    obtain ⟨θ, z, good⟩ : ∃ θ > (0 : ℝ), ample H (b + θ • 𝐡) := ⟨k + 1, by positivity, 1, one_pos, by rwa [show Model.Over.lower (b + (k + 1 : ℝ) • 𝐡) 1 = k • 𝐡 + b by
      unfold Model.Over.lower; module]⟩
    have one (c : Deg H) := (add_sub_cancel_left c (θ • 𝐡)).symm.subst (motive := fun g => 1 ∈ F.sec g.1) (F.one (smul_nonneg z.le pos))
    have this (c) : ∃ T : Matrix _ _ L, T * R.act c (c + θ • 𝐡) 1 = R.act c c 1 ∧ (¬ample H c → T = 0) := by
      by_cases g : ample H c; exacts [(exists_back (one c) (free c g θ z)).imp fun _ => (⟨·, absurd g⟩), ⟨0, by simp [R.off _ (g ·.1)]⟩]
    choose T back zero using this
    let Ψ : (∀ c, F.Alg H →+ Fin (n c) → L) →ₗ[Lᵐᵒᵖ] ∀ c, F.Alg H →+ Fin (n c) → L :=
      ⟨⟨fun f c => (Mx.lin (T c)).toAddMonoidHom.comp (f _), fun _ _ => funext fun _ => AddMonoidHom.comp_add ..⟩,
        fun r f => funext fun c => AddMonoidHom.ext fun t => (Mx.lin (T c)).map_smul r (f _ t)⟩
    have le : (spanned R ⊤).row b ≤ .map (Ψ ∘ₗ products R (b + θ • 𝐡)) ⊤ := spanned_le fun a x m v _ => ⟨R.act a _ (F.value x) *ᵥ v, trivial, funext fun c => AddMonoidHom.ext fun t => by
      have k := value_mem (DirectSum.decompose (F.deg H) t (c - b)).2
      have both := F.mul_mem_sub (value_mem m) k
      rw [translate_products R m, ← R.one_mul both, ← back, Matrix.mul_assoc]
      change T c *ᵥ R.act _ _ (F.value (DirectSum.decompose (F.deg H) t (c + θ • 𝐡 - (b + θ • 𝐡))).1) *ᵥ _ = _
      by_cases g : ample H c; swap; simp [zero c g]
      rw [add_sub_add_right_eq_sub, mulVec_mulVec v, R.mul good (by simpa only [one_mul] using F.mul_mem_sub (value_mem m) (one b)) (Robustness.Values.mem_shift k _),
        R.mul g both (one c), one_mul, mulVec_mulVec]⟩
    exact ne_top_of_le_ne_top (Rk.ne_top ⊤ _) ((Rk_mod_le _ _ b).trans ((Rk.mono_left le).trans_eq (Rk.map_left ..)))
  · obtain ⟨v, e⟩ := spanned_le (V := (products R a).range) (fun _ _ m v _ => ⟨_, (translate_eq g m v).symm⟩) w.2
    exact ⟨_, ⟨v, rfl⟩, congrArg (Robustness.Sub.cls a) (Subtype.ext ((proj a v).trans e))⟩
  · obtain ⟨w, m, e⟩ := spanned_le (U := U) (V := (U a).map (products R a)) (fun b _ m v k => ⟨_, by
      by_cases h : ample H b; exacts [keeps.mem (Weak.isConvex_of_ample h) (Weak.isConvex_of_ample g) (value_mem m) k, by simp [R.off _ (h ·.1)]], (translate_eq g m v).symm⟩) m
    replace e : R.act a a (F.value (DirectSum.decompose (F.deg H) 1 (a - a)).1) *ᵥ w = R.act a a _ *ᵥ v := congr($e a 1)
    rw [DirectSum.decompose_of_mem_same _ (sub_self a ▸ SetLike.one_mem_graded _), map_one, one, keeps.one (Weak.isConvex_of_ample g) m] at e
    exact e ▸ m
  exact congrArg (Submodule.mkQ _) (Subtype.ext ((translate_eq g (Subtype.prop _) v).trans (by rw [DirectSum.decompose_of_mem_same (F.deg H) (of_mem ..), value_of m]; rfl)))

omit [F.IsWhole] in
theorem Presents.dim_top_eq_of_presents {W π} [HasLengths W] (h : Presents R U W π) (g : ample H a) : dm (⊤ : Submodule Lᵐᵒᵖ (W.obj a)) = ex (Mx.img (R.act a a 1)) (U a) := by
  rw [← h.onto g, Products.Rough.dim_map_eq_sub_dim_inf_ker, ex_eq _ (U a)]
  rw [show Mx.img (R.act a a 1) ⊓ (π a).ker = Mx.img (R.act a a 1) ⊓ U a from
    Submodule.ext fun _ => and_congr_right fun ⟨v, e⟩ => h.ker g (by simp [← e, R.mul_one (R.one a)])]

theorem Presents.grows {W π} [HasLengths W] (h : Presents R U W π) (g : ample H b) {s} (m : s ∈ F.sec ↑(b - a)) :
    ex ⊤ (W.act a b (F.of (b - a) s)).hom.range ≤ R.dim b - Mx.rk (R.act a b s) := by
  rw [Rows.dim, ← dim_img_eq_rank, ← dim_img_eq_rank, ← ex_of_le (K := L) (R.one_mul m ▸ (Mx.img_mul ..).trans_le LinearMap.map_le_range), ← h.onto g]
  exact (ex_mono le_rfl (by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, h.comm v g m⟩)).trans (ex_map_le ..)

open Model Model.Over PartialClassEmbedding Summit.Near in
theorem action_ground {X : Model P d} {𝕋 : EvenSiteBaseChange X.self} {G} (A : Weak.Ready G 𝕋) (big : X.IsBig H) {s} (m : s ∈ X.self.all.sec ↑(b - a)) :
    (A.action big).act a b (ground 𝕋.base.flat s) = (A.wideMat big).act a b (ev ((termMap X H).ring s)) := by
  have old {D s} (m : s ∈ X.self.all.sec D) : ev ((termMap X H).ring s) ∈ X.self.wide.sec D := map_ev (termwise X) _ ▸ smul_mem_sections₃ _ (fn_mem m)
  have mem {D Q} {s : X.self.Ring} (q : X.Near D Q) (m : ∀ n, s n ∈ (X.self.variety n).𝒜 (Q n)) : s ∈ X.self.all.sec D :=
    (Tests.Tower.mem_sec (T := X.self.tower) q).2 (.of_mem m)
  have key {D Q} {s : X.self.Ring} {a b : Deg H} (q : X.Near D Q) (m : ∀ n, s n ∈ (X.self.variety n).𝒜 (Q n)) (l : a.1 + D ≤ b.1) :
      (A.action big).act a b (ground 𝕋.base.flat s) = (A.wideMat big).act a b (ev ((termMap X H).ring s)) := by
    have k := mem q m
    obtain ⟨t, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
    have e : (termMap X H).ring (UltraPower.mk late ∘ t) = X.self.seq fun q _ => UltraPower.diag late (t q.1 q.2.1) := by
      change termwise X (mk₂ fun q => t q.1 q.2) = mk₃ fun q => X.self.embed (t q.1 q.2.1)
      simp [termwise, mk₃_apply, mk₂_apply]
    rw [e]
    exact A.action_eq_wide big (x := fun q => 𝕋.change.hom (X.self.embed (t q.1 q.2.1)))
      (fun n => ⟨_, (X.self.variety n).axioms.mk_mem_iff.1 (m n), fun _ => Submodule.subset_span ⟨_, ⟨_, rfl, rfl⟩, rfl⟩⟩) q (ground_mem _ k)
      ((congrArg 𝕋.base.flat.fn (funext fun n => UltraPower.map_mk ..)).trans (congrArg mk₃ (funext fun q : ℕ × ℕ × ℕ => (𝕋.embed (t q.1 q.2.1)).symm)))
      (.of_forall fun _ => rfl) (e ▸ fn_mem k) l
  obtain rfl | ⟨D, Q, q, l, k⟩ := id m
  · simp only [map_zero, Rows.act_zero]
  obtain ⟨N, τ, n, x, y, u⟩ := exists_narrow_terms q ((Tests.Tower.mem_sec q).2 k)
  have o : τ ∈ X.self.all.sec ↑(a - a) := by rw [sub_self]; exact mem n x
  obtain ⟨W, inv⟩ : ∃ W, (A.wideMat big).act a a (ev ((termMap X H).ring τ)) * (A.wideMat big).act a a W = (A.wideMat big).act a a 1 := by
    obtain ⟨σ, den, β, fat, e⟩ := exists_den big (old (mem n x))
    obtain ⟨w, k, inv⟩ := IsDen.exists_inv big ⟨fat, e ▸ ((u.map (termwise X)).map ev).mul den.2⟩
    exact ⟨X.self.seq σ * w, by rw [(A.wideMat big).mul' (fun h _ => h) (s := X.self.seq σ * w)
      (by simpa using! mul_mem_wideSec (den.1.mem big (zero_mem (convex P).Convex)) k) (old o), ← mul_assoc, e, inv]⟩
  rw [← (A.action big).mul_one (ground_mem _ m), (A.action_one big le_rfl).trans (A.wideMat_one big).symm, ← (A.wideMat big).mul_one (old m), ← inv, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, (A.wideMat big).mul' (fun h _ => h) (old o) (old m), ← key n x (add_zero _).le, (A.action big).mul' (fun h _ => h) (ground_mem _ o) (ground_mem _ m),
    ← _root_.map_mul, ← _root_.map_mul, ← _root_.map_mul, key (add_zero D ▸ q.add n) y (le_sub_iff_add_le'.1 l)]

end FormsAsCovers.Summit.Diagonal.SheafComparison
