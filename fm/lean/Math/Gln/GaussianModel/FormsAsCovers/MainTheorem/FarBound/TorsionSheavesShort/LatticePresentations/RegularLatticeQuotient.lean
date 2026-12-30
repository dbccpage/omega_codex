import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LatticePresentations.LatticeTestExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.ThickRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FineSheafDeepModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.ModuleComplexSpans

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Diagonal
open CategoryTheory Grand.Limit RamanujanBound RamanujanBound.Axes Filter Topology PartialClassEmbedding Transport Transport.Frame Tests.Filtration
open Robustness.Covers (IsDeep In deepModuleThinness)
open Summit.Model (dim)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H h : (convex P).Convex} {m t k r δ θ : ℝ}

local notation "𝐡" => Tests.Space.polar H

theorem free_has {T : PartialClassEmbedding.Test (X.self.all.axes H)} (plain : T.IsPlain) (γ : 0 ≤ T.γ.1) (big : X.IsBig H) (pos : 0 < r) (c : IsConvex (t • 𝐡).1) (b) :
    ∃ a, T.Has ((Native.free Y pos).action H).hom b (fun g => Free.rows Y pos ↑(g + t • 𝐡)) 0 a := by
  let y := Module.toModuleEnd (S := Y.flat.Fn) Y.flat.Cᵐᵒᵖ (Free.FreeAmbientModule Y pos)
  let v : ((Free.sheaf Y pos H).twist (t • 𝐡) c).M ⟶ amb _ (y.comp (Y.flat.fn.comp Y.flat.all.value)) := GrMod.homMk (fun _ => ModuleCat.ofHom (Submodule.subtype _)) fun a c x m => by
    rw [GrMod.mk'_act m]; exact (show (Free.module Y pos H).act (a + t • 𝐡) (c + t • 𝐡) x = _ from GrMod.mk'_act (by rwa [add_sub_add_right_eq_sub])) =≫ _
  obtain ⟨O, zero⟩ := (Free.sheaf Y pos H).exists_multiple le_rfl zero_le_one
  have null (a) : O.size a = 0 := (zero.dim a).trans (zero_mul _)
  refine ⟨PartialClassEmbedding.value T.t ((Free.sheaf Y pos H).twist (t • 𝐡) c).cx, ?_⟩
  · convert has_ker (E := O) (η := 0) (b := b) plain γ big y 0 v (fun _ => Subtype.val_injective)
      fun _ _ => ((𝔤).anti_right bot_le).trans ((gauge_eq_Rk ..).trans ((ENNReal.toReal_eq_zero_iff _).1 (null _) |>.resolve_right (O.finite _))).le using 1
    · exact funext fun _ => ((congrArg _ LinearMap.ker_zero).trans (Submodule.map_subtype_top _)).symm
    simp [PartialClassEmbedding.value, show ∀ g, O.cx.obj.chi g = 0 from fun g => congr($(Summit.Model.polyFun_ext (q := 0) fun g c => (O.hilbert_eq c).trans (null g)) g)]

theorem coker_le_of_exact {M N : Y.Mod H} {K : ℝ} {η : ℝ≥0} (exact : IsExact (Y.all.rich H) (K • 𝐡) N) (φ : M ⟶ N.twist 𝐡) (z : 0 < θ) (start : QuaternionForms.Rk ⊤ (φ.app (θ • 𝐡)).hom.range ≤ η)
    (k : ℕ) (x : θ ≤ t) (l : d * (t - θ) ≤ k) (far : t + 1 ≤ K) : 𝔤 ⊤ (φ.app (t • 𝐡)).hom.range ≤ ↑((d + 1) ^ k * η) := by
    have pd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    rw [gauge_eq_Rk]
    induction k generalizing t with
    | zero => rw [show t = θ by push_cast at l; nlinarith]; simpa using! start
    | succ k i =>
      obtain rfl | lt := x.eq_or_lt
      · exact start.trans (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' (one_le_pow₀ le_add_self)))
      obtain ⟨c, rfl⟩ : ∃ c, t = θ + k * c + c := ⟨(t - θ) / (k + 1), by field_simp; ring⟩
      have q := k.cast_nonneg (α := ℝ)
      have p : 0 < c := by nlinarith
      have one : d * c ≤ 1 := by push_cast at l; nlinarith
      rw [add_smul]
      obtain ⟨𝔸, e, -, ex⟩ := exact (g := c • 𝐡) (IsAmple.polar.smul p)
      have cast {a b} (e : a = b) (k : Function.Exact (Model.koszul 𝔸 N a) (Model.koszul 𝔸 N a)) : Function.Exact (Model.koszul 𝔸 N b) (Model.koszul 𝔸 N b) := by subst e; exact k
      have dom {s : ℝ} (x : 0 ≤ s) (y : s ≤ K) : Dom (Y.all.rich H) (K • 𝐡) (s • 𝐡) := .of_abs H.2 (by rwa [abs_of_nonneg x])
      have := Free.coker_succ_le (𝔸 := 𝔸) (g := (θ + k * c - d * c) • 𝐡) φ (cast (funext fun _ => add_right_comm ..) (ex (a := (θ + k * c - d * c) • 𝐡 + 𝐡)
        ((dom (s := θ + k * c - d * c + 1) (by nlinarith) (by nlinarith)).congr rfl (by module)) ((dom (by positivity) far).congr rfl (by first | module | (rw [e]; module)))))
      rw [succ_nsmul, ← add_assoc, e, show (θ + k * c - d * c) • 𝐡 + d • c • 𝐡 = (θ + k * c) • 𝐡 by module] at this
      exact this.trans ((mul_le_mul_right (i (t := θ + k * c) (by nlinarith) (by nlinarith) (by linarith)) _).trans_eq (by push_cast; ring))

structure Shows (χ : Deg H → ℝ) (𝒵 : Set (P → ℝ)) (A : Native X) (Γ Z : Deg H → A.Sub) (b n : ℕ) (r : ℝ) (η : ℝ≥0) (ω : ℝ → ℝ) : Prop where
  top : A.Lattice Γ
  bot : A.Lattice Z
  le : Z ≤ Γ
  size {a : Deg H} : IsConvex a.1 → 𝔤 (Γ a) ⊥ = .ofReal (r * X.vol a)
  kills {z : Deg H} : z.1 ∈ 𝒵 → ∀ a, Γ (a - z) ≤ Z a
  quot {t : ℝ} : 1 ≤ t → t ≤ n → 𝔤 (Γ (t • 𝐡)) (Z (t • 𝐡)) ≤ .ofReal (χ (t • 𝐡 + 𝐡))
  onto {t : ℝ} : 1 ≤ t → t ≤ n → .ofReal (χ (t • 𝐡 + 𝐡)) ≤ 𝔤 (Γ (t • 𝐡)) (Z (t • 𝐡)) + η
  thin {t x : ℝ} : 2 ≤ t → t ≤ n → x ∈ Set.Ioc 0 1 → 𝔤 (Γ (t • 𝐡)) (Z (t • 𝐡) ⊔ Γ ((t - x) • 𝐡)) ≤ .ofReal (ω x) + η
  has {T : PartialClassEmbedding.Test (X.self.all.axes H)} {t : ℝ} : T.IsPlain ∧ T.γ = 𝐡 → 1 ≤ t → t ≤ n → ∃ a, T.Has (A.action H).hom b (fun g => Γ (g + t • 𝐡)) 0 a ∧
    T.Has (A.action H).hom b (fun g => Z (g + t • 𝐡)) η (a - ∑ g ∈ T.t.support, T.t g * χ (g + t • 𝐡 + 𝐡))

section
variable (pos : 0 < r) {N : Y.flat.Mod H} (φ : Free.module Y pos H ⟶ N.twist ((convex P).polar H)) {𝒵 : Set (P → ℝ)} {K s : ℝ} {ω : ℝ → ℝ}

theorem gauge_rows (a : Deg H) : 𝔤 (Free.rows Y pos a) ⊥ = elen ((Free.sheaf Y pos H).M.obj a) := by simp; rfl

variable (Y H) in
theorem lattice_rows : (Native.free Y pos).Lattice fun a : Deg H => Free.rows Y pos a := ⟨fun a c s m v k => by
  simpa only [fn_ground, Submodule.coe_sub, sub_add_cancel] using! Free.smul_mem_rows (ground_mem Y.flat m) k, fun a => (gauge_rows pos a).trans_ne ((Free.sheaf Y pos H).finite a)⟩

variable {pos}

def nullRow (a : Deg H) : Submodule Y.flat.Cᵐᵒᵖ (Free.FreeAmbientModule Y pos) := (φ.app a).hom.ker.map (Free.rows Y pos a).subtype

theorem mem_nullRow {a c : Deg H} {s} (m : s ∈ Y.flat.all.sec ↑(c - a)) (v : Free.rows Y pos a) (e : Model.Over.mul N (a + 𝐡) (c + 𝐡) s (φ.app a v) = 0) :
    Y.flat.fn s • v.1 ∈ nullRow φ c :=
  ⟨_, congr($(φ.comm a c (Y.flat.all.of (c - a) s)) v).trans (by rwa [← Robustness.Covers.mul_twist] at e), Free.mul_module m v⟩

theorem gauge_step {a c : Deg H} (le : a.1 ≤ c.1) (fin : elen (N.obj (c + 𝐡)) ≠ ∞) :
    𝔤 (Free.rows Y pos c) (nullRow φ c ⊔ Free.rows Y pos a) ≤ .ofReal (dim N (c + 𝐡) - Model.reach N (a + 𝐡) (c + 𝐡) 1) + 𝔤 ⊤ (φ.app a).hom.range := by
  have one : 1 ∈ Y.flat.all.sec ↑(c - a) := Y.flat.all.one (sub_nonneg.2 le)
  let u : Free.rows Y pos a →ₗ[Y.flat.Cᵐᵒᵖ] Free.rows Y pos c := (Model.Over.mul (Free.module Y pos H) a c 1).hom
  let v := (Model.Over.mul N (a + 𝐡) (c + 𝐡) 1).hom
  let f (a : Deg H) : Free.rows Y pos a →ₗ[Y.flat.Cᵐᵒᵖ] N.obj (a + 𝐡) := (φ.app a).hom
  have comm : f c ∘ₗ u = v ∘ₗ f a := LinearMap.ext fun x => congr($(φ.comm a c (Y.flat.all.of (c - a) 1)) x).trans (by unfold v; rw [LinearMap.comp_apply, ← Robustness.Covers.mul_twist]; rfl)
  have sub : (u.range ⊔ (f c).ker).map (Free.rows Y pos c).subtype ≤ nullRow φ c ⊔ Free.rows Y pos a := (Submodule.map_sup ..).trans_le <| sup_le
    (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact Submodule.mem_sup_right (Set.mem_of_eq_of_mem ((Free.mul_module one x).trans (by rw [map_one, one_smul])) x.2)) le_sup_left
  calc _ ≤ 𝔤 ((⊤ : Submodule _ (Free.rows Y pos c)).map (Free.rows Y pos c).subtype) ((u.range ⊔ (f c).ker).map (Free.rows Y pos c).subtype) :=
        (𝔤).mono (Submodule.map_subtype_top _).ge sub
    _ ≤ 𝔤 (.map (f c) ⊤) (u.range.map (f c)) := (QuaternionForms.Gauge.map_le ..).trans (QuaternionForms.Gauge.map_map ..).ge
    _ ≤ 𝔤 ⊤ ((f a).range.map v) := (𝔤).mono le_top (by rw [← LinearMap.range_comp, ← LinearMap.range_comp, comm])
    _ ≤ 𝔤 ⊤ (.map v ⊤) + 𝔤 (.map v ⊤) ((f a).range.map v) := QuaternionForms.Gauge.triangle ..
    _ ≤ _ := add_le_add ?_ (QuaternionForms.Gauge.map_le ..)
  rw [Submodule.map_top, gauge_eq_Rk, ← ENNReal.ofReal_toReal (Model.Rk_row_ne_top fin ⊤ v.range)]
  exact ENNReal.ofReal_le_ofReal (eq_sub_of_add_eq (QuaternionForms.Rk.real_add_of_le le_top bot_le fin)).le

variable (𝒵) in
def relations (a : Deg H) : Submodule Y.flat.Cᵐᵒᵖ (Free.FreeAmbientModule Y pos) := nullRow φ a ⊔ ⨆ z : {z : Deg H // z.1 ∈ 𝒵}, Free.rows Y pos ↑(a - z.1)

theorem relations_le (small : AreSmall Y.flat 𝒵 𝐡) (a) : relations φ 𝒵 a ≤ Free.rows Y pos a := sup_le (Submodule.map_subtype_le ..) (iSup_le fun z v m => by
  simpa only [map_one, one_smul, Submodule.coe_sub, add_sub_cancel] using Free.smul_mem_rows (Y.flat.all.one (small _ z.2).1) m)

theorem lattice_relations (small : AreSmall Y.flat 𝒵 𝐡) : (Native.free Y pos).Lattice (relations φ 𝒵) := by
  refine ⟨fun a c s m => ?_, fun a => ne_top_of_le_ne_top ((lattice_rows Y H pos).2 a) ((𝔤).mono_left (relations_le φ small a))⟩
  refine sup_le (α := Submodule Y.flat.Cᵐᵒᵖ (Free.FreeAmbientModule Y pos)) ?_ (iSup_le fun z v k => ?_)
  · rintro _ ⟨v, k, rfl⟩
    have := mem_nullRow φ (ground_mem Y.flat m) v (by rw [show φ.app a v = 0 from k, map_zero])
    rw [fn_ground] at this; exact Submodule.mem_sup_left this
  exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem z ((lattice_rows Y H pos).1 (a := a - z.1) (b := c - z.1) (s := s) (by rwa [sub_sub_sub_cancel_right]) k))

theorem dom_polar {s x : ℝ} (u : 0 ≤ s) (y : s ≤ x) : Dom (Y.all.rich H) (x • 𝐡) (s • 𝐡) := .of_abs H.2 (by rwa [abs_of_nonneg u])

theorem relations_eq (deep : IsDeep 𝐡 K ω 𝒵 N s) (small : AreSmall Y.flat 𝒵 𝐡) (x : 0 ≤ t) (y : t + 2 ≤ K) : relations φ 𝒵 (t • 𝐡) = nullRow φ (t • 𝐡) := by
  refine sup_of_le_left (iSup_le fun z v m => ?_)
  have := deep.plain.space
  have k := Model.eq_zero_of_reach (deep.kills _ z.2 (small _ z.2).1 (t • 𝐡 - z.1 + 𝐡) (t • 𝐡 + 𝐡)
    (((dom_polar (s := t + 1) (x := K - 1) (by linarith) (by linarith)).add (small.dom z.2).neg).congr (by module) (by module))
    ((dom_polar (s := t + 1) (x := K) (by linarith) (by linarith)).congr rfl (by module)) (by push_cast; abel))
  simpa only [map_one, one_smul] using mem_nullRow φ (c := t • 𝐡) (a := t • 𝐡 - z.1) (Y.flat.all.one (by simpa using (small _ z.2).1)) ⟨v, m⟩ congr($k _)

abbrev Native.Lattice.toSub {A : Native X} {Z : Deg H → A.Sub} (k : A.Lattice Z) : Robustness.Sub (X.self.all.deg H) (A.action H).hom := ⟨Z, k.keeps⟩

theorem Native.Lattice.isFinite {A : Native X} {Z : Deg H → A.Sub} (k : A.Lattice Z) : k.toSub.IsFinite := k.2

theorem Native.Lattice.hasRows {A : Native X} {Z : Deg H → A.Sub} (k : A.Lattice Z) (C) : Rate.Fast.HasRows (k.toSub.mod C) := k.isFinite.hasRows C

theorem Native.Lattice.sp_eq {A : Native X} {Z : Deg H → A.Sub} (k : A.Lattice Z) (C) : k.toSub.sp C = Rate.Fast.toSpaces.obj ⟨_, k.hasRows C⟩ := k.isFinite.sp_eq C

variable (N) in
abbrev grounded := ((Robustness.Covers.shift Y.flat (.refl _)).map (H := H) (H' := H) (𝐡).2).res N

set_option maxHeartbeats 800000 in
theorem exists_graph {Z} (bot : (Native.free Y pos).Lattice (H := H) Z) (finite : ∀ a, elen (N.obj a) ≠ ∞) :
    ∃ (S : _) (f : S ⟶ (lattice_rows Y H pos).toSub.sp bot.toSub) (g : S ⟶ (Rate.Fast.toSpaces.obj ⟨grounded N, fun _ => finite _⟩).twist 𝐡), ∀ a, Z a = nullRow φ a →
      isoError (f.app a) + isoError (g.app a) = dim N (a + 𝐡) - (QuaternionForms.Rk (φ.app a).hom.range ⊥).toReal := by
  have fin := lattice_rows Y H pos
  let c (a) : Free.rows Y pos ↑(a : Deg H) →ₗ[Y.flat.Cᵐᵒᵖ] _ := Robustness.Sub.cls (A := (lattice_rows Y H pos).toSub) (C := bot.toSub) a
  let ψ (a) : Free.rows Y pos ↑(a : Deg H) →ₗ[Y.flat.Cᵐᵒᵖ] ((grounded N).twist 𝐡).obj a := (φ.app a).hom
  obtain ⟨S, f, g, e⟩ := Robustness.Covers.exists_span_relation (Y := X.self) (K := Y.flat.C) (B := (grounded N).twist 𝐡) (fin.hasRows bot.toSub) (fun _ => finite _)
    (fun a => ((c a).prod (ψ a)).range) <| by
      rintro a b x m _ ⟨v, rfl⟩
      obtain ⟨s, i, rfl⟩ := exists_of m
      have k := ground_mem Y.flat i
      refine ⟨Model.Over.mul (Free.module Y pos H) a b (ground Y.flat s) v, Prod.ext ?_ ?_⟩
      · refine .trans (congrArg (c b) (Subtype.ext ((Free.mul_module k v).trans ?_))) (Robustness.Sub.act_cls (A := (lattice_rows Y H pos).toSub) (C := bot.toSub) m v).symm
        rw [fn_ground]; exact (LinearMap.congr_fun (((Native.free Y pos).action H).hom_of i) v.1).symm
      have same : Robustness.Covers.pullRing Y.flat (.refl _) s = ground Y.flat s := by ext1; simp [Robustness.Covers.pullRing]
      have act : ((grounded N).twist 𝐡).act a b (X.self.all.of (b - a) s) = (N.twist 𝐡).act a b (Y.flat.all.of (b - a) (ground Y.flat s)) := by
        rw [← same, ← add_sub_add_right_eq_sub b a 𝐡]; exact Map.res_act _ N (by rwa [add_sub_add_right_eq_sub])
      exact congr($(φ.comm a b _) v).trans congr($act (φ.app a v)).symm
  rw [fin.sp_eq]
  refine ⟨S, f, g, fun a eq => ?_⟩
  have ker : (c a).ker = (ψ a).ker := Submodule.ext fun v => (Robustness.Sub.cls_eq_zero (A := (lattice_rows Y H pos).toSub) (C := bot.toSub)).trans
    (SetLike.ext_iff.1 ((congrArg (Submodule.comap (Free.rows Y pos a).subtype) eq).trans (Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _) _)) v)
  have len : QuaternionForms.Rk (c a).range ⊥ = QuaternionForms.Rk (ψ a).range ⊥ := by simp only [QuaternionForms.Rk.range_left, Submodule.comap_bot, ker]
  exact e a (QuaternionForms.Rk (ψ a).range ⊥) (by simp only [QuaternionForms.Rk.range_left, Submodule.comap_bot, LinearMap.ker_prod, ker, inf_idem])
    (.trans (congrArg (QuaternionForms.Rk · ⊥) (LinearMap.range_eq_top.2 (Robustness.Sub.cls_surjective a)).symm) len)
    (by rw [← LinearMap.range_comp]; exact len) (by rw [← LinearMap.range_comp]; rfl)

set_option maxHeartbeats 800000 in
theorem exists_spanned {Z} {η : ℝ≥0} {χ : Grand.PolyFun (Deg H)} (bot : (Native.free Y pos).Lattice (H := H) Z) (deep : IsDeep 𝐡 (2 * K) ω 𝒵 N s) (wide : d + 1 ≤ K)
    (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (same : ∀ a, In K 𝐡 a → dim N a = χ a) : ∃ Q : (stage X H ∅ Y.flat.Cᵐᵒᵖ).Cx, (∀ a, Q.obj.chi a = χ a) ∧ Robustness.ExactTestTheory.Belongs ∅ Q ∧
      Spanned (l := stage X H ∅ Y.flat.Cᵐᵒᵖ) {a | In K 𝐡 (a + 𝐡) ∧ Z a = nullRow φ a ∧ dim N (a + 𝐡) - (QuaternionForms.Rk (φ.app a).hom.range ⊥).toReal ≤ η} η
        ((lattice_rows Y H pos).toSub.sp bot.toSub) ((Shear.tw _ _ 𝐡).obj Q) := by
  obtain ⟨⟨_, complex⟩, _, f, g, e⟩ := And.intro (Robustness.Covers.exists_complex X).exists (exists_graph φ bot deep.finite)
  obtain ⟨Q, has, -, -, reg, M, U, i, u, v, iso⟩ := complex (𝒵 := ∅) (.refl _) { deep with kills := nofun } .polar wide lim
  obtain ⟨S, f', g', k⟩ := Robustness.Covers.exists_span_comp f (g ≫ (GrMod.twistF _ _ 𝐡).map i) ((GrMod.twistF _ _ 𝐡).map u) ((GrMod.twistF _ _ 𝐡).map v ≫ (cohTw Q 𝐡).inv)
  refine ⟨Q, fun a => congr($(polyFun_ext_range (IsAmple.polar (A := X.self.all.rich H) |>.smul (show 0 < K by linarith [d.cast_nonneg (α := ℝ)])) (p := Grand.GradedComplexes.hilbert Q) (q := χ)
    fun a x => (reg a ⟨x.1, x.2⟩).2.trans (same a ⟨x.1, x.2⟩)) a), has nofun, S, f', g', fun a ⟨inside, whole, small⟩ => ?_⟩
  obtain ⟨ii, iu, iv⟩ := iso _ inside
  have sum := k a iu (IsIso.comp_isIso' iv (inferInstanceAs (IsIso ((cohTw Q 𝐡).inv.app a))))
  have le : isoError ((g ≫ (GrMod.twistF _ _ 𝐡).map i).app a) ≤ isoError (g.app a) + 0 := (isoError_comp_le ..).trans (add_le_add le_rfl (isoError_of_isIso (i.app (a + 𝐡))).le)
  have := e a whole; have := isoError_nonneg (f'.app a); have := isoError_nonneg (g'.app a)
  exact ⟨by linarith, by linarith, (irreg_tw ..).trans (reg _ inside).1⟩

end

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_shows (b n : ℕ) : ∃ C ≥ (1 : ℝ≥0), ∀ᶠ K : ℝ in atTop, ∀ {Y : X.Over} {H r} (pos : 0 < r) {ω 𝒵 s} {η : ℝ≥0} {N : Y.flat.Mod H} {χ : Grand.PolyFun (Deg H)}, letI p := (convex P).polar H
    X.IsBig H → IsLarge H.1 → Nonempty P → IsDeep p (2 * K) ω 𝒵 N s → Tendsto ω (𝓝[>] 0) (𝓝 0) → AreSmall Y.flat 𝒵 p → (∀ a, In K p a → dim N a = χ a) →
    ∀ φ : Free.module Y pos H ⟶ N.twist p, (∀ t ∈ Set.Icc 1 K, 𝔤 ⊤ (φ.app (t • p)).hom.range ≤ η) → ∃ Z, Shows χ 𝒵 (Native.free Y pos) (Free.rows Y pos ·) Z b n r (C * η)
      (2 * deepModuleThinness d K ω s ·) := by
  obtain ⟨B, C, main⟩ := exists_has_sub d b
  refine ⟨C + 1, le_add_self, ?_⟩
  filter_upwards [eventually_ge_atTop (d + 1 : ℝ), eventually_ge_atTop (B + n + 1 : ℝ)] with K wide far Y H r pos ω 𝒵 s η N χ big large _ deep lim small same φ onto
  have B0 := B.cast_nonneg (α := ℝ); have n0 := n.cast_nonneg (α := ℝ)
  have bot := lattice_relations φ small
  have inside {t : ℝ} (x : 1 ≤ t) (y : t ≤ B + n) : In K ((convex P).polar H) (t • (convex P).polar H + (convex P).polar H) :=
    have k : Dom (Y.flat.all.rich H) (K • (convex P).polar H) (t • (convex P).polar H + (convex P).polar H) :=
      (dom_polar (s := t + 1) (by linarith) (by linarith)).congr rfl (by rw [add_smul, one_smul])
    ⟨k.1, k.2⟩
  have eq {t : ℝ} (x : 1 ≤ t) (y : t ≤ B + n) := relations_eq φ (t := t) deep small (by linarith) (by linarith)
  have quot {t : ℝ} (x : 1 ≤ t) (y : t ≤ B + n) :
      𝔤 (Free.rows Y pos ↑(t • (convex P).polar H)) (relations φ 𝒵 (t • (convex P).polar H)) = 𝔤 (φ.app (t • (convex P).polar H)).hom.range ⊥ := by
    rw [eq x y, QuaternionForms.Gauge.range_left, ← (𝔤).map_eq (Submodule.injective_subtype _) ⊤, Submodule.map_subtype_top]; rfl
  have total {t : ℝ} (x : 1 ≤ t) (y : t ≤ B + n) : ENNReal.ofReal (χ (t • (convex P).polar H + (convex P).polar H)) =
      𝔤 (⊤ : Submodule Y.flat.Cᵐᵒᵖ (N.obj (t • (convex P).polar H + (convex P).polar H))) ⊥ :=
    same _ (inside x y) ▸ (ENNReal.ofReal_toReal (deep.finite _)).trans (gauge_eq_Rk ⊤ ⊥).symm
  have near {t : ℝ} (x : 1 ≤ t) (y : t ≤ B + n) :
      𝔤 (⊤ : Submodule Y.flat.Cᵐᵒᵖ (N.obj (t • (convex P).polar H + (convex P).polar H))) ⊥ ≤ 𝔤 (φ.app (t • (convex P).polar H)).hom.range ⊥ + η :=
    ((𝔤).triangle ..).trans ((add_le_add (onto t ⟨x, by linarith⟩) le_rfl).trans_eq (add_comm ..))
  refine ⟨_, lattice_rows Y H pos, bot, relations_le φ small,
    fun {a} c => (gauge_rows pos a).trans (Free.dim_module (Y := Y) (pos := pos) c ▸ (ENNReal.ofReal_toReal ((Free.sheaf Y pos H).finite a)).symm),
    fun m _ => le_sup_of_le_right (le_iSup_of_le ⟨_, m⟩ le_rfl), fun x y => (quot x (by linarith)).trans_le (((𝔤).mono_left le_top).trans (total x (by linarith)).ge),
    fun x y => (total x (by linarith)).trans_le ((near x (by linarith)).trans (add_le_add (quot x (by linarith)).ge (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_add_self)))),
    fun {t x} u v o => ?_, fun {T t} plain x y => ?_⟩
  · have same : (t - x) • (convex P).polar H + (convex P).polar H + x • (convex P).polar H = t • (convex P).polar H + (convex P).polar H := by module
    obtain ⟨ker, slow⟩ := deep.thin .polar wide (v := x • (convex P).polar H) (inside (t := t - x) (by linarith [o.2]) (by linarith [o.1])) (same ▸ inside (by linarith) (by linarith)) o
      (big.smul o.1).1 (Set.mem_of_eq_of_mem (s := {a : Deg H | IsConvex a.1}) (sub_self _) (zero_mem (convex P).Convex))
    replace ker := ker 1 (Y.flat.all.one (big.smul o.1).2) isUnit_one
    rw [same] at ker slow; rw [eq (by linarith) (by linarith)]
    exact (gauge_step φ (smul_le_smul_of_nonneg_right (sub_le_self t o.1.le) big.nonneg) (deep.finite _)).trans (add_le_add (ENNReal.ofReal_le_ofReal (by linarith [le_of_abs_le slow]))
      ((onto (t - x) ⟨by linarith [o.2], by linarith [o.1]⟩).trans (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_add_self))))
  obtain ⟨⟨a, free⟩, Q, chi, has, span⟩ := And.intro (free_has (Y := Y) plain.1 (plain.2 ▸ big.nonneg) big pos (big.smul (one_pos.trans_le x)).1 (b + B))
    (exists_spanned φ (η := η) bot deep wide lim same)
  have suits := plain.1.suits large plain.2 ∅ Y.flat.Cᵐᵒᵖ
  have fin := (lattice_rows Y H pos).isFinite
  have := main (l := stage X H ∅ Y.flat.Cᵐᵒᵖ) (Γ := Robustness.Inner.shift (lattice_rows Y H pos).toSub (t • (convex P).polar H)) (Z := Robustness.Inner.shift bot.toSub (t • (convex P).polar H))
    suits (plain.1.acts _) (fun _ => fin _) (fun _ => relations_le φ small _) (free.mono le_add_self le_rfl)
    (((suits.thick suits.mem has.thick).twist (X.self.all.rich H).toAmple _).twist (X.self.all.rich H).toAmple _)
    (span.shift fin (t • (convex P).polar H) (Set.forall_mem_image.2 fun j (o : j ≤ B) => by
      have u : 1 ≤ j + t := le_add_of_nonneg_of_le j.cast_nonneg x
      have v : j + t ≤ B + n := by gcongr
      refine Set.mem_of_eq_of_mem (show j • (convex P).polar H + t • (convex P).polar H = (j + t) • (convex P).polar H by module) ⟨inside u v, eq u v, sub_le_iff_le_add'.2 ?_⟩
      exact ENNReal.toReal_le_add (c := η) (by simpa only [gauge_eq_Rk] using! near u v) (Model.Rk_row_ne_top (deep.finite _) _ _) ENNReal.coe_ne_top))
  refine ⟨a, free.mono le_self_add le_rfl, Eq.subst (motive := T.Has _ b _ _) ?_ (this.mono le_rfl (mul_le_mul_left le_self_add _))⟩
  exact congrArg _ (Finset.sum_congr rfl fun g _ => congrArg (T.t g * ·) (((chi_shift ..).trans (chi_shift ..)).trans (chi _)))

theorem cost_chi_le_mul_of_size_le (E : Y.Cx h) (le : size ((convex P).polar h) E ≤ m) (o : t ∈ Set.Icc 0 k) : E.obj.chi (t • (convex P).polar h) ≤ cost d k * m := by
  exact (le_of_abs_le (abs_chi_le_row E _)).trans ((row_le (A := Y.all.rich h) (h := (convex P).polar h) h.2 (.of_abs h.2 ((abs_of_nonneg o.1).trans_le o.2)) E).trans
    (mul_le_mul_of_nonneg_left le (cost_twist_constant_pos ..).le))

theorem chi_le_chi_add_of_size_le (E : Y.Cx h) (le : size ((convex P).polar h) E ≤ m) (o : t ∈ Set.Icc 0 k) (w : δ ∈ Set.Icc 0 1) :
    E.obj.chi (t • (convex P).polar h) ≤ E.obj.chi ((t + δ) • (convex P).polar h) + cost d k * slope d * m * δ := by
  have := cost_twist_constant_pos d k; have := slope_pos d; have := w.1
  have am : IsAmple (Y.all.rich h) ((convex P).polar h) := .polar
  have e := abs_tw_le am (chi_additive (Y.all.axes h) Y.Cᵐᵒᵖ (t • (convex P).polar h)) (cost_twist_constant_pos d k).le (fun X => (abs_chi_le_row X _).trans
    (row_le am.nef (.of_abs am.nef ((abs_of_nonneg o.1).trans_le o.2)) X)) w.1 w.2 (.of_abs am.nef (abs_of_nonneg w.1).le) E
  grw [le, chi_shift, abs_le, ← add_smul] at e
  linarith only [e]

theorem areSmall_flat {𝒵} (small : AreSmall X.self 𝒵 𝐡) : AreSmall Y.flat 𝒵 𝐡 := fun z m => (small z m).imp_right (.imp fun _ => .imp_right fun k => ⟨k.1, k.2⟩)

set_option maxHeartbeats 800000 in
theorem exists_covering {K : ℕ} {M : Y.Mod H} {ω 𝒵} {e : ℝ≥0} (pos : 0 < r) (big : X.IsBig H) (deep : IsDeep 𝐡 (676 * (2 * K)) ω 𝒵 M m) (wide : (d + 2 : ℝ) ≤ K)
    (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (o : θ ∈ Set.Ioc 0 1) (thin : deepModuleThinness d K ω m θ ≤ e / 4) (many : cost d K * m * (cost d K * m) / (r * X.vol (θ • H.1)) ≤ e / 2) :
    ∃ (N : Y.flat.Mod H) (φ : Free.module Y pos H ⟶ N.twist 𝐡), IsDeep 𝐡 (2 * K) (Robustness.Covers.slower ω m) 𝒵 N m ∧ (∀ a, dim N a = dim M a) ∧
      ∀ t ∈ Set.Icc (1 : ℝ) K, 𝔤 ⊤ (φ.app (t • 𝐡)).hom.range ≤ ↑((d + 1) ^ (d * K) * e) := by
  obtain ⟨⟨pθ, one⟩, ⟨L⟩⟩ := And.intro o (deep.nonempty_flat big)
  have d0 := d.cast_nonneg (α := ℝ); have m0 := deep.nonneg
  have am : IsAmple (Y.all.rich H) 𝐡 := .polar
  have next := deep.next am big (by linarith) L
  have short : IsDeep 𝐡 (2 * K) ω 𝒵 M m := deep.mono am (by linarith)
  have mem {s x : ℝ} {a} (e : s • 𝐡 = a) (u : 0 ≤ s) (y : s ≤ x) : In x 𝐡 a := have k : Dom (Y.all.rich H) (x • 𝐡) a := e ▸ dom_polar u y; ⟨k.1, k.2⟩
  have u := mem (x := K) (one_smul ..) zero_le_one (by linarith)
  have v := mem (x := K) (s := 1 + θ) (a := 𝐡 + θ • 𝐡) (by module) (by linarith) (by linarith)
  have l : (d + 1 : ℝ) ≤ K := by linarith
  obtain ⟨ker, slow⟩ := short.thin am l u v o (big.smul pθ).1 (by rw [sub_self]; exact zero_mem (convex P).Convex)
  obtain ⟨φ, le⟩ := Free.exists_large_hom (v := θ • 𝐡) L big (short.steady am l lim (mem (one_smul ..) zero_le_one (by linarith))) (big.smul pθ).1 (big.smul pθ).3 pos ker
  refine ⟨_, φ, next, Robustness.Covers.dim_next L, fun s o => coker_le_of_exact next.exact φ pθ ?_ _ (one.trans o.1) (by push_cast; gcongr; linarith [o.2]) (by linarith [o.2])⟩
  refine ((ENNReal.le_ofReal_iff_toReal_le (Model.Rk_row_ne_top (next.finite _) _ _) e.2).2 ?_).trans_eq (ENNReal.ofReal_coe_nnreal (p := e))
  have sum : (QuaternionForms.Rk ⊤ (φ.app (θ • 𝐡)).hom.range).toReal + (QuaternionForms.Rk (φ.app (θ • 𝐡)).hom.range ⊥).toReal = dim M (𝐡 + θ • 𝐡) :=
    (QuaternionForms.Rk.real_add_of_le le_top bot_le (next.finite (θ • 𝐡 + 𝐡))).trans ((Robustness.Covers.dim_next L _).trans (congrArg _ (add_comm ..)))
  have := cost_twist_constant_pos d K
  have few := (div_le_div_of_nonneg_right (mul_le_mul (short.dim_le am l u) (short.dim_le am l v) ENNReal.toReal_nonneg (by positivity)) (mul_pos pos (big.smul pθ).3).le).trans many
  rw [mul_div_assoc] at few
  change dim M 𝐡 * (1 - _ / (r * X.vol (θ • H.1))) - _ ≤ _ at le
  change _ ≤ (e : ℝ); linarith only [sum, few, le, thin, le_of_abs_le slow]

variable (X) in
set_option maxHeartbeats 1600000 in
theorem exists_fine_covered [Nonempty P] (N : ℕ) (late : 1 ≤ t) : ∃ C > (0 : ℝ≥0), ∀ᶠ K : ℝ in atTop, ∀ {ω}, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ m : ℝ≥0, ∃ ω' : ℝ → ℝ,
    Tendsto ω' (𝓝[>] 0) (𝓝 0) ∧ ∀ η > (0 : ℝ≥0), ∃ M, ∃ δ ∈ Set.Ioc (0 : ℝ) 1,
    ∀ {κ : Type} {Y : X.Over} {h 𝒵} (E : Y.Cx h) {T : PartialClassEmbedding.Test (X.self.all.axes h)} {g : κ → Deg h}, letI p := (convex P).polar h
      X.IsBig h → IsLarge h.1 → T.IsPlain ∧ T.γ = p → IsFine 𝒵 (K • p) E → HasModulus p ω m E → AreSmall X.self 𝒵 p → (∀ j, ∃ z : Deg h, z.1 ∈ 𝒵 ∧ z.1 ≤ g j) →
        ∃ (r : ℝ) (pos : 0 < r) (Z : Deg h → _),
        (∀ x ∈ Set.Ioc (0 : ℝ) 1, 𝔤 (Free.rows Y pos ↑((3 * d : ℝ) • p + t • p)) (Z ((3 * d : ℝ) • p) ⊔ Free.rows Y pos ↑((3 * d - x) • p + t • p)) ≤ .ofReal (ω' x) + η) ∧
        (Native.free Y pos).Quotient T g N δ M η (C * m) (fun D => Free.rows Y pos ↑(D + t • p)) Z (∑ a ∈ T.t.support, T.t a * E.obj.chi (a + (3 * d + t + 1) • p)) := by
  obtain ⟨n, far⟩ := exists_nat_ge (N + 3 * d + t + 2)
  have c := cost_twist_constant_pos d n; have := d.cast_nonneg (α := ℝ); have := N.cast_nonneg (α := ℝ)
  obtain ⟨A, A1, shows⟩ := exists_shows d (X := X) N n
  obtain ⟨K, shows, wide⟩ := (tendsto_natCast_atTop_atTop.eventually (shows.and (eventually_ge_atTop (d + 2 : ℝ)))).exists
  have K0 : (0 : ℝ) < K := by linarith
  refine ⟨(cost d n).toNNReal, Real.toNNReal_pos.2 c, (Robustness.Covers.exists_deep X (K := 676 * (2 * K)) (by positivity)).mono fun K' deep ω old m => ?_⟩
  have lim : Tendsto (m * ω ·) (𝓝[>] 0) (𝓝 0) := by simpa using old.const_mul (m : ℝ)
  refine ⟨(2 * deepModuleThinness d K (Robustness.Covers.slower (m * ω ·) m) m ·), by simpa using (Robustness.Covers.tendsto_deepModuleThinness (Robustness.Covers.tendsto_slower lim m) d K m).const_mul 2, fun η pη => ?_⟩
  obtain ⟨e, pe, third⟩ := exists_pos_mul_lt (show 0 < η / 3 by positivity) (2 ^ (d + 1) * (3 * d + 5) * (A * (d + 1) ^ (d * K)))
  rw [mul_assoc, mul_assoc A] at third
  have error := (le_mul_of_one_le_left' (one_le_mul (one_le_pow₀ one_le_two) (le_add_left (by norm_num)))).trans third.le
  have part : η / 3 ≤ η := div_le_self η.2 (by norm_num)
  obtain ⟨θ, thin, pθ, one⟩ := (((Robustness.Covers.tendsto_deepModuleThinness lim d K m).eventually_le_const (show (0 : ℝ) < e / 4 by positivity)).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨R, pR, many⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_nhds (x := cost d K * m * (cost d K * m))).div_atTop (tendsto_id.atTop_mul_const (pow_pos pθ d))).eventually_le_const
    (show (0 : ℝ) < e / 2 by positivity))).exists
  have tiny {f : ℝ → ℝ} (c : Continuous f) (z : f 0 = 0) := (c.tendsto' 0 0 z).eventually_le_const (show (0 : ℝ) < η / 3 by positivity)
  obtain ⟨δ, pδ, narrow, slow, flat⟩ := ((eventually_le_nhds one_pos).and ((tiny (continuous_const_mul (cost d n * Frame.slope d * m)) (mul_zero _)).and ((Finset.Icc 1 N).eventually_all.2
    fun k _ => tiny (f := fun δ => R * (k + δ + t) ^ d - R * (k + t) ^ d) (by fun_prop) (by simp)))).exists_gt
  refine ⟨(R * (N + t) ^ d).toNNReal, δ, ⟨pδ, narrow⟩, fun {κ Y h 𝒵} E T g big large plain fine mod small kills => ?_⟩
  have bound := mod.size
  have pos := div_pos pR big.3
  have vol {s : ℝ} (p : 0 ≤ s) : R / X.vol h * X.vol (s • h.1) = R * s ^ d := by have := big.3; rw [X.vol_smul h.2 p]; field_simp
  obtain ⟨M, deep, same, -⟩ := deep big .polar fine mod old
  obtain ⟨W, φ, next, eq, onto⟩ := exists_covering (e := e) pos big deep wide lim ⟨pθ, one⟩ thin (by rwa [vol pθ.le])
  obtain ⟨χ, eχ⟩ : ∃ χ : Grand.PolyFun (Deg h), ⇑χ = E.obj.chi := ⟨Grand.GradedComplexes.hilbert E, rfl⟩
  obtain ⟨Z, k⟩ := shows pos (χ := χ) big large ‹_› next (Robustness.Covers.tendsto_slower lim _) (areSmall_flat small)
    (fun a x => (eq a).trans ((same a (x.mono h.2 (by linarith))).trans (congrFun eχ a).symm)) φ onto
  rw [eχ] at k
  have has {s : ℝ} (x : t ≤ s) (y : s ≤ 3 * d + t) := k.has (T := T) (t := s) plain (by linarith) (by linarith)
  obtain ⟨⟨_, u, v⟩, a, u', v'⟩ := And.intro (has le_rfl (by linarith)) (has (by linarith) le_rfl)
  have len {s : ℝ} (p : 0 ≤ s) := (k.size (a := s • (convex P).polar h) (Divisors.smul_mem p h.2)).trans (congrArg _ (vol p))
  have quot := @k.quot
  have up {V} (l : (Native.free Y pos).Lattice V) (j : ℕ) := l.mono (a := (j + t) • (convex P).polar h) (c := (j + δ + t) • (convex P).polar h) (smul_le_smul_of_nonneg_right (by linarith) big.nonneg)
  have growth (j) (o : j ∈ Finset.Icc 1 N) := gauge_sub (x := η / 3) (y := 0) (up k.top j) (a := .ofReal (R * (j + t) ^ d)) (by
    grw [len (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add_le]; exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 (flat j o))) (le_add_right (len (by positivity)).ge)
  refine ⟨_, pos, fun D => Z (D + t • (convex P).polar h), fun x o => by
    simp only [← add_smul, sub_add_eq_add_sub]
    exact (k.thin (by linarith [show (1 : ℝ) ≤ d from mod_cast NeZero.pos d]) (by linarith) o).trans (add_le_add le_rfl (ENNReal.coe_le_coe.2 (error.trans part))),
    ⟨a - ∑ a ∈ T.t.support, T.t a * E.obj.chi (a + (3 * d + t + 1) • (convex P).polar h),
    ⟨k.top.twist _, (u.isNearlyRegularLattice_of_has (k.top.twist _).keeps).mono le_rfl (by simp), ?_, fun j o => ?_, ?_⟩,
    k.bot.twist _, (v.isNearlyRegularLattice_of_has (k.bot.twist _).keeps).mono le_rfl (third.le.trans part), ?_, fun j o => ?_, ?_⟩, fun _ => k.le _,
    fun j D => let ⟨z, m, l⟩ := kills j; le_trans (k.top.mono (a := D - g j + t • (convex P).polar h) (c := D + t • (convex P).polar h - z)
      ((sub_add_eq_add_sub ..).trans_le (sub_le_sub_left l _))) (k.kills m _), fun j o => ?_⟩
  · simpa only [add_sub_cancel, add_smul, add_assoc] using u'.mono le_rfl (bot_le (a := η))
  · simp only [← add_smul]; exact (growth j o).trans (ENNReal.coe_le_coe.2 (by rwa [add_zero]))
  · simp only [← add_smul]; exact (len (by positivity)).le
  · simpa only [add_smul, one_smul, add_assoc] using v'.mono le_rfl (error.trans part)
  · have l := Nat.cast_le (α := ℝ) |>.2 (Finset.mem_Icc.1 o).2
    have later := ENNReal.ofReal_le_ofReal ((chi_le_chi_add_of_size_le E bound (t := j + t + 1) (k := n) ⟨by positivity, by linarith⟩ ⟨pδ.le, narrow⟩).trans (add_le_add le_rfl slow))
    rw [show j + t + 1 + δ = j + δ + t + 1 by ring, add_smul _ 1, add_smul _ 1, one_smul] at later
    simp only [← add_smul]
    refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (k.top.finite ((j + δ + t) • (convex P).polar h)) (QuaternionForms.Gauge.anti_right 𝔤 (bot_le (a := Z ((j + δ + t) • (convex P).polar h))))) ?_
    rw [QuaternionForms.Gauge.add_of_le _ (k.le _) (up k.bot j)]
    refine (QuaternionForms.Gauge.triangle ..).trans ((add_le_add (growth j o) (((quot (by linarith [j.cast_nonneg (α := ℝ)]) (by linarith)).trans later).trans (ENNReal.ofReal_add_le.trans (add_le_add ((k.onto (by linarith [j.cast_nonneg (α := ℝ)])
      (by linarith)).trans (add_le_add le_rfl (ENNReal.coe_le_coe.2 error))) (ENNReal.ofReal_coe_nnreal (p := η / 3)).le)))).trans ?_)
    rw [add_zero, add_assoc, add_left_comm, ← ENNReal.coe_add, ← ENNReal.coe_add, ← add_assoc, add_thirds]
  · simp only [← add_smul]; exact (QuaternionForms.Gauge.mono_left _ (k.le _)).trans (len (by positivity)).le
  simp only [← add_smul]
  refine (quot (by linarith [j.cast_nonneg (α := ℝ)]) (by linarith [Nat.cast_le (α := ℝ) |>.2 (Finset.mem_Icc.1 o).2])).trans (ENNReal.ofReal_le_of_le_toReal ?_)
  simpa [add_smul _ (1 : ℝ), c.le] using cost_chi_le_mul_of_size_le E bound (t := j + t + 1) (k := n) ⟨by positivity, by linarith [Nat.cast_le (α := ℝ) |>.2 (Finset.mem_Icc.1 o).2]⟩

end FormsAsCovers.Summit.Diagonal
