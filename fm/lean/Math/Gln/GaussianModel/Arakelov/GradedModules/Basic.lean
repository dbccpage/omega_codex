import Gln.GaussianModel.Arakelov.GradedModules.Defs
import Gln.GaussianModel.Arakelov.GradedModules.GaugeHomology

noncomputable section
namespace Arakelov.Graded
open Finset RamanujanBound Function
open QuaternionForms (Gauge)
open scoped ENNReal
variable {G A Λ σ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r : ℕ} {a b c e : G} {f g : A} {W W' : Set G}

theorem prod_mem {ι : Type} {s : ι → Subring.center A} {D : ι → G} {t : Finset ι} (h : ∀ j ∈ t, (s j).1 ∈ 𝒜.deg (D j)) :
    (∏ j ∈ t, s j).1 ∈ 𝒜.deg (∑ j ∈ t, D j) := by
  induction t using Finset.cons_induction with
  | empty => exact 𝒜.one_mem
  | cons j t _ k => rw [prod_cons, sum_cons]; exact 𝒜.mul_mem' (h _ (by simp)) (k fun _ m => h _ (by simp [m]))

namespace Axes
variable (x : 𝒜.Axes r) {m n m' n' p q : ℤ}

theorem pow_mem (j) (k : ℕ) (h : k • x.unit = a := by degrees) : x.form j ^ k ∈ 𝒜.deg a := h ▸ Graded.pow_mem (x.mem j) k

theorem zsmul_mem_cone (h : 0 ≤ m) : m • x.unit ∈ x.cone := by
  lift m to ℕ using h; simpa using nsmul_mem x.unit_mem m

theorem zsmul_mem_window (i : ℤ) (h : m ≤ i ∧ i ≤ n := by omega) : i • x.unit ∈ x.window m n := by
  simpa only [window, Set.mem_ofPred_eq, ← sub_smul] using ⟨x.zsmul_mem_cone (by omega), x.zsmul_mem_cone (by omega)⟩

variable {x}

theorem add_mem (h : a ∈ x.window m n) (k : b ∈ x.window m' n') (l : p ≤ m + m' ∧ n + n' ≤ q := by omega) : a + b ∈ x.window p q := by
  constructor
  · convert x.cone.add_mem (x.cone.add_mem h.1 k.1) (x.zsmul_mem_cone (sub_nonneg.2 l.1)) using 1; module
  · convert x.cone.add_mem (x.cone.add_mem h.2 k.2) (x.zsmul_mem_cone (sub_nonneg.2 l.2)) using 1; module

theorem move (h : a ∈ x.window m n) (i : ℤ) (k : b = a + i • x.unit := by degrees) (l : p ≤ m + i ∧ n + i ≤ q := by omega) : b ∈ x.window p q :=
  k ▸ add_mem h (x.zsmul_mem_window (m := i) (n := i) i)

theorem widen (h : a ∈ x.window m n) (l : p ≤ m ∧ n ≤ q := by omega) : a ∈ x.window p q := move h 0

theorem window_mono (l : p ≤ m ∧ n ≤ q := by omega) : x.window m n ⊆ x.window p q := fun _ h => widen h

theorem neg_mem (h : a ∈ x.window m n) : -a ∈ x.window (-n) (-m) := ⟨by convert h.2 using 1; module, by convert h.1 using 1; module⟩

theorem mem_near {n : ℕ} (h : a ∈ W) (i : ℤ) (k : b = a + i • x.unit := by degrees) (l : -n ≤ i ∧ i ≤ n := by omega) : b ∈ x.near n W :=
  ⟨a, h, i, abs_le.2 l, k⟩

theorem near_subset {n : ℕ} (h : W ⊆ x.window m m') (l : p ≤ m - n ∧ m' + n ≤ q := by omega) : x.near n W ⊆ x.window p q :=
  fun _ ⟨_, a, i, b, e⟩ => have := abs_le.1 b; move (h a) i e

theorem near_near {m n k : ℕ} (h : W' ⊆ x.near m W) (l : m + n ≤ k := by omega) : x.near n W' ⊆ x.near k W := by
  rintro _ ⟨_, a, i, b, rfl⟩
  obtain ⟨_, d, j, c, rfl⟩ := h a
  rw [abs_le] at b c; exact mem_near d (j + i)

theorem near_mono {m n : ℕ} (h : W' ⊆ W) (l : m ≤ n := by omega) : x.near m W' ⊆ x.near n W := near_near (m := 0) fun _ k => mem_near (h k) 0

end Axes

namespace Mod
variable {S T U : 𝒜.Mod Λ}

variable (T) in
def actHom (a b : G) (m : T a) : 𝒜.deg (b - a) →+ T b := .mk' (T.act a b · m) fun f g => T.act_add f.2 g.2 m

@[simp] theorem act_zero (m) : T.act a b 0 m = 0 := (T.actHom a b m).map_zero

@[simp] theorem act_neg (m) : T.act a b (-f) m = -T.act a b f m := by
  by_cases h : f ∈ 𝒜.deg (b - a)
  exacts [(T.actHom a b m).map_neg ⟨f, h⟩, by simp [act_of_notMem, h]]

theorem act_sub (h : f ∈ 𝒜.deg (b - a)) (k : g ∈ 𝒜.deg (b - a)) (m) : T.act a b (f - g) m = T.act a b f m - T.act a b g m :=
  (T.actHom a b m).map_sub ⟨f, h⟩ ⟨g, k⟩

theorem act_zsmul (h : f ∈ 𝒜.deg (b - a)) (n : ℤ) (m) : T.act a b (n • f) m = n • T.act a b f m := map_zsmul (T.actHom a b m) n ⟨f, h⟩

theorem act_sum {ι : Type} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, f i ∈ 𝒜.deg (b - a)) (m) : T.act a b (∑ i ∈ s, f i) m = ∑ i ∈ s, T.act a b (f i) m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ k => rw [forall_mem_cons] at h; rw [sum_cons, sum_cons, T.act_add h.1 (sum_mem h.2), k h.2]

theorem act_one_act (h : b = c) (m) : T.act b c 1 (T.act a b f m) = T.act a c f m := by subst h; simp

theorem act_act_one (h : a = b) (m) : T.act b c f (T.act a b 1 m) = T.act a c f m := by subst h; simp

theorem bijective_act_one (h : a = b) : Bijective (T.act a b 1) := by subst h; simp [Bijective, Injective, Surjective]

namespace Hom

instance instZero : Zero (S.Hom T) := ⟨⟨0, by simp⟩⟩
instance instAdd : Add (S.Hom T) := ⟨fun φ ψ => ⟨φ.app + ψ.app, by simp [comm]⟩⟩
instance instNeg : Neg (S.Hom T) := ⟨fun φ => ⟨-φ.app, by simp [comm]⟩⟩
instance instSub : _root_.Sub (S.Hom T) := ⟨fun φ ψ => ⟨φ.app - ψ.app, by simp [comm]⟩⟩
instance instSMulNat : SMul ℕ (S.Hom T) := ⟨fun n φ => ⟨n • φ.app, by simp [comm]⟩⟩
instance instSMulInt : SMul ℤ (S.Hom T) := ⟨fun n φ => ⟨n • φ.app, by simp [comm]⟩⟩

instance instAddCommGroup : AddCommGroup (S.Hom T) :=
  Injective.addCommGroup app (fun _ _ => Hom.ext) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

variable (φ ψ : S.Hom T)

@[simp] theorem zero_app : (0 : S.Hom T) a = 0 := rfl
@[simp] theorem add_app : (φ + ψ) a = φ a + ψ a := rfl
@[simp] theorem neg_app : (-φ) a = -φ a := rfl
@[simp] theorem sub_app : (φ - ψ) a = φ a - ψ a := rfl
@[simp] theorem zsmul_app (n : ℤ) : (n • φ) a = n • φ a := rfl

@[simp] theorem sum_app {ι : Type} (s : Finset ι) (φ : ι → S.Hom T) : (∑ i ∈ s, φ i) a = ∑ i ∈ s, φ i a :=
  map_sum (AddMonoidHom.mk' (fun φ : S.Hom T => φ a) fun _ _ => rfl) ..

@[simps] def prod (ψ : S.Hom U) : S.Hom (T.prod U) := ⟨fun a => (φ a).prod (ψ a), fun _ _ _ _ => Prod.ext (φ.comm ..) (ψ.comm ..)⟩

@[simps] def fst : (S.prod T).Hom S := ⟨fun _ => .fst .., fun _ _ _ _ => rfl⟩

@[simps] def snd : (S.prod T).Hom T := ⟨fun _ => .snd .., fun _ _ _ _ => rfl⟩

@[simps] def pi {ι : Type} {T : ι → 𝒜.Mod Λ} (φ : ∀ i, S.Hom (T i)) : S.Hom (.pi T) :=
  ⟨fun a => .pi (φ · a), fun _ _ _ _ => funext fun i => (φ i).comm ..⟩

@[simps] def eval {ι : Type} (T : ι → 𝒜.Mod Λ) (i) : (Mod.pi T).Hom (T i) := ⟨fun _ => .proj i, fun _ _ _ _ => rfl⟩

@[simps] def twist (e : G) : (S.twist e).Hom (T.twist e) := ⟨fun _ => φ _, fun _ _ _ _ => φ.comm ..⟩

@[simps! app] def comap {G' A' : Type} [AddCommGroup G'] [Ring A'] {𝒜' : Graded G' A'} (p : 𝒜'.Map 𝒜) (d : G' → G) (h) :
    (S.comap p d h).Hom (T.comap p d h) := .of (fun _ => φ _) fun _ _ _ k _ => by simp [k, comm]

end Hom

variable (T) in
@[simps! app] def mul (s : Subring.center A) (h : s.1 ∈ 𝒜.deg e) : (T.twist (-e)).Hom T := .of (fun _ => T.act _ _ s) fun _ _ f k _ => by
  rw [T.act_act (cast k) (cast h), T.act_act (cast h) k, Subring.mem_center_iff.1 s.2]

namespace Sub

instance : PartialOrder T.Sub := .lift obj fun _ _ => Sub.ext

theorem le_def {I J : T.Sub} : I ≤ J ↔ ∀ a, I a ≤ J a := .rfl

theorem le_comap (I : T.Sub) : I a ≤ (I b).comap (T.act a b f) := fun _ => I.mem b f

instance instCompleteLattice : CompleteLattice T.Sub where
  sup I J := ⟨fun a => I a ⊔ J a, fun _ _ _ h =>
    sup_le (I.le_comap.trans (Submodule.comap_mono le_sup_left)) (J.le_comap.trans (Submodule.comap_mono le_sup_right)) h⟩
  inf I J := ⟨fun a => I a ⊓ J a, fun _ _ _ h => ⟨I.mem _ _ h.1, J.mem _ _ h.2⟩⟩
  sSup s := ⟨fun a => ⨆ I ∈ s, I a, fun b _ _ h =>
    iSup₂_le (fun (I : T.Sub) m => I.le_comap.trans (Submodule.comap_mono (le_iSup₂ (f := fun (I : T.Sub) (_ : I ∈ s) => I b) I m))) h⟩
  sInf s := ⟨fun a => ⨅ I ∈ s, I a, by simp +contextual [mem]⟩
  top := ⟨fun _ => ⊤, by simp⟩
  bot := ⟨fun _ => ⊥, by simp⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k a := sup_le (h a) (k a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k a := le_inf (h a) (k a)
  isLUB_sSup s := ⟨fun I m a => le_iSup₂ (f := fun (I : T.Sub) (_ : I ∈ s) => I a) I m, fun _ h a => iSup₂_le fun _ m => h m a⟩
  isGLB_sInf s := ⟨fun I m a => iInf₂_le I m, fun _ h a => le_iInf₂ fun _ m => h m a⟩
  le_top _ _ := le_top
  bot_le _ _ := bot_le

variable (I J : T.Sub)

@[simp] theorem sup_obj : (I ⊔ J) a = I a ⊔ J a := rfl
@[simp] theorem inf_obj : (I ⊓ J) a = I a ⊓ J a := rfl
@[simp] theorem top_obj : (⊤ : T.Sub) a = ⊤ := rfl
@[simp] theorem bot_obj : (⊥ : T.Sub) a = ⊥ := rfl
@[simp] theorem iSup_obj {ι : Sort*} (I : ι → T.Sub) : (⨆ i, I i) a = ⨆ i, I i a := iSup_range (g := fun I : T.Sub => I a)
@[simp] theorem iInf_obj {ι : Sort*} (I : ι → T.Sub) : (⨅ i, I i) a = ⨅ i, I i a := iInf_range (g := fun I : T.Sub => I a)

@[simps] def map (φ : T.Hom U) : U.Sub := ⟨fun a => (I a).map (φ a), fun _ _ _ ⟨_, m, h⟩ => ⟨_, I.mem _ _ m, h ▸ φ.comm ..⟩⟩

@[simps] def comap (φ : S.Hom T) : S.Sub := ⟨fun a => (I a).comap (φ a), by simp +contextual [Hom.comm, mem]⟩

@[simps] def twist (e : G) : (T.twist e).Sub := ⟨fun _ => I _, fun _ _ _ => I.mem _ _⟩

@[simps] def lift (φ : S.Hom T) (h : ∀ a m, φ a m ∈ I a) : S.Hom I.mod := ⟨fun a => (φ a).codRestrict _ (h a), fun _ _ _ _ => Subtype.ext (φ.comm ..)⟩

@[simps] def desc (φ : T.Hom U) (h : I ≤ φ.ker) : I.quot.Hom U :=
  ⟨fun a => (I a).liftQ (φ a) (h a), fun _ _ _ => (Submodule.Quotient.mk_surjective _).forall.2 fun _ => φ.comm ..⟩

abbrev layer : 𝒜.Mod Λ := (J.comap I.incl).quot

theorem short (a) : Short I.incl I.proj a := ⟨Subtype.val_injective, LinearMap.exact_subtype_mkQ _, Submodule.mkQ_surjective _⟩

variable {I J} in
abbrev inclusion (h : J ≤ I) : J.mod.Hom I.mod := I.lift J.incl fun a m => h a m.2

variable {I J} in
theorem short_layer (h : J ≤ I) (a) : Short (inclusion h) (J.comap I.incl).proj a :=
  ⟨Submodule.inclusion_injective (h a), fun m => (Submodule.Quotient.mk_eq_zero _).trans ⟨fun k => ⟨⟨m, k⟩, rfl⟩, fun ⟨n, e⟩ => e ▸ n.2⟩,
    Submodule.mkQ_surjective _⟩

end Sub

abbrev Hom.onto (φ : S.Hom T) : S.Hom φ.range.mod := φ.range.lift φ fun _ m => ⟨m, rfl⟩

theorem Hom.short (φ : S.Hom T) (a) : Short φ.ker.incl φ.onto a :=
  ⟨Subtype.val_injective, fun m => Subtype.ext_iff.trans ((φ a).exact_subtype_ker_map m), (φ a).surjective_rangeRestrict⟩

variable (S T) in
theorem short_prod (a) : Short ((Hom.id S).prod (0 : S.Hom T)) .snd a := ⟨LinearMap.inl_injective (R := Λ), .inl_snd (R := Λ), Prod.snd_surjective⟩

variable (μ : Gauge Λ)

theorem Short.length {φ : S.Hom T} {ψ : T.Hom U} (h : Short φ ψ a) : T.length μ a = S.length μ a + U.length μ a := by
  rw [Mod.length, ← μ.add_of_le (Y := (ψ a).ker) le_top bot_le, μ.top_ker h.surjective, h.exact.linearMap_ker_eq, μ.range_left,
    Submodule.comap_bot, LinearMap.ker_eq_bot.2 h.injective, add_comm]

theorem Sub.length_mod (I : T.Sub) : I.mod.length μ a = μ (I a) ⊥ := μ.top_bot_subtype _

theorem Sub.length_quot (I : T.Sub) : I.quot.length μ a = μ ⊤ (I a) := μ.top_bot_quotient _

theorem Sub.length_layer (I J : T.Sub) : (I.layer J).length μ a = μ (I a) (J a) := (μ.top_bot_quotient _).trans (μ.top_comap_subtype ..)

theorem length_pi {ι : Type} [Fintype ι] (T : ι → 𝒜.Mod Λ) : (pi T).length μ a = ∑ i, (T i).length μ a := by
  simpa using μ.pi (M := (T · a)) (fun _ => ⊤) fun _ => ⊥

theorem length_le_size (h : a ∈ W) : T.length μ a ≤ T.size μ W := le_biSup _ h

theorem size_mono (h : W ⊆ W') : T.size μ W ≤ T.size μ W' := biSup_mono h

theorem len_nonneg : 0 ≤ T.len μ a := ENNReal.toReal_nonneg

end Mod

namespace Axes.Room.Closed
variable {x : 𝒜.Axes r} {R : Type} [Ring R] {ρ : x.Room R} {𝒦 𝒦' : Set (𝒜.Mod Λ)} {T : 𝒜.Mod Λ}

theorem univ : ρ.Closed (.univ : Set (𝒜.Mod Λ)) := by constructor <;> simp

theorem iInter {ι : Sort*} {𝒦 : ι → Set (𝒜.Mod Λ)} (h : ∀ i, ρ.Closed (𝒦 i)) : ρ.Closed (⋂ i, 𝒦 i) := by
  constructor <;> simp only [Set.mem_iInter]
  exacts [fun k i => (h i).pi (k · i), fun e k i => (h i).twist e (k i), fun k i => (h i).copy (k i), fun φ j k i => (h i).sub φ j (k i),
    fun φ j k i => (h i).quot φ j (k i)]

theorem inter (h : ρ.Closed 𝒦) (k : ρ.Closed 𝒦') : ρ.Closed (𝒦 ∩ 𝒦') := Set.inter_eq_iInter ▸ iInter (Bool.forall_bool.2 ⟨k, h⟩)

theorem mod (h : ρ.Closed 𝒦) (k : T ∈ 𝒦) (I : T.Sub) : I.mod ∈ 𝒦 := h.sub I.incl (I.short · |>.injective) k

theorem quotient (h : ρ.Closed 𝒦) (k : T ∈ 𝒦) (I : T.Sub) : I.quot ∈ 𝒦 := h.quot I.proj (I.short · |>.surjective) k

theorem kills (e : G) {s : Set A} (h : ∀ f ∈ s, ρ.copy f ∈ s) : ρ.Closed {T : 𝒜.Mod Λ | ∀ f ∈ s, T.Kills .univ e f} where
  pi k f m a t b q _ := funext fun i => k i f m a t b q _
  twist _ k f m _ _ _ q _ := k f m _ trivial _ (by rw [← q, add_assoc]) _
  copy k f m a t b q v := by by_cases d : f ∈ 𝒜.deg (b - a) <;> simp [d, k _ (h f m) a t b q]
  sub φ i k f m a t b q _ := i b (by rw [φ.comm, k f m a t b q, map_zero])
  quot φ o k f m a t b q := (o a).forall.2 fun _ => by rw [← φ.comm, k f m a t b q, map_zero]

end Axes.Room.Closed
end Arakelov.Graded
