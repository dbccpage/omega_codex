import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.InverseLimitModel
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Rank

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter Carrier

variable {I : Index} {κ κ' : Type} [Plots I κ] [Plots I κ'] {A A' : Carrier I} {B C : FinAb I} {T : Type*} [Plots I T]

namespace BoxModel
variable (M : BoxModel I κ)

def ev (π : A.To B) : M.free.E A →+ M.E B := .mk' (fun x : M.limit A => x.1 B π) fun _ _ => rfl

variable {M} {π : A.To B} {π' : A.To C}

theorem ev_app (π : A.To B) (f : A'.Hom A) (x : M.free.E A') : M.ev π (f x) = M.ev (fun i => (π i).comp (f.out i)) x := rfl
theorem app_ev {g : B.Hom C} (h : ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i a) (x) : g.app (M.ev π x) = M.ev π' x := x.2.1 h
theorem ev_ext {x y : M.free.E A} (h : ∀ B (π : A.To B), M.ev π x = M.ev π y) : x = y := Subtype.ext (funext₂ h)
theorem exists_mem_box (x : M.free.E A) : ∃ t, x ∈ M.free.box 0 t := x.2.2

theorem ev_eq_zero {x} (h : M.ev π x = 0) (k : ∀ᶠ i in I.𝒰, ∀ a, π i a = 0 → π' i a = 0) : M.ev π' x = 0 := by
  have ne := mul_ne_zero B.order_ne_zero C.order_ne_zero
  have a := induced_red ne (dvd_mul_right ..) π
  have b := induced_red ne (dvd_mul_left ..) π'
  refine (app_ev b x).symm.trans (M.app_eq_zero (x.2.2.choose_spec _ _) ((app_ev a x).trans h) ?_)
  filter_upwards [a, b, k] with i a b k using (A.red_surjective _ i).forall.2 fun x => by rw [a, b]; exact k x

theorem ev_red_eq_zero {N : I.Z} (h : N ≠ 0) {x} : M.ev (A.red N) x = 0 ↔ ∃ y, x = N • y := by
  have zero {A : Carrier I} (y : M.free.E A) : M.ev (A.red N) (N • y) = 0 := limit_red y h
  refine ⟨fun e => ?_, fun ⟨y, e⟩ => e ▸ zero y⟩
  obtain ⟨t, m⟩ := exists_mem_box x
  suffices x ∈ N • M.free.box 0 t from (Model.Noise.mem_smul.1 this).imp fun _ h => h.2.symm
  refine Sub.mem_of_proj _ x fun j B π => ray_le_finBox j ?_
  obtain ⟨y, a, z, b, k⟩ := Model.divide h (M.free.mem_box.1 m j)
  have : M.ev ((int I).red N) (M.free.hom (.proj A j) x) = 0 := (ev_app _ (.proj A j) x).trans <| ev_eq_zero e <| by
    filter_upwards [A.red_eq_zero h, (int I).red_eq_zero h] with i a b x e
    obtain ⟨x, rfl⟩ := (a x).1 e
    exact (b _).2 ⟨_, map_zsmul _ _ _⟩
  rw [k, map_add, zero, zero_add] at this
  obtain rfl : z = 0 := limit_eq_zero b ((int I).separates_red h le_rfl) this
  change M.ev (fun i => zmultiplesHom _ (π i (A.unit i (j i)))) (M.free.hom (.proj A j) x) ∈ _
  rw [k, add_zero]
  refine (M.ray_congr _ (.of_forall fun i => ?_)).le (Sub.mem_β.1 (Model.β_mono (sub_le_self _ N.size_nonneg) a) B
    fun i => (zmultiplesHom _ (π i (A.unit i (j i)))).comp ((N • Hom.id (int I)).out i))
  simp

end BoxModel

namespace Model.Noise
open BoxModel
variable {M : BoxModel I κ}

def under (Y : M.free.Noise A) (π : A.To B) : M.Noise B := Sub.im Y π

def lift (Y : M.free.Noise A) (π : A.To B) (Z : M.Noise B) : M.free.Noise A := Sub.lift Y π Z

def Faithful (Y : M.free.Noise A) (π : A.To B) : Prop := ∀ x ∈ Y, M.ev π x = 0 → x = 0

variable {Y Y' V : M.free.Noise A} {π : A.To B} {π' : A.To C} {Z : M.Noise B} {t : I.K}

theorem mem_under {z} : z ∈ Y.under π ↔ ∃ x ∈ Y, M.ev π x = z := Sub.mem_im Y
@[simp] theorem mem_lift {x} : x ∈ Y.lift π Z ↔ x ∈ Y ∧ M.ev π x ∈ Z := .rfl
theorem under_sup : (Y ⊔ Y').under π = Y.under π ⊔ Y'.under π := rfl
theorem under_map (f : A.Hom A') (π : A'.To B) : (Y.map f).under π = Y.under fun i => (π i).comp (f.out i) := rfl
theorem map_under {g : B.Hom C} (h : ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i a) : (Y.under π).map g = Y.under π' := Sub.map_im Y h
theorem under_β (π : (int I).To B) (w) : (M.free.β w).under π = M.ray (fun i => π i 1) w := finBox_int π
theorem under_box {w : A.Widths} : (M.free.box w t).under π = M.finBox w t π := rfl

theorem under_box_le_iff {w : A.Widths} :
    (M.free.box w t).under π ≤ Z ↔ ∀ j, M.ray (fun i => π i (A.unit i (j i))) (w.val j + t) ≤ Z := finBox_le_iff

theorem under_iSup_le_iff {n} {Y : I.N → M.free.Noise A} (h : Internal Y) : (iSup n Y).under π ≤ Z ↔ ∀ j < n, (Y j).under π ≤ Z :=
  Sub.im_iSup_le h

theorem faithful (le : Y ≤ M.free.box 0 t) (h : A.Separates π t) : Y.Faithful π := fun _ m => limit_eq_zero (le m) h

end Model.Noise

namespace Internal
open BoxModel
variable {M : BoxModel I κ} {Y : T → M.free.Noise A}

theorem under' {π : T → A.To B} (h : Internal Y) (k : Indexed π) : Internal fun x => (Y x).under (π x) := Sub.internal_im h k
@[fun_prop] theorem under (π : A.To B) (h : Internal Y) : Internal fun x => (Y x).under π := h.under' (indexed_const π)

@[fun_prop] theorem noise_internal_lift₂ {Z : T → M.Noise B} (π : A.To B) (h : Internal Y) (k : Internal Z) : Internal fun x => (Y x).lift π (Z x) :=
  Sub.internal_lift π h k

theorem le_box {J} {Y : I.Seq J → M.free.Noise A} (h : Internal Y) : ∃ t, ∀ j, Y j ≤ M.free.box 0 t :=
  h.isPlot.1.imp fun _ h j => (Sub.subset_iff _ _).2 fun _ => h j

end Internal

set_option allowUnsafeReducibility true in
attribute [irreducible] BoxModel.free BoxModel.ev Model.Noise.under Model.Noise.lift

namespace Model.Noise
open BoxModel
variable {M : BoxModel I κ} {Y Y' V : M.free.Noise A} {π : A.To B} {π' : A.To C} {Z : M.Noise B} {t : I.K}

theorem ev_mem_under {x} (h : x ∈ Y) (π : A.To B) : M.ev π x ∈ Y.under π := mem_under.2 ⟨x, h, rfl⟩
theorem under_le_iff : Y.under π ≤ Z ↔ ∀ x ∈ Y, M.ev π x ∈ Z := by simp [FinModel.Noise.le_iff, mem_under]
@[gcongr] theorem under_mono (h : Y ≤ Y') : Y.under π ≤ Y'.under π := under_le_iff.2 fun _ m => ev_mem_under (h m) π
theorem under_lift : (Y.lift π Z).under π = Y.under π ⊓ Z := by ext; simp only [FinModel.Noise.mem_inf, mem_under, mem_lift]; grind
@[simp] theorem under_bot : (⊥ : M.free.Noise A).under π = ⊥ := le_bot_iff.1 (under_le_iff.2 (by simp))
theorem lift_le : Y.lift π Z ≤ Y := fun _ m => (mem_lift.1 m).1

theorem exists_faithful (Y : M.free.Noise A) : ∃ N : I.Z, N ≠ 0 ∧ ∀ N' ≠ 0, N ∣ N' → Y.Faithful (A.red N') :=
  let ⟨t, h⟩ := M.free.le_box Y; let ⟨N, ne, le⟩ := Index.Z.exists_long t
  ⟨N, ne, fun _ ne d => faithful h (A.separates_red ne (le.trans (Index.Z.size_le_of_dvd d ne)))⟩

theorem Faithful.mono (h : V.Faithful π) (le : Y ≤ V) : Y.Faithful π := fun x m => h x (le m)

theorem Faithful.mem_iff (h : V.Faithful π) (le : Y ≤ V) {x} (m : x ∈ V) : x ∈ Y ↔ M.ev π x ∈ Y.under π :=
  ⟨(ev_mem_under · π), fun k => let ⟨y, k, e⟩ := mem_under.1 k; sub_eq_zero.1 (h _ (sub_mem (le k) m) (by simp [e])) ▸ k⟩

theorem Faithful.le_iff (h : V.Faithful π) (le : Y ≤ V) (le' : Y' ≤ V) : Y ≤ Y' ↔ Y.under π ≤ Y'.under π :=
  ⟨under_mono, fun k _ m => (h.mem_iff le' (le m)).2 (k (ev_mem_under m π))⟩

theorem Faithful.under_inf (h : (Y ⊔ Y').Faithful π) : (Y ⊓ Y').under π = Y.under π ⊓ Y'.under π := by
  rw [← under_lift]; congr 1; ext x
  simpa using fun m => h.mem_iff le_sup_right (mem_sup_left m)

theorem Faithful.under_pull {f : A.Hom A'} {V : M.free.Noise A'} {π' : A'.To C} {g : B.Hom C} (h : (Y.map f ⊔ V).Faithful π')
    (e : ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i (f.out i a)) : (Y.pull f V).under π = (Y.under π).pull g (V.under π') := by
  have {x} (m : x ∈ Y) : f x ∈ V ↔ g.app (M.ev π x) ∈ V.under π' := by
    rw [h.mem_iff le_sup_right (mem_sup_left (app_mem_map f m)), ev_app, app_ev (π' := fun i => (π' i).comp (f.out i)) e]
  ext z
  simp only [FinModel.Noise.mem_pull, mem_under (π := π), mem_pull]
  grind

theorem Faithful.dim_map {g : B.Hom C} (h : Y.Faithful π') (e : ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i a) (k) :
    M.dim k (Y.under π') = M.dim k (Y.under π) := by
  rw [← map_under e]
  refine FinModel.Noise.inj_iff_dim.1 (fun z m k => ?_) k
  obtain ⟨x, m, rfl⟩ := mem_under.1 m
  rw [h x ‹_› ((app_ev e x).symm.trans k), _root_.map_zero]

theorem exists_dim (Y : M.free.Noise A) (k) : ∃ d, ∀ {B} {π : A.To B}, Y.Faithful π → d = M.dim k (Y.under π) :=
  let ⟨N, ne, h⟩ := Y.exists_faithful
  ⟨_, fun {_ π} f => ((h N ne dvd_rfl).dim_map (both_fst _ π) k).trans (f.dim_map (both_snd (A.red N) π) k).symm⟩

end Model.Noise

theorem Internal.of_under {M : BoxModel I κ} {Y : T → M.free.Noise A} {V : M.free.Noise A} {π : A.To B} (f : V.Faithful π)
    (le : ∀ x, Y x ≤ V) (h : Internal fun x => (Y x).under π) : Internal Y :=
  ((internal_const V).noise_internal_lift₂ π h).congr fun j => Model.Noise.ext fun _ => Model.Noise.mem_lift.trans
    ⟨fun m => (f.mem_iff (le j) m.1).2 m.2, fun m => ⟨le j m, Model.Noise.ev_mem_under m π⟩⟩

theorem Carrier.Hom.exists_square (f : A.Hom A') (t : I.K) : ∃ (B B' : FinAb I) (π : A.To B) (π' : A'.To B') (g : B.Hom B'),
    A.Separates π t ∧ A'.Separates π' t ∧ ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i (f.out i a) :=
  let ⟨_, π, h⟩ := A.exists_separates t; let ⟨_, π', h'⟩ := A'.exists_separates t
  ⟨_, _, BoxModel.both π fun i => (π' i).comp (f.out i), π', .snd _ _, h.mono le_rfl (.of_forall fun _ _ => congrArg Prod.fst), h',
    .of_forall fun _ _ => rfl⟩

open Model.Noise in
theorem BoxModel.internal_dim {M : BoxModel I κ} {Y : T → M.free.Noise A} {k : T → κ} (hk : Internal k) (h : Internal Y) :
    Internal fun x => ((Y x).exists_dim (k x)).choose := .of_seq fun _ p =>
  let ⟨t, le⟩ := (h.comp p).le_box; let ⟨_, π, s⟩ := A.exists_separates t
  ((hk.comp p).fin_dim ((h.comp p).under π)).congr fun j => ((exists_dim ..).choose_spec (Model.Noise.faithful (le j) s)).symm

open Model.Noise in
def BoxModel.rank (M : BoxModel I κ) (k : κ) : M.free.Rank where
  dim Y := (Y.exists_dim k).choose
  mono {_ Y Z} le := by
    obtain ⟨N, ne, h⟩ := Z.exists_faithful
    rw [(Z.exists_dim k).choose_spec (h N ne dvd_rfl), (Y.exists_dim k).choose_spec ((h N ne dvd_rfl).mono le)]
    exact FinModel.Noise.dim_mono k (under_mono le)
  dim_map Y f := by
    obtain ⟨⟨s, a⟩, t, b⟩ := And.intro (M.free.le_box Y) (M.free.le_box (Y.map f))
    obtain ⟨_, _, π, π', g, h, h', e⟩ := f.exists_square (max s t)
    replace a := Model.Noise.faithful (le_trans a (Model.box_mono (le_max_left s t))) h
    replace b := Model.Noise.faithful (le_trans b (Model.box_mono (le_max_right s t))) h'
    rw [(exists_dim _ k).choose_spec a, (exists_dim _ k).choose_spec b, (exists_dim _ k).choose_spec (a.mono pull_le),
      (b.mono (sup_bot_eq _).le).under_pull e, under_bot, under_map, ← map_under (π' := fun i => (π' i).comp (f.out i)) e]
    exact M.dim_map ..
  dim_β {w} h := by
    obtain ⟨N, ne, le⟩ := Index.Z.exists_long w
    rw [(exists_dim _ k).choose_spec (Model.Noise.faithful (B := .residues N) (π := fun _ => Int.castAddHom _) Model.box_zero.ge
      ⟨N, ne, le, (N.nat_eq ne).mono fun i e a k => Int.natAbs_dvd.1 (e ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd a _).1 k)⟩),
      under_β, M.dim_ray k h (N.is_log_nat.congr (by simp)), min_eq_left le]
  internal := internal_dim (internal_const k) internal_id

theorem Model.Noise.Faithful.dim_eq {M : BoxModel I κ} {Y : M.free.Noise A} {π : A.To B} (h : Y.Faithful π) (k) :
    (M.rank k).dim Y = M.dim k (Y.under π) := (Y.exists_dim k).choose_spec h

theorem Internal.rank_dim {M : BoxModel I κ} {Y : T → M.free.Noise A} {k : T → κ} (hk : Internal k) (h : Internal Y) :
    Internal fun x => (M.rank (k x)).dim (Y x) := BoxModel.internal_dim hk h

attribute [irreducible] BoxModel.rank

theorem Model.Noise.le_of_rank {M : BoxModel I κ} {Y Y' : M.free.Noise A} (h : ∀ k, (M.rank k).gap Y Y' = 0) : Y ≤ Y' := by
  obtain ⟨N, ne, f⟩ := (Y ⊔ Y').exists_faithful
  replace f := f N ne dvd_rfl
  refine (f.le_iff le_sup_left le_sup_right).2 (FinModel.Noise.le_of_dim fun k => ?_)
  rw [← under_sup, ← f.dim_eq, ← (f.mono le_sup_right).dim_eq]
  exact (sub_eq_zero.1 (h k)).le

structure BoxModel.Hom (M : BoxModel I κ) (N : BoxModel I κ') where
  toFun {A : FinAb I} : M.Noise A → N.Noise A
  map_le {A B : FinAb I} {f : A.Hom B} {Y : M.Noise A} {Z} : Y.map f ≤ Z → (toFun Y).map f ≤ toFun Z
  dim_eq (k') : ∃ k, ∀ {A : FinAb I} (Y : M.Noise A), N.dim k' (toFun Y) = M.dim k Y
  ray {A : FinAb I} (α : ∀ i, A i) (w) : toFun (M.ray α w) = N.ray α w
  internal {A : FinAb I} : Internal (toFun (A := A))

namespace BoxModel.Hom
open Model.Noise
variable {M : BoxModel I κ} {N : BoxModel I κ'} (h : M.Hom N) {Y : M.free.Noise A} {X : N.free.Noise A} {π : A.To B} {π' : A.To C}

theorem under_eq {g : B.Hom C} (e : ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i a) (f : Y.Faithful π') (f' : X.Faithful π')
    (k : X.under π = h.toFun (Y.under π)) : X.under π' = h.toFun (Y.under π') :=
  N.faithful (by rw [← map_under e, k]; exact h.map_le (map_under e).le) fun c =>
    let ⟨c', d⟩ := h.dim_eq c; by rw [f'.dim_map e, k, d, d, f.dim_map e]

theorem le_under_box {t} (le : Y ≤ M.free.box 0 t) (n : I.Z) : h.toFun (Y.under (A.red n)) ≤ (N.free.box 0 t).under (A.red n) := by
  have := under_mono (π := A.red n) le
  rw [under_box, le_finBox_iff] at this ⊢
  exact fun j => (h.map_le (this j)).trans_eq (h.ray ..)

def Carries (Y : M.free.Noise A) (X : N.free.Noise A) : Prop :=
  ∃ n : I.Z, n ≠ 0 ∧ ∀ m ≠ 0, n ∣ m → X.under (A.red m) = h.toFun (Y.under (A.red m))

theorem exists_carries {t} (le : Y ≤ M.free.box 0 t) : ∃ X ≤ N.free.box 0 t, h.Carries Y X := by
  obtain ⟨n, ne, l⟩ := Index.Z.exists_long t
  let X (m) := (N.free.box 0 t).lift (A.red m) (h.toFun (Y.under (A.red m)))
  have e (m) : (X m).under (A.red m) = _ := under_lift.trans (inf_eq_right.2 (h.le_under_box le m))
  have s := A.separates_red ne l
  have f := Model.Noise.faithful (M := N) le_rfl s
  refine ⟨X n, lift_le, _, (A.mod n).order_ne_zero, fun m ne d => ?_⟩
  have := (h.under_eq (induced_red ne d _) (Model.Noise.faithful le s) (f.mono lift_le) (e m)).trans (e n).symm
  rw [← e, le_antisymm ((f.le_iff lift_le lift_le).2 this.le) ((f.le_iff lift_le lift_le).2 this.ge) (a := X m)]

def free (h : M.Hom N) (Y : M.free.Noise A) : N.free.Noise A := Classical.epsilon (h.Carries Y)

theorem carries_free (Y : M.free.Noise A) : h.Carries Y (h.free Y) :=
  let ⟨_, le⟩ := M.free.le_box Y; Classical.epsilon_spec ((h.exists_carries le).imp fun _ => And.right)

theorem exists_above (Y : M.free.Noise A) (π : A.To B) : ∃ (C : FinAb I) (ρ : A.To C) (g : C.Hom B),
    (∀ᶠ i in I.𝒰, ∀ a, g i (ρ i a) = π i a) ∧ (h.free Y).under ρ = h.toFun (Y.under ρ) :=
  let ⟨_, ne, e⟩ := h.carries_free Y; have ne := mul_ne_zero ne B.order_ne_zero
  ⟨_, _, _, induced_red ne (dvd_mul_left ..) π, e _ ne (dvd_mul_right ..)⟩

theorem free_le_box {t} (le : Y ≤ M.free.box 0 t) : h.free Y ≤ N.free.box 0 t := by
  obtain ⟨⟨X, le, a, ha, e⟩, b, hb, e'⟩ := And.intro (h.exists_carries le) (h.carries_free Y)
  obtain ⟨c, hc, f⟩ := (h.free Y ⊔ X).exists_faithful
  have ne := mul_ne_zero (mul_ne_zero ha hb) hc
  refine le_trans (((f _ ne (dvd_mul_left ..)).le_iff le_sup_left le_sup_right).2 ?_) le
  rw [e _ ne ((dvd_mul_right ..).mul_right _), e' _ ne ((dvd_mul_left ..).mul_right _)]

theorem under_free {t} (le : Y ≤ M.free.box 0 t) (k : A.Separates π t) : (h.free Y).under π = h.toFun (Y.under π) :=
  let ⟨_, _, _, e, u⟩ := h.exists_above Y π
  h.under_eq e (Model.Noise.faithful le k) (Model.Noise.faithful (h.free_le_box le) k) u

theorem under_free_le : (h.free Y).under π ≤ h.toFun (Y.under π) := by
  obtain ⟨_, _, _, e, u⟩ := h.exists_above Y π
  rw [← map_under e, u]
  exact h.map_le (map_under e).le

theorem free_map_le {f : A.Hom A'} {Z} (le : Y.map f ≤ Z) : (h.free Y).map f ≤ h.free Z := by
  obtain ⟨⟨a, ha, e⟩, b, hb, k⟩ := And.intro (h.carries_free Z) ((h.free Y).map f ⊔ h.free Z).exists_faithful
  have ne := mul_ne_zero ha hb
  rw [(k _ ne (dvd_mul_left ..)).le_iff le_sup_left le_sup_right, e _ ne (dvd_mul_right ..), under_map]
  exact h.under_free_le.trans (by simpa using h.map_le (f := .id _) (by simpa [under_map] using under_mono le))

theorem free_β (w) : h.free (M.free.β w) = N.free.β w := by
  obtain ⟨_, π, s⟩ := (int I).exists_separates w
  have le := h.free_le_box (t := w) Model.box_zero.ge
  refine (le.trans_eq Model.box_zero).antisymm (((Model.Noise.faithful le_rfl s).le_iff Model.box_zero.ge le).2 ?_)
  rw [h.under_free Model.box_zero.ge s, under_β, under_β, h.ray]

theorem dim_free {k k'} (e : ∀ {A : FinAb I} (Y : M.Noise A), N.dim k' (h.toFun Y) = M.dim k Y) :
    (N.rank k').dim (h.free Y) = (M.rank k).dim Y := by
  obtain ⟨t, le⟩ := M.free.le_box Y
  obtain ⟨_, π, s⟩ := A.exists_separates t
  rw [(Model.Noise.faithful le s).dim_eq, (Model.Noise.faithful (h.free_le_box le) s).dim_eq, h.under_free le s, e]

theorem internal_free : Internal (h.free (A := A)) := .of_seq fun Y p => by
  obtain ⟨t, le⟩ := p.le_box
  obtain ⟨_, π, s⟩ := A.exists_separates t
  exact .of_under (Model.Noise.faithful le_rfl s) (fun j => h.free_le_box (le j))
    ((h.internal.comp (p.under π)).congr fun j => (h.under_free (le j) s).symm)

attribute [irreducible] free

end BoxModel.Hom
end FiniteCoverTheory.DivisibilityMarkings
