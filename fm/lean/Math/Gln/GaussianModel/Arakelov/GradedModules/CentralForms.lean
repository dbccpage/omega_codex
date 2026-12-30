import Gln.GaussianModel.Arakelov.GradedModules.Basic
import Gln.GaussianModel.Arakelov.GradedModules.KoszulSubspaces

noncomputable section
namespace Arakelov.Graded
open Finset RamanujanBound Function Layers
open GaussianVarieties.Jets (kos kos_apply kos_kos strand)
open QuaternionForms (Gauge)
open scoped ENNReal
variable {G A Λ σ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A}

variable (𝒜) in
@[ext] structure Central where
  deg : G
  val : A
  mem : val ∈ 𝒜.deg deg
  comm (f : A) : Commute val f

variable {r : ℕ} {a b c e : G} {f g : A} {W W' : Set G}

namespace Central

instance : CommMonoid 𝒜.Central where
  mul s t := ⟨_, _, 𝒜.mul_mem' s.mem t.mem, fun f => (s.comm f).mul_left (t.comm f)⟩
  one := ⟨_, _, 𝒜.one_mem, .one_left⟩
  npow n s := ⟨_, _, pow_mem s.mem n, fun f => (s.comm f).pow_left n⟩
  mul_assoc _ _ _ := Central.ext (add_assoc ..) (mul_assoc ..)
  one_mul _ := Central.ext (zero_add _) (one_mul _)
  mul_one _ := Central.ext (add_zero _) (mul_one _)
  mul_comm s _ := Central.ext (add_comm ..) (s.comm _)
  npow_zero _ := Central.ext (zero_nsmul _) (pow_zero _)
  npow_succ _ _ := Central.ext (succ_nsmul ..) (pow_succ ..)

variable (s t : 𝒜.Central) (n : ℕ)

@[simp] theorem one_deg : (1 : 𝒜.Central).deg = 0 := rfl
@[simp] theorem one_val : (1 : 𝒜.Central).val = 1 := rfl
@[simp] theorem mul_deg : (s * t).deg = s.deg + t.deg := rfl
@[simp] theorem mul_val : (s * t).val = s.val * t.val := rfl
@[simp] theorem pow_deg : (s ^ n).deg = n • s.deg := rfl
@[simp] theorem pow_val : (s ^ n).val = s.val ^ n := rfl

theorem maps (h : a + s.deg = b := by degrees) : s.val ∈ 𝒜.deg (b - a) := h ▸ cast s.mem

end Central

@[simps] def Axes.axis (x : 𝒜.Axes r) (j : Fin (r + 1)) : 𝒜.Central := ⟨_, _, x.mem j, x.central j⟩

theorem Axes.maps (x : 𝒜.Axes r) (j) (h : a + x.unit = b := by degrees) : x.form j ∈ 𝒜.deg (b - a) := (x.axis j).maps h

namespace Mod
variable {S U : 𝒜.Mod Λ} (T : 𝒜.Mod Λ)

open Classical in
def emb (a : G) : T a →ₗ[Λ] ∀ a, T a := .single Λ T.obj a

theorem emb_injective : Injective (T.emb a) := by classical exact Pi.single_injective _

abbrev part (a : G) := (T.emb a).range

def op (e : G) (f : A) : Module.End Λ (∀ a, T a) := .pi fun b => T.act _ b f ∘ₗ .proj (b - e)

theorem op_apply (h : a + e = b) (v) : T.op e f v b = T.act a b f (v a) := by obtain rfl := eq_sub_of_add_eq h; rfl

theorem op_emb (h : a + e = b) (m) : T.op e f (T.emb a m) = T.emb b (T.act a b f m) := funext fun c => by
  obtain rfl | n := eq_or_ne c b
  · simp [T.op_apply h, emb]
  · simp [op, emb, n, sub_eq_iff_eq_add, h]

def ops : 𝒜.Central →* Module.End Λ (∀ a, T a) where
  toFun s := T.op s.deg s.val
  map_one' := LinearMap.ext fun v => funext fun a => by simp [T.op_apply (add_zero a)]
  map_mul' s t := LinearMap.ext fun v => funext fun a => (T.op_apply (a := a - s.deg - t.deg) (by degrees) v).trans <| by
    rw [Central.mul_val, s.comm, ← T.act_act (b := a - s.deg) t.maps s.maps]; rfl

theorem ops_emb (s : 𝒜.Central) (h : a + s.deg = b) (m) : T.ops s (T.emb a m) = T.emb b (T.act a b s.val m) := T.op_emb h m

theorem acts : Acts Central.deg T.part T.ops := ⟨fun _ _ => rfl, fun s _ _ ⟨m, e⟩ => ⟨_, e ▸ (T.ops_emb s rfl m).symm⟩⟩

variable [LinearOrder σ] (μ : Gauge Λ) (y : σ → 𝒜.Central) {s : σ → A} {d : Finset σ → G} {x : 𝒜.Axes r}

abbrev along (a : G) := T.homology μ (y · |>.val) (a + ∑ j ∈ ·, (y j).deg)

variable (x) in
abbrev koszulDefect (a : G) := T.homology μ x.form (x.from a)

theorem along_axis : T.along μ x.axis a = T.koszulDefect μ x a := congrArg (T.homology μ x.form) (funext fun _ => by simp)

theorem koszulExact_iff : T.KoszulExact s d ↔ T.homology (.strict Λ) s d = 0 := Gauge.strict_eq_zero.symm

def embedPi (d : Finset σ → G) : (∀ V, T (d V)) →ₗ[Λ] Finset σ → ∀ a, T a := .pi fun V => T.emb _ ∘ₗ .proj V

theorem centralForms_embs_injective : Injective (T.embedPi d) := fun _ _ h => funext fun V => T.emb_injective (congrFun h V)

theorem embs_koszul_eq_kos_embs (h : ∀ V, d V = a + ∑ j ∈ V, (y j).deg) (m) : T.embedPi d (T.koszul (y · |>.val) d m) = kos (T.ops <| y ·) (T.embedPi d m) := funext fun V => by
  simp only [embedPi, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, koszul_apply, kos_apply, map_sum, map_zsmul]
  exact sum_congr rfl fun j m => by rw [T.ops_emb _ (b := d V) (by rw [h, h, add_assoc, sum_erase_add _ _ m])]

theorem koszul_koszul (h : ∀ V, d V = a + ∑ j ∈ V, (y j).deg) (m) : T.koszul (y · |>.val) d (T.koszul (y · |>.val) d m) = 0 :=
  T.centralForms_embs_injective <| by rw [T.embs_koszul_eq_kos_embs y h, T.embs_koszul_eq_kos_embs y h, kos_kos fun _ _ => commute .., map_zero]

theorem koszul_sq (m) : T.koszul x.form (x.from a) (T.koszul x.form (x.from a) m) = 0 := T.koszul_koszul x.axis (a := a) (by simp) m

theorem kosLength_eq : kosLength μ T.part (T.ops <| y ·) (y · |>.deg) a = T.along μ y a := by
  have : strand T.part (y · |>.deg) a = .map (T.embedPi (a + ∑ j ∈ ·, (y j).deg)) ⊤ := by
    ext; simp [embedPi, funext_iff (α := Finset σ), Classical.skolem]
  rw [kosLength, this, μ.homology_map (T.embs_koszul_eq_kos_embs y fun _ => rfl) T.centralForms_embs_injective, Gauge.homology_top]; rfl

theorem koszul_kills {d' : Finset σ → G} (h : ∀ V, d V = a + ∑ j ∈ V, (y j).deg) (h' : ∀ V, d' V = d V + e) {m} (z : T.koszul (y · |>.val) d m = 0) (j)
    (k : g ∈ 𝒜.deg (e - (y j).deg)) : (fun V => T.act _ (d' V) ((y j).val * g) (m V)) ∈ (T.koszul (y · |>.val) d').range := by
  refine ⟨fun V => if j ∈ V then 0 else Koszul.sign j V • T.act _ _ g (m (insert j V)), funext fun V => ?_⟩
  rw [koszul_apply]
  by_cases n : j ∈ V
  · rw [sum_eq_single_of_mem j n fun i _ e => by simp [n, e.symm], ite_eq_right (by simp), insert_erase n, map_zsmul, smul_smul, Koszul.sign_erase _ n,
      T.act_act (cast k (by simp [h, h', n]; abel)) ((y j).maps (by simp [h, h', n]; abel))]
    simp [Koszul.sign_mul_self, ((y j).comm g).eq]
  have p {V} (n : j ∉ V) : g ∈ 𝒜.deg (d' V - d (insert j V)) := cast k (by simp [h, h', n]; abel)
  have q {i V} (n : i ∈ V) : (y i).val ∈ 𝒜.deg (d V - d (V.erase i)) := (y i).maps (by simp [h, n, add_assoc])
  replace z := congrArg (Koszul.sign j V • T.act _ (d' V) g ·) (congrFun z (insert j V))
  simp only [koszul_apply, map_sum, map_zsmul, Pi.zero_apply, map_zero, smul_zero] at z
  rw [sum_congr rfl fun i m => by rw [T.act_act (q m) (p n)], sum_insert n, erase_insert n, smul_add, smul_smul, Koszul.sign_insert _ n,
    ite_eq_right (lt_irrefl _), Koszul.sign_mul_self, one_smul, add_eq_zero_iff_eq_neg, smul_sum, ← sum_neg_distrib] at z
  refine z ▸ sum_congr rfl fun i m => ?_
  have n' : j ∉ V.erase i := by simp [n]
  have o : i ≠ j := ne_of_mem_of_not_mem m n
  rw [ite_eq_right n', map_zsmul, T.act_act (p n') (cast (q m) (by simp [h'])), erase_insert_of_ne o.symm, Koszul.sign_insert _ n, Koszul.sign_erase _ m,
    (y i).comm, smul_comm]
  obtain l | l := o.lt_or_gt <;> simp [l, l.not_gt]

theorem homology_pi {ι : Type} [Fintype ι] (T : ι → 𝒜.Mod Λ) : (pi T).homology μ s d ≤ ∑ i, (T i).homology μ s d := by
  let t : (∀ V, pi T (d V)) →ₗ[Λ] ∀ i V, T i (d V) := ⟨⟨swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have e (m i V) : (T i).koszul s d (t m i) V = (pi T).koszul s d m V i := by simp [koszul_apply, t, swap]
  refine (μ.pi ..).le.trans' (μ.le_of_map t (fun m z i _ => funext fun V => (e ..).trans (congrFun₂ z ..)) fun m _ h => ?_)
  choose b h using fun i => h i trivial
  exact ⟨swap b, funext₂ fun V i => (e ..).symm.trans (congrFun (h i) V)⟩

theorem koszulDefect_twist : (T.twist e).koszulDefect μ x a = T.koszulDefect μ x (e + a) := congrArg (T.homology μ x.form) (funext fun _ => (add_assoc ..).symm)

theorem homology_le_length [Fintype σ] : T.homology μ s d ≤ ∑ V, T.length μ (d V) :=
  (μ.mono (by simp) (by simp)).trans (μ.pi (M := (T <| d ·)) (fun _ => ⊤) fun _ => ⊥).le

variable {T}

theorem Hom.koszul (φ : S.Hom T) (m V) : φ (d V) (S.koszul s d m V) = T.koszul s d (fun V => φ _ (m V)) V := by simp [koszul_apply, φ.comm]

theorem homology_le {φ : S.Hom T} {ψ : T.Hom U} (dd : ∀ m, T.koszul s d (T.koszul s d m) = 0) (h : ∀ V, Short φ ψ (d V)) :
    S.homology μ s d ≤ T.homology μ s d + U.homology μ s d ∧ T.homology μ s d ≤ S.homology μ s d + U.homology μ s d ∧
      U.homology μ s d ≤ S.homology μ s d + T.homology μ s d :=
  μ.homology_le (g := .pi fun V => φ _ ∘ₗ .proj V) (f := .pi fun V => ψ _ ∘ₗ .proj V) dd (fun _ => funext (ψ.koszul _)) (fun _ => funext (φ.koszul _))
    (.piMap fun V => (h V).injective) (fun m => by simp [funext_iff, (h _).exact _, Classical.skolem]) (.piMap fun V => (h V).surjective)

theorem homology_congr (φ : S.Hom T) (h : ∀ V, Bijective (φ (d V))) : S.homology μ s d = T.homology μ s d := by
  let f : (∀ V, S (d V)) →ₗ[Λ] ∀ V, T (d V) := .pi fun V => φ _ ∘ₗ .proj V
  have b : Bijective f := .piMap h
  simpa [LinearMap.range_eq_top.2 b.2, homology] using (μ.homology_map (P := ⊤) (Q := ⊤) (f := f) (fun _ => funext (φ.koszul (s := s) _)) b.1).symm

theorem koszulInexactness_le_defect (h : a ∈ W) : T.koszulDefect μ x a ≤ T.defect μ x W := le_biSup (T.koszulDefect μ x) h

theorem defect_mono (h : W ⊆ W') : T.defect μ x W ≤ T.defect μ x W' := biSup_mono h

theorem regular_iff : T.Regular x W ↔ ∀ a ∈ W, T.koszulDefect (.strict Λ) x a = 0 := by simp only [Regular, koszulExact_iff]

namespace Regular

theorem koszulDefect_eq_zero_of_regular (h : T.Regular x W) (m : a ∈ W) : T.koszulDefect μ x a = 0 := μ.eq_zero (h a m)

theorem mono (h : T.Regular x W) (l : W' ⊆ W) : T.Regular x W' := fun a m => h a (l m)

theorem twist (h : T.Regular x W) (l : ∀ a ∈ W', e + a ∈ W) : (T.twist e).Regular x W' := regular_iff.2 fun a m => by rw [koszulDefect_twist, h.koszulDefect_eq_zero_of_regular _ (l a m)]

theorem pi {ι : Type} [Fintype ι] {T : ι → 𝒜.Mod Λ} (h : ∀ i, (T i).Regular x W) : (pi T).Regular x W :=
  regular_iff.2 fun _ m => le_bot_iff.1 ((homology_pi ..).trans (sum_eq_zero fun i _ => (h i).koszulDefect_eq_zero_of_regular _ m).le)

theorem congr (φ : S.Hom T) (h : ∀ a ∈ W, ∀ V, Bijective (φ (x.from a V))) : S.Regular x W ↔ T.Regular x W :=
  forall₂_congr fun a m => by rw [koszulExact_iff, koszulExact_iff, homology_congr _ φ (h a m)]

section
variable {φ : S.Hom T} {ψ : T.Hom U} (h : ∀ a ∈ W, ∀ V, Short φ ψ (x.from a V))
include h

theorem left (p : T.Regular x W) (q : U.Regular x W) : S.Regular x W :=
  regular_iff.2 fun a m => by simpa [p.koszulDefect_eq_zero_of_regular _ m, q.koszulDefect_eq_zero_of_regular _ m] using (homology_le (.strict Λ) T.koszul_sq (h a m)).1

theorem middle (p : S.Regular x W) (q : U.Regular x W) : T.Regular x W :=
  regular_iff.2 fun a m => by simpa [p.koszulDefect_eq_zero_of_regular _ m, q.koszulDefect_eq_zero_of_regular _ m] using (homology_le (.strict Λ) T.koszul_sq (h a m)).2.1

theorem right (p : S.Regular x W) (q : T.Regular x W) : U.Regular x W :=
  regular_iff.2 fun a m => by simpa [p.koszulDefect_eq_zero_of_regular _ m, q.koszulDefect_eq_zero_of_regular _ m] using (homology_le (.strict Λ) T.koszul_sq (h a m)).2.2
end

theorem prod (p : S.Regular x W) (q : T.Regular x W) : (S.prod T).Regular x W := middle (fun _ _ _ => short_prod S T _) p q

theorem quot {I : T.Sub} (p : I.mod.Regular x W) (q : T.Regular x W) : I.quot.Regular x W := right (fun _ _ _ => I.short _) p q

theorem layer {I J : T.Sub} (p : I.mod.Regular x W) (q : J.mod.Regular x W) (l : J ≤ I) : (I.layer J).Regular x W :=
  right (fun _ _ _ => Sub.short_layer l _) q p

end Regular
end Arakelov.Graded.Mod
