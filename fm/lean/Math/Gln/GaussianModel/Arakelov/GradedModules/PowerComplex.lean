import Gln.GaussianModel.Arakelov.GradedModules.KoszulEstimates

noncomputable section
namespace Arakelov.Graded
open Finset Function RamanujanBound Arakelov.Graded.Mod
open QuaternionForms (Gauge)
open scoped ENNReal
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r k m n : ℕ} {a b : G} {S T U : 𝒜.Mod Λ} {W : Set G}

theorem Mod.Regular.map {x : 𝒜.Axes r} {I : S.Sub} {J : T.Sub} (φ : S.Hom T) (l : I.map φ ≤ J) (onto : ∀ a ∈ W, ∀ V, J (x.from a V) ≤ I.map φ _)
    (p : I.mod.Regular x W) : (I ⊓ φ.ker).mod.Regular x W ↔ J.mod.Regular x W :=
  have h (a m V) : Short (Sub.inclusion (inf_le_left (b := φ.ker))) (J.lift (φ.comp I.incl) fun a m => l a ⟨_, m.2, rfl⟩) (x.from a V) :=
    ⟨Submodule.inclusion_injective inf_le_left, fun z => ⟨fun e => ⟨⟨z, z.2, congrArg Subtype.val e⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ Subtype.ext y.2.2⟩,
      fun z => have ⟨y, k, e⟩ := onto a m V z.2; ⟨⟨y, k⟩, Subtype.ext e⟩⟩
  ⟨(right h · p), left h p⟩

namespace Axes
variable (x : 𝒜.Axes r)

def above (n : ℤ) : Set G := {a | a - n • x.unit ∈ x.cone}

variable {x} in
theorem climb {p q : ℤ} (h : a ∈ x.above p) (i : ℤ) (e : b = a + i • x.unit := by degrees) (l : q ≤ p + i := by omega) : b ∈ x.above q := by
  convert x.cone.add_mem h (x.zsmul_mem_cone (sub_nonneg.2 l)) using 0; rw [e, above, Set.mem_ofPred_eq]; congr! 1; module

theorem card_le (V : Finset (Fin (r + 1))) : #V ≤ r + 1 := (card_le_univ V).trans (by simp)

abbrev jump (m : ℕ) (a : G) (V : Finset (Fin (r + 1))) : G := a + #V • m • x.unit

theorem maps_jump {V j} (h : j ∈ V) : x.form j ^ m ∈ 𝒜.deg (x.jump m a V - x.jump m a (V.erase j)) :=
  x.pow_mem j m (by simp only [jump, ← card_erase_add_one h]; module)

variable (T m)

abbrev chains : 𝒜.Mod Λ where
  obj a := ∀ V, T (x.jump m a V)
  act _ _ f := .pi fun V => T.act _ _ f ∘ₗ .proj V
  act_of_notMem h _ := funext fun _ => T.act_of_notMem (by simpa) _
  act_one _ _ := funext fun _ => T.act_one ..
  act_add h k _ := funext fun _ => T.act_add (cast h) (cast k) _
  act_act h k _ := funext fun _ => T.act_act (cast h) (cast k) _

def diff : (x.chains m T).Hom (x.chains m T) := .of (fun a => (T.koszul (x.form · ^ m) (x.jump m a)).copy
    (fun z V => ∑ j ∈ V, Koszul.sign j V • T.act _ _ (x.form j ^ m) (z (V.erase j))) (funext₂ fun _ _ => (T.koszul_apply ..).symm))
  fun a b f h z => funext fun V => by
    simp only [LinearMap.coe_copy, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
    exact sum_congr rfl fun j k => by
      rw [T.act_act (cast h) (x.maps_jump k), T.act_act (x.maps_jump k) (cast h), ((x.central j f).pow_left m).eq]

def term (k : ℕ) : (x.chains m T).Sub := ⟨fun _ => .pi {V | #V ≠ k} fun _ => ⊥, by simp +contextual⟩

def cycles (k : ℕ) : (x.chains m T).Sub := x.term m T k ⊓ (x.diff m T).ker

def Vanishes (k : ℕ) (a : G) : Prop := ∀ z ∈ x.cycles m T (k + 1) a, ∃ y ∈ x.term m T k a, x.diff m T a y = z

variable {T}

def chainMap (φ : S.Hom T) : (x.chains m S).Hom (x.chains m T) := ⟨fun _ => .pi fun V => φ _ ∘ₗ .proj V, fun _ _ _ _ => funext fun _ => φ.comm ..⟩

variable {x m}

theorem chainMap_apply (φ : S.Hom T) (z : x.chains m S a) (V) : x.chainMap m φ a z V = φ (x.jump m a V) (z V) := rfl

theorem diff_eq : x.diff m T a = T.koszul (x.form · ^ m) (x.jump m a) := LinearMap.ext fun _ => funext fun _ => (T.koszul_apply ..).symm

theorem diff_apply (z V) : x.diff m T a z V = ∑ j ∈ V, Koszul.sign j V • T.act _ _ (x.form j ^ m) (z (V.erase j)) := rfl

@[simp] theorem diff_diff (z) : x.diff m T a (x.diff m T a z) = 0 := diff_eq (T := T) ▸ T.koszul_koszul (x.axis · ^ m) (a := a) (by simp) z

theorem diff_chainMap (φ : S.Hom T) (z) : x.diff m T a (x.chainMap m φ a z) = x.chainMap m φ a (x.diff m S a z) :=
  funext fun _ => by rw [chainMap_apply, diff_eq, diff_eq, φ.koszul]; rfl

theorem mem_term {z} : z ∈ x.term m T k a ↔ ∀ V, #V ≠ k → z V = 0 := .rfl

theorem mem_cycles {z} : z ∈ x.cycles m T k a ↔ z ∈ x.term m T k a ∧ x.diff m T a z = 0 := .rfl

theorem diff_mem {z} (h : z ∈ x.term m T k a) : x.diff m T a z ∈ x.cycles m T (k + 1) a :=
  ⟨fun V n => (diff_apply ..).trans <| sum_eq_zero fun j i => by simp [mem_term.1 h (V.erase j) (by simp at n; grind)], diff_diff _⟩

theorem chainMap_mem (φ : S.Hom T) {z} (h : z ∈ x.term m S k a) : x.chainMap m φ a z ∈ x.term m T k a := fun V n => (congrArg _ (h V n)).trans (φ _).map_zero

theorem chainMap_cycles (φ : S.Hom T) {z} (h : z ∈ x.cycles m S k a) : x.chainMap m φ a z ∈ x.cycles m T k a :=
  mem_cycles.2 ⟨chainMap_mem φ h.1, by rw [diff_chainMap, (mem_cycles.1 h).2, map_zero]⟩

theorem eq_zero_of_mem {z} (h : z ∈ x.term m T k a) (l : r + 1 < k) : z = 0 := funext fun V => h V ((card_le V).trans_lt l).ne

theorem exists_lift (φ : S.Hom T) {z} (h : z ∈ x.term m T k a) (onto : ∀ V, #V = k → ∃ y, φ _ y = z V) : ∃ y ∈ x.term m S k a, x.chainMap m φ a y = z := by
  choose! y e using onto
  refine ⟨fun V => if #V = k then y V else 0, fun V n => ite_eq_right n, funext fun V => ?_⟩
  by_cases n : #V = k
  exacts [by rw [chainMap_apply, ite_eq_left n, e V n], by rw [chainMap_apply, ite_eq_right n, mem_term.1 h V n, map_zero]]

theorem eq_zero_of_map (φ : S.Hom T) {z} (h : z ∈ x.term m S k a) (i : Injective (φ (a + k • m • x.unit))) (e : x.chainMap m φ a z = 0) : z = 0 :=
  funext fun V => (em (#V = k)).elim (by rintro rfl; exact i ((congrFun e V).trans (map_zero _).symm)) (h V)

theorem exists_term {y} (h : x.diff m T a y ∈ x.term m T (k + 1) a) : ∃ z ∈ x.term m T k a, x.diff m T a z = x.diff m T a y := by
  have t : (fun V => if #V = k then y V else 0) ∈ x.term m T k a := fun V n => ite_eq_right n
  refine ⟨_, t, funext fun V => (em (#V = k + 1)).elim (fun e => ?_) fun n => ((diff_mem t).1 V n).trans (h V n).symm⟩
  rw [diff_apply, diff_apply]
  exact sum_congr rfl fun j i => by rw [ite_eq_left (by simp [i, e])]

theorem vanishes_top (l : r < k) : x.Vanishes m T k a := fun z h => ⟨0, zero_mem _, by rw [eq_zero_of_mem h.1 (by omega), map_zero]⟩

theorem homology_jump (μ : Gauge Λ) {ε} (p : 0 < m) (h : ∀ q ≤ (r + 1) * m, T.koszulDefect μ x (a + q • x.unit) ≤ ε) :
    μ (x.diff m T a).ker (x.diff m T a).range ≤ 2 ^ ((r + 1) * m) * ε := by
  rw [diff_eq]; exact (congrArg (T.homology μ _) (funext fun _ => by simp)).trans_le (x.along_pow μ p h)

theorem vanishes (h : T.Regular x W) (p : 0 < m) (l : ∀ q ≤ (r + 1) * m, a + q • x.unit ∈ W) : x.Vanishes m T k a := fun z c => by
  obtain ⟨y, rfl⟩ := Gauge.strict_eq_zero.1 (le_bot_iff.1 ((homology_jump (.strict Λ) p fun q i => (h.koszulDefect_eq_zero_of_regular _ (l q i)).le).trans (by simp))) c.2
  exact exists_term c.1

theorem Vanishes.middle {φ : S.Hom T} {ψ : T.Hom U} (h : ∀ i ≥ k, Short φ ψ (a + i • m • x.unit)) (p : x.Vanishes m U k a) {z}
    (c : z ∈ x.cycles m T (k + 1) a) : ∃ y ∈ x.cycles m S (k + 1) a, ∃ w ∈ x.term m T k a, x.chainMap m φ a y = z - x.diff m T a w := by
  obtain ⟨_, t, e⟩ := p _ (chainMap_cycles ψ c)
  obtain ⟨w, u, rfl⟩ := exists_lift ψ t fun V e => (h _ e.ge).surjective _
  have d := sub_mem c (diff_mem u)
  obtain ⟨y, s, f⟩ := exists_lift φ d.1 fun V l => ((h #V (by omega)).exact _).1
    (congrFun (show x.chainMap m ψ a (z - x.diff m T a w) = 0 by rw [map_sub, ← diff_chainMap, e, sub_self]) V)
  exact ⟨y, ⟨s, eq_zero_of_map φ (diff_mem s).1 (h _ (by omega)).injective (by rw [← diff_chainMap, f]; exact d.2)⟩, w, u, f⟩

theorem Vanishes.right {φ : S.Hom T} {ψ : T.Hom U} (h : ∀ i > k, Short φ ψ (a + i • m • x.unit)) (p : x.Vanishes m S (k + 1) a)
    (q : x.Vanishes m T k a) : x.Vanishes m U k a := fun z c => by
  obtain ⟨y, t, rfl⟩ := exists_lift ψ c.1 fun V e => (h #V (by omega)).surjective _
  obtain ⟨v, s, e⟩ := exists_lift φ (diff_mem t).1 fun V e => ((h #V (by omega)).exact _).1 (congrFun ((diff_chainMap ..).symm.trans c.2) V)
  obtain ⟨v, u, rfl⟩ := p v ⟨s, eq_zero_of_map φ (diff_mem s).1 (h _ (by omega)).injective (by rw [← diff_chainMap, e, diff_diff])⟩
  obtain ⟨w, o, f⟩ := q (y - x.chainMap m φ a v) (mem_cycles.2 ⟨sub_mem t (chainMap_mem φ u), by rw [map_sub, diff_chainMap, e, sub_self]⟩)
  refine ⟨_, chainMap_mem ψ o, ?_⟩
  rw [diff_chainMap, f, map_sub, sub_eq_self]
  exact funext fun V => (em (#V = k + 1)).elim (fun e => (h #V (by omega)).exact.apply_apply_eq_zero _) (chainMap_mem ψ (chainMap_mem φ u) V)

variable (x m T) in
def termMap (k) : (x.term m T k).mod.Hom (pi fun _ : {V : Finset (Fin (r + 1)) // #V = k} => T.twist (k • m • x.unit)) :=
  ⟨fun a => .pi fun V => T.act _ _ 1 ∘ₗ .proj V.1 ∘ₗ Submodule.subtype _, fun a b f z => funext fun V =>
    (T.act_one_act (by simp [V.2, add_comm]) _).trans (T.act_act_one (by simp [V.2, add_comm]) _).symm⟩

theorem bijective_termMap : Bijective (x.termMap m T k a) := by
  have b {V} (e : #V = k) := T.bijective_act_one (show x.jump m a V = k • m • x.unit + a by simp [e, add_comm])
  refine ⟨fun y z h => Subtype.ext (funext fun V => (em (#V = k)).elim (fun e => (b e).1 (congrFun h ⟨V, e⟩)) fun n => (y.2 V n).trans (z.2 V n).symm), fun z => ?_⟩
  choose! y h using fun V e => (b e).2 (z ⟨V, e⟩)
  exact ⟨⟨fun V => if #V = k then y V else 0, fun V n => ite_eq_right n⟩, funext fun V => (congrArg _ (ite_eq_left V.2)).trans (h _ V.2)⟩

theorem regular_term {W'} (h : T.Regular x W') (l : ∀ a ∈ W, k • m • x.unit + a ∈ W') : (x.term m T k).mod.Regular x W :=
  (Regular.congr _ fun _ _ _ => bijective_termMap).2 (.pi fun _ => h.twist l)

theorem length_term (μ : Gauge Λ) : μ (x.term m T k a) ⊥ = (r + 1).choose k * T.length μ (k • m • x.unit + a) := by
  rw [← μ.top_bot_subtype, μ.congr (.ofBijective _ bijective_termMap)]
  exact (length_pi μ _).trans (by simp)

theorem regular_zero (h : ∀ a, Subsingleton (T a)) : T.Regular x W := fun _ _ z _ => ⟨z, Subsingleton.elim ..⟩

theorem regular_cycles {W'} {k : ℕ} (h : T.Regular x W') (l : ∀ a ∈ W, ∀ i, k ≤ i → i ≤ r + 1 → i • m • x.unit + a ∈ W')
    (v : ∀ a ∈ W, ∀ V, ∀ i ≥ k, x.Vanishes m T i (x.from a V)) : (x.cycles m T k).mod.Regular x W := by
  by_cases t : r + 1 < k
  · exact regular_zero fun _ => subsingleton_of_forall_eq 0 fun z => Subtype.ext (eq_zero_of_mem z.2.1 t)
  exact (Regular.map (J := x.cycles m T (k + 1)) (x.diff m T) (fun _ => Submodule.map_le_iff_le_comap.2 fun _ => diff_mem)
    (fun a i V => v a i V k le_rfl) (regular_term h fun a i => l a i k le_rfl (by omega))).2
    (regular_cycles (k := k + 1) h (fun a i j p => l a i j (by omega)) fun a i V j p => v a i V j (by omega))
termination_by r + 2 - k

variable (x m T) in
def start : T.Hom (x.chains m T) := .of (fun _ => .single Λ _ ∅ ∘ₗ T.act _ _ 1) fun a b f _ z => funext fun V => by
  obtain rfl | n := eq_or_ne V ∅
  · simp only [LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_same, LinearMap.pi_apply, LinearMap.proj_apply]
    exact (T.act_one_act (by simp) _).trans (T.act_act_one (by simp) _).symm
  · simp [n]

theorem start_mem (z) : x.start m T a z ∈ x.term m T 0 a := fun _ n => Pi.single_eq_of_ne (by simpa using n) _

theorem start_empty (z) : x.start m T a z ∅ = T.act _ _ 1 z := Pi.single_eq_same (M := (T <| x.jump m a ·)) ∅ _

variable (x m T) in
abbrev raise : T.Hom (x.chains m T) := (x.diff m T).comp (x.start m T)

theorem raise_mem (z) : x.raise m T a z ∈ x.cycles m T 1 a := diff_mem (start_mem z)

theorem raise_single (z j) : x.raise m T a z {j} = T.act _ _ (x.form j ^ m) z := by
  refine (diff_apply (x.start m T a z) {j}).trans ?_
  rw [sum_singleton, erase_singleton, start_empty, T.act_act_one (by simp)]; simp [Koszul.sign]

theorem term_ext {y z} (p : y ∈ x.term m T 1 a) (q : z ∈ x.term m T 1 a) (h : ∀ j, y {j} = z {j}) : y = z := funext fun V =>
  (em (#V = 1)).elim (fun e => by obtain ⟨j, rfl⟩ := card_eq_one.1 e; exact h j) fun n => (p V n).trans (q V n).symm

theorem raise_map (φ : S.Hom T) (z) : x.raise m T a (φ a z) = x.chainMap m φ a (x.raise m S a z) :=
  term_ext (raise_mem _).1 (chainMap_mem φ (raise_mem _).1) fun j => by rw [chainMap_apply, raise_single, raise_single, φ.comm]

theorem Vanishes.raise (h : x.Vanishes m T 0 a) {z} (c : z ∈ x.cycles m T 1 a) : ∃ y, x.raise m T a y = z := by
  obtain ⟨y, t, rfl⟩ := h z c
  obtain ⟨v, e⟩ := (T.bijective_act_one (a := a) (by simp)).2 (y ∅)
  exact ⟨v, congrArg (x.diff m T a) (funext fun V => (em (#V = 0)).elim (fun n => by obtain rfl := card_eq_zero.1 n; rwa [start_empty])
    fun n => (start_mem v V n).trans (t V n).symm)⟩

theorem raise_le (μ : Gauge Λ) : μ (x.raise m T a).ker ⊥ ≤ μ (x.diff m T a).ker (x.diff m T a).range ∧
    μ (x.cycles m T 1 a) (x.raise m T a).range ≤ μ (x.diff m T a).ker (x.diff m T a).range := by
  have b := T.bijective_act_one (a := a) (b := x.jump m a ∅) (by simp)
  refine ⟨μ.le_of_map (x.start m T a) (fun _ => id) fun z _ ⟨y, e⟩ => b.1 ?_, μ.le_of_map .id (fun _ h => h.2) ?_⟩
  · rw [← start_empty, ← e, diff_apply]; simp
  · rintro _ c ⟨y, rfl⟩
    obtain ⟨y, t, f⟩ := exists_term c.1
    obtain ⟨v, e⟩ := b.2 (y ∅)
    exact ⟨v, (congrArg (x.diff m T a) (funext fun V => (em (#V = 0)).elim (fun n => by obtain rfl := card_eq_zero.1 n; rwa [start_empty])
      fun n => (start_mem v V n).trans (t V n).symm)).trans f⟩

theorem injective_raise (h : T.Regular x W) (p : 0 < m) (l : ∀ q ≤ (r + 1) * m, a + q • x.unit ∈ W) : Injective (x.raise m T a) := by
  simpa [-Hom.comp_app, LinearMap.ker_eq_bot] using (raise_le (.strict Λ)).1.trans (homology_jump _ p fun q i => (h.koszulDefect_eq_zero_of_regular _ (l q i)).le)

end Axes
end Arakelov.Graded
