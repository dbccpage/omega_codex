import Gln.GaussianModel.Arakelov.GradedModules.HereditaryRings

noncomputable section
namespace Arakelov.Graded
open QuaternionForms (Gauge)
open Finset Function RamanujanBound Arakelov.Graded.Mod Arakelov.Graded.Axes
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r k m n c : ℕ} {a b e : G} {S T : 𝒜.Mod Λ} {x : 𝒜.Axes r} {d p h : ℤ}

attribute [local instance 10] AddCommGroup.toIntModule

namespace Mod

section
variable (T) (H : Set G)

def cofreeAct (a b : G) (f : A) (h : f ∈ 𝒜.deg (b - a)) : (∀ e : H, 𝒜.deg (e - a) →+ T e) →ₗ[Λ] ∀ e : H, 𝒜.deg (e - b) →+ T e :=
  ⟨⟨fun z e => (z e).comp (.mk' (fun g => ⟨f * g, mul_mem h g.2⟩) (by simp [mul_add])), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def cofree : 𝒜.Mod Λ := of _ (T.cofreeAct H) (fun _ _ z => funext fun e => AddMonoidHom.ext fun _ => congrArg (z e) (Subtype.ext (one_mul _)))
  (fun _ _ _ _ _ _ z => funext fun e => AddMonoidHom.ext fun _ => Eq.trans (congrArg (z e) (Subtype.ext (add_mul ..))) ((z e).map_add ⟨_, _⟩ ⟨_, _⟩))
  fun _ _ _ _ _ _ _ _ z => funext fun e => AddMonoidHom.ext fun _ => congrArg (z e) (Subtype.ext (mul_assoc ..).symm)

theorem cofree_act {f} (h : f ∈ 𝒜.deg (b - a)) : (T.cofree H).act a b f = T.cofreeAct H a b f h := by simp only [cofree, h, ↓reduceDIte]; rfl

def toCofree : T.Hom (T.cofree H) :=
  .of (fun a => ⟨⟨fun z e => T.actHom a e z, fun _ _ => funext fun _ => AddMonoidHom.ext fun _ => (T.act ..).map_add ..⟩,
    fun _ _ => funext fun _ => AddMonoidHom.ext fun _ => (T.act ..).map_smul ..⟩) fun _ _ _ h z => by
    rw [cofree_act _ _ h]; exact funext fun _ => AddMonoidHom.ext fun g => T.act_act h g.2 z

variable {T}

def Hom.cofree (φ : S.Hom T) : (S.cofree H).Hom (T.cofree H) :=
  .of (fun a => ⟨⟨fun z e => (φ e).toAddMonoidHom.comp (z e), fun _ _ => funext fun _ => AddMonoidHom.ext fun _ => (φ _).map_add ..⟩,
    fun _ _ => funext fun _ => AddMonoidHom.ext fun _ => (φ _).map_smul ..⟩) fun _ _ _ h z => by rw [cofree_act _ _ h, cofree_act _ _ h]; rfl

theorem Hom.toCofree (φ : S.Hom T) (z) : φ.cofree H a (S.toCofree H a z) = T.toCofree H a (φ a z) := funext fun _ => AddMonoidHom.ext fun _ => φ.comm ..
end

variable {H : Set G}

theorem cofree_eq_zero {z : T.cofree H a} (h : ∀ b ∈ H, ∀ f ∈ 𝒜.deg (b - a), (T.cofree H).act a b f z = 0) : z = 0 :=
  funext fun e => AddMonoidHom.ext fun f => by
    have := h e e.2 f f.2
    rw [cofree_act _ _ f.2] at this
    exact (congrArg (z e) (Subtype.ext (mul_one _).symm)).trans (DFunLike.congr_fun (congrFun this e) ⟨1, cast 𝒜.one_mem⟩)

variable {P X : 𝒜.Mod ℤ}

theorem exists_extend (ι : P.Hom X) (ψ : P.Hom (T.cofree H).forget) (onto : ∀ a ∈ H, Surjective (ι a)) (ker : ∀ a ∈ H, ∀ z, ι a z = 0 → ψ a z = 0) :
    ∃ θ : X.Hom (T.cofree H).forget, θ.comp ι = ψ := by
  have (e : H) : ∃ u : X e →+ T.cofree H e, ∀ z, u (ι e z) = ψ e z :=
    ⟨_, AddMonoidHom.liftOfRightInverse_comp_apply (ι e).toAddMonoidHom _ (rightInverse_surjInv (onto e e.2)) ⟨(ψ e).toAddMonoidHom, ker e e.2⟩⟩
  choose u k using this
  let v (e : H) : X e →+ T e := .mk' (u e · e ⟨1, cast 𝒜.one_mem⟩) fun _ _ => by simp only [map_add]; rfl
  refine ⟨.of (fun a => linear (N := T.cofree H a) (fun z e => (v e).comp (X.actHom a e z)) fun _ _ => ?_) fun a b f h z => ?_,
    Hom.ext (funext fun a => LinearMap.ext fun z => funext fun e => AddMonoidHom.ext fun f => ?_)⟩
  · exact funext fun e => AddMonoidHom.ext fun _ => (congrArg (v e) ((X.act ..).map_add ..)).trans (map_add ..)
  · refine Eq.trans ?_ (LinearMap.congr_fun (cofree_act T H h) _).symm
    exact funext fun e => AddMonoidHom.ext fun g => congrArg (v e) (X.act_act h g.2 z)
  · have : u e (X.act a e f (ι a z)) = T.cofreeAct H a e f f.2 (ψ a z) := by rw [← ι.comm, k, ψ.comm, ← cofree_act]; rfl
    exact (DFunLike.congr_fun (congrFun this e) _).trans (congrArg (ψ a z e) (Subtype.ext (mul_one _)))

theorem eq_zero_of_raise (ψ : P.Hom (T.cofree (x.above h)).forget) (reg : P.Regular x (x.above p)) (pos : 0 < m) (l : p + (r + 1) * m ≤ h)
    (k : ∀ a z, x.raise m (T.cofree _) a (ψ a z) = 0) (z) : ψ a z = 0 := cofree_eq_zero fun b i f _ => by
  obtain ⟨y, e⟩ := (vanishes (a := b - ((r + 1) * m) • x.unit) reg pos fun q _ => climb i (q - (r + 1) * m) (by module)).exists_sum
    (b := b - m • x.unit) (by module) (sub_add_cancel ..) (P.act a b f z)
  refine (ψ.comm ..).symm.trans ?_
  rw [← e, map_sum]
  refine sum_eq_zero fun j _ => (ψ.comm ..).trans ?_
  have := congrArg ((T.cofree _).act _ b 1 <| · {j}) (k _ (y j))
  rw [raise_single, act_one_act (by simp only [jump, card_singleton]; module)] at this
  exact this.trans (LinearMap.map_zero _)

end Mod

namespace Axes

theorem raise_cycle {z} (h : z ∈ x.cycles m T 1 a) (j) : x.raise m T _ (z {j}) = (x.chains m T).act a _ (x.form j ^ m) z := by
  refine term_ext (raise_mem _).1 ((x.term m T 1).mem _ _ h.1) fun i => (raise_single ..).trans ?_
  obtain rfl | n := eq_or_ne i j
  · rfl
  have := (congrArg (T.act _ (x.jump m (x.jump m a {j}) {i}) 1 <| · {i, j}) (mem_cycles.1 h).2).trans (LinearMap.map_zero _)
  have e : x.jump m a {i, j} = x.jump m (x.jump m a {j}) {i} := by simp only [jump, card_pair n, card_singleton]; module
  rw [diff_apply, sum_pair n, erase_insert (by simpa), erase_insert_of_ne n, erase_singleton] at this
  simp only [map_add, map_zsmul, T.act_one_act e, Koszul.sign, prod_pair n] at this
  obtain l | l := n.lt_or_gt <;> simp [l, l.not_gt, add_neg_eq_zero, neg_add_eq_zero] at this <;> exact this

theorem Vanishes.congr {S T : 𝒜.Mod Λ} (φ : S.Hom T) (h : ∀ i ≥ k, i ≤ k + 2 → Bijective (φ (a + i • m • x.unit))) : x.Vanishes m S k a ↔ x.Vanishes m T k a := by
  refine ⟨fun v z c => ?_, fun v z c => ?_⟩
  · obtain ⟨y, t, rfl⟩ := exists_lift φ c.1 fun V e => (h #V (by omega) (by omega)).2 _
    obtain ⟨w, u, rfl⟩ := v y ⟨t, eq_zero_of_map φ (diff_mem t).1 (h _ (by omega) le_rfl).1 ((diff_chainMap ..).symm.trans c.2)⟩
    exact ⟨_, chainMap_mem φ u, diff_chainMap ..⟩
  · obtain ⟨y, t, e⟩ := v _ (chainMap_cycles φ c)
    obtain ⟨w, u, rfl⟩ := exists_lift φ t fun V e => (h #V (by omega) (by omega)).2 _
    exact ⟨w, u, sub_eq_zero.1 (eq_zero_of_map φ (sub_mem (diff_mem u) c).1 (h _ (by omega) (by omega)).1 (by rw [map_sub, ← diff_chainMap, e, sub_self]))⟩

def slack (r c : ℕ) : ℕ := r * (r + c) + 1

namespace IsHereditary
variable (H : x.IsHereditary c n) {P Q : 𝒜.Mod ℤ}
include H

theorem two (reg : P.Regular x (x.above h)) (i : a ∈ x.above d) (two : 2 ≤ k) (l : d ≤ h ∧ h - d + slack r c ≤ min m n := by omega) : x.Vanishes m P k a :=
  H.vanishes_two (i := (h - d).toNat) (reg.mono fun _ ⟨q, _, e⟩ => climb i q (by simp [e])) two r (by omega) (by unfold slack at l; omega)

theorem quot (ι : P.Hom Q) (u : P.Regular x (x.above p)) (v : Q.Regular x (x.above h)) (onto : ∀ a ∈ x.above h, Surjective (ι a))
    (l : p ≤ h ∧ h - p + slack r c ≤ min m n := by omega) : (x.cycles m Q 1).mod.Regular x (x.above p) := by
  have pos : 0 < m := by unfold slack at l; omega
  have s {a} (i) : Short ι.ker.incl ι a := ⟨Subtype.val_injective, (ι a).exact_subtype_ker_map, onto a i⟩
  have up {a} (i : a ∈ x.above p) (k) (o : 1 ≤ k) : a + k • m • x.unit ∈ x.above h :=
    have := Nat.le_mul_of_pos_left m o; climb i (k * m : ℕ) (by module)
  exact regular_cycles v (fun a i k o _ => add_comm a _ ▸ up i k o) fun a i V k o =>
    have j : x.from a V ∈ x.above p := climb i #V
    .right (fun q _ => s (up j q (by omega))) (H.two (h := h) (.left (fun _ i V => s (climb i #V)) (u.mono fun _ i => climb i 0) v) j (by omega))
      (Axes.vanishes u pos fun q _ => climb j q)

end IsHereditary

variable (x m T) in
abbrev toCycles : T.Hom (x.cycles m T 1).mod := Sub.lift _ (x.raise m T) fun _ => raise_mem

theorem bijective_toCycles (u : T.Regular x (x.above p)) (pos : 0 < m) (i : a ∈ x.above p) : Bijective (x.toCycles m T a) :=
  ⟨fun _ _ e => injective_raise u pos (fun q _ => climb i q) (congrArg Subtype.val e),
    fun z => ((vanishes u pos fun q _ => climb i q).raise z.2).imp fun _ => Subtype.ext⟩

theorem IsHereditary.solve (H : x.IsHereditary c n) {P : 𝒜.Mod ℤ} (u : P.Regular x (x.above p)) (K : P.Sub) {y} (cy : x.diff m P a y = 0) (mem : ∀ V, y V ∈ K _)
    (pos : 0 < m) (i : a ∈ x.window d (h - c - (r + 1) * m)) (l : d ≤ p ∧ p ≤ h ∧ h - d + slack r c ≤ n) :
    ∃ (P₀ X : 𝒜.Mod ℤ) (ι : (P.prod P₀).Hom X) (w : x.chains m (P.prod P₀) a), P₀.Regular x (x.above p) ∧ X.Regular x (x.above p) ∧
      (∀ b ∈ x.above h, Surjective (ι b) ∧ ∀ z, ι b z = 0 → z.1 ∈ K b) ∧ (∀ V, (w V).1 = 0) ∧ ∀ V, ι _ (x.diff m _ a w V) = ι _ (y V, 0) := by
  have np : 0 < n := by unfold slack at l; omega
  let e := -(a + (r + 1) • m • x.unit)
  have up (b) (j : b ∈ x.above h) : e + b ∈ x.above c := by
    convert x.cone.add_mem j i.2 using 0; rw [above, Set.mem_ofPred_eq]; congr! 1; module
  have all (q) : (x.cycles m 𝒜.self q).mod.Regular x (x.above c) := regular_cycles H.regular (fun _ j i _ _ => climb j (i * m : ℕ) (by module))
    fun _ j V _ _ => Axes.vanishes H.regular pos fun q _ => climb j (#V + q) (by module)
  let F := (x.diff m 𝒜.self).ker.mod.twist e
  let δ : (x.dual m a).Hom F := (Sub.lift _ (x.diff m 𝒜.self) fun _ => by exact diff_diff).twist e
  have f : F.Regular x (x.above h) := (regular_ker all).twist up
  have onto (b j) (z : F b) : ∃ w, δ b w = z := (Gauge.strict_eq_zero.1 (le_bot_iff.1 ((homology_jump (.strict ℤ) pos fun q _ =>
    (H.regular.koszulDefect_eq_zero_of_regular _ (climb (up b j) q)).le).trans (by simp))) z.2).imp fun _ => Subtype.ext
  let P₀ := (x.term n F 1).mod
  have u₀ : P₀.Regular x (x.above d) := regular_term f fun _ j => climb j n (by module)
  let κ : F.Hom P₀ := Sub.lift _ (x.raise n F) fun _ z => (raise_mem z).1
  have inj (b) (j : b ∈ x.above h) : Injective (κ b) := fun _ _ e => injective_raise f np (fun q _ => climb j q) (congrArg Subtype.val e)
  obtain ⟨w, dw⟩ : ∃ w, x.diff m P₀ a w = x.chainMap m (κ.comp δ) a (x.generic m a) :=
    Gauge.strict_eq_zero.1 (le_bot_iff.1 ((homology_jump (.strict ℤ) pos fun q _ => (u₀.koszulDefect_eq_zero_of_regular _ (climb (p := d) i.1 q)).le).trans (by simp))) <|
      (diff_chainMap ..).trans <| funext fun V => by
        rw [chainMap_apply, diff_generic]; exact (congrArg (κ _) (Subtype.ext (diff_diff _))).trans (κ _).map_zero
  have ker (b) (j : b ∈ x.above h) (z) (k : δ b z = 0) : pair y b z = 0 := by
    obtain ⟨v, q⟩ := onto b j ⟨z, congrArg Subtype.val k⟩
    obtain rfl : x.diff m 𝒜.self _ v = z := congrArg Subtype.val q
    rw [pair_diff, cy, pair_apply]; exact sum_eq_zero fun _ _ => (congrArg _ (LinearMap.map_zero _)).trans (zsmul_zero _)
  replace mem (b z) : pair y b z ∈ K b := by rw [pair_apply]; exact sum_mem fun V _ => zsmul_mem (K.mem _ _ (mem V)) _
  replace u₀ : P₀.Regular x (x.above p) := u₀.mono fun _ j => climb j 0
  clear_value κ P₀ δ
  let Γ := ((pair y).prod δ).range
  have g (b) (j : b ∈ x.above h) : Bijective (Hom.snd.comp Γ.incl b) :=
    ⟨(injective_iff_map_eq_zero _).2 (by rintro ⟨_, z, rfl⟩ k; exact Subtype.ext (Prod.ext (ker b j z k) k)),
      fun z => have ⟨w, k⟩ := onto b j z; ⟨⟨_, w, rfl⟩, k⟩⟩
  let ℓ := (Hom.fst.prod (κ.comp .snd)).comp Γ.incl
  have v : ℓ.range.quot.Regular x (x.above h) := .right (φ := ℓ) (ψ := ℓ.range.proj) (fun _ j V =>
    have j : x.from _ V ∈ x.above h := climb j #V
    ⟨fun _ _ e => (g _ j).1 (inj _ j (congrArg Prod.snd e)), LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩)
    ((Regular.congr _ fun _ j V => g _ (climb j #V)).2 f) ((u.prod u₀).mono fun _ j => climb j 0)
  refine ⟨P₀, _, (x.toCycles n _).comp ℓ.range.proj, x.chainMap m (Hom.prod 0 (-.id _)) a w, u₀,
    H.quot ℓ.range.proj (u.prod u₀) v fun _ _ => Submodule.mkQ_surjective _, fun b j => ?_, fun _ => rfl, fun V => ?_⟩
  · have t := bijective_toCycles v np j
    refine ⟨t.2.comp (Submodule.mkQ_surjective _), fun z k => ?_⟩
    obtain ⟨⟨_, z, rfl⟩, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 (t.1 (k.trans (map_zero _).symm))
    exact mem b z
  · refine congrArg (x.toCycles n ℓ.range.quot _) ((Submodule.Quotient.eq (ℓ.range (x.jump m a V))).2 ⟨⟨_, x.generic m a V, rfl⟩, ?_⟩).symm
    rw [diff_chainMap, dw]
    exact Prod.ext ((pair_generic y V).trans (sub_zero _).symm) ((zero_sub _).trans (neg_neg _)).symm

end Axes
end Arakelov.Graded
