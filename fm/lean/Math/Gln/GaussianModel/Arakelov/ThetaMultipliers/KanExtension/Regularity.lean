import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.ProbeKernels

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Core
open CategoryTheory GaussianVarieties Finset Matrix Pres Filter

variable {G B D R Λ : Type} [AddCommGroup G] [Ring B] [Ring D] [Ring R] [Ring Λ] [Algebra Qbar R] {𝒯 : Graded G B} {𝒟 : Graded G D} {r : ℕ} {ξ : 𝒯.Axes r}
  (c : Const R 𝒯) {e : G} {P Q Y : Pres ξ}

def Closed {θ : 𝒯 →ᵍ 𝒟} {E : 𝒟.Mod Λ} (Φ : Steps ξ θ E) (H : G) : Prop :=
  ∀ P k, (∀ b, b - H ∈ ξ.cone → ∀ u ∈ P.null fun _ : Unit => b, mat E P.src (fun _ => b) (u.map θ.ring) k = 0) → k ∈ Φ.obj P

theorem mat_eq_zero {θ : 𝒯 →ᵍ 𝒟} {E : 𝒟.Mod Λ} (Φ : Steps ξ θ E) (f : P ⟶ Q) {u : P ⟶ Y} {b : Unit → G} {v y k} (p : Maps 𝒯 Q.src b v) (q : Maps 𝒯 Y.src b y)
    (z : Φ.map u k = 0) (h : val f * v - val u * y ∈ P.null b) : mat E _ b (v.map θ.ring) (Φ.map f k).1 = 0 := by
  have := Φ.solves k.2 h
  rw [Matrix.map_sub _ (map_sub _), mat_sub E (((maps_val f).mul p).map θ) (((maps_val u).mul q).map θ), Matrix.map_mul, Matrix.map_mul,
    ← mat_mat E ((maps_val u).map θ) (q.map θ), ← Φ.coe_map, z, ← mat_mat E ((maps_val f).map θ) (p.map θ)] at this
  exact (sub_eq_zero.1 this).trans (map_zero _)

namespace Tate
variable (Θ : Tate R r)

variable (e P) in
def Good : Prop := (∀ i, e - P.src i - (r + 4) • ξ.unit ∈ ξ.cone) ∧ (rels c e P).Fine 1 Θ.t Θ.T

variable {c Θ} (reg : ξ.IsRegular) (t : 0 ≤ Θ.t)

theorem Good.twist {d} (h : Θ.Good c (e - d) P) : Θ.Good c e (P.twist d) :=
  ⟨fun i => Set.mem_of_eq_of_mem (by dsimp; abel) (h.1 i), h.2.congr (e := 0) rfl fun g _ => by
    have p (a) : e + g • ξ.unit - (d + a) = e - d + g • ξ.unit - a := by abel
    have q (a b) : e + g • ξ.unit + b - (d + a) = e - d + g • ξ.unit + b - a := by abel
    ext; exact mem_relations.trans (.trans (by simp only [add_zero, p, q]) mem_relations.symm)⟩

include reg t

theorem good_free (z : P.rel = 0) (h : ∀ i, e - P.src i - (r + 4) • ξ.unit ∈ ξ.cone) : Θ.Good c e P :=
  ⟨h, ((rels c e P).fine_zero (b := Θ.t)).congr (e := 0) rfl fun g l => eq_bot_iff.2 fun w m => by
    obtain ⟨k, o⟩ := (eventually_all.2 (mem_relations.1 m).2).exists
    exact (fine_cols c Θ reg t h).reg.eq_zero (rels_le c e P m) fun j => have ⟨_, _, o⟩ := o j; (rels_pow c e P j k w).trans (by simp [← o, z])⟩

theorem Good.ker {u : P ⟶ Y} {f : Q ⟶ Y} (p : Θ.Good c e P) (q : Θ.Good c e (ker f)) (dom : Dominates f u) : Θ.Good c e (ker (desc u f)) :=
  ⟨Sum.rec p.1 q.1, dom.fine p.2 q.2 (fine_cols c Θ reg t (P := P.sum Q) (Sum.rec p.1 q.1)).reg (fine_cols c Θ reg t (P := Q) q.1).reg⟩

theorem Good.sum (p : Θ.Good c e P) (q : Θ.Good c e Q) : Θ.Good c e (P.sum Q) :=
  (p.ker reg t (u := (0 : P ⟶ P)) ⟨q.1, (rels_ker (c := c) (.of_eq rfl)).symm ▸ q.2⟩ fun _ _ _ _ => by simp).imp_right
    (congrArg (Right.Fine 1 Θ.t · Θ.T) (rels_ker (c := c) (e := e) (f := desc (0 : P ⟶ P) (0 : Q ⟶ P)) (.of_eq (hom_ext (by simp [desc]))))).mp

theorem exists_kanExtension_regularity_data {n : ℕ} (fine : ∀ e, e + (n + 1) • ξ.unit ∈ ξ.cone → ((along ξ c e).dual Θ.L 0).Fine 1 (Θ.t - (r + 1)) Θ.T) (o : G) {𝓕 : Filter G}
    (ball : ξ.ball 1 ∈ 𝓕) (zero : pure 0 ≤ 𝓕) (add : Tendsto (fun p : G × G => p.1 + p.2) (𝓕 ×ˢ 𝓕) 𝓕) : ∃ 𝒢 : Probes ξ,
    (∀ P, 𝒢.good P → ∀ᶠ d in 𝓕, 𝒢.good (P.twist d)) ∧ (∀ P : Pres ξ, P.rel = 0 → (∀ i, o - (r + 5) • ξ.unit - P.src i ∈ ξ.cone) → 𝒢.good P) ∧
      ∀ a, a - o ∈ ξ.window 0 n → ∀ {D Λ : Type} [Ring D] [Ring Λ] {𝒟 : Graded G D} {θ : 𝒯 →ᵍ 𝒟} {E : 𝒟.Mod Λ} (Φ : Steps ξ θ E), letI X := system Θ.bundle ξ c
        (Φ.push 𝒢 (total X a)).ker ≤ (Φ.push 𝒢 (total X a)).range ∧
          (Closed Φ (o + (Θ.t + (r + 1) * Θ.c) • ξ.unit) → Function.Injective (Φ.value 𝒢 (X.twist a))) := by
  have free (P : Pres ξ) (z : P.rel = 0) (h : ∀ i, o - (r + 5) • ξ.unit - P.src i ∈ ξ.cone) : ∀ᶠ d in 𝓕, ∀ e, e + d - o ∈ ξ.cone → Θ.Good c e P :=
    mem_of_superset ball fun d m e l => good_free reg t z fun i => Set.mem_of_eq_of_mem (by module) (add_mem (add_mem l m.2) (h i))
  let 𝒢 : Probes ξ := ⟨fun P => ∀ᶠ d in 𝓕, ∀ e, e + d - o ∈ ξ.cone → Θ.Good c e P, ⟨_, free (Pres.free ξ (ι := .of Empty) 0) rfl nofun⟩,
    fun p q => (p.and q).mono fun _ h e l => (h.1 e l).sum reg t (h.2 e l)⟩
  refine ⟨𝒢, fun P h => (add.eventually h).curry.mono fun d h => h.mono fun d' h e l => (h _ (Set.mem_of_eq_of_mem (by dsimp; abel) l)).twist, free,
    fun a m D Λ _ _ 𝒟 θ E Φ => ?_⟩
  let w := n + 2 * r + 5
  have low := free (family (Theta.low Θ.bundle ξ w) (ξ.from a)) (by ext; simp) fun i => Set.mem_of_eq_of_mem (by simp only [tw_two, w]; module)
    (add_mem m.2 (ξ.zsmul_mem_cone (m := r + 1 - #i.1) (by have := i.1.card_le_univ; simp at this; omega)))
  have cell {d e} (p : d ∈ ξ.ball 1) (l : e + d - o ∈ ξ.cone) (q : Θ.Good c e _) := Θ.cell (w := w) (a := a)
    (fine _ (Set.mem_of_eq_of_mem (by module) (add_mem (add_mem l p.2) m.2))) (fine_cols c Θ reg t q.1).reg
  have kernels (q) (h) : 𝒢.Kernels (Y := Θ.terms ξ c a) q (Θ.covers ξ c w a) := fun P p u =>
    ((p.and low).and ball).mono fun d k e l => (k.1.1 e l).ker reg t (f := Θ.covers ξ c w a ≫ q) ⟨(k.1.2 e l).1, (cell k.2 l (k.1.2 e l)).1 q h⟩ (Θ.dominates u q)
      |> (congrArg (Θ.Good c e <| Pres.ker ·) (hom_ext (fromRows_mul ..) : desc u (Θ.covers ξ c w a) ≫ q = desc (u ≫ q) (_ ≫ q))).mpr
  refine ⟨Φ.exact (total_total _ a) (kernels _ (.inl rfl)) (kernels _ (.inr rfl)) fun P p u z => ?_, fun closed => ?_⟩
  · obtain ⟨p, q⟩ := zero p a (by simpa using m.1)
    let d := Jets.kos (((cols c a P).axial.pi (Θ.T.V 0) 0).axis · ^ 1)
    let f (u : Matrix P.ι (Θ.terms ξ c a).ι B) (U l i) := u i (U, l)
    have src (U l) : (Θ.terms ξ c a).src (U, l) = a + (Θ.t + #U) • ξ.unit := by simp only [tw_one]; module
    have tgt (U l) : (Θ.terms ξ c a).tgt (U, l) = a + (Θ.t + #U + Θ.c) • ξ.unit := by simp only [tw_zero]; module
    have rel (u U l) : (cols c a P).mat (Θ.T.d 0) (f u U) l = fun i => (u * (Θ.terms ξ c a).rel) i (U, l) := by
      ext i; simp [Right.mat_apply, cols, mul_apply, Fintype.sum_prod_type, f]; rfl
    have kos (u U l) : d (f u) U l = f (u * val (total _ a)) U l := by
      ext i
      simp only [d, Jets.kos_apply, Finset.sum_apply, f, mul_apply, Fintype.sum_prod_type]
      simp [total, koszul, scale, cols, Finset.mul_sum, sum_comm (t := U), -zsmul_eq_mul]
    obtain ⟨y, h, k⟩ := exists_lift q (fine_cols c Θ reg t p) (z := f (val u))
      (fun U => ⟨fun l => (mem_cols ..).2 fun i => src U l ▸ maps_val u i (U, l), fun l => by
        rw [rel, mem_rels, ← tgt U l]; exact null_iff.1 (val_mul_mem u (rel_mem _)) _⟩) fun U l => by
      rw [mem_rels, ← src U l]; exact Set.mem_of_eq_of_mem (kos ..) (null_iff.1 z (U, l))
    let v : Matrix P.ι (Θ.terms ξ c a).ι B := fun i l => y l.1 l.2 i
    exact ⟨homMk v (fun i l => (src l.1 l.2).symm ▸ (mem_cols ..).1 ((h l.1).1 l.2) i) (null_iff.2 fun l => by
      rw [tgt]; exact Set.mem_of_eq_of_mem (rel v ..).symm ((h l.1).2 l.2)), null_iff.2 fun l => by
        rw [src]; exact Set.mem_of_eq_of_mem (congrArg (· - f (val u) l.1 l.2) (kos v l.1 l.2).symm) (k l.1 l.2)⟩
  refine (injective_iff_map_eq_zero _).2 fun x z => ?_
  obtain ⟨P, p, u', k, rfl⟩ := Φ.exists_cls x
  let X := system Θ.bundle ξ c
  let u := u' ≫ X.scalar a _ 1 (Graded.cast 𝒯.one_mem) ≫ inj X (ξ.from a) ∅
  replace z : Φ.map u k = 0 := by rw [← Φ.map_map, ← Φ.value_cls p, z, map_zero]
  suffices Φ.cls 𝒢 u k = 0 by
    convert congr(Φ.push 𝒢 (prj X (ξ.from a) ∅ ≫ X.scalar _ a 1 (Graded.cast 𝒯.one_mem)) $this) using 1 <;> simp only [Steps.push_cls, map_zero]
    have : inj X (ξ.from a) ∅ ≫ prj X _ ∅ = 𝟙 _ := by ext; rw [val_inj_prj]; simp [one_apply]
    congr 2; ext1; simp [u, reassoc_of% this]
  refine (Φ.cls_eq_zero p).2 ⟨_, 𝒢.sum p low, pair (𝟙 _) 0, desc (u ≫ 𝟙 _) (Θ.covers ξ c w a ≫ 𝟙 _), by simp, Φ.mem_rel.2 (closed _ _ fun b l v h => ?_)⟩
  obtain ⟨e, rfl⟩ := add_right_surjective ((Θ.t + (r + 1) * Θ.c) • ξ.unit) b
  replace l : e + 0 - o ∈ ξ.cone := by simpa using l
  obtain ⟨s, hs⟩ := exists_right (u ≫ 𝟙 _) (Θ.covers ξ c w a ≫ 𝟙 _)
  obtain ⟨y, my, ey⟩ := (cell (zero ball) l (zero low e l)).2 _ le_rfl _ (Set.mem_of_eq_of_mem (hs (v · ())).symm ((hom_rels c e s).mem h))
  have := (Θ.dominates u (𝟙 _)).left (sub_mem (x := (v · ())) h (mulVec_mem (h := Sum.elim 0 y) (rel_mem _) (Sum.rec (fun _ => zero_mem _) my)))
    (by rw [rel_mulVec]; ext i; simpa [sub_eq_zero, mulVec, dotProduct] using (congrFun ey i).symm)
  exact mat_eq_zero Φ (pair (𝟙 P) (0 : P ⟶ family (Theta.low Θ.bundle ξ w) (ξ.from a))) h.1 (y := replicateCol Unit y) (fun l _ => my l) z
    (Set.mem_of_eq_of_mem (by rw [rel_mulVec]; ext; simp [pair, mul_apply, one_apply, mulVec, dotProduct]) this)

end Tate
end Arakelov.Theta.Core
