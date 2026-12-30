import Gln.GaussianModel.Cohomology.Classes.Sheaf.AdditiveExtension
import Gln.GaussianModel.Cohomology.Classes.BaseChange.SplitSequences
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.AbelianCategory

noncomputable section
namespace GaussianCohomology.Cut.Limit
open CategoryTheory Function RamanujanBound RamanujanBound.Variety RamanujanBound.Variety.Rep

variable {k Λ S : Type} [Field k] {X : Variety k} [X.Projective] [Ring Λ] [Algebra k Λ] [Ring S] [Algebra k S] {M N P : X.Rep Λ} {b c n : ℕ}

def Reg (b : ℕ) (M : X.Rep Λ) : Prop := ∀ n ≥ b, M.Good (n • X.pol) ∧ Space Λ (M.Part (n • X.pol))

theorem on_ray {Q : X.G → Prop} : (∀ n ≥ b, Q (n • X.pol)) ↔ ∀ n : ℕ, Q (b • X.pol + n • X.pol) :=
  ⟨fun h n => add_smul b n X.pol ▸ h _ le_self_add, fun h n l => by obtain ⟨n, rfl⟩ := exists_add_of_le l; rw [add_smul]; exact h n⟩

structure Same (b : ℕ) (M N : X.Rep Λ) : Prop where
  like : M.Like N
  reg : Reg b M ↔ Reg b N

theorem Same.symm (h : Same b M N) : Same b N M := ⟨h.1.symm, h.2.symm⟩
theorem Same.trans (h : Same b M N) (h' : Same b N P) : Same b M P := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem Same.of (u : M ⟶ N) (h : ∀ n ≥ b, Bijective (u.part (n • X.pol))) : Same b M N := by
  have z {M : X.Mod} (z : ∀ n ≥ b, M.deg (n • X.pol) = ⊥) n (l : n ≥ b) : M.Good (n • X.pol) :=
    (Mod.good_of_null (Mod.null_of_ray X.ample_pol ((on_ray (Q := (M.deg · = ⊥))).1 z))).2 (z n l)
  refine ⟨like_of_ray u X.ample_pol ((on_ray (Q := fun g => Bijective (u.part g))).1 h), forall₂_congr fun n l => and_congr ?_
    ⟨(·.congr (.ofBijective _ (h n l))), (·.congr (.symm (.ofBijective _ (h n l))))⟩⟩
  have a := z (M := Mod.ker u.mod) (fun n l => eq_bot_iff.2 fun m hm => Subtype.ext
    congr($((map_eq_zero_iff _ (h n l).1 (x := ⟨m.1, hm⟩)).1 (Part.val_eq_zero.1 m.2)).1)) n l
  have c := z (M := Mod.coker u.mod) (fun n l => Mod.quot_deg_eq_bot fun m hm => mem_range_part.1 ((h n l).2 ⟨m, hm⟩)) n l
  have e : Exact (fromKer u).mod.hom (toImage u).mod.hom := fun m => Subtype.ext_iff.trans (Mod.exact_incl u.mod m)
  have e' : Exact (fromImage u).mod.hom (toCoker u).mod.hom := LinearMap.exact_subtype_mkQ _
  have o : Surjective (toImage u).mod.hom := Mod.toImage_surjective u.mod
  exact ⟨fun g => Mod.good₂ Subtype.val_injective e' (toCoker_surjective u) (Mod.good₃ Subtype.val_injective e o a g) c,
    fun g => Mod.good₂ Subtype.val_injective e o a (Mod.good₁ Subtype.val_injective e' (toCoker_surjective u) g c)⟩

theorem Same.of_sub (u : M ⟶ P) (v : N ⟶ P) (i : ∀ n ≥ b, Injective (u.part (n • X.pol))) (j : ∀ n ≥ b, Injective (v.part (n • X.pol)))
    (h : ∀ n ≥ b, ∀ x, x ∈ Set.range (u.part (n • X.pol)) ↔ x ∈ Set.range (v.part _)) : Same b M N := by
  have key {M N D : X.Rep Λ} (u : M ⟶ P) (v : N ⟶ P) (p : D ⟶ M) (q : D ⟶ N) (z : ∀ m, p m = 0 → q m = 0 → m = 0)
      (e : ∀ l a, u l = v a ↔ ∃ m, p m = l ∧ q m = a) {g} (j : Injective (v.part g)) (h : ∀ x, u.part g x ∈ Set.range (v.part g)) : Bijective (p.part g) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun m w => ?_, fun m => (h m).elim fun a w => mem_range_part.2 (((e ..).1 (congrArg Part.val w).symm).imp fun _ => And.left)⟩
    have w : p m.1 = 0 := congrArg Part.val w
    exact Part.val_eq_zero.1 (z _ w (congrArg Part.val ((map_eq_zero_iff _ j (x := q.part g m)).1
      (Part.val_eq_zero.1 (((e ..).2 ⟨_, w, rfl⟩).symm.trans (map_zero _))))))
  obtain ⟨D, p, q, z, e⟩ := exists_pullback u v
  exact (Same.of p fun n l => key u v p q z e (j n l) fun x => (h n l _).1 ⟨x, rfl⟩).symm.trans
    (.of q fun n l => key v u q p (fun m a c => z m c a) (fun _ _ => by rw [eq_comm, e]; simp only [and_comm]) (i n l) fun x => (h n l _).2 ⟨x, rfl⟩)

theorem Same.of_quot (u : P ⟶ M) (v : P ⟶ N) (i : ∀ n ≥ b, Surjective (u.part (n • X.pol))) (j : ∀ n ≥ b, Surjective (v.part (n • X.pol)))
    (h : ∀ n ≥ b, ∀ x, u.part (n • X.pol) x = 0 ↔ v.part _ x = 0) : Same b M N := by
  have key {D M : X.Rep Λ} (w : P ⟶ D) (p : D ⟶ M) {g} (o : Surjective w.hom) (s : Surjective ((w ≫ p).part g))
      (z : ∀ x, (w ≫ p).part g x = 0 → w x.1 = 0) : Bijective (p.part g) :=
    ⟨(injective_iff_map_eq_zero _).2 ((part_surjective o g).forall.2 fun x e => Part.val_eq_zero.1 (z x e)), .of_comp (g := w.part g) s⟩
  have o : Surjective (toImage (pair u v)).hom := Mod.toImage_surjective (pair u v).mod
  have z {g} x (a : u.part g x = 0) (c : v.part g x = 0) : toImage (pair u v) x.1 = 0 := Subtype.ext (Prod.ext (congrArg Part.val a) (congrArg Part.val c))
  exact (Same.of (fromImage (pair u v) ≫ M.fst N) fun n l => key _ _ o (i n l) fun x e => z x e ((h n l x).1 e)).symm.trans
    (.of (fromImage (pair u v) ≫ M.snd N) fun n l => key _ _ o (j n l) fun x e => z x ((h n l x).2 e) e)

theorem exact_fromKer (u : M ⟶ N) (g) : Exact ((fromKer u).part g) (u.part g) := part_exact (u := fromKer u) (Mod.exact_incl u.mod) g

theorem injective_fromKer (u : M ⟶ N) (g) : Injective ((fromKer u).part g) := part_injective (u := fromKer u) Subtype.val_injective g

namespace Reg

theorem mono (h : Reg b M) (l : b ≤ c := by omega) : Reg c M := fun n e => h n (l.trans e)

theorem regular (h : Reg b M) : M.Regular X.pol (b • X.pol) := (on_ray (Q := M.Good)).1 fun n l => (h n l).1

theorem regularFrom (h : Reg b M) : M.RegularFrom X.pol (b • X.pol) := (on_ray (Q := M.Fine)).1 fun n l => .of_good (h n l).1 (h n l).2.1 (h n l).2.2

theorem isSheaf (h : Reg b M) : M.IsSheaf := h.regularFrom.isSheaf X.ample_pol

theorem of_regularFrom (h : M.RegularFrom X.pol (b • X.pol)) : Reg b (M.H 0) := fun n l =>
  have f := (on_ray (Q := M.Fine)).2 h n l; ⟨f.good, f.space 0⟩

theorem map (h : Reg b M) (φ : Λ →ₐ[k] S) : Reg b (M.map φ) := fun n l =>
  have := (h n l).2.1; have := (h n l).2.2
  ⟨(on_ray (Q := (M.map φ).Good)).2 ((M.isMap φ).regular X.polarises_pol X.generated_pol h.regular
    ((on_ray (Q := fun g => Module.Projective Λ (M.Part g))).1 fun n l => (h n l).2.2)) n l, ((M.isMap φ).induced _).finite, ((M.isMap φ).induced _).projective⟩

theorem ker [RegularRing Λ] (h : Reg b M) (h' : Reg b N) (u : M ⟶ N) (o : ∀ n ≥ b, Surjective (u.part (n • X.pol))) : Reg b (Variety.Rep.ker u) := fun n l =>
  ⟨Mod.good_ker u.mod (null_coker_of_ray u X.ample_pol ((on_ray (Q := fun g => Surjective (u.part g))).1 o)) (h n l).1 (h' n l).1
    fun m hm => mem_range_part.1 (o n l ⟨m, hm⟩), .left (injective_fromKer u _) (exact_fromKer u _) (h n l).2 (h' n l).2⟩

theorem mem (h : Reg b M) (l : b + X.width ≤ c) (l' : c ≤ n) {A : Submodule X.A M} (z : ∀ m : M.Part (c • X.pol), m.1 ∈ A) (m : M.Part (n • X.pol)) : m.1 ∈ A := by
  obtain ⟨c, rfl⟩ := exists_add_of_le (show b ≤ c by omega)
  obtain ⟨n, rfl⟩ := exists_add_of_le (show b ≤ n by omega)
  exact Mod.spanDeg_le.2 (by rintro _ rfl m hm; exact z ⟨m, by rwa [add_smul]⟩)
    (h.regular.mem_spanDeg (S := X.coordinates) (r := c) (n := n) (by simp; omega) (by omega) (by rw [← add_smul]; exact m.2))

end Reg
end GaussianCohomology.Cut.Limit
