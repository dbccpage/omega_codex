import Gln.GaussianModel.Arakelov.FlagBundles.AdamsOperation
import Gln.GaussianModel.Arakelov.FlagBundles.ImagesAndKernels
import Gln.GaussianModel.Varieties.WeilCohomology.Pullback
import Gln.GaussianModel.Varieties.WeilCohomology.IdealPowerCycles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Flag
open RamanujanBound RamanujanBound.Variety Function GaussianCohomology GaussianVarieties GaussianFoundations.Laurent TensorProduct
open CategoryTheory hiding Over Free
open Weil (Obj obj image form degree)
open MvPolynomial (aeval IsHomogeneous)
variable {V W : Obj} {X Y : Factor} {I J R : Type} {B : Type*} [Fintype I] [Fintype J] [AddCommGroup B] [OpField R] [Algebra Qbar R] {r s : ℕ} {E : Family X J} {g : W ⟶ obj X}

open MvPolynomial in
theorem ext_coords {V : Variety Qbar} {S} [E : Embedded V S] {a b : V.A} (h : ∀ w : V.Coords Qbar, w.eval a = w.eval b) : a = b := by
  obtain ⟨f, e⟩ := E.surjective (a - b)
  let d (s : S.Var) := Statement.hyper s.1
  rw [← sub_eq_zero, ← e, ← sum_weightedHomogeneousComponent d f, finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f), map_sum]
  have val (w : V.Coords Qbar) (f) : w.eval (E.reduce f) = aeval (fun s => w.eval (E.reduce (MvPolynomial.X s))) f := congr($(aeval_unique (w.eval.comp E.reduce)) f)
  refine Finset.sum_eq_zero fun c _ => Weil.eq_of_coords (E.reduce_mem (g := c) (by simpa only [d, Statement.hyper_eq] using weightedHomogeneousComponent_mem d f c)) (zero_mem _) fun w => ?_
  rw [val, map_zero]
  refine Statement.aeval_component (b := Sigma.fst) (fun t => ?_) c
  obtain ⟨v, k⟩ := Weil.exists_coords E (fun s => t s.1 * w.eval (E.reduce (MvPolynomial.X s)))
    (fun i => by simpa using not_forall.1 fun z => w.relevant ((E.irr_le_iff (h := RingHom.ker_isPrime _)).2 ⟨i, z⟩)) fun i p m =>
      Weil.aeval_mul_eq_zero_of_mem_eqs (x := fun j => w.eval ((E.system i).val j)) m (by rw [← Weil.map_aeval_int w.eval, E.aeval_system i p m, map_zero]) (t i)
  simp only [← k, ← val, e, map_sub, h, sub_self]

theorem exists_scalar (g : W ⟶ obj X) (w : W.Pt) :
    ∃ t ≠ 0, ∀ {n} {p : MvPolynomial X.Var ℤ}, p.IsHomogeneous n → w.eval (aeval (form g) p) = t ^ n * aeval (image g w).1.rep p := by
  obtain ⟨t, e⟩ := Weil.on_image g w; obtain ⟨j, n⟩ := Weil.exists_value g w
  exact ⟨t, left_ne_zero_of_mul (e j ▸ n), fun h => by simp only [Weil.map_aeval_int w.eval, Weil.eval_form, e, Weil.aeval_smul h]⟩

variable (W J) in
abbrev vectors : W.var.Mod := .pi fun _ : J => W.var.O

def vec (w : W.Pt) : vectors W J →ₛₗ[w.eval.toRingHom] J → Qbar := ⟨⟨fun s j => w.eval (s j), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun _ => map_mul w.eval ..⟩

theorem vec_apply (w : W.Pt) (s : vectors W J) (j) : vec w s j = w.eval (s j) := rfl

theorem vec_ext {s t : vectors W J} (h : ∀ w, vec w s = vec w t) : s = t := funext fun j => ext_coords fun w => congrFun (h w) j

variable (g) in
def Arrow.hom (M : Arrow X I J) : vectors W I ⟶ (vectors W J).twist (M.deg • degree g) := ⟨(M.val.map (aeval (form g))).mulVecLin, fun h => Mod.mem_pi.2 fun j =>
  sum_mem fun i _ => W.var.mul_mem (MvPolynomial.aeval_map_algebraMap Qbar (form g) (M.val j i) ▸ Weil.aeval_mem (Weil.form_mem g) ((M.homogeneous j i).map _)) (Mod.mem_pi.1 h i)⟩

theorem Arrow.vec_hom {w : W.Pt} {t} (h : ∀ {n} {p : MvPolynomial X.Var ℤ}, p.IsHomogeneous n → w.eval (aeval (form g) p) = t ^ n * aeval (image g w).1.rep p)
    (M : Arrow X I J) (s) : vec w (M.hom g s) = t ^ M.deg • M.at (image g w) (vec w s) := funext fun j => (map_sum w.eval ..).trans <| by
  simp only [Matrix.map_apply, map_mul, h (M.homogeneous ..), Pi.smul_apply, Arrow.at, Statement.valueAt_apply, vec_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]; rfl

def sections (E : W.Pt → Submodule Qbar (J → Qbar)) : Submodule W.var.A (vectors W J) := .span _ {s | (∃ d, s ∈ (vectors W J).deg d) ∧ ∀ w, vec w s ∈ E w}

instance (E : W.Pt → _) : (vectors W J).Homog (sections E) := Mod.homog_span _ fun _ => And.left

abbrev sheaf (E : W.Pt → Submodule Qbar (J → Qbar)) := (vectors W J).sub (sections E)

theorem vec_mem {E : W.Pt → _} {s : vectors W J} (m : s ∈ sections E) (w) : vec w s ∈ E w := Submodule.span_le (p := (E w).comap (vec w)) |>.2 (fun _ h => h.2 w) m

theorem Arrow.mem_sections (Q : Arrow X J I) {s} : s ∈ sections (fun w => (Q.at (image g w)).ker) ↔ Q.hom g s = 0 := by
  have iff (s) : Q.hom g s = 0 ↔ ∀ w, Q.at (image g w) (vec w s) = 0 :=
    .trans ⟨fun e w => congrArg (vec w) e, vec_ext⟩ (forall_congr' fun w => have ⟨t, z, h⟩ := exists_scalar g w; by simp [Q.vec_hom h, z])
  exact ⟨fun m => (iff s).2 (vec_mem m), fun m => (vectors W J).le_of_homog (S := (Q.hom g).hom.ker) (fun d s k m => Submodule.subset_span (by exact ⟨⟨d, k⟩, (iff s).1 m⟩)) m⟩

theorem exists_near (x : W.var.Point) : ∃ v : W.Pt, ∀ {δ}, v.eval δ ≠ 0 → δ ∉ x.ideal :=
  (x.exists_coords_ne x.ideal.one_notMem).imp fun _ l _ n m => n (core_le (l.1 m))

theorem Arrow.exists_section (M : Arrow X I J) (h : ∀ x, Module.finrank Qbar (M.at x).range = r) (g : W ⟶ obj X) (v : W.Pt) :
    ∃ δ, v.eval δ ≠ 0 ∧ ∃ H : vectors W J →ₗ[W.var.A] vectors W I, ∀ w : W.Pt, ∀ s, vec w s ∈ (M.at (image g w)).range → vec w (M.hom g (H s)) = vec w (δ • s) := by
  obtain ⟨H, δ, d, z, e⟩ := M.exists_inverse (image g v) fun _ => by rw [h, h]
  refine ⟨aeval (form g) δ, ?_, (H.hom g).hom, fun w s ⟨u, k⟩ => ?_⟩
  · obtain ⟨t, n, q⟩ := exists_scalar g v
    exact (q d).trans_ne (mul_ne_zero (pow_ne_zero _ n) z)
  obtain ⟨t, -, q⟩ := exists_scalar g w
  rw [(vec w).map_smulₛₗ]; erw [q d]
  simp [M.vec_hom q, H.vec_hom q, ← k, e, smul_smul]; congr 1; ring

namespace IsSub
variable (h : IsSub E r)
include h

theorem mem_sections {s} : s ∈ sections (E <| image g ·) ↔ ∀ w, vec w s ∈ E (image g w) := by
  obtain ⟨_, _, Q, e⟩ := h.exists_ker
  obtain rfl := funext e
  exact ⟨vec_mem, fun m => Q.mem_sections.2 (vec_ext fun w => have ⟨_, _, h⟩ := exists_scalar g w; by simp [Q.vec_hom h, LinearMap.mem_ker.1 (m w)])⟩

variable (g)

theorem exists_retract (x : W.Pt) :
    ∃ δ, x.eval δ ≠ 0 ∧ ∃ ρ : vectors W J →ₗ[W.var.A] sheaf (E <| image g ·), ∀ w s, vec w s ∈ E (image g w) → vec w (ρ s).1 = vec w (δ • s) := by
  obtain ⟨_, _, M, e⟩ := h.2
  obtain ⟨δ, n, H, k⟩ := M.exists_section (fun x => e x ▸ h.1 x) g x
  exact ⟨δ, n, ((M.hom g).hom.codRestrict _ fun s => h.mem_sections.2 fun w => have ⟨_, _, q⟩ := exists_scalar g w; M.vec_hom q s ▸ Submodule.smul_mem _ _ (e _ ▸ ⟨_, rfl⟩)) ∘ₗ H,
    fun w s m => k w s ((e _).ge m)⟩

theorem bundle : W.var.Bundle (sheaf (E <| image g ·)) := ⟨inferInstance, flatOn_of_points fun x _ => have ⟨v, k⟩ := exists_near x; have ⟨_, n, ρ, e⟩ := h.exists_retract g v
  .of_retract (flatOn_of_flat (M := J → W.var.A)) (Submodule.subtype _) ρ (fun _ e => e ▸ k n) fun s => Subtype.ext (vec_ext fun w => e w s (vec_mem s.2 w))⟩

theorem sheaf_add (N : Arrow X J I) (k : IsSub (fun x => (E x).map (N.at x)) s) {l : W.var.Mod → B} (a : IsAdditive .univ l) :
    l (sheaf (E <| image g ·)) = l (sheaf fun w => E (image g w) ⊓ (N.at (image g w)).ker) + l ((sheaf fun w => (E (image g w)).map (N.at (image g w))).twist (N.deg • degree g)) := by
  have ker := h.ker N.over (.pow .linear _) fun x => Nat.eq_sub_of_add_eq (k.1 x ▸ (finrank_parts _ (N.at x)).trans (h.1 x))
  let φ : sheaf (E <| image g ·) ⟶ (sheaf fun w => (E (image g w)).map (N.at (image g w))).twist (N.deg • degree g) := ⟨(N.hom g).hom.restrict fun s m => k.mem_sections.2 fun w =>
    have ⟨_, _, q⟩ := exists_scalar g w; N.vec_hom q s ▸ Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (vec_mem m w)), (N.hom g).map_mem⟩
  have zero (s) : φ s = 0 ↔ ∀ w, vec w s.1 ∈ (N.at (image g w)).ker := Subtype.ext_iff.trans <|
    .trans ⟨fun e w => congrArg (vec w) e, vec_ext⟩ (forall_congr' fun w => have ⟨t, z, h⟩ := exists_scalar g w; show vec w (N.hom g s) = vec w 0 ↔ _ by simp [N.vec_hom h, z])
  refine a.of_exactOn_supp (on_univ _) (on_univ _) (on_univ _) (Mod.lift (Mod.incl ..) _ fun s => h.mem_sections.2 (vec_mem s.2 · |>.1)) φ
    (.of_injective fun _ _ e => Subtype.ext congr($e.1)) (.of_exact fun s => (zero s).trans
      ⟨fun z => ⟨⟨s, ker.mem_sections.2 fun w => ⟨vec_mem s.2 w, z w⟩⟩, rfl⟩, fun ⟨t, e⟩ w => e ▸ (vec_mem t.2 w).2⟩) (surjOn_iff.2 fun x _ t => ?_)
  obtain ⟨_, _, M, e⟩ := h.2
  let P : Arrow X _ I := ⟨N.deg + M.deg, N.val * M.val, fun _ _ => .sum _ _ _ fun _ _ => (N.homogeneous ..).mul (M.homogeneous ..)⟩
  have range (x) : (P.at x).range = (E x).map (N.at x) := by rw [← e, ← LinearMap.range_comp]; exact congrArg _ (Statement.valueAt_mul ..)
  obtain ⟨v, near⟩ := exists_near x
  obtain ⟨δ, n, H, q⟩ := P.exists_section (r := s) (fun x => by rw [range]; exact k.1 x) g v
  refine ⟨δ, near n, ⟨M.hom g (H t.1), h.mem_sections.2 fun w => ?_⟩, Subtype.ext (vec_ext fun w => .trans ?_ (q w t.1 ((range _).ge (vec_mem t.2 w))))⟩ <;> obtain ⟨_, _, q⟩ := exists_scalar g w
  · exact M.vec_hom q _ ▸ Submodule.smul_mem _ _ (e _ ▸ ⟨_, rfl⟩)
  exact (N.vec_hom q _).trans (by erw [M.vec_hom q, P.vec_hom q]; simp [P, Arrow.at, pow_add, mul_smul])

theorem exists_pull (f : V ⟶ W) : ∃ φ : f.map.pull (sheaf (E <| image g ·)) ⟶ sheaf (E <| image (f ≫ g) ·), V.var.IsoOn .univ φ.hom := by
  classical
  let φ := f.map.pullDesc (sheaf (E <| image g ·)) (sheaf (E <| image (f ≫ g) ·)) ⟨⟨fun s => ⟨(f.map.ring <| s.1 ·), h.mem_sections.2 fun v => Weil.image_map f g v ▸ vec_mem s.2 (v.map f.map)⟩,
    fun _ _ => Subtype.ext (funext fun _ => map_add ..)⟩, fun _ _ => Subtype.ext (funext fun _ => map_mul f.map.ring ..)⟩
    fun _ _ m => Mod.mem_pi.2 fun j => f.map.map_mem (Mod.mem_pi.1 m j)
  have val (s) (v : V.Pt) : vec v (φ (f.map.toPull _ s)).1 = vec (v.map f.map) s.1 := 
    congrArg (vec v ∘ Subtype.val) (f.map.descLin_toPull ..)
  suffices ∀ x : V.var.Point, ∃ δ ∉ x.ideal, ∃ ρ : _ →ₗ[V.var.A] _, (∀ z, ρ (φ z) = δ • z) ∧ ∀ s, φ (ρ s) = δ • s from
    ⟨φ, .mk (injOn_iff.2 fun x _ z e => have ⟨δ, n, ρ, k, _⟩ := this x; ⟨δ, n, by rw [← k, e, map_zero]⟩) (surjOn_iff.2 fun x _ s => have ⟨δ, n, _, _, k⟩ := this x; ⟨δ, n, _, k s⟩)⟩
  intro x
  obtain ⟨v, near⟩ := exists_near x
  obtain ⟨δ, n, ρ, e⟩ := h.exists_retract g (v.map f.map)
  have lin (s : vectors W J) : ρ s = ∑ j, (show W.var.A from s j) • ρ (Pi.single j 1) := by simp only [← map_smul, ← map_sum, ← Pi.single_smul']; simp [Finset.univ_sum_single]
  let ρ' := Fintype.linearCombination V.var.A (fun j => f.map.toPull _ (ρ (Pi.single j 1))) ∘ₗ (sections (E <| image (f ≫ g) ·)).subtype
  refine ⟨f.map.ring δ, near n, ρ', LinearMap.congr_fun (f := ρ' ∘ₗ φ.hom) (g := f.map.ring δ • .id) (LinearMap.ext_on_range (f.map.span_toPull ..) fun s => ?_),
    fun s => Subtype.ext (vec_ext fun v => ?_)⟩
  · rw [LinearMap.smul_apply, LinearMap.id_apply, ← map_smulₛₗ (f.map.toPull _), ← show ρ s.1 = δ • s from Subtype.ext (vec_ext fun w => e w s (vec_mem s.2 w)), lin, map_sum]
    exact (congrArg ρ' (f.map.descLin_toPull ..)).trans (Finset.sum_congr rfl fun _ _ => (map_smulₛₗ (f.map.toPull _) ..).symm)
  have c : vec (v.map f.map) (fun j => algebraMap Qbar W.var.A (vec v s.1 j)) = vec v s.1 := funext fun _ => (v.map f.map).eval.commutes _
  have := e _ _ (by rw [c, Weil.image_map]; exact vec_mem s.2 v)
  rw [lin, map_smulₛₗ, c] at this
  refine .trans ?_ (this.trans ((vec v).map_smulₛₗ ..).symm)
  simp only [ρ', LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, (vec _).map_smulₛₗ, val]; simp; rfl

end IsSub
end Arakelov.Flag
