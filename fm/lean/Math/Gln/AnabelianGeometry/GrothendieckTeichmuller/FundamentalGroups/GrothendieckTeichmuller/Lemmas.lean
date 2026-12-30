import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Basic

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

theorem Hat.ext {G : Type} [Group G] {H : Type} [TopologicalSpace H] [T2Space H]
    {f g : Hat G → H} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f (Hat.of x) = g (Hat.of x)) : f = g :=
  Hat.dense.equalizer hf hg (funext h)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem cls_trans {x y z : X} (p : Path x y) (q : Path y z) : cls (p.trans q) = cls q * cls p := by
  rw [cls, ucls_path_trans, map_mul]; rfl

theorem cls_hom {x y : X} {p q : Path x y} (H : p.Homotopic q) : cls p = cls q :=
  congrArg Hat.of (ucls_eq_of_homotopic H)

theorem cls_refl (x : X) : cls (Path.refl x) = 1 := by
  have h := cls_trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact (mul_eq_left.1 h.symm)

theorem cls_symm {x y : X} (p : Path x y) : cls p.symm = (cls p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← cls_trans, cls_hom (Path.Homotopic.trans_symm p), cls_refl]

theorem cls_cast {x y x' y' : X} (p : Path x y) (hx : x' = x) (hy : y' = y) :
    cls (p.cast hx hy) = cls p := by
  subst hx hy; rfl

theorem cls_congr {x y x' y' : X} (p : Path x y) (q : Path x' y') (h : ∀ s, p s = q s) :
    cls p = cls q := by
  have hx : x = x' := by rw [← p.source, h, q.source]
  have hy : y = y' := by rw [← p.target, h, q.target]
  subst hx hy
  exact congrArg cls (Path.ext (funext h))

theorem gmap_cls_eq_cls_map (f : C(X, Y)) {x y : X} (p : Path x y) :
    profinitePathMap f (cls p) = cls (p.map f.continuous) := by
  rw [profinitePathMap, cls, Hat.lift_of, MonoidHom.comp_apply, umap, PathGroupoidUniversalGroup.lift_apply_ucls]; rfl

theorem G.ext {H : Type} [Group H] [TopologicalSpace H] [T2Space H] {f g : G X →ₜ* H}
    (h : ∀ x y (p : Path x y), f (cls p) = g (cls p)) : f = g := by
  have : f.toMonoidHom.comp Hat.of = g.toMonoidHom.comp Hat.of :=
    PresentedGroup.ext (rels := pRel X) fun a => h _ _ a.2.2
  exact DFunLike.ext' (Hat.ext f.continuous g.continuous fun x => DFunLike.congr_fun this x)

theorem profinitePathMap_comp (g : C(Y, Z)) (f : C(X, Y)) (p : G X) :
    profinitePathMap (g.comp f) p = profinitePathMap g (profinitePathMap f p) := by
  have : profinitePathMap (g.comp f) = (profinitePathMap g).comp (profinitePathMap f) := G.ext fun _ _ p => by
    change _ = profinitePathMap g (profinitePathMap f (cls p))
    rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]; rfl
  rw [this]; rfl

theorem gmap_id_apply (p : G X) : profinitePathMap (ContinuousMap.id X) p = p := by
  have : profinitePathMap (ContinuousMap.id X) = ContinuousMonoidHom.id _ := G.ext fun _ _ p => by
    rw [gmap_cls_eq_cls_map]; rfl
  rw [this]; rfl

theorem cls_mem {x y : X} (p : Path x y) : cls p ∈ P x y := subset_closure ⟨p, rfl⟩
theorem P.closed (x y : X) : IsClosed (P x y) := isClosed_closure
theorem P.compact (x y : X) : IsCompact (P x y) := (P.closed x y).isCompact

theorem P.ind {x y : X} {S : Set (G X)} (hS : IsClosed S) (h : ∀ p : Path x y, cls p ∈ S) :
    P x y ⊆ S := closure_minimal (by rintro _ ⟨p, rfl⟩; exact h p) hS

theorem P.one (x : X) : 1 ∈ P x x := cls_refl x ▸ cls_mem _

theorem P.inv {x y : X} {p : G X} (h : p ∈ P x y) : p⁻¹ ∈ P y x :=
  P.ind (S := {p | p⁻¹ ∈ P y x}) ((P.closed y x).preimage continuous_inv)
    (fun q => by simpa only [Set.mem_ofPred_eq, ← cls_symm] using cls_mem _) h

theorem P.mul {x y z : X} {p q : G X} (hq : q ∈ P y z) (hp : p ∈ P x y) : q * p ∈ P x z := by
  refine map_mem_closure₂ (f := fun a b : G X => a * b) continuous_mul hq hp ?_
  rintro _ ⟨q, rfl⟩ _ ⟨p, rfl⟩
  exact ⟨p.trans q, cls_trans p q⟩

theorem P.map (f : C(X, Y)) {x y : X} {p : G X} (h : p ∈ P x y) : profinitePathMap f p ∈ P (f x) (f y) :=
  P.ind (S := {p | profinitePathMap f p ∈ P (f x) (f y)}) ((P.closed _ _).preimage (profinitePathMap f).continuous)
    (fun q => by simpa only [Set.mem_ofPred_eq, gmap_cls_eq_cls_map] using cls_mem _) h

theorem mem_Pi {x : X} {g : G X} : g ∈ ProfiniteFundamentalGroup x ↔ g ∈ P x x := by
  constructor
  · intro h
    refine closure_minimal (fun g hg => ?_) (P.closed x x) h
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact subset_closure hg
    | one => exact P.one x
    | mul a b _ _ ha hb => exact P.mul ha hb
    | inv a _ ha => exact P.inv ha
  · exact fun h => closure_mono Subgroup.subset_closure h

theorem P.eqOn {H : Type} [TopologicalSpace H] [T2Space H] {x y : X} {f g : G X → H}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ p : Path x y, f (cls p) = g (cls p)) :
    Set.EqOn f g (P x y) := P.ind (isClosed_eq hf hg) h

theorem gmap_eq_one_of_const (f : C(X, Y)) (c : Y) (hf : ∀ x, f x = c) (p : G X) : profinitePathMap f p = 1 := by
  have : profinitePathMap f = 1 := G.ext fun _ _ p => by
    rw [gmap_cls_eq_cls_map, cls_congr _ (Path.refl c) fun s => hf _, cls_refl]; rfl
  rw [this]; rfl

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H]

def gauge (e : G X →ₜ* H) (u : X → H) : G X →ₜ* H :=
  Hat.lift (PathGroupoidUniversalGroup.lift (fun x y p => u y * e (cls p) * (u x)⁻¹)
    (fun _ _ _ p q => by rw [cls_trans, map_mul]; group)
    (fun _ _ _ _ h => by rw [cls_hom h]))

theorem gauge_P (e : G X →ₜ* H) (u : X → H) {x y : X} {p : G X} (h : p ∈ P x y) :
    gauge e u p = u y * e p * (u x)⁻¹ :=
  P.eqOn (f := gauge e u) (g := fun p => u y * e p * (u x)⁻¹) (gauge e u).continuous
    ((continuous_const.mul e.continuous).mul continuous_const)
    (fun q => by rw [gauge, cls, Hat.lift_of, PathGroupoidUniversalGroup.lift_apply_ucls]; rfl) h
end

theorem fg_mk {I J : Type} (j : J ↪ I) (a : PlaneConfiguration I) : fg j (mk a) = mk (forgetConfiguration j a) := rfl

theorem fg_trans {I J L : Type} (k : L ↪ J) (j : J ↪ I) : fg (k.trans j) = (fg k).comp (fg j) := by
  ext ⟨a⟩; rfl

theorem fg_pt {I J K : Type} [Field K] (ι : K →+* ℂ) (j : J ↪ I) (a : I ↪ K) :
    fg j (pt ι a) = pt ι (j.trans a) := rfl

theorem fg_inc {I : Type} (a : PlaneConfiguration I) (z : PuncturedLine a) :
    fg Function.Embedding.some (inc a z) = mk a := rfl

end PadicSections.GrothendieckTeichmullerTheory
