import Gln.GaussianModel.Arakelov.Lattices.Defs
import Gln.GaussianModel.RationalPoints.Isotropic.GenericConstantMaps

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent GaussianCohomology Function
open Lin.Map (ofMat)
variable [Ground] {ι κ μ : Type} {X Y : L.Sub ι} {U V : Submodule Tame (ι → Tame)} {w : L.M}

def ev (w : L.M) : (ι → Tame) →+ ι → L.M := .mk' (fun u i => app (u i).val w) fun _ _ => rfl

theorem ev_apply (u : ι → Tame) (i) : ev w u i = app (u i).val w := rfl
@[simp] theorem ev_smul (a : Tame) (u : ι → Tame) : ev w (a • u) = ev (app a.val w) u := rfl
theorem mem_vectors {u} : u ∈ vectors X ↔ ∀ w, ev w u ∈ X := .rfl
theorem ev_ext {u v : ι → Tame} (h : ∀ w, ev w u = ev w v) : u = v := funext fun i => Tame.ext (app_ext fun w => congrFun (h w) i)

@[gcongr] theorem vectors_mono (h : X ≤ Y) : vectors X ≤ vectors Y := fun _ m w => h (m w)

def ofIntMatrix {M : Type} [AddCommGroup M] [Module Tame M] (m : Mat ι κ) : (ι → M) →ₗ[Tame] κ → M :=
  ⟨⟨m.app, by simp⟩, fun a u => funext (m.app_natural (DistribSMul.toAddMonoidHom M a) u)⟩

@[simp] theorem ofInts_apply {M : Type} [AddCommGroup M] [Module Tame M] (m : Mat ι κ) (u : ι → M) : ofIntMatrix m u = m.app u := rfl

@[simp] theorem ev_app (m : Mat ι κ) (u : ι → Tame) : ev w (m.app u) = m.app (ev w u) :=
  (funext (m.app_natural (AddMonoidHom.mk' (fun x : Tame => app x.val w) fun _ _ => rfl) u)).symm

variable [Finite ι] [Finite κ] [Finite μ]

@[simp] theorem vectors_inf : vectors (X ⊓ Y) = vectors X ⊓ vectors Y := by ext; simp [mem_vectors, forall_and]
@[simp] theorem vectors_top : vectors (⊤ : L.Sub ι) = ⊤ := by ext; simp [mem_vectors]
@[simp] theorem vectors_bot : vectors (⊥ : L.Sub ι) = ⊥ := bot_unique fun _ h => ev_ext (by simpa [mem_vectors] using h)

@[elab_as_elim] theorem ev_induction {p : (ι → L.M) → Prop} (ev : ∀ u w, p (ev w u)) (add : ∀ x y, p x → p y → p (x + y)) (x) : p x := by
  classical
  refine Pi.single_induction p x (ev 0 0) add fun i w => ?_
  convert ev (Pi.single i 1) w
  ext j; by_cases h : j = i <;> simp [ev_apply, h]

theorem map_ext {f g : L.Map ι κ} (h : ∀ u w, f (ev w u) = g (ev w u)) : f = g := Lin.Map.ext (ev_induction h (by simp +contextual))

theorem exists_mapOf (f : (ι → Tame) →ₗ[Tame] κ → Tame) : ∃ g : L.Map ι κ, Bdl.HasMap g ∧ ∀ u w, g (ev w u) = ev w (f u) := by
  classical
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  refine ⟨∑ i, ∑ j, .comp (ofMat (.extend fun _ => j)) ((toMap (f (Pi.single i 1) j).val).comp (ofMat (.pull fun _ => i))),
    .sum fun _ _ => .sum fun _ _ => .comp (.ofMat _) (.comp (Tame.bundle_hasMap_toMap _) (.ofMat _)), fun u w => ?_⟩
  conv_rhs => rw [pi_eq_sum_univ' u]
  ext j; simp [toMap_apply, ev_apply, Function.extend_def]

@[irreducible] def mapOf (f : (ι → Tame) →ₗ[Tame] κ → Tame) : L.Map ι κ := (exists_mapOf f).choose

variable (f : (ι → Tame) →ₗ[Tame] κ → Tame)

theorem bundle_hasMap_mapOf : Bdl.HasMap (mapOf f) := by unfold mapOf; exact (exists_mapOf f).choose_spec.1
@[simp] theorem mapOf_ev (u) : mapOf f (ev w u) = ev w (f u) := by unfold mapOf; exact (exists_mapOf f).choose_spec.2 u w
@[simp] theorem mapOf_ofIntMatrix (m : Mat ι κ) : mapOf (ofIntMatrix m) = ofMat m := map_ext (by simp)
theorem mapOf_comp (g : (κ → Tame) →ₗ[Tame] μ → Tame) : mapOf (g ∘ₗ f) = (mapOf g).comp (mapOf f) := map_ext (by simp)

theorem mapOf_apply [Fintype ι] [DecidableEq ι] (x j) : mapOf f x j = ∑ i, app (f (Pi.single i 1) j).val (x i) := by
  induction x using ev_induction with
  | ev u w => rw [mapOf_ev]; conv_lhs => rw [pi_eq_sum_univ' u]
              simp [ev_apply]
  | add x y a b => simp [a, b, Finset.sum_add_distrib]

theorem exists_linear {g : L.Map ι κ} (h : Bdl.HasMap g) : ∃ f, mapOf f = g := by
  classical
  have := Fintype.ofFinite ι
  have this (i j) : ∃ a : Tame, ∀ w, app a.val w = g (Pi.single i w) j :=
    ⟨.mk (toMap.symm (.comp (ofMat (.pull fun _ => j)) (g.comp (ofMat (.extend fun _ => i))))) (Class.HasMap.comp (.ofMat _) (h.comp (.ofMat _))), fun w => by
      change Lin.Map.comp (ofMat (.pull fun _ : Unit => j)) (g.comp (ofMat (.extend fun _ : Unit => i))) (fun _ => w) () = _
      simp only [Lin.Map.comp_apply, Lin.Map.ofMat_apply, Mat.pull_app]
      exact congrArg (g · j) (funext (by simp [Function.extend_def, Pi.single_apply, eq_comm]))⟩
  choose A e using this
  refine ⟨(Matrix.of A).vecMulLinear, Lin.Map.ext fun x => funext fun j => ?_⟩
  simp [mapOf_apply, e, ← Finset.sum_apply, ← map_sum g, Finset.univ_sum_single]

theorem exists_neutral_compl (X : L.Sub ι) : ∃ C, Neutral C ∧ IsCompl X C :=
  Galois.SubField.exists_isCompl_of_swaps (k := Integers.constants L) (Integers.hasPackings le_rfl) (fun g S c f ι _ X _ ε p => by
    obtain ⟨θ, k, u, l, e⟩ := QuaternionForms.Global.exchanges_constants L {⟨X⟩} (Set.subset_univ _) (Set.countable_singleton _) g S c f
    exact ⟨θ.graph, k, Op.lies_iff.1 l, Op.isPacking_graph.2 u, (dist_eq_zero.2 (e _ rfl)).trans_lt p⟩) X

theorem exists_section {Γ : L.Sub (ι ⊕ κ)} (b : Bdl Γ) : ∃ f, ∀ x y, Γ.Rel x y → Γ.Rel x (mapOf f x) := by
  obtain ⟨C, n, c⟩ := exists_neutral_compl (Γ.map .fst)
  obtain ⟨D, m, d⟩ := exists_neutral_compl (Γ.comap .inr)
  have step {x y} (r : Γ.Rel x y) : ∃ z ∈ D, Γ.Rel x z := by
    obtain ⟨a, p, z, q, rfl⟩ := Lin.Sub.mem_sup.1 (d.sup_eq_top.ge (Lin.Sub.mem_top (x := y)))
    exact ⟨z, q, by simpa using r.sub (show Γ.Rel 0 a by simpa [Lin.Sub.Rel] using p)⟩
  obtain ⟨Δ, k, e⟩ : ∃ Δ : L.Sub (ι ⊕ κ), Bdl Δ ∧ ∀ x y, Δ.Rel x y ↔ ∃ a, x - a ∈ C ∧ Γ.Rel a y ∧ y ∈ D :=
    ⟨(Γ ⊓ D.comap .snd).relComp (C.comap (.fst - .snd)), Bdl.relComp (Bdl.inf b (Bdl.comap m.1)) (Bdl.comap n.1), fun x y => by
      rw [Lin.Sub.rel_relComp]; simp [Lin.Sub.Rel]⟩
  obtain ⟨g, rfl⟩ : ∃ g : L.Map ι κ, g.graph = Δ := by
    refine ⟨_, Lin.Map.graph_ofGraph _ (top_unique fun x h => ?_) (bot_unique fun y h => ?_)⟩
    · obtain ⟨a, p, z, q, rfl⟩ := Lin.Sub.mem_sup.1 (c.sup_eq_top.ge h)
      obtain ⟨y, s, t⟩ := step (Lin.Sub.mem_map_fst.1 p).choose_spec
      exact Lin.Sub.mem_map_fst.2 ⟨y, (e ..).2 ⟨a, by simpa, t, s⟩⟩
    · obtain ⟨a, p, q, r⟩ := (e 0 y).1 (by simpa [Lin.Sub.Rel] using h)
      obtain rfl : a = 0 := Lin.Sub.mem_bot.1 (c.inf_eq_bot.le ⟨Lin.Sub.mem_map_fst.2 ⟨_, q⟩, by simpa using p⟩)
      exact d.inf_eq_bot.le ⟨by simpa [Lin.Sub.Rel] using q, r⟩
  obtain ⟨f, rfl⟩ := exists_linear k
  exact ⟨f, fun x y r => have ⟨z, p, q⟩ := step r; Lin.Map.rel_graph.1 ((e x z).2 ⟨x, by simp, q, p⟩) ▸ q⟩

@[simp] theorem vectors_preimage (Z) : vectors ((mapOf f).preimage Z) = (vectors Z).comap f := by ext; simp [mem_vectors]

theorem vectors_image (b : Bdl X) : vectors ((mapOf f).image X) = (vectors X).map f := by
  refine le_antisymm (fun u h => ?_) (Submodule.map_le_iff_le_comap.2 fun u h w => Lin.Map.mem_image.2 ⟨_, h w, mapOf_ev f u⟩)
  obtain ⟨g, e⟩ := exists_section (Bdl.inf (Bdl.relSymm (bundle_hasMap_mapOf f)) (Bdl.comap (f := .snd) b))
  have this (w) : ev w (f (g u)) = ev w u ∧ ev w (g u) ∈ X := by
    obtain ⟨x, p, q⟩ := Lin.Map.mem_image.1 (mem_vectors.1 h w)
    have t := e (ev w u) x ⟨Lin.Sub.rel_relSymm.2 (Lin.Map.rel_graph.2 q), by simpa⟩
    exact ⟨by simpa using Lin.Sub.rel_relSymm.1 t.1, by simpa using t.2⟩
  exact ⟨g u, fun w => (this w).2, ev_ext fun w => (this w).1⟩

theorem exists_range (b : Bdl X) : ∃ f : Module.End Tame (ι → Tame), (mapOf f).range = X := by
  obtain ⟨C, n, c⟩ := exists_neutral_compl X
  obtain ⟨f, e⟩ := exists_section (Bdl.inf (Bdl.comap (f := .snd) b) (Bdl.comap (f := .fst - .snd) n.1))
  have this (x) : mapOf f x ∈ X ∧ x - mapOf f x ∈ C := by
    obtain ⟨a, p, z, q, rfl⟩ := Lin.Sub.mem_sup.1 (c.sup_eq_top.ge (Lin.Sub.mem_top (x := x)))
    simpa [Lin.Sub.Rel, -Pi.add_apply] using e (a + z) a (by simpa [Lin.Sub.Rel, p, -Pi.add_apply])
  exact ⟨f, le_antisymm (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (this x).1) fun x h =>
    Lin.Map.mem_image.2 ⟨x, trivial, (sub_eq_zero.1 (Lin.Sub.mem_bot.1 (c.inf_eq_bot.le (Lin.Sub.mem_inf.2 ⟨sub_mem h (this x).1, (this x).2⟩)))).symm⟩⟩

theorem fg_vectors (b : Bdl X) : (vectors X).FG := by
  obtain ⟨f, rfl⟩ := exists_range b
  rw [vectors_image f Bdl.top, vectors_top]; exact Module.Finite.fg_top.map f

theorem vectors_le_iff (b : Bdl X) : vectors X ≤ vectors Y ↔ X ≤ Y := by
  refine ⟨fun h => ?_, vectors_mono⟩
  obtain ⟨f, rfl⟩ := exists_range b
  rw [vectors_image f Bdl.top, Submodule.map_le_iff_le_comap, ← vectors_preimage] at h
  exact Lin.Map.image_le_iff.2 fun x _ => ev_induction (fun u => mem_vectors.1 (h (by simp))) (fun _ _ => add_mem) x

@[simp] theorem bundle_space (U : Submodule Tame (ι → Tame)) : Bdl (space U) := by unfold space; split_ifs with h; exacts [h.choose_spec.1, Bdl.bot]

theorem vectors_space (h : U.FG) : vectors (space U) = U := by
  obtain ⟨n, f, rfl⟩ := (Submodule.fg_iff_exists_fin_linearMap ..).1 h
  have : ∃ X, Bdl X ∧ vectors X = f.range := ⟨_, (bundle_hasMap_mapOf f).image Bdl.top, by simp [vectors_image]⟩
  rw [space, dite_eq_left this, this.choose_spec.2]

@[simp] theorem space_vectors (b : Bdl X) : space (vectors X) = X :=
  have := vectors_space (fg_vectors b)
  le_antisymm ((vectors_le_iff (bundle_space _)).1 this.le) ((vectors_le_iff b).1 this.ge)

theorem exists_vectors (h : U.FG) : ∃ X, Bdl X ∧ vectors X = U := ⟨_, bundle_space U, vectors_space h⟩

theorem vectors_map (m : Mat ι κ) (b : Bdl X) : vectors (X.map m) = (vectors X).map (ofIntMatrix m) := by simp [← vectors_image _ b]
theorem vectors_comap (m : Mat κ ι) : vectors (X.comap m) = (vectors X).comap (ofIntMatrix m) := by simp [← vectors_preimage]

theorem vectors_sup (a : Bdl X) (b : Bdl Y) : vectors (X ⊔ Y) = vectors X ⊔ vectors Y := by
  obtain ⟨Z, -, e⟩ := exists_vectors ((fg_vectors a).sup (fg_vectors b))
  exact le_antisymm (e ▸ vectors_mono (sup_le ((vectors_le_iff a).1 (e ▸ le_sup_left)) ((vectors_le_iff b).1 (e ▸ le_sup_right))))
    (sup_le (vectors_mono le_sup_left) (vectors_mono le_sup_right))

@[simp] theorem space_bot : space (⊥ : Submodule Tame (ι → Tame)) = ⊥ := by rw [← vectors_bot, space_vectors Bdl.bot]
@[simp] theorem space_top : space (⊤ : Submodule Tame (ι → Tame)) = ⊤ := by rw [← vectors_top, space_vectors Bdl.top]

theorem space_map (h : U.FG) : space (U.map f) = (mapOf f).image (space U) := by
  rw [← space_vectors ((bundle_hasMap_mapOf f).image (bundle_space U)), vectors_image _ (bundle_space U), vectors_space h]

theorem space_comap {V} (h : Submodule.FG V) : space (V.comap f) = (mapOf f).preimage (space V) := by
  rw [← space_vectors ((bundle_hasMap_mapOf f).preimage (bundle_space V)), vectors_preimage, vectors_space h]

theorem space_sup (h : U.FG) (k : V.FG) : space (U ⊔ V) = space U ⊔ space V := by
  rw [← space_vectors (Bdl.sup (bundle_space U) (bundle_space V)), vectors_sup (bundle_space U) (bundle_space V), vectors_space h, vectors_space k]

theorem space_inf (h : U.FG) (k : V.FG) : space (U ⊓ V) = space U ⊓ space V := by
  rw [← space_vectors (Bdl.inf (bundle_space U) (bundle_space V)), vectors_inf, vectors_space h, vectors_space k]

theorem space_le_iff (h : U.FG) : space U ≤ X ↔ U ≤ vectors X := by rw [← vectors_le_iff (bundle_space U), vectors_space h]

instance : RegularRing Tame := ⟨fun x => by
  obtain ⟨f, e⟩ := exists_section (Bdl.relSymm x.bundle_hasMap_toMap)
  refine ⟨f (Pi.single () 1) (), Tame.ext (app_ext fun w => ?_)⟩
  simpa [toMap_apply, mapOf_apply, funext_iff] using e (toMap x.val fun _ => w) (fun _ => w) (by simp)⟩

end Arakelov.Lattice
