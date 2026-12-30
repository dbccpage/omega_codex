import Gln.GaussianModel.Arakelov.Lattices.SheafRing

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Sheaf Function
open scoped ENNReal
variable [Ground] {ι κ V V' V'' : Type} [Finite ι] [Finite κ] [AddCommGroup V] [Module Tame V] [AddCommGroup V'] [Module Tame V'] [AddCommGroup V''] [Module Tame V'']

variable (V) in
def Pieces : Type := Big →ₗ[Tame] V deriving AddCommGroup

def Pieces.val : Pieces V ≃+ (Big →ₗ[Tame] V) := .refl _

theorem Pieces.ext {x y : Pieces V} (h : ∀ p, x.val p = y.val p) : x = y := val.injective (LinearMap.ext h)

instance : Module Arrows (Pieces V) where
  smul a x := Pieces.val.symm (x.val ∘ₗ a.val)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ x := Pieces.ext fun _ => map_add x.val ..
  zero_smul x := Pieces.ext fun _ => map_zero x.val

def lift : (V →ₗ[Tame] V') →+ Pieces V →ₗ[Arrows] Pieces V' :=
  .mk' (fun g => ⟨⟨fun x => Pieces.val.symm (g ∘ₗ x.val), fun _ _ => Pieces.ext fun _ => map_add g ..⟩, fun _ _ => rfl⟩) fun _ _ => rfl

def piece (X : L.Sheaf ι) : ((ι → Tame) →ₗ[Tame] V) →+ Pieces V := .mk' (fun f => Pieces.val.symm (f ∘ₗ proj X)) fun _ _ => rfl

def Pieces.on (x : Pieces V) (X : L.Sheaf ι) : (ι → Tame) →ₗ[Tame] V := x.val ∘ₗ inc X

variable (V) in
abbrev Lat := Submodule Arrows (Pieces V)

abbrev Lat.push (N : Lat V) (g : V →ₗ[Tame] V') : Lat V' := N.map (lift g)
abbrev Lat.pull (N : Lat V') (g : V →ₗ[Tame] V') : Lat V := N.comap (lift g)

variable {Y : L.Sheaf κ} {X F G : L.Sheaf ι} {m : Mat κ ι} {f f' : (ι → Tame) →ₗ[Tame] V} {g : V →ₗ[Tame] V'} {N P : Lat V} {N' : Lat V'} {x : Pieces V}
  {U U' : Submodule Tame V} {r : ℝ≥0∞}

@[simp] theorem lift_val (p) : (lift g x).val p = g (x.val p) := rfl
@[simp] theorem lift_id : lift (.id : V →ₗ[Tame] V) = .id := rfl
theorem lift_comp (g' : V' →ₗ[Tame] V'') (g : V →ₗ[Tame] V') : lift (g' ∘ₗ g) = lift g' ∘ₗ lift g := rfl
@[simp] theorem lift_piece : lift g (piece X f) = piece X (g ∘ₗ f) := rfl
theorem Lat.push_push (g' : V' →ₗ[Tame] V'') : (N.push g).push g' = N.push (g' ∘ₗ g) := (Submodule.map_comp ..).symm
@[simp] theorem ofIntMatrix_one : ofIntMatrix (M := V) (1 : Mat ι ι) = .id := LinearMap.ext (by simp)
theorem ofIntMatrix_comp {ν : Type} (n : Mat ν κ) : ofIntMatrix (M := V) (m.comp n) = ofIntMatrix m ∘ₗ ofIntMatrix n := LinearMap.ext (by simp)

theorem piece_congr (h : ∀ u ∈ vectors (sat X), f u = f' u) : piece X f = piece X f' := Pieces.ext fun p => h _ (proj_mem X p)

theorem piece_on {u} (h : u ∈ vectors (sat X)) : (piece X f).on X u = f u := congrArg f (proj_inc h)

theorem gen_smul (h : Into Y X m) (x : Pieces V) : gen Y X m • x = piece Y (x.on X ∘ₗ ofIntMatrix m) := Pieces.ext fun p => congrArg x.val (gen_apply h p)

theorem gen_piece (h : Into Y X m) : gen Y X m • piece X f = piece Y (f ∘ₗ ofIntMatrix m) := (gen_smul h _).trans (piece_congr fun _ k => piece_on (h.vectors k))

def Has (N : Lat V) (F : L.Sheaf ι) (f : (ι → Tame) →ₗ[Tame] V) : Prop := Colon N ⊤ (piece ⊤ f) F

theorem has_iff : Has N F f ↔ ∃ (κ : Type) (_ : Finite κ) (Y : L.Sheaf κ) (m : _), piece Y (f ∘ₗ ofIntMatrix m) ∈ N ∧ F ≤ Y.map m := by
  simp only [Has, Colon, Into.top, gen_piece, true_and]

theorem colon_iff : Colon N X x F ↔ F ≤ X ∧ Has N F (x.on X) := by
  have := Colon.gen_iff (N := N) (x := piece ⊤ (x.on X)) (G := F) (.top X (1 : Mat ι ι))
  rwa [gen_piece (.top X (1 : Mat ι ι)), ← gen_smul (.one X), Colon.gen_iff (.one X), Lin.Sub.map_one, and_iff_right_of_imp Colon.le] at this

theorem has_map {F} : Has N (F.map m) f ↔ Has N F (f ∘ₗ ofIntMatrix m) := by simp [Has, ← gen_piece (.top ⊤ m), Colon.gen_iff (.top ⊤ m)]

theorem has_pull : Has (N'.pull g) F f ↔ Has N' F (g ∘ₗ f) := .rfl

namespace Has
theorem anti (l : G ≤ F) (h : Has N F f) : Has N G f := Colon.anti l h
theorem mono (l : N ≤ P) (h : Has N F f) : Has P F f := Colon.mono l h
theorem sup (h : Has N F f) (k : Has N G f) : Has N (F ⊔ G) f := Colon.sup h k
theorem add (h : Has N F f) (k : Has N F f') : Has N F (f + f') := Colon.add h k
theorem neg (h : Has N F f) : Has N F (-f) := by simpa [Has, Colon] using h
theorem sub (h : Has N F f) (k : Has N F f') : Has N F (f - f') := sub_eq_add_neg f f' ▸ h.add k.neg
theorem of_mem (h : piece X f ∈ N) : Has N X f := has_iff.2 ⟨ι, ‹_›, X, 1, by simpa⟩
theorem push (h : Has N F f) (g : V →ₗ[Tame] V') : Has (N.push g) F (g ∘ₗ f) := has_pull.1 (h.mono (Submodule.le_comap_map ..))

theorem zero (h : ∀ u ∈ vectors (sat F), f u = 0) : Has N F f := of_mem (by simp [piece_congr (f' := 0) h])
theorem bot : Has N ⊥ f := zero (by simp)
theorem congr (h : Has N F f) (e : ∀ u ∈ vectors (sat F), f u = f' u) : Has N F f' := by simpa using h.sub (zero (f := f - f') (by simpa [sub_eq_zero]))

theorem sum {α : Type} {s : Finset α} {f : α → _} (h : ∀ a ∈ s, Has N F (f a)) : Has N F (∑ a ∈ s, f a) := Finset.sum_induction _ _ (fun _ _ => add) (zero (by simp)) h

theorem inf (h : Has N F f) (k : Has P F f) : Has (N ⊓ P) F f := by
  obtain ⟨_, _, Y, m, i, h, e⟩ := h
  have e : (Y ⊓ F.comap m).map m = F := by rw [Lin.Sub.map_inf_comap, inf_eq_right.2 e]
  obtain ⟨_, _, Z, n, j, k, l⟩ := (Colon.gen_iff i).2 ⟨inf_le_left, e.symm ▸ k⟩
  exact e ▸ ((Colon.gen_iff i).1 ((Colon.of_mem (N := N ⊓ P) j ⟨N.smul_mem _ h, k⟩).anti l)).2
end Has

theorem has_inf : Has (N ⊓ P) F f ↔ Has N F f ∧ Has P F f := ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.inf h.2⟩

namespace AdditiveSheafSize
variable (μ : AdditiveSheafSize)

def piece (F : L.Sheaf ι) (f : (ι → Tame) →ₗ[Tame] V) (P : Lat V) : ℝ≥0∞ := ⨅ (G) (_ : Has P G f), μ.of F G

theorem piece_le (h : Has P G f) : μ.piece F f P ≤ μ.of F G := iInf₂_le G h
theorem piece_mono (l : F ≤ G) : μ.piece F f P ≤ μ.piece G f P := iInf₂_mono fun _ _ => μ.mono l

theorem piece_map {F} : μ.piece (F.map m) f P = μ.piece F (f ∘ₗ ofIntMatrix m) P :=
  le_antisymm (le_iInf₂ fun _ h => (μ.piece_le (has_map.2 h)).trans (μ.map_le ..))
    (le_iInf₂ fun _ h => (μ.piece_le (has_map.1 (h.anti (Lin.Sub.map_le_iff.2 le_rfl)))).trans (μ.map_left ..).ge)

theorem piece_congr (e : ∀ u ∈ vectors (sat F), f u = f' u) : μ.piece F f P ≤ μ.piece F f' P := le_iInf₂ fun G h =>
  (μ.piece_le ((h.anti inf_le_right).congr fun u k => (e u (vectors_mono (sat.mono inf_le_left) k)).symm)).trans (μ.self_inf F G).le

theorem gauge_le (h : ∀ (ι : Type) [Finite ι] (X : L.Sheaf ι), ∀ x ∈ N, μ.piece X (x.on X) P ≤ r) : μ.gauge N P ≤ r :=
  μ.size_le fun ι _ X x k => le_trans (le_iInf₂ fun G g => iInf₂_le_of_le _ (colon_iff.2 ⟨inf_le_left, g.anti inf_le_right⟩) (μ.self_inf _ G).le) (h ι X x k)

theorem le_gauge (h : Has N F f) : μ.piece F f P ≤ μ.gauge N P := by
  obtain ⟨_, _, Y, m, i, k, e⟩ := h
  exact le_trans (le_iInf₂ fun G g => (μ.piece_le ((Colon.gen_iff i).1 g).2).trans ((μ.mono e).trans (μ.map_le ..))) (μ.le_size Y k)
end AdditiveSheafSize

theorem has_on (X : L.Sheaf ι) (h : x ∈ N) : Has N X (x.on X) := (colon_iff.1 (.self X h)).2

def Lat.LatticeInclusion₂ (N P : Lat V) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃F : L.Sheaf ι⦄ ⦃f⦄, Has N F f → Has P F f

theorem Lat.LatticeInclusion₂.gauge (h : N.LatticeInclusion₂ P) (μ : AdditiveSheafSize) : μ.gauge N P = 0 := le_zero_iff.1 (μ.gauge_le fun _ _ X _ k => (μ.piece_le (h (has_on X k))).trans (μ.self _).le)

def inside (U : Submodule Tame V) : Lat V := ⟨⟨⟨{x | ∀ p, x.val p ∈ U}, fun h k p => U.add_mem (h p) (k p)⟩, fun _ => U.zero_mem⟩, fun _ _ h _ => h _⟩

theorem mem_inside : x ∈ inside U ↔ ∀ p, x.val p ∈ U := .rfl
@[gcongr] theorem inside_mono (h : U' ≤ U) : inside U' ≤ inside U := fun _ k p => h (k p)
theorem inside_comap {U} : inside (U.comap g) = (inside U).pull g := rfl
theorem inside_inf : inside (U ⊓ U') = inside U ⊓ inside U' := Submodule.ext fun _ => forall_and
@[simp] theorem inside_top : inside (⊤ : Submodule Tame V) = ⊤ := top_unique fun _ _ _ => trivial
@[simp] theorem inside_bot : inside (⊥ : Submodule Tame V) = ⊥ := bot_unique fun _ h => Pieces.ext h

theorem inside_map : inside (U.map g) = (inside U).push g := by
  refine le_antisymm (fun x h => ?_) (Submodule.map_le_iff_le_comap.2 fun _ h p => Submodule.mem_map_of_mem (h p))
  obtain ⟨y, e⟩ := Module.projective_lifting_property _ (x.val.codRestrict _ h) (g.submoduleMap_surjective U)
  exact ⟨Pieces.val.symm (U.subtype ∘ₗ y), fun p => (y p).2, Pieces.ext fun p => congr(($e p).1)⟩

theorem inside_sup : inside (U ⊔ U') = inside U ⊔ inside U' := by
  rw [← U'.ker_mkQ, ← Submodule.comap_map_eq, inside_comap, inside_map, Lat.pull, Submodule.comap_map_eq, ← Submodule.comap_bot U'.mkQ, inside_comap, inside_bot]; rfl

theorem has_inside : Has (inside U) F f ↔ vectors (sat F) ≤ U.comap f := by
  refine ⟨fun h => ?_, fun h => .of_mem (mem_inside.2 fun p => h (proj_mem _ p))⟩
  obtain ⟨_, _, Y, m, k, e⟩ := has_iff.1 h
  grw [sat.mono e, Hom.map_map, vectors_map m (isBundle_sat Y)]
  exact Submodule.map_le_iff_le_comap.2 fun u i => (congrArg (· ∈ U) (piece_on (f := f ∘ₗ ofIntMatrix m) i)).mp (k (inc Y u))

variable (V) in
structure Sieve where
  maps {ι : Type} [Finite ι] : L.Sheaf ι → AddSubgroup ((ι → Tame) →ₗ[Tame] V)
  comp {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sheaf ι} {Y : L.Sheaf κ} {m : Mat κ ι} : Into Y X m → ∀ f ∈ maps X, f ∘ₗ ofIntMatrix m ∈ maps Y

theorem Sieve.exists_on (Q : Sieve V) (h : f ∈ Q.maps X) (Y : L.Sheaf κ) : ∃ f' ∈ Q.maps Y, ∀ u ∈ vectors (sat Y), (piece X f).on Y u = f' u :=
  have ⟨_, i, e⟩ := exists_overlap Y X
  ⟨_, Q.comp i f h, fun u k => congrArg f (e u k)⟩

def Sieve.lat (Q : Sieve V) : Lat V :=
  let H : AddSubgroup (Pieces V) :=
    { carrier := {x | ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sheaf ι), ∃ f ∈ Q.maps X, ∀ u ∈ vectors (sat X), x.on X u = f u}
      zero_mem' _ _ _ := ⟨0, zero_mem _, fun _ _ => rfl⟩
      add_mem' h k _ _ X := have ⟨_, p, e⟩ := h X; have ⟨_, q, d⟩ := k X; ⟨_, add_mem p q, fun u m => congr($(e u m) + $(d u m))⟩
      neg_mem' h _ _ X := have ⟨_, p, e⟩ := h X; ⟨_, neg_mem p, fun u m => congr(-$(e u m))⟩ }
  suffices ∀ a : Arrows, ∀ x ∈ H, a • x ∈ H from ⟨H.toAddSubmonoid, this⟩
  fun a => by
    refine Arrows.induction (fun X Y m i x h _ _ Z => ?_) (by simp) (by simp) (by simp +contextual [add_smul, add_mem]) (by simp +contextual [mul_smul]) a
    obtain ⟨f, p, e⟩ := h X
    rw [gen_smul i, piece_congr (f' := f ∘ₗ ofIntMatrix m) fun _ k => e _ (i.vectors k)]
    exact Q.exists_on (Q.comp i f p) Z

theorem Sieve.has (Q : Sieve V) (h : f ∈ Q.maps X) : Has Q.lat X f := .of_mem fun _ _ => Q.exists_on h

def ofSheaf (F : L.Sheaf ι) : Lat (ι → Tame) := Sieve.lat {
  maps X := { carrier := {f | ∃ m, Into X F m ∧ ofIntMatrix m = f}, zero_mem' := ⟨0, ⟨by simp⟩, LinearMap.ext (by simp)⟩
              add_mem' := fun ⟨m, h, e⟩ ⟨n, k, d⟩ => ⟨m + n, (gen_add h k).1, LinearMap.ext (by simp [← e, ← d])⟩
              neg_mem' := fun ⟨m, h, e⟩ => ⟨-m, ⟨by simpa using h.1⟩, LinearMap.ext (by simp [← e])⟩ }
  comp := fun i _ ⟨_, h, e⟩ => ⟨_, h.comp i, e ▸ ofIntMatrix_comp _⟩ }

theorem has_ofSheaf : Has (ofSheaf F) G .id ↔ G ≤ F := by
  refine ⟨fun h => ?_, fun l => Sieve.has _ ⟨1, ⟨by simpa⟩, ofIntMatrix_one⟩⟩
  obtain ⟨_, _, Y, m, k, l⟩ := has_iff.1 h
  obtain ⟨_, ⟨n, p, rfl⟩, e⟩ := k Y
  exact l.trans (Into.le ⟨fun y i => (eqOn_vectors (m := m) (m' := n)).1 (fun u i => (piece_on (f := ofIntMatrix m) i).symm.trans (e u i)) y i ▸ p.1 y i⟩)

theorem has_push_ofSheaf : Has ((ofSheaf F).push f) F f := (has_ofSheaf.2 le_rfl).push f

theorem AdditiveSheafSize.gauge_push (μ : AdditiveSheafSize) : μ.gauge ((ofSheaf F).push f) P = μ.piece F f P := by
  refine le_antisymm (μ.gauge_le ?_) (μ.le_gauge has_push_ofSheaf)
  rintro _ _ X _ ⟨x, h, rfl⟩
  obtain ⟨_, ⟨n, p, rfl⟩, e⟩ := h X
  grw [← μ.piece_mono p.le, μ.piece_map]
  exact μ.piece_congr fun u k => congrArg f (e u k)

theorem AdditiveSheafSize.gauge_ofSheaf (μ : AdditiveSheafSize) (F G : L.Sheaf ι) : μ.gauge (ofSheaf F) (ofSheaf G) = μ.of F G := by
  rw [← Submodule.map_id (ofSheaf F)]
  exact (μ.gauge_push (f := .id)).trans ((μ.piece_le (has_ofSheaf.2 le_rfl)).antisymm (le_iInf₂ fun _ h => μ.anti (has_ofSheaf.1 h)))

end Arakelov.Lattice
