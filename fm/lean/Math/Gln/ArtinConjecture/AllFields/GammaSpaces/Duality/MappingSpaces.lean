import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.Cells
import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.MappingSpace
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.LongExactSequence
open CategoryTheory Limits Opposite Simplicial MonoidalCategory ArtinAllFields.Tr
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual
unseal SimplexCategory.Hom

variable {A S : Type} [CommGroup A] [MulAction A S] {m n : SimplexCategoryᵒᵖ} {K : FinPt} {k : ℕ} {X Y : Space A} {R : Action SimplicialGammaGroup A}

abbrev spaceAct (X : Space A) (n) : MulAction A (X.V.obj n) := inferInstance
local instance cellsAct : MulAction A ((cells A S k).V.obj n) := spaceAct (cells A S k) n
local instance skAct : MulAction A ((sk k (cells A S k)).V.obj n) := spaceAct (sk k (cells A S k)) n

open Moore CartesianMonoidalCategory in
lemma surj_boundary (G : SimplicialGammaGroup) (h : Fill ((level K).obj (ofGrp.obj G)) k) (n : ℕ) :
    Function.Surjective (((groupLevel K).map ((mapGrpRes (A := ⊥) (A' := ⊥) (SSet.boundary k).ι fun _ _ h => h).app G)).app (op ⦋n⦌)) := by
  refine fun y => mem_range _ (fun m y hy => ?_) y fun v => ?_
  · have hy := (trivOn_mappingSimplicialGroup_iff (G := (groupLevel K).obj G) y).1 hy
    have := lift_anodyne (toOne ((groupLevel K).obj G)) (fun _ _ => ⟨1, rfl⟩)
      (SSet.anodyneExtensions_unionProd_ι' (SSet.horn (m + 1) 0) (SSet.boundary k) (SSet.anodyneExtensions.horn_ι _))
    obtain ⟨ψ, -, h2⟩ := ext_lift (Δ[m + 1] ◁ (SSet.boundary k).ι) (fun _ => Function.injective_id.prodMap Subtype.val_injective)
      ((SSet.horn (m + 1) 0).preimage (fst _ _)) ((SSet.horn (m + 1) 0).unionProd (SSet.boundary k)) (by
        rintro l ⟨a, b⟩
        exact mem_union.trans <| or_congr Iff.rfl ⟨fun h => ⟨(a, ⟨b, h⟩), rfl⟩, fun ⟨c, h⟩ => (show c.2.1 = b from congrArg Prod.snd h) ▸ c.2.2⟩)
      (G := (groupLevel K).obj G) y (fun l x hx => hy l x.1 hx x.2) (toOne _) rfl
    exact ⟨⟨ψ.1, ψ.2.1, fun _ _ => False.elim⟩, Maps.ext h2⟩
  · generalize ((groupLevel K).obj _).map v.op y = y
    obtain ⟨g, hg⟩ := h (lift (SSet.const (SSet.stdSimplex.const 0 0 _)) (𝟙 _) ≫ Maps.toHom y)
    exact ⟨Maps.ofHom (G := (groupLevel K).obj G) (snd _ _ ≫ g) fun _ _ => False.elim, Maps.ext fun l b =>
      (congrArg (·.app l b.2) hg).trans (congrArg (a₂ := b) (y.1 l) (Prod.ext (pt_eq _ _) (by rfl)))⟩

lemma exists_cellMap (r : Reps A S) (f : r.J → ∀ m, (n ⟶ m) → (op ⦋k⦌ ⟶ m) → GammaElement (un.obj R).V m K)
    (h : ∀ j m l (θ : m ⟶ l) α β, fc θ (f j m α β) = f j l (α ≫ θ) (β ≫ θ)) :
    ∃ φ : GammaElement (un.obj (maps (cells A S k) R ⊥)).V n K, ∀ j m α β, val φ α (r.rep j, β) = f j m α β := by
  obtain ⟨F, h1, h2⟩ := r.extend (fun a j => a • f j) 1
  refine ⟨ofVal (fun m α x => F x.1 m α x.2) ?_ ?_ ?_, fun j m α β => ?_⟩
  · rintro m l θ α ⟨s, β⟩
    change fc θ (F s m α β) = F s l (α ≫ θ) (β ≫ θ)
    rcases r.cases s with hs | ⟨a, j, rfl⟩ <;> simp [*]
  · rintro m α b ⟨s, β⟩
    change F (b • s) m α β = b • F s m α β
    rcases r.cases s with hs | ⟨a, j, rfl⟩
    · simp [h2 _ hs, h2 _ (hs.smul b)]
    · simp [smul_smul, h1]
  · intro m α x hx
    simp [h2 x.1 ((hx.resolve_right id).map (fun x : (cells A S k).V.obj m => x.1) fun _ _ => rfl)]
  · have := h1 1 j
    rw [one_smul, one_smul] at this
    rw [← this]; rfl

lemma cell_ext (r : Reps A S) {φ ψ : GammaElement (un.obj (maps (cells A S k) R ⊥)).V n K}
    (h : ∀ j m (α : n ⟶ m) β, val φ α (r.rep j, β) = val ψ α (r.rep j, β)) : φ = ψ := val_ext fun m α ⟨s, β⟩ => by
  rcases r.cases s with hs | ⟨a, j, rfl⟩
  · have := hs.map (T := (cells A S k).V.obj m) (fun s => (s, β)) fun _ _ => rfl
    rw [val_eq_one _ _ _ (.inl this), val_eq_one _ _ _ (.inl this)]
  · exact (val_smul φ α (r.rep j, β) a).trans ((congrArg _ (h ..)).trans (val_smul ψ α (r.rep j, β) a).symm)

lemma surj_cells (h : ∀ K, Fill ((level K).obj (un.obj R).V) k) : Surj (un.map (res R (skι k (cells A S k)))).hom := by
  rintro ⟨⟨n⟩⟩ K φ
  obtain ⟨r⟩ := nonempty_reps A S
  have bd {m} (s : S) (β : op ⦋k⦌ ⟶ m) : dm (cells A S k).V (s, β) < k ↔ Moore.sx β.unop ∈ (SSet.boundary k).obj m :=
    (dm_cells_lt_iff_not_epi _).trans SimplexCategory.epi_iff_surjective.not
  choose ψ hψ using fun j => surj_boundary R.V (h K) n
    ⟨fun m b => val φ b.1.down.op ⟨(r.rep j, b.2.1.down.op), (bd _ _).2 b.2.2⟩,
      fun m l θ b => (simplicialOp_val φ b.1.down.op ⟨(r.rep j, b.2.1.down.op), (bd _ _).2 b.2.2⟩ θ).symm, fun _ _ => False.elim⟩
  obtain ⟨ξ, hξ⟩ := exists_cellMap (R := R) (K := K) (n := op ⦋n⦌) (k := k) r (fun j m α β => (ψ j).1 m (Moore.sx α.unop, Moore.sx β.unop))
    fun j m l θ α β => ((ψ j).2.1 m l θ (Moore.sx α.unop, Moore.sx β.unop)).symm
  refine ⟨ξ, val_ext fun m α ⟨⟨s, β⟩, hx⟩ => ?_⟩
  let pt (t : S) : (sk k (cells A S k)).V.obj m := ⟨(t, β), (bd _ _).2 ((bd _ _).1 hx)⟩
  change val _ α (pt s) = val φ α (pt s)
  rcases r.cases s with hs | ⟨a, j, e⟩
  · have := hs.map pt fun _ _ => rfl
    rw [val_eq_one _ _ _ (.inl this), val_eq_one _ _ _ (.inl this)]
  · rw [show pt s = a • pt (r.rep j) from congrArg pt e.symm, val_smul, val_smul, val_res]
    exact congrArg _ ((hξ j m α β).trans (congrArg (·.1 m (Moore.sx α.unop, ⟨_, (bd _ _).1 hx⟩)) (hψ j)))

variable {u : Y ⟶ X}

lemma Attach.glue (hu : Attach k u) {U} (ψ : GammaElement (un.obj (maps Y R U)).V n K) (φ : GammaElement (un.obj (maps (sk k X) R ⊥)).V n K)
    (h : ∀ m (α : n ⟶ m) y h, val ψ α y = val φ α ⟨u.hom.app m y, h⟩) : ∃ ξ : GammaElement (un.obj (maps X R ⊥)).V n K,
      (∀ m (α : n ⟶ m) (x : (sk k X).V.obj m), val ξ α x.1 = val φ α x) ∧ ∀ m (α : n ⟶ m) y, val ξ α (u.hom.app m y) = val ψ α y := by
  have (m) (α : n ⟶ m) (x : X.V.obj m) : ∃ v, (∀ h, v = val φ α ⟨x, h⟩) ∧ ∀ y, u.hom.app m y = x → v = val ψ α y := by
    by_cases hx : dm _ x < k
    · exact ⟨val φ α ⟨x, hx⟩, fun _ => rfl, by rintro y rfl; exact (h ..).symm⟩
    · obtain ⟨y, rfl⟩ := (hu.surj x).resolve_left hx
      exact ⟨val ψ α y, fun h => (hx h).elim, fun y' e => by rw [hu.inj y y' e.symm hx]⟩
  choose F h1 h2 using this
  have h2 (m α y) := h2 m α _ y rfl
  refine ⟨ofVal F (fun m l θ α x => ?_) (fun m α a x => ?_) fun m α x hs => ?_, fun m α x => h1 m α x.1 x.2, h2⟩
  · rcases hu.surj x with hx | ⟨y, rfl⟩
    · rw [h1 _ _ _ hx, simplicialOp_val]; exact (h1 ..).symm
    · rw [← NatTrans.naturality_apply, h2, h2, simplicialOp_val]
  · rcases hu.surj x with hx | ⟨y, rfl⟩
    · rw [h1 _ _ _ hx, ← val_smul]; exact h1 ..
    · rw [← hom_smul, h2, h2, val_smul]
  · obtain ⟨a, ha, e⟩ := hs.resolve_right id
    by_cases hx : dm _ x < k
    · exact (h1 _ _ _ hx).trans (val_eq_one _ _ _ (.inl ⟨a, ha, Subtype.ext e⟩))
    · obtain ⟨y, rfl⟩ := (hu.surj x).resolve_left hx
      exact (h2 ..).trans (val_eq_one _ _ _ (.inl ⟨a, ha, (hu.inj _ _ ((hom_smul ..).trans e).symm hx).symm⟩))

lemma Attach.onto (hu : Attach k u) (h : Surj (un.map (res R (skι k Y))).hom) : Surj (un.map (res R (skι k X))).hom := by
  intro n K φ
  let v : sk k Y ⟶ sk k X := homMk (fun m y => ⟨u.hom.app m y.1, (dm_app_le _ _).trans_lt y.2⟩)
    (fun θ y => Subtype.ext (NatTrans.naturality_apply u.hom θ y.1)) fun _ a y => Subtype.ext (hom_smul u a y.1)
  obtain ⟨ψ, hψ⟩ := h n K (ap (un.map (res R v)).hom φ)
  obtain ⟨ξ, h1, -⟩ := hu.glue ψ φ fun m α y hy => congrArg (val (X := sk k Y) · α ⟨y, hu.low y hy⟩) hψ
  exact ⟨ξ, val_ext h1⟩

variable (k X) in
def low (n) : Set (X.V.obj n) := {x | dm X.V x < k}

lemma low_map (u : Y ⟶ X) : ∀ n, ∀ y ∈ low k Y n, u.hom.app n y ∈ low k X n := fun _ _ h => (dm_app_le _ _).trans_lt h

lemma exists_rel (ξ : GammaElement (un.obj (maps X R ⊥)).V n K) (h : ∀ m (α : n ⟶ m), ∀ x ∈ low k X m, val ξ α x = 1) :
    ∃ φ, ap (un.map (res' (U := low k X) (U' := ⊥) R (𝟙 X) fun _ _ => False.elim)).hom φ = ξ :=
  ⟨ofVal (fun _ => val ξ) (by simp) (by simp) fun m α x e => e.elim (fun e => val_eq_one _ _ _ (.inl e)) (h m α x), rfl⟩

lemma Attach.isIso (hu : Attach k u) (R : Action SimplicialGammaGroup A) : IsIso (un.map (res' R u (low_map (k := k) u))).hom := by
  refine Inj.isIso (fun n K φ ψ h => val_ext fun m α x => ?_) fun n K ψ => ?_
  · rcases hu.surj x with hx | ⟨y, rfl⟩
    · rw [val_eq_one _ _ _ (.inr hx), val_eq_one _ _ _ (.inr hx)]
    · exact congrArg (val · α y) h
  · obtain ⟨ξ, h1, h2⟩ := hu.glue ψ 1 fun m α y hy => val_eq_one _ _ _ (.inr (hu.low y hy))
    obtain ⟨φ, rfl⟩ := exists_rel (k := k) ξ fun m α x hx => h1 m α ⟨x, hx⟩
    exact ⟨φ, val_ext h2⟩

variable (k R) in
def corner (s : S) : un.obj (maps (cells A S k) R ⊥) ⟶ un.obj R where
  hom := mkHom _ _ (fun {n _} φ => val φ (𝟙 _) (s, (SimplexCategory.const n.unop ⦋k⦌ 0).op))
    (fun {m _ _} θ φ => (simplicialOp_val φ (𝟙 _) (s, (SimplexCategory.const m.unop ⦋k⦌ 0).op) θ).symm) fun _ _ => rfl
  comm _ := rfl

def mkHtpy {E E' : GSp} {f g : E ⟶ E'} (h : ∀ {n K}, (Fin (n.unop.len + 1) →o Bool) → GammaElement E n K → GammaElement E' n K)
    (h₁ : ∀ {m n K} (θ : m ⟶ n) t (x : GammaElement E m K), fc θ (h t x) = h (t.comp θ.unop.toOrderHom) (fc θ x))
    (h₂ : ∀ {n K L} (u : K ⟶ L) t (x : GammaElement E n K), h t (gm u x) = gm u (h t x))
    (h₃ : ∀ n K (x : GammaElement E n K), h (OrderHom.const _ false) x = ap f x) (h₄ : ∀ n K (x : GammaElement E n K), h (OrderHom.const _ true) x = ap g x) :
    SimplicialObjectHomotopy f g where
  h n t := { app K := ↾(@h n K t), naturality _ _ u := ConcreteCategory.hom_ext _ _ (h₂ u t) }
  nat θ t := GammaSet₂.hom_ext fun _ => h₁ θ t
  h₀ n := GammaSet₂.hom_ext (h₃ n)
  h₁ n := GammaSet₂.hom_ext (h₄ n)

variable (k R) in
lemma exists_corners (Λ : Type) [CommRing Λ] (r : Reps A S) : ∃ f : (un.obj (maps (cells A S k) R ⊥)).V ⟶ (pi r.J).obj fun _ => (un.obj R).V,
    IsEqv Λ f ∧ ∀ j, f ≫ piProj _ j = (corner k R (r.rep j)).hom := by
  choose s hs using fun n K (x : r.J → GammaElement (un.obj R).V n K) => exists_cellMap (k := k) r (fun j _ α _ => fc α (x j)) (by simp)
  let sq {m} (t : Fin (m.unop.len + 1) →o Bool) (x : (cells A S k).V.obj m) : (cells A S k).V.obj m :=
    (x.1, (Formal.squash t (Moore.sx x.2.unop)).down.op)
  refine ⟨mkHom _ _ (fun φ j => ap (corner k R (r.rep j)).hom φ) (fun _ _ => funext fun _ => app_simplicialOp ..) fun _ _ => rfl, ?_, fun _ => rfl⟩
  refine SimplicialObjectHomotopy.isEqv Λ (mkHom _ _ (s _ _) (fun θ x => cell_ext r fun j m α β => ?_) fun u x => cell_ext r fun j m α β => ?_)
    (ap_ext fun n K x => funext fun j => (hs n K x j n (𝟙 _) _).trans (simplicialOp_id _)) ?_
  · exact (hs ..).trans ((fc_fc_eq_fc_comp (E := (un.obj R).V) θ α (x j)).trans (hs _ _ x j m (θ ≫ α) β).symm)
  · exact (hs ..).trans ((fc_gm_comm (E := (un.obj R).V) α u (x j)).trans (congrArg (gm u) (hs _ _ x j m α β).symm))
  exact mkHtpy (fun t φ => ofVal (fun m α x => val φ α (sq (t.comp α.unop.toOrderHom) x)) (fun _ _ _ _ _ => simplicialOp_val ..)
      (fun m α a x => val_smul φ α (sq _ x) a) fun m α x h => val_eq_one _ _ _ (.inl ((h.resolve_right id).map (sq _) fun _ _ => rfl)))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun n K φ => cell_ext r fun j m α β => ((hs ..).trans (simplicialOp_val φ (𝟙 _) _ α)).symm) fun _ _ _ => rfl

end ArtinAllFields.GammaSpaceModel.Dual
