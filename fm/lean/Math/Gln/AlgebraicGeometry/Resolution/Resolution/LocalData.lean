import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Resolution.StrongResolution
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

section BlowupSeqAux

variable {X : Scheme.{u}}

theorem BlowupSeq.down_refl (s : BlowupSeq X) (i : ℕ) :
    s.down (le_refl i) = 𝟙 (s.obj i) := by
  rw [s.down_def]
  simp

def BlowupSeq.transportIso (s : BlowupSeq X) {i j : ℕ} (h : i = j) : s.obj i ≅ s.obj j :=
  eqToIso (congrArg s.obj h)

theorem BlowupSeq.transportIso_hom_structMap (s : BlowupSeq X) {i j : ℕ} (h : i = j) :
    (s.transportIso h).hom ≫ s.structMap j = s.structMap i := by
  subst h
  simp [BlowupSeq.transportIso]

end BlowupSeqAux

structure LocalSeqComparison {S T : Scheme.{u}} (φ : T ⟶ S) (s' : BlowupSeq T)
    (s : BlowupSeq S) where
  reindex : ℕ → ℕ
  iso : ∀ i : ℕ, i ≤ s'.length →
    (s'.obj i ≅ (pullback φ (s.structMap (reindex i)) : Scheme.{u}))
  reindex_length : reindex s'.length = s.length
  retention : ∀ i : ℕ, i < s.length →
    ((∃ j : ℕ, ∃ _ : j < s'.length, reindex j = i) ↔
      ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structMap i))).support)
  iso_hom_fst : ∀ (i : ℕ) (h : i ≤ s'.length),
    (iso i h).hom ≫ pullback.fst φ (s.structMap (reindex i)) = s'.structMap i
  center_eq : ∀ (i : ℕ) (h : i < s'.length),
    s'.center i =
      (s.center (reindex i)).comap
        ((iso i h.le).hom ≫ pullback.snd φ (s.structMap (reindex i)))

theorem nonempty_localSeqComparison {S T : Scheme.{u}} (φ : T ⟶ S) (s' : BlowupSeq T)
    (s : BlowupSeq S) (h : IsPullbackSeq φ s' s) : Nonempty (LocalSeqComparison φ s' s) := by
  unfold IsPullbackSeq at h
  obtain ⟨r, e, hlt, hmono, hlen, hret, hfst, hblow, descentField1⟩ := h
  have hret' : ∀ i : ℕ, i < s.length →
      ((∃ j : ℕ, ∃ _ : j < s'.length, r j = i) ↔
        ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structMap i))).support) := by
    intro i hi
    refine ⟨fun hj => (hret i hi).2 ?_, fun hx => ?_⟩
    · obtain ⟨j, hj1, hj2⟩ := hj
      exact ⟨j, hj1, hj2⟩
    · obtain ⟨j, hj1, hj2⟩ := (hret i hi).1 hx
      exact ⟨j, hj1, hj2⟩
  exact ⟨⟨r, e, hlen, hret', hfst, descentField1⟩⟩

structure LocalData (k : Type u) [instFieldk : Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (s : BlowupSeq X) where
  cover : Scheme.OpenCover.{u, u} X
  seq : ∀ i : cover.I₀, BlowupSeq (cover.X i)
  isPullback : ∀ i : cover.I₀, IsPullbackSeq (cover.f i) (seq i) s
  finiteType : ∀ i : cover.I₀, LocallyOfFiniteType (cover.f i ≫ f)
  isResolution : ∀ i : cover.I₀,
    @IsStrongResolution k instFieldk (cover.X i) (cover.f i ≫ f) (finiteType i) (seq i)

attribute [instance] LocalData.finiteType

namespace LocalData

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSeq X}

def comparison (d : LocalData k f s) (i : d.cover.I₀) :
    LocalSeqComparison (d.cover.f i) (d.seq i) s :=
  (nonempty_localSeqComparison (d.cover.f i) (d.seq i) s (d.isPullback i)).some

def reindex (d : LocalData k f s) (i : d.cover.I₀) : ℕ → ℕ := (d.comparison i).reindex

def chartIso (d : LocalData k f s) (i : d.cover.I₀) (j : ℕ) (hj : j ≤ (d.seq i).length) :
    ((d.seq i).obj j ≅ (pullback (d.cover.f i) (s.structMap (d.reindex i j)) : Scheme.{u})) :=
  (d.comparison i).iso j hj

theorem reindex_length (d : LocalData k f s) (i : d.cover.I₀) :
    d.reindex i (d.seq i).length = s.length :=
  (d.comparison i).reindex_length

theorem chartIso_hom_fst (d : LocalData k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j ≤ (d.seq i).length) :
    (d.chartIso i j hj).hom ≫ pullback.fst (d.cover.f i) (s.structMap (d.reindex i j))
      = (d.seq i).structMap j :=
  (d.comparison i).iso_hom_fst j hj

theorem center_chartIso (d : LocalData k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j < (d.seq i).length) :
    (d.seq i).center j =
      (s.center (d.reindex i j)).comap
        ((d.chartIso i j hj.le).hom ≫
          pullback.snd (d.cover.f i) (s.structMap (d.reindex i j))) :=
  (d.comparison i).center_eq j hj

theorem reindex_retention (d : LocalData k f s) (i : d.cover.I₀) (j : ℕ) (hj : j < s.length) :
    ((∃ l : ℕ, ∃ _ : l < (d.seq i).length, d.reindex i l = j) ↔
      ∃ x, x ∈ ((s.center j).comap (pullback.snd (d.cover.f i) (s.structMap j))).support) :=
  (d.comparison i).retention j hj

theorem topPullback_eq (d : LocalData k f s) (i : d.cover.I₀) :
    (pullback (d.cover.f i) (s.structMap (d.reindex i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) s.topMap : Scheme.{u}) := by
  have h1 : (pullback (d.cover.f i) (s.structMap (d.reindex i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) (s.structMap s.length) : Scheme.{u}) :=
    congrArg (fun n : ℕ => (pullback (d.cover.f i) (s.structMap n) : Scheme.{u}))
      (d.reindex_length i)
  have h2 : (pullback (d.cover.f i) (s.structMap s.length) : Scheme.{u})
      = (pullback (d.cover.f i) s.topMap : Scheme.{u}) :=
    congrArg (fun g : s.top ⟶ X => (pullback (d.cover.f i) g : Scheme.{u}))
      s.topMap_eq_structMap.symm
  exact h1.trans h2

def topIso (d : LocalData k f s) (i : d.cover.I₀) :
    ((d.seq i).top ≅ (pullback (d.cover.f i) s.topMap : Scheme.{u})) :=
  (d.chartIso i (d.seq i).length le_rfl).trans (eqToIso (d.topPullback_eq i))

private theorem eqToHom_comp_pullback_fst {X₀ X₁ Y₀ Y₁ : Scheme.{u}} (φ : X₁ ⟶ X₀)
    {g : Y₀ ⟶ X₀} {g' : Y₁ ⟶ X₀} (hY : Y₀ = Y₁) (hg : eqToHom hY ≫ g' = g)
    (e : (pullback φ g : Scheme.{u}) = (pullback φ g' : Scheme.{u})) :
    eqToHom e ≫ pullback.fst φ g' = pullback.fst φ g := by
  subst hY
  simp only [eqToHom_refl, Category.id_comp] at hg
  subst hg
  simp

private theorem base_comp_apply {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (t : ↥A) :
    (a ≫ b).base t = b.base (a.base t) := by
  simp

theorem topIso_hom_fst (d : LocalData k f s) (i : d.cover.I₀) :
    (d.topIso i).hom ≫ pullback.fst (d.cover.f i) s.topMap = (d.seq i).topMap := by
  have hg : eqToHom (congrArg s.obj (d.reindex_length i)) ≫ s.topMap
      = s.structMap (d.reindex i (d.seq i).length) := by
    rw [s.topMap_eq_structMap]
    exact s.transportIso_hom_structMap (d.reindex_length i)
  have key := eqToHom_comp_pullback_fst (d.cover.f i)
    (congrArg s.obj (d.reindex_length i)) hg (d.topPullback_eq i)
  have e1 : (d.topIso i).hom
      = (d.chartIso i (d.seq i).length le_rfl).hom ≫ eqToHom (d.topPullback_eq i) := rfl
  rw [e1, Category.assoc, key, d.chartIso_hom_fst i (d.seq i).length le_rfl,
    (d.seq i).topMap_eq_structMap]

def chartEmbedding (d : LocalData k f s) (i : d.cover.I₀) : (d.seq i).top ⟶ s.top :=
  (d.topIso i).hom ≫ pullback.snd (d.cover.f i) s.topMap

theorem chartEmbedding_eq (d : LocalData k f s) (i : d.cover.I₀) :
    d.chartEmbedding i = (d.topIso i).hom ≫ pullback.snd (d.cover.f i) s.topMap :=
  rfl

theorem isOpenImmersion_chartEmbedding (d : LocalData k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.chartEmbedding i) := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  rw [d.chartEmbedding_eq i]
  infer_instance

instance instIsOpenImmersionChartEmbedding (d : LocalData k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.chartEmbedding i) :=
  d.isOpenImmersion_chartEmbedding i

theorem chartEmbedding_comp_topMap (d : LocalData k f s) (i : d.cover.I₀) :
    d.chartEmbedding i ≫ s.topMap = (d.seq i).topMap ≫ d.cover.f i := by
  rw [d.chartEmbedding_eq i, Category.assoc, ← pullback.condition, ← Category.assoc,
    d.topIso_hom_fst i]

theorem exists_chartEmbedding_eq (d : LocalData k f s) (x : ↥(s.top)) :
    ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.chartEmbedding i).base y = x := by
  obtain ⟨w, hw⟩ := d.cover.covers (s.topMap.base x)
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback w x hw
  refine ⟨d.cover.idx (s.topMap.base x), (d.topIso _).inv.base p, ?_⟩
  have h2 : (d.topIso (d.cover.idx (s.topMap.base x))).inv ≫
      d.chartEmbedding (d.cover.idx (s.topMap.base x))
      = pullback.snd (d.cover.f (d.cover.idx (s.topMap.base x))) s.topMap := by
    rw [d.chartEmbedding_eq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h3 := congrArg
    (fun m : (pullback (d.cover.f (d.cover.idx (s.topMap.base x))) s.topMap : Scheme.{u}) ⟶ s.top
      => m.base p) h2
  simp only [base_comp_apply] at h3
  exact h3.trans hp2

private theorem topCover_covers (d : LocalData k f s) :
    ∀ x : ↥(s.top), ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.chartEmbedding i) y = x :=
  fun x => d.exists_chartEmbedding_eq x

def topCover (d : LocalData k f s) : Scheme.OpenCover.{u, u} s.top :=
  Scheme.Cover.mkOfCovers d.cover.I₀ (fun i => (d.seq i).top)
    (fun i => d.chartEmbedding i) d.topCover_covers
    (fun i => d.isOpenImmersion_chartEmbedding i)

theorem smoothLocus_chart (d : LocalData k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i) ⁻¹ᵁ f.smoothLocus = (d.cover.f i ≫ f).smoothLocus := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  exact Scheme.Hom.preimage_smoothLocus_eq _ _

theorem singularLocus_chart (d : LocalData k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i).base ⁻¹' ((singularLocus f : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((singularLocus (d.cover.f i ≫ f) :
          TopologicalSpace.Closeds ↥(d.cover.X i)) : Set ↥(d.cover.X i)) := by
  have h : ((d.cover.f i).base ⁻¹' (f.smoothLocus : Set ↥X))
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i)) :=
    congrArg (fun U : TopologicalSpace.Opens ↥(d.cover.X i) => (U : Set ↥(d.cover.X i)))
      (d.smoothLocus_chart i)
  show (d.cover.f i).base ⁻¹' ((f.smoothLocus : Set ↥X))ᶜ
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i))ᶜ
  rw [Set.preimage_compl, h]

end LocalData

end Hironaka

end
