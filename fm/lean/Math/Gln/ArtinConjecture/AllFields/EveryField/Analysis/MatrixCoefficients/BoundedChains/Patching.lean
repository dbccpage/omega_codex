import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Core
open CategoryTheory HomologicalComplex Sh Filter
variable {A : Type} [CommRing A] {n a b : ℤ}

section
variable {Y : ArtinAllFields.OperatorCalculus.Cx A} (𝔅 : Submodule A (Y.X n)) (f : Y.X n →ₗ[A] Y.X n)

def CommutesWithDifferentialOn : Prop := ∃ g : Y.X (n + 1) →ₗ[A] Y.X (n + 1), ∀ v ∈ 𝔅, (Y.d n _).hom (f v) = g ((Y.d n _).hom v)
def IsNullHomotopicOn : Prop := ∃ (a : Y.X n →ₗ[A] Y.X (n - 1)) (b : Y.X (n + 1) →ₗ[A] Y.X n), ∀ v ∈ 𝔅, f v = (Y.d _ n).hom (a v) + b ((Y.d n _).hom v)
def HomotopyRetractsOnto : Prop := ∃ r : ℕ → Y.X n →ₗ[A] Y.X n, (∀ m, IsNullHomotopicOn ⊤ (r m)) ∧ ∀ v, ∀ᶠ m in atTop, v - r m v ∈ 𝔅

def Cls (y : Y.X n) (h : Y.homology n) : Prop := ∃ z, (Y.iCycles n).hom z = y ∧ (Y.homologyπ n).hom z = h

variable {y y' : Y.X n} {h h' : Y.homology n}

theorem Cls.unique : Cls y h → Cls y h' → h = h' := by
  rintro ⟨z, rfl, rfl⟩ ⟨z', e, rfl⟩
  rw [(ModuleCat.mono_iff_injective (Y.iCycles n)).1 inferInstance e]

theorem Cls.lin (c : A) : Cls y h → Cls y' h' → Cls (c • y + y') (c • h + h') := by
  rintro ⟨z, rfl, rfl⟩ ⟨z', rfl, rfl⟩
  exact ⟨c • z + z', by simp⟩

theorem Cls.map (T : Y ⟶ Y) : Cls y h → Cls ((T.f n).hom y) ((homologyMap T n).hom h) := by
  rintro ⟨z, rfl, rfl⟩
  exact ⟨(cyclesMap T n).hom z, congr($(cyclesMap_i T n).hom z), congr($((homologyπ_naturality T n).symm).hom z)⟩

theorem Cls.d : Cls y h → (Y.d n (n + 1)).hom y = 0 := by
  rintro ⟨z, rfl, -⟩
  exact congr($(Y.iCycles_d n (n + 1)).hom z)

theorem cls_d (v : Y.X a) : Cls ((Y.d a n).hom v) 0 := ⟨(Y.toCycles a n).hom v, congr($(Y.toCycles_i a n).hom v), congr($(Y.toCycles_comp_homologyπ a n).hom v)⟩

theorem exists_cycle (h : Y.homology n) : ∃ y, Cls y h :=
  let ⟨z, e⟩ := (ModuleCat.epi_iff_surjective (Y.homologyπ n)).1 inferInstance h; ⟨_, z, rfl, e⟩

theorem exists_cls (z : (Y.d n (n + 1)).hom y = 0) : ∃ h, Cls y h := by
  have := Y.liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton A _ y)) (n + 1) (by simp) (by ext; simpa)
  exact ⟨_, _, Eq.trans congr($(this).hom 1) (one_smul A y), rfl⟩
end

variable {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* A) {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)}

def pm (f : ∀ i : StageIndex₂, (Y i).X a →ₗ[R i.1] (Y i).X b) : ((patchingFunctor x).obj Y).X a →ₗ[A] ((patchingFunctor x).obj Y).X b :=
  ((ArtinAllFields.OperatorCalculus.tens x).F.map (ArtinAllFields.OperatorCalculus.piMod.map (X := fun i => (Y i).X a) (Y := fun i => (Y i).X b) fun i => ModuleCat.ofHom (f i))).hom

theorem patchedMap_toPatched (f : ∀ i : StageIndex₂, (Y i).X a →ₗ[R i.1] (Y i).X b) (v) : pm x f (toPatched x Y a v) = toPatched x Y b fun i => f i (v i) := rfl

theorem of_lin (c : StageRingProduct R) (v w : ∀ i, (Y i).X a) : (toPatched x Y a fun i => c i • v i + w i) = x c • toPatched x Y a v + toPatched x Y a w := by
  letI := x.toAlgebra
  have (v w : (ArtinAllFields.OperatorCalculus.pi Y).X a) : (1 : A) ⊗ₜ[StageRingProduct R] (c • v + w) = algebraMap _ A c • (1 : A) ⊗ₜ[StageRingProduct R] v + (1 : A) ⊗ₜ w := by
    rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, algebraMap_smul]
  exact this v w

theorem exists_sum (y : ((patchingFunctor x).obj Y).X a) : ∃ s : Finset (A × _), y = ∑ k ∈ s, k.1 • toPatched x Y a k.2 := by
  letI := x.toAlgebra
  obtain ⟨s, e⟩ := TensorProduct.exists_finset (R := StageRingProduct R) (M := A) (N := (ArtinAllFields.OperatorCalculus.pi Y).X a) y
  exact ⟨s, e.trans (Finset.sum_congr rfl fun k _ => TensorProduct.tmul_eq_smul_one_tmul _ _)⟩

theorem pm_smul_add (c : StageRingProduct R) (f g : ∀ i : StageIndex₂, (Y i).X a →ₗ[R i.1] (Y i).X b) (y) : pm x (fun i => c i • f i + g i) y = x c • pm x f y + pm x g y := by
  obtain ⟨s, rfl⟩ := exists_sum x y
  simp only [map_sum, map_smul, patchedMap_toPatched, LinearMap.add_apply, LinearMap.smul_apply, of_lin, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm (x c)]

theorem patchedMap_comp (T : Y ⟶ Y) (f : ∀ i : StageIndex₂, (Y i).X a →ₗ[R i.1] (Y i).X b) (y) : pm x (fun i => ((T i).f b).hom ∘ₗ f i) y = (((patchingFunctor x).map T).f b).hom (pm x f y) := by
  obtain ⟨s, rfl⟩ := exists_sum x y
  simp only [map_sum, map_smul]; rfl

def bdd (𝔅 : ∀ i : StageIndex₂, Submodule (R i.1) ((Y i).X n)) : Submodule A (((patchingFunctor x).obj Y).X n) := .span A (toPatched x Y n '' {v | ∀ᶠ i in StageUltrafilter₃, v i ∈ 𝔅 i})

variable {x} (ae : FactorsThroughGerm x) {𝔅 : ∀ i : StageIndex₂, Submodule (R i.1) ((Y i).X n)} {f : ∀ i : StageIndex₂, (Y i).X n →ₗ[R i.1] (Y i).X n} {y : ((patchingFunctor x).obj Y).X n}
  {v : ((patchingFunctor x).obj Y).homology n}
include ae

theorem of_congr {v w : ∀ i, (Y i).X a} (h : ∀ᶠ i in StageUltrafilter₃, v i = w i) : toPatched x Y a v = toPatched x Y a w := by
  have := of_lin x (fun i => if v i = w i then 0 else 1) (fun i => v i - w i) w
  rw [ae _ (h.mono fun _ e => if_pos e), zero_smul, zero_add] at this
  exact .trans (congrArg _ (funext fun i => by split_ifs with e <;> simp [e])) this

theorem cls_adm (m : y ∈ bdd x 𝔅) (c : Cls y v) (h : ∀ᶠ i in StageUltrafilter₃, CommutesWithDifferentialOn (𝔅 i) (f i)) : ∃ h, Cls (pm x f y) h := by
  obtain ⟨g, h⟩ := Filter.skolem.1 h
  have := LinearMap.eqOn_span (f := (((patchingFunctor x).obj Y).d n (n + 1)).hom ∘ₗ pm x f) (g := pm x g ∘ₗ (((patchingFunctor x).obj Y).d n (n + 1)).hom) ?_ m
  · exact exists_cls (this.trans ((congrArg (pm x g) c.d).trans (map_zero _)))
  rintro _ ⟨v, k, rfl⟩
  exact of_congr ae ((h.and k).mono fun i h => h.1 _ h.2)

theorem cls_pm_zero_of_eventually_nullHomotopic (m : y ∈ bdd x 𝔅) (c : Cls y v) (h : ∀ᶠ i in StageUltrafilter₃, IsNullHomotopicOn (𝔅 i) (f i)) : Cls (pm x f y) 0 := by
  obtain ⟨a, h⟩ := Filter.skolem.1 h
  obtain ⟨b, h⟩ := Filter.skolem.1 h
  rw [LinearMap.eqOn_span (f := pm x f) (g := (((patchingFunctor x).obj Y).d (n - 1) n).hom ∘ₗ pm x a + pm x b ∘ₗ (((patchingFunctor x).obj Y).d n (n + 1)).hom) ?_ m]
  · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, c.d, map_zero, add_zero]; exact cls_d _
  rintro _ ⟨v, k, rfl⟩
  have := of_lin (Y := Y) (a := n) x 1
  simp only [map_one, Pi.one_apply, one_smul] at this
  exact (of_congr ae ((h.and k).mono fun i h => h.1 _ h.2)).trans (this _ _)

theorem exists_bdd (h : ∀ᶠ i in StageUltrafilter₃, HomotopyRetractsOnto (𝔅 i)) (v) : ∃ y ∈ bdd x 𝔅, Cls y v := by
  obtain ⟨y, c⟩ := exists_cycle v
  obtain ⟨s, e⟩ := exists_sum x y
  have : ∀ᶠ i in StageUltrafilter₃, ∃ r, IsNullHomotopicOn ⊤ r ∧ ∀ k ∈ s, k.2 i - r (k.2 i) ∈ 𝔅 i := h.mono fun i ⟨r, a, b⟩ =>
    let ⟨m, h⟩ := (s.eventually_all.2 fun k _ => b (k.2 i)).exists; ⟨r m, a m, h⟩
  obtain ⟨r, h⟩ := Filter.skolem.1 this
  have m : y ∈ bdd x (Y := Y) (n := n) fun _ => ⊤ := by
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.2, h.mono fun _ _ => trivial, rfl⟩)
  have := (cls_pm_zero_of_eventually_nullHomotopic ae m c (h.mono fun _ => And.left)).lin (x (-1)) c
  rw [smul_zero, zero_add] at this
  refine ⟨_, ?_, this⟩
  simp only [e, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib, smul_comm (x (-1)), ← smul_add, patchedMap_toPatched, ← of_lin]
  exact sum_mem fun k m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h.mono fun i h => by simpa [neg_add_eq_sub] using h.2 k m, rfl⟩)

end ArtinAllFields.EF.An.Core
