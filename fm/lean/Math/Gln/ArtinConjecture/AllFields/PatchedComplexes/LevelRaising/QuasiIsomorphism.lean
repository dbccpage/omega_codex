import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMaps
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorQuotient.Cohomology
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.LevelRaising
open CategoryTheory OperatorCalculus.RankOneValues
variable {A R : Type} [CommRing A] [CommRing R] {x : A →+* R} (C : OperatorCalculus.Coeff x) {Y Y' Y'' : Cx A} {M N P : ModuleCat.{0} A}

def lin : (M →ₗ[A] N) →ₛₗ[x] (C.F.obj M →ₗ[R] C.F.obj N) where
  toFun f := (C.F.map (X := M) (Y := N) (ModuleCat.ofHom f)).hom
  map_add' f g := congrArg ModuleCat.Hom.hom (C.F.map_add (X := M) (Y := N) (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g))
  map_smul' a f := congrArg ModuleCat.Hom.hom (C.smul (M := M) (N := N) a (ModuleCat.ofHom f))

theorem lin_comp (f : M →ₗ[A] N) (g : N →ₗ[A] P) : lin C (g ∘ₗ f) = lin C g ∘ₗ lin C f :=
  congrArg ModuleCat.Hom.hom (C.F.map_comp (X := M) (Y := N) (Z := P) (ModuleCat.ofHom f) (ModuleCat.ofHom g))

theorem lin_dif (i j) : lin C (dif Y i j) = dd C Y i j := rfl

theorem lin_mat (f : Y ⟶ Y') (i) : lin C (mat f i i) = ff C f i := by rw [mat_same]; rfl

theorem comp_zero_apply (f : Mat Y Y') (g : Mat Y' Y'') (i j) : (g ∘[0] f) i j = g i j ∘ₗ f i i :=
  congrArg (fun k => g k j ∘ₗ f i k) (add_zero i)

variable {𝔟 𝔡 : Ideal A} {π : R}

theorem lin_mem (h : ∀ a ∈ 𝔟, π ∣ x a) {f : M →ₗ[A] N} (m : f ∈ 𝔟 • (⊤ : Submodule A (M →ₗ[A] N))) (v) : ∃ e, lin C f v = π • e := by
  have := OperatorCalculus.CoefficientChange.map_mem (lin C) (J := .span {π}) (fun a k => Ideal.mem_span_singleton.2 (h a k)) m
  rw [Submodule.ideal_span_singleton_smul] at this
  obtain ⟨g, -, e⟩ := this
  exact ⟨g v, congr($e v).symm⟩

theorem exists_comm_differential_eq_smul (h : ∀ a ∈ 𝔟, π ∣ x a) {f : Mat Y Y'} (c : IsChainMapMod 𝔟 0 f) {i j} (e : i + 1 = j) (v) :
    ∃ e, lin C (f j j) (dd C Y i j v) - dd C Y' i j (lin C (f i i) v) = π • e := by
  subst e
  have k : (f ∘[1] dif Y) i (i + 1) = f _ _ ∘ₗ dif Y i (i + 1) := rfl
  simpa [comm, k, comp_zero_apply, lin_comp, lin_dif] using lin_mem C h (c i (i + 1) (by simp)) v

theorem lin_null (h : ∀ a ∈ 𝔟, π ∣ x a) {f : Mat Y Y'} (c : Null 𝔟 0 f) {i j} (e : i + 1 = j) :
    ∃ b : C.F.obj (Y.X j) →ₗ[R] C.F.obj (Y'.X i), ∀ v, ∃ a e, lin C (f i i) v - dd C Y' (i - 1) i a - b (dd C Y i j v) = π • e := by
  subst e
  obtain ⟨a, b, k⟩ := c i i (by simp)
  exact ⟨lin C b, fun v => ⟨lin C a v, by simpa [lin_comp, lin_dif] using lin_mem C h k v⟩⟩

theorem lin_mem_range_dd_of_null (h : ∀ a ∈ 𝔡, x a = 0) {f : Mat Y Y'} (c : Null 𝔡 0 f) {i} (v : OperatorCalculus.RankOneValues.cyc C i Y) :
    lin C (f i i) v ∈ LinearMap.range (dd C Y' (i - 1) i) := by
  obtain ⟨b, k⟩ := lin_null C (π := 0) (by simpa using h) c (i := i) rfl
  obtain ⟨a, e, k⟩ := k v
  exact ⟨a, Eq.symm (by simpa [sub_eq_zero] using k)⟩

theorem homologyMap_eq_zero_of_null {f : Y ⟶ Y'} (c : Null ⊥ 0 (mat f)) (i) : hmap C i f = 0 :=
  LinearMap.ext ((cls_surj C i).forall.2 fun v => (cls_zero C i (v := cocycleMap₅ C i f v)).2 (by
    have := lin_mem_range_dd_of_null C (by simp) c v
    rwa [lin_mat] at this))

theorem of_inter (h : ∀ a ∈ 𝔡, x a = 0) {α : Mat Y Y'} {i} {f : H C i Y →ₗ[R] H C i Y'} (F : OperatorCalculus.RankOneValues.cyc C i Y → OperatorCalculus.RankOneValues.cyc C i Y')
    (hf : ∀ v, f (cls C i v) = cls C i (F v)) (hF : ∀ v, F v = lin C (α i i) v) {a b} (c : Inter 𝔡 0 α a b) (v) :
    f (hmap C i a v) = hmap C i b (f v) := by
  obtain ⟨v, rfl⟩ := cls_surj C i v
  simp only [cohomologyMap_class, hf]
  rw [← sub_eq_zero, ← map_sub, cls_zero]
  have z {Y : Cx A} (a : Y ⟶ Y) (v) : (cocycleMap₅ C i a v).1 = ff C a i v := rfl
  simpa only [Submodule.coe_sub, z, hF, Pi.sub_apply, comp_zero_apply, map_sub, lin_comp, lin_mat, LinearMap.sub_apply,
    LinearMap.comp_apply] using lin_mem_range_dd_of_null C h c v

theorem commute_of_inter {f a : Y ⟶ Y} (c : Inter ⊥ 0 (mat f) a a) (i) : Commute (hmap C i f) (hmap C i a) :=
  LinearMap.ext (of_inter C (by simp) (f := hmap C i f) (cocycleMap₅ C i f) (fun _ => rfl) (fun _ => by rw [lin_mat]; rfl) c)

theorem exists_bijective_intertwining_hmap (hd : ∀ a ∈ 𝔡, x a = 0) (hb : ∀ a ∈ 𝔟, π ∣ x a) (nil : IsNilpotent π) {α : Mat Y Y'} {β : Mat Y' Y} {Δ : A}
    (un : IsUnit (x Δ)) (cα : IsChainMapMod 𝔡 0 α) (cβ : IsChainMapMod 𝔟 0 β) (h1 : Null 𝔟 0 (β ∘[0] α - Δ • mat (𝟙 Y)))
    (h2 : Null 𝔟 0 (α ∘[0] β - Δ • mat (𝟙 Y'))) (i) :
    ∃ f : H C i Y →ₗ[R] H C i Y', Function.Bijective f ∧ ∀ {a b}, Inter 𝔡 0 α a b → ∀ v, f (hmap C i a v) = hmap C i b (f v) := by
  have ch {i j} (e : i + 1 = j) (v) : dd C Y' i j (lin C (α i i) v) = lin C (α j j) (dd C Y i j v) :=
    Eq.symm (by simpa [sub_eq_zero] using exists_comm_differential_eq_smul C (π := 0) (by simpa using hd) cα e v)
  have key {i j} (e : i + 1 = j) (v w) (dv : dd C Y j (j + 1) v = 0) (dw : lin C (α j j) v = dd C Y' i j w) :
      ∃ u a, dd C Y i j u = v ∧ lin C (α i i) u + dd C Y' (i - 1) i a = w := by
    obtain ⟨b₁, k₁⟩ := lin_null C hb h1 (i := j) rfl
    obtain ⟨b₂, k₂⟩ := lin_null C hb h2 e
    have k₃ := exists_comm_differential_eq_smul C hb cβ e
    have k₄ := ch e
    have id {Y : Cx A} (i v) : ff C (𝟙 Y) i v = v := by simp [ff]
    simp only [Pi.sub_apply, Pi.smul_apply, comp_zero_apply, map_sub, LinearMap.map_smulₛₗ, lin_comp, lin_mat, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, id] at k₁ k₂
    generalize lin C (α j j) = α₁, lin C (α i i) = α₀, lin C (β j j) = β₁, lin C (β i i) = β₀, x Δ = c at *
    obtain ⟨n, hn⟩ := nil
    obtain ⟨s, hs, ⟨v₀, hv⟩, w₀, hw⟩ : ∃ s, s * π ^ n = 0 ∧ (∃ v₀, s • v₀ = v) ∧ ∃ w₀, s • w₀ = w := ⟨1, by simp [hn]⟩
    clear hn
    induction n generalizing s v w v₀ w₀ with
    | zero => exact ⟨0, 0, by simp [← hv, ← hw, show s = 0 by simpa using hs]⟩
    | succ n ih =>
      subst hv hw
      obtain ⟨a₁, e₁, r₁⟩ := k₁ v₀
      obtain ⟨e₃, r₃⟩ := k₃ w₀
      obtain ⟨u, L, hu⟩ : ∃ u L, s • (c • v₀ - dd C Y i j u) = (s * π) • L := by
        obtain rfl : i = j - 1 := by omega
        refine ⟨β₀ w₀ - a₁, e₃ - e₁, ?_⟩
        linear_combination (norm := (simp only [map_sub, map_smul, map_zero]; module)) s • r₃ - s • r₁ + congr(β₁ $dw) - congr(b₁ $dv)
      obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = c • w₀ - α₀ u := ⟨_, rfl⟩
      have d₁ : s • dd C Y' i j w₁ = (s * π) • α₁ L := by
        linear_combination (norm := (simp only [hw₁, map_sub, map_smul, k₄]; module)) congr(α₁ $hu) - c • dw
      obtain ⟨a₂, e₂, r₂⟩ := k₂ w₁
      obtain ⟨e₄, r₄⟩ := k₃ w₁
      obtain ⟨u', a', p₁, p₂⟩ := ih (s := s * π) (v := (c * c) • s • v₀ - dd C Y i j (s • (c • u + β₀ w₁)))
        (w := (c * c) • s • w₀ - α₀ (s • (c • u + β₀ w₁)) + dd C Y' _ _ (s • a₂))
        (v₀ := c • L - β₁ (α₁ L) + e₄) (w₀ := -b₂ (α₁ L) - e₂)
        (dv := by rw [map_sub, coeffDifferential_comp_self, map_smul, dv]; simp)
        (dw := by rw [map_sub, map_smul, dw]; simp only [map_add, map_sub, map_smul, coeffDifferential_comp_self, k₄]; module)
        (hs := by linear_combination hs)
        (hv := by linear_combination (norm := (simp only [map_add, map_smul]; module)) congr(β₁ $d₁) - c • hu - s • r₄)
        (hw := by linear_combination (norm := (simp only [map_add, map_smul]; module)) congr(b₂ $d₁) + s • r₂ + (s * c) • hw₁)
      obtain ⟨t, ht⟩ := (un.mul un).exists_left_inv
      refine ⟨t • (u' + s • (c • u + β₀ w₁)), t • (a' - s • a₂), ?_, ?_⟩
      · linear_combination (norm := (simp only [map_add, map_smul]; module)) t • p₁ + ht • (s • v₀)
      · linear_combination (norm := (simp only [map_add, map_sub, map_smul]; module)) t • p₂ + ht • (s • w₀)
  obtain ⟨F, hF⟩ : ∃ F : OperatorCalculus.RankOneValues.cyc C i Y →ₗ[R] OperatorCalculus.RankOneValues.cyc C i Y', ∀ v, F v = lin C (α i i) v :=
    ⟨(lin C (α i i)).restrict fun v (h : _ = 0) => by rw [LinearMap.mem_ker, ch rfl, h, map_zero], fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : H C i Y →ₗ[R] H C i Y', ∀ v, f (cls C i v) = cls C i (F v) :=
    ⟨Submodule.mapQ _ _ F fun v ⟨u, h⟩ => ⟨lin C (α _ _) u, by rw [ch (by simp), h]; exact (hF v).symm⟩, fun _ => rfl⟩
  refine ⟨f, ⟨(injective_iff_map_eq_zero _).2 ((cls_surj C i).forall.2 fun v h => ?_), (cls_surj C i).forall.2 fun w => ?_⟩,
    of_inter C hd F hf hF⟩
  · rw [hf, cls_zero, hF] at h
    obtain ⟨w, h⟩ := h
    obtain ⟨u, -, e, -⟩ := key (by simp) v.1 w v.2 h.symm
    exact (cls_zero C i).2 ⟨u, e⟩
  · obtain ⟨u, a, e, k⟩ := key rfl 0 w.1 (map_zero _) (by simp)
    refine ⟨cls C i ⟨u, e⟩, ?_⟩
    rw [hf, ← sub_eq_zero, ← map_sub, cls_zero]
    exact ⟨-a, by simp [hF, ← k]⟩

end ArtinAllFields.CyclicPatchedModules.LevelRaising
