import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
open Classical
namespace PadicSections.G.LtL_XS3_A
open PadicSections.B

theorem le_iff_mem {F : Type} [Field F] (V : ValuationSubring F) {a b : F} (hb : b ≠ 0) :
    V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀]
  have h0 : V.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  constructor
  · intro h; exact div_le_one_of_le₀ h zero_le
  · intro h
    have := mul_le_mul_of_nonneg_right h (zero_le : (0 : _) ≤ V.valuation b)
    rwa [div_mul_cancel₀ _ h0, one_mul] at this

variable {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L'] (e : L ≃ₐ[K] L')

def pl (V : HPlace K L) : HPlace K L' :=
  ⟨V.1.comap (e.symm : L' →+* L), fun c => by
      rw [ValuationSubring.mem_comap]
      have : (e.symm : L' →+* L) (algebraMap K L' c) = algebraMap K L c := e.symm.commutes c
      rw [this]; exact V.2.1 c,
   fun h => V.2.2 (by
      ext x
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have : e x ∈ V.1.comap (e.symm : L' →+* L) := by rw [h]; trivial
      rw [ValuationSubring.mem_comap] at this
      simpa using this)⟩

theorem map_mem_placeMap_iff (V : HPlace K L) (x : L) : e x ∈ (pl e V).1 ↔ x ∈ V.1 := by
  show (e.symm : L' →+* L) (e x) ∈ V.1 ↔ _
  simp

theorem pl_symm_apply_pl (V : HPlace K L) : pl e.symm (pl e V) = V := by
  apply Subtype.ext
  ext x
  show (e.symm.symm : L →+* L') x ∈ (pl e V).1 ↔ x ∈ V.1
  have : (e.symm.symm : L →+* L') x = e x := rfl
  rw [this, map_mem_placeMap_iff]

theorem pl_apply_pl_symm (W : HPlace K L') : pl e (pl e.symm W) = W := by
  have := pl_symm_apply_pl e.symm W
  simpa using this

def plE : HPlace K L ≃ HPlace K L' where
  toFun := pl e
  invFun := pl e.symm
  left_inv := pl_symm_apply_pl e
  right_inv := pl_apply_pl_symm e

theorem val_le (V : HPlace K L) (a b : L) :
    (pl e V).1.valuation (e a) ≤ (pl e V).1.valuation (e b) ↔ V.1.valuation a ≤ V.1.valuation b := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff, EmbeddingLike.map_eq_zero_iff]
  have hb' : e b ≠ 0 := by simpa using hb
  rw [le_iff_mem _ hb, le_iff_mem _ hb', ← map_div₀, map_mem_placeMap_iff]

theorem val_eq (V : HPlace K L) (a b : L) :
    (pl e V).1.valuation (e a) = (pl e V).1.valuation (e b) ↔ V.1.valuation a = V.1.valuation b := by
  rw [le_antisymm_iff, le_antisymm_iff, val_le, val_le]

theorem val_lt (V : HPlace K L) (a b : L) :
    (pl e V).1.valuation (e a) < (pl e V).1.valuation (e b) ↔ V.1.valuation a < V.1.valuation b := by
  rw [← not_le, ← not_le, val_le]

theorem unif (V : HPlace K L) (t : L) : IsUnif (pl e V) (e t) ↔ IsUnif V t := by
  unfold IsUnif
  have h1 : ∀ a : L, (pl e V).1.valuation (e a) < 1 ↔ V.1.valuation a < 1 := fun a => by
    have := val_lt e V a 1
    simpa using this
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨(h1 t).1 ht, fun a ha => (val_le e V a t).1 (h _ ((h1 a).2 ha))⟩
  · rintro ⟨ht, h⟩
    refine ⟨(h1 t).2 ht, fun a ha => ?_⟩
    obtain ⟨a, rfl⟩ := e.surjective a
    exact (val_le e V a t).2 (h _ ((h1 a).1 ha))


def dm (D : HDiv K L) : HDiv K L' := Finsupp.equivMapDomain (plE e) D

theorem divisorMap_apply_placeMap (D : HDiv K L) (V : HPlace K L) : dm e D (pl e V) = D V := by
  unfold dm; rw [Finsupp.equivMapDomain_apply]; congr 1; exact pl_symm_apply_pl e V

theorem placeMap_surjective (W : HPlace K L') : ∃ V, pl e V = W := ⟨pl e.symm W, pl_apply_pl_symm e W⟩

theorem divisorMap_surjective (D' : HDiv K L') : ∃ D, dm e D = D' := by
  refine ⟨Finsupp.equivMapDomain (plE e).symm D', ?_⟩
  ext W
  obtain ⟨V, rfl⟩ := placeMap_surjective e W
  rw [divisorMap_apply_placeMap, Finsupp.equivMapDomain_apply]
  simp [plE]

theorem isDivOf (f : L) (D : HDiv K L) : IsDivOf K L f D ↔ IsDivOf K L' (e f) (dm e D) := by
  constructor
  · intro h W t' ht'
    obtain ⟨V, rfl⟩ := placeMap_surjective e W
    obtain ⟨t, rfl⟩ := e.surjective t'
    rw [unif] at ht'
    rw [divisorMap_apply_placeMap, ← map_zpow₀, ← map_zpow₀ e, val_eq, map_zpow₀]
    exact h V t ht'
  · intro h V t ht
    have := h (pl e V) (e t) ((unif e V t).2 ht)
    rw [divisorMap_apply_placeMap, ← map_zpow₀, ← map_zpow₀ e, val_eq, map_zpow₀] at this
    exact this

theorem inL (f : L) (D : HDiv K L) : InL D f ↔ InL (dm e D) (e f) := by
  constructor
  · intro h W t' ht'
    obtain ⟨V, rfl⟩ := placeMap_surjective e W
    obtain ⟨t, rfl⟩ := e.surjective t'
    rw [unif] at ht'
    rw [divisorMap_apply_placeMap, ← map_zpow₀, ← map_zpow₀ e, val_le, map_zpow₀]
    exact h V t ht'
  · intro h V t ht
    have := h (pl e V) (e t) ((unif e V t).2 ht)
    rw [divisorMap_apply_placeMap, ← map_zpow₀, ← map_zpow₀ e, val_le, map_zpow₀] at this
    exact this

theorem lSp_dm_eq_map (D : HDiv K L) : LSp (dm e D) = (LSp D).map e.toLinearEquiv.toLinearMap := by
  unfold LSp
  rw [Submodule.map_span]
  congr 1
  ext g
  constructor
  · intro hg
    refine ⟨e.symm g, ?_, by simp⟩
    show InL D (e.symm g)
    rw [inL e]; simpa using hg
  · rintro ⟨f, hf, rfl⟩
    exact (inL e f D).1 hf

theorem finiteDimensional_and_finrank_lSp_dm (D : HDiv K L) (h : FiniteDimensional K (LSp D)) :
    FiniteDimensional K (LSp (dm e D)) ∧ Module.finrank K (LSp (dm e D)) = Module.finrank K (LSp D) := by
  rw [lSp_dm_eq_map]
  exact ⟨LinearEquiv.finiteDimensional (e.toLinearEquiv.submoduleMap (LSp D)),
    LinearEquiv.finrank_map_eq e.toLinearEquiv (LSp D)⟩

theorem deg_divisorMap (hd : ∀ V : HPlace K L, V.deg = 1) (hd' : ∀ W : HPlace K L', W.deg = 1) (D : HDiv K L) :
    HDiv.deg (dm e D) = HDiv.deg D := by
  unfold HDiv.deg dm
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  simp [hd, hd']

theorem isGenus (e : L ≃ₐ[K] L') (hd : ∀ V : HPlace K L, V.deg = 1) (hd' : ∀ W : HPlace K L', W.deg = 1) (g : ℤ)
    (h : IsGenus K L g) : IsGenus K L' g := by
  refine ⟨fun D' => ?_, ?_⟩
  · obtain ⟨D, rfl⟩ := divisorMap_surjective e D'
    obtain ⟨h1, h2⟩ := h.1 D
    obtain ⟨k1, k2⟩ := finiteDimensional_and_finrank_lSp_dm e D h1
    refine ⟨k1, ?_⟩
    rw [k2, deg_divisorMap e hd hd']; exact h2
  · obtain ⟨D, hD⟩ := h.2
    obtain ⟨k1, k2⟩ := finiteDimensional_and_finrank_lSp_dm e D (h.1 D).1
    exact ⟨dm e D, by rw [k2, deg_divisorMap e hd hd']; exact hD⟩

end PadicSections.G.LtL_XS3_A
