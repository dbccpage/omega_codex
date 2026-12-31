import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.MatrixDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TriangularCompressionAlgebra
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {A : Type} [CommRing A] {X Y Z : Cx A} {𝔟 : Ideal A}

def app (a : End X) (i : ℤ) : X.X i →ₗ[A] X.X i := (a.f i).hom

theorem app_mul (a b : End X) (i : ℤ) (v : X.X i) : app (a * b) i v = app a i (app b i v) := rfl
theorem app_one (i : ℤ) (v : X.X i) : app (1 : End X) i v = v := rfl
theorem app_add (a b : End X) (i : ℤ) (v : X.X i) : app (a + b) i v = app a i v + app b i v := rfl
theorem app_sub (a b : End X) (i : ℤ) (v : X.X i) : app (a - b) i v = app a i v - app b i v := rfl
theorem app_smul (c : A) (a : End X) (i : ℤ) (v : X.X i) : app (c • a) i v = c • app a i v := rfl
theorem app_zero (i : ℤ) (v : X.X i) : app (0 : End X) i v = 0 := rfl
theorem app_sum {τ : Type*} (s : Finset τ) (a : τ → End X) (i : ℤ) (v : X.X i) :
    app (∑ x ∈ s, a x) i v = ∑ x ∈ s, app (a x) i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [app_zero]
  | insert x s hx ih => simp [Finset.sum_insert hx, app_add, ih]

theorem comp_app {n i j k : ℤ} (g : Mat Y Z) (f : Mat X Y) (h : i + n = k) (v : X.X i) :
    comp n g f i j v = g k j (f i k v) := by subst h; rfl

theorem ideal_smul_mem {M : Type} [AddCommGroup M] [Module A M] {c : A} (hc : c ∈ 𝔟) (x : M) :
    c • x ∈ 𝔟 • (⊤ : Submodule A M) := Submodule.smul_mem_smul hc trivial

theorem ideal_map {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) {x : M}
    (hx : x ∈ 𝔟 • (⊤ : Submodule A M)) : f x ∈ 𝔟 • (⊤ : Submodule A N) := by
  have h1 : f x ∈ Submodule.map f (𝔟 • ⊤) := Submodule.mem_map_of_mem hx
  rw [Submodule.map_smul''] at h1
  exact Submodule.smul_mono le_rfl le_top h1

theorem hom_apply_mem {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {f : M →ₗ[A] N}
    (hf : f ∈ 𝔟 • (⊤ : Submodule A (M →ₗ[A] N))) (x : M) : f x ∈ 𝔟 • (⊤ : Submodule A N) :=
  ideal_map (LinearMap.applyₗ x) hf

theorem mem_boundaries_of_mem_smul_top {i : ℤ} {x : X.X i} (hx : x ∈ 𝔟 • (⊤ : Submodule A (X.X i))) : x ∈ boundary₂ X 𝔟 i :=
  Submodule.mem_sup_right hx

theorem differential_apply_mem_boundaries {k j : ℤ} (h : k + 1 = j) (x : X.X k) : dif X k j x ∈ boundary₂ X 𝔟 j := by
  obtain rfl : k = j - 1 := by omega
  exact Submodule.mem_sup_left ⟨x, rfl⟩

theorem mem_cyc {i j : ℤ} (h : i + 1 = j) {v : X.X i} (hv : v ∈ cyc X 𝔟 i) :
    dif X i j v ∈ 𝔟 • (⊤ : Submodule A (X.X j)) := by subst h; exact hv

theorem hom_dif (f : X ⟶ Y) (i j : ℤ) (v : X.X i) : dif Y i j ((f.f i).hom v) = (f.f j).hom (dif X i j v) :=
  ConcreteCategory.congr_hom (f.comm i j) v

theorem hom_cyc (f : X ⟶ Y) {i : ℤ} {v : X.X i} (hv : v ∈ cyc X 𝔟 i) : (f.f i).hom v ∈ cyc Y 𝔟 i := by
  show dif Y i (i + 1) ((f.f i).hom v) ∈ 𝔟 • (⊤ : Submodule A (Y.X (i + 1)))
  rw [hom_dif]
  exact ideal_map _ hv

theorem hom_apply_mem_boundaries₂ (f : X ⟶ Y) {i : ℤ} {v : X.X i} (hv : v ∈ boundary₂ X 𝔟 i) : (f.f i).hom v ∈ boundary₂ Y 𝔟 i := by
  obtain ⟨_, ⟨a, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add, ← hom_dif]
  exact add_mem (differential_apply_mem_boundaries (by omega) _) (mem_boundaries_of_mem_smul_top (ideal_map _ hb))

theorem app_cyc (a : End X) {i : ℤ} {v : X.X i} (hv : v ∈ cyc X 𝔟 i) : app a i v ∈ cyc X 𝔟 i := hom_cyc a hv
theorem app_mem_boundaries_of_mem (a : End X) {i : ℤ} {v : X.X i} (hv : v ∈ boundary₂ X 𝔟 i) : app a i v ∈ boundary₂ X 𝔟 i := hom_apply_mem_boundaries₂ a hv

variable (𝔟) in
def Pres (n : ℤ) (φ : Mat X Y) : Prop :=
  ∀ i j, i + n = j → (∀ v ∈ cyc X 𝔟 i, φ i j v ∈ cyc Y 𝔟 j) ∧ ∀ v ∈ boundary₂ X 𝔟 i, φ i j v ∈ boundary₂ Y 𝔟 j

theorem pres_mat (f : X ⟶ Y) : Pres 𝔟 0 (mat f) := by
  intro i j h
  obtain rfl : i = j := by omega
  rw [mat_same]
  exact ⟨fun v => hom_cyc f, fun v => hom_apply_mem_boundaries₂ f⟩

theorem unit_smul_mem_iff {M : Type} [AddCommGroup M] [Module A M] (S : Submodule A M) (e : ℤˣ) {x : M} :
    e • x ∈ S ↔ x ∈ S := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp
  · simp [Units.smul_def]

theorem preserves_of_isChainMap_mat {n : ℤ} {φ : Mat X Y} (h : IsChainMapMod 𝔟 n φ) : Pres 𝔟 n φ := by
  intro i j hij
  subst hij
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have h1 := hom_apply_mem (h i (i + n + 1) rfl) v
    simp only [ArtinAllFields.CyclicPatchedModules.comm, Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      comp_app φ (dif X) (rfl : i + 1 = i + 1), comp_app (dif Y) φ (rfl : i + n = i + n)] at h1
    exact (unit_smul_mem_iff (𝔟 • (⊤ : Submodule A (Y.X (i + n + 1)))) n.negOnePow).1
      ((Submodule.sub_mem_iff_right _ (ideal_map _ hv)).1 h1)
  · obtain ⟨_, ⟨a, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    refine add_mem ?_ (mem_boundaries_of_mem_smul_top (ideal_map _ hb))
    have h1 := hom_apply_mem (h (i - 1) (i + n) (by omega)) a
    simp only [ArtinAllFields.CyclicPatchedModules.comm, Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      comp_app φ (dif X) (show i - 1 + 1 = i by omega), comp_app (dif Y) φ (rfl : i - 1 + n = i - 1 + n)] at h1
    refine (Submodule.sub_mem_iff_left _ ?_).1 (mem_boundaries_of_mem_smul_top h1)
    exact (unit_smul_mem_iff _ _).2 (differential_apply_mem_boundaries (by omega) _)

theorem pres_comp {n m k : ℤ} {f : Mat X Y} {g : Mat Y Z} (hg : Pres 𝔟 m g) (hf : Pres 𝔟 n f) (hk : n + m = k) :
    Pres 𝔟 k (g ∘[n] f) := by
  intro i j h
  obtain ⟨f1, f2⟩ := hf i (i + n) rfl
  obtain ⟨g1, g2⟩ := hg (i + n) j (by omega)
  exact ⟨fun v hv => g1 _ (f1 v hv), fun v hv => g2 _ (f2 v hv)⟩

theorem null_app {n : ℤ} {f : Mat X Y} (h : Null 𝔟 n f) {i j : ℤ} (hij : i + n = j) {v : X.X i} (hv : v ∈ cyc X 𝔟 i) :
    f i j v ∈ boundary₂ Y 𝔟 j := by
  obtain ⟨a, b, hab⟩ := h i j hij
  have h1 := hom_apply_mem hab v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h1
  have h2 := (Submodule.sub_mem_iff_left _ (mem_boundaries_of_mem_smul_top (ideal_map b hv))).1 (mem_boundaries_of_mem_smul_top h1)
  exact (Submodule.sub_mem_iff_left _ (differential_apply_mem_boundaries (by omega) _)).1 h2

theorem deg_cons {r : ℕ} (c : Cap r) (η : List (Cap r)) : deg (c :: η) = capDeg c + deg η := by simp [deg]

theorem pres_word {r : ℕ} {κ : Cap r → Mat X X} (h : ∀ c, IsChainMapMod 𝔟 (capDeg c) (κ c)) :
    ∀ η : List (Cap r), Pres 𝔟 (deg η) (word κ η) := by
  intro η
  induction η with
  | nil => exact pres_mat (𝟙 X)
  | cons c η ih => exact pres_comp (preserves_of_isChainMap_mat (h c)) ih (by rw [deg_cons]; omega)

variable (𝔟) in
def IntertwinesModBoundariesUnitCase (n : ℤ) (φ : Mat X Y) (a : End X) (b : End Y) : Prop :=
  ∀ i j, i + n = j → ∀ v ∈ cyc X 𝔟 i, φ i j (app a i v) - app b j (φ i j v) ∈ boundary₂ Y 𝔟 j

variable {n : ℤ} {φ : Mat X Y}

theorem IntertwinesModBoundariesUnitCase.mem {a : End X} {b : End Y} (h : IntertwinesModBoundariesUnitCase 𝔟 n φ a b) {i j : ℤ} (hij : i + n = j) {v : X.X i}
    (hv : v ∈ cyc X 𝔟 i) : φ i j (app a i v) ∈ boundary₂ Y 𝔟 j ↔ app b j (φ i j v) ∈ boundary₂ Y 𝔟 j :=
  ⟨fun m => (Submodule.sub_mem_iff_right _ m).1 (h i j hij v hv),
   fun m => (Submodule.sub_mem_iff_left _ m).1 (h i j hij v hv)⟩

theorem intertwinesModBoundariesUnitCase_of_inter {a : X ⟶ X} {b : Y ⟶ Y} (h : Inter 𝔟 n φ a b) : IntertwinesModBoundariesUnitCase 𝔟 n φ a b := by
  intro i j hij v hv
  have h1 := null_app h hij hv
  simpa only [app, Pi.sub_apply, LinearMap.sub_apply, comp_app φ (mat a) (add_zero i), comp_app (mat b) φ hij, mat_same] using h1

theorem intertwinesModBoundariesUnitCase_mat {f : X ⟶ Y} {a : X ⟶ X} {b : Y ⟶ Y} (h : a ≫ f = f ≫ b) : IntertwinesModBoundariesUnitCase 𝔟 0 (mat f) a b := by
  intro i j hij v _
  obtain rfl : i = j := by omega
  have h1 : (f.f i).hom (app (a : End X) i v) = app (b : End Y) i ((f.f i).hom v) :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h i) v
  rw [mat_same, h1, sub_self]
  exact zero_mem _

theorem IntertwinesModBoundariesUnitCase.one : IntertwinesModBoundariesUnitCase 𝔟 n φ (1 : End X) (1 : End Y) := by
  intro i j _ v _
  simp only [app_one, sub_self, zero_mem]

theorem IntertwinesModBoundariesUnitCase.mul {a a' : End X} {b b' : End Y} (h : IntertwinesModBoundariesUnitCase 𝔟 n φ a b) (h' : IntertwinesModBoundariesUnitCase 𝔟 n φ a' b') :
    IntertwinesModBoundariesUnitCase 𝔟 n φ (a * a') (b * b') := by
  intro i j hij v hv
  simp only [app_mul]
  have h1 := h i j hij _ (app_cyc a' hv)
  have h2 := app_mem_boundaries_of_mem b (h' i j hij v hv)
  rw [map_sub] at h2
  simpa using add_mem h1 h2

theorem IntertwinesModBoundariesUnitCase.pow {a : End X} {b : End Y} (h : IntertwinesModBoundariesUnitCase 𝔟 n φ a b) : ∀ m : ℕ, IntertwinesModBoundariesUnitCase 𝔟 n φ (a ^ m) (b ^ m)
  | 0 => by simpa using IntertwinesModBoundariesUnitCase.one
  | m + 1 => by rw [pow_succ, pow_succ]; exact (h.pow m).mul h

theorem IntertwinesModBoundariesUnitCase.smul {a : End X} {b : End Y} (h : IntertwinesModBoundariesUnitCase 𝔟 n φ a b) (c : A) : IntertwinesModBoundariesUnitCase 𝔟 n φ (c • a) (c • b) := by
  intro i j hij v hv
  simp only [app_smul, map_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (h i j hij v hv)

theorem IntertwinesModBoundariesUnitCase.sum {τ : Type*} {s : Finset τ} {a : τ → End X} {b : τ → End Y} (h : ∀ x ∈ s, IntertwinesModBoundariesUnitCase 𝔟 n φ (a x) (b x)) :
    IntertwinesModBoundariesUnitCase 𝔟 n φ (∑ x ∈ s, a x) (∑ x ∈ s, b x) := by
  intro i j hij v hv
  simp only [app_sum, map_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun x hx => h x hx i j hij v hv

theorem IntertwinesModBoundariesUnitCase.scal {a : End X} {b : End Y} {c c' : A} (h : IntertwinesModBoundariesUnitCase 𝔟 n φ (c • a) (c' • b)) (hc : c - 1 ∈ 𝔟) (hc' : c' - 1 ∈ 𝔟) :
    IntertwinesModBoundariesUnitCase 𝔟 n φ a b := by
  intro i j hij v hv
  have h1 := h i j hij v hv
  simp only [app_smul, map_smul] at h1
  have h2 := mem_boundaries_of_mem_smul_top (ideal_smul_mem hc (φ i j (app a i v)))
  have h3 := mem_boundaries_of_mem_smul_top (ideal_smul_mem hc' (app b j (φ i j v)))
  convert add_mem (sub_mem h1 h2) h3 using 1
  module

theorem intertwinesModBoundariesUnitCase_word {r : ℕ} {κ : Cap r → Mat X X} (hκ : ∀ c, IsChainMapMod 𝔟 (capDeg c) (κ c)) {a : End X}
    (h : ∀ c, IntertwinesModBoundariesUnitCase 𝔟 (capDeg c) (κ c) a a) : ∀ η : List (Cap r), IntertwinesModBoundariesUnitCase 𝔟 (deg η) (word κ η) a a := by
  intro η
  induction η with
  | nil => exact intertwinesModBoundariesUnitCase_mat (by simp)
  | cons c η ih =>
    intro i j hij v hv
    rw [deg_cons] at hij
    show (κ c ∘[deg η] word κ η) i j (app a i v) - app a j ((κ c ∘[deg η] word κ η) i j v) ∈ _
    rw [comp_app _ _ (rfl : i + deg η = _), comp_app _ _ (rfl : i + deg η = _)]
    have h1 := (preserves_of_isChainMap_mat (hκ c) (i + deg η) j (by omega)).2 _ (ih i _ rfl v hv)
    rw [map_sub] at h1
    simpa using add_mem h1 (h c (i + deg η) j (by omega) _ ((pres_word hκ η i _ rfl).1 v hv))

variable {ι : Type} {k : Type} [Field k] {f : k → A} {a : ι → End X} {b : ι → End Y}

theorem intertwinesModBoundariesUnitCase_prod (ca cb : A) : ∀ w : List ι, (∀ ν ∈ w, IntertwinesModBoundariesUnitCase 𝔟 n φ (ca • a ν) (cb • b ν)) →
    IntertwinesModBoundariesUnitCase 𝔟 n φ (ca ^ w.length • (w.map a).prod) (cb ^ w.length • (w.map b).prod) := by
  intro w
  induction w with
  | nil => intro _; simpa using IntertwinesModBoundariesUnitCase.one
  | cons ν w ih =>
    intro h i j hij v hv
    have h1 := ((h ν List.mem_cons_self).mul (ih fun x hx => h x (List.mem_cons_of_mem _ hx))) i j hij v hv
    simpa only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, app_mul, app_smul, map_smul, mul_smul] using h1

theorem pow_sub_one {c : A} {d m : ℕ} (hc : c ^ d - 1 ∈ 𝔟) (hm : d ∣ m) : c ^ m - 1 ∈ 𝔟 := by
  obtain ⟨q, rfl⟩ := hm
  rw [pow_mul]
  have h : c ^ d - 1 ∣ (c ^ d) ^ q - 1 := by simpa using sub_dvd_pow_sub_pow (c ^ d) 1 q
  exact Ideal.mem_of_dvd _ h hc

theorem intertwinesModBoundariesUnitCase_wordPolyEval {d : ℕ} {ca cb : A} (ha : ca ^ d - 1 ∈ 𝔟) (hb : cb ^ d - 1 ∈ 𝔟) {P : List ι →₀ k}
    (h : ∀ w ∈ P.support, d ∣ w.length ∧ ∀ ν ∈ w, IntertwinesModBoundariesUnitCase 𝔟 n φ (ca • a ν) (cb • b ν)) :
    IntertwinesModBoundariesUnitCase 𝔟 n φ (evalWords f a P) (evalWords f b P) :=
  IntertwinesModBoundariesUnitCase.sum fun w hw => IntertwinesModBoundariesUnitCase.smul ((intertwinesModBoundariesUnitCase_prod ca cb w (h w hw).2).scal (pow_sub_one ha (h w hw).1) (pow_sub_one hb (h w hw).1)) _

theorem intertwinesModBoundariesUnitCase_linearEval {ℓ : ι →₀ k} {ca cb : A} (h : ∀ ν ∈ ℓ.support, IntertwinesModBoundariesUnitCase 𝔟 n φ (ca • a ν) (cb • b ν)) :
    IntertwinesModBoundariesUnitCase 𝔟 n φ (ca • evalLetters f a ℓ) (cb • evalLetters f b ℓ) := by
  intro i j hij v hv
  have h1 := (IntertwinesModBoundariesUnitCase.sum fun ν hν => (h ν hν).smul (f (ℓ ν))) i j hij v hv
  simpa only [evalLetters, Finsupp.sum, app_smul, app_sum, Finset.smul_sum, map_sum, map_smul, smul_comm _ ca, smul_comm _ cb] using h1

theorem intertwinesModBoundariesUnitCase_linearEval_pow {ℓ : ι →₀ k} {ca cb : A} (h : ∀ ν ∈ ℓ.support, IntertwinesModBoundariesUnitCase 𝔟 n φ (ca • a ν) (cb • b ν)) :
    ∀ m : ℕ, IntertwinesModBoundariesUnitCase 𝔟 n φ (ca ^ m • evalLetters f a ℓ ^ m) (cb ^ m • evalLetters f b ℓ ^ m)
  | 0 => by simpa using IntertwinesModBoundariesUnitCase.one
  | m + 1 => by
    intro i j hij v hv
    have h1 := ((intertwinesModBoundariesUnitCase_linearEval_pow h m).mul (intertwinesModBoundariesUnitCase_linearEval (f := f) h)) i j hij v hv
    simpa only [pow_succ, app_mul, app_smul, map_smul, mul_smul, smul_comm _ ca, smul_comm _ cb] using h1

end ArtinAllFieldsProofs.TriangularCompressionAlgebra
