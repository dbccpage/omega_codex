import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Defs
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory
variable {A : Type} [CommRing A] {X Y Z T : Cx A} {𝔟 𝔠 : Ideal A} {n m k : ℤ} {r : ℕ}

section Small
variable {M N P : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
theorem small_map (f : M →ₗ[A] N) {x : M} (h : x ∈ 𝔟 • (⊤ : Submodule A M)) : f x ∈ 𝔟 • (⊤ : Submodule A N) :=
  Submodule.smul_top_le_comap_smul_top 𝔟 f h
theorem small_mono (l : 𝔟 ≤ 𝔠) {x : M} (h : x ∈ 𝔟 • (⊤ : Submodule A M)) : x ∈ 𝔠 • (⊤ : Submodule A M) :=
  Submodule.smul_mono_left l h
variable {f : M →ₗ[A] N} (h : f ∈ 𝔟 • (⊤ : Submodule A (M →ₗ[A] N)))
include h
theorem small_apply (x : M) : f x ∈ 𝔟 • (⊤ : Submodule A N) := small_map (LinearMap.applyₗ x) h
theorem small_post (g : N →ₗ[A] P) : g ∘ₗ f ∈ 𝔟 • (⊤ : Submodule A (M →ₗ[A] P)) := small_map (LinearMap.llcomp A M N P g) h
theorem small_pre (g : P →ₗ[A] M) : f ∘ₗ g ∈ 𝔟 • (⊤ : Submodule A (P →ₗ[A] N)) := small_map (LinearMap.lcomp A N g) h
end Small

@[simp] theorem dif_dif (i j l : ℤ) (x : X.X i) : dif X j l (dif X i j x) = 0 := congr($(X.d_comp_d i j l).hom x)
theorem hom_dif (f : X ⟶ Y) (i j : ℤ) (x : X.X i) : f.f j (dif X i j x) = dif Y i j (f.f i x) := congr($(f.comm i j).hom x).symm

section Comp
variable (g g' : Mat Y Z) (f f' : Mat X Y)
theorem comp_at {i : ℤ} (l : ℤ) (j : ℤ) (h : i + n = l) : (g ∘[n] f) i j = g l j ∘ₗ f i l := by subst h; rfl
theorem comp_assoc (h : Mat Z T) (e : n + m = k) : h ∘[m] g ∘[n] f = h ∘[k] (g ∘[n] f) := by
  funext i j; rw [comp_at h (g ∘[n] f) (i + n + m) _ (by omega)]; rfl
theorem add_comp : (g + g') ∘[n] f = g ∘[n] f + g' ∘[n] f := rfl
theorem sub_comp : (g - g') ∘[n] f = g ∘[n] f - g' ∘[n] f := rfl
theorem neg_comp : (-g) ∘[n] f = -(g ∘[n] f) := rfl
theorem smul_comp (a : A) : (a • g) ∘[n] f = a • g ∘[n] f := rfl
theorem zsmul_comp (a : ℤ) : (a • g) ∘[n] f = a • g ∘[n] f := rfl
@[simp] theorem zero_comp : (0 : Mat Y Z) ∘[n] f = 0 := rfl
theorem sum_comp {α : Type} (s : Finset α) (g : α → Mat Y Z) : (∑ a ∈ s, g a) ∘[n] f = ∑ a ∈ s, g a ∘[n] f := by ext; simp [comp]
theorem comp_add : g ∘[n] (f + f') = g ∘[n] f + g ∘[n] f' := by ext; simp [comp]
theorem comp_sub : g ∘[n] (f - f') = g ∘[n] f - g ∘[n] f' := by ext; simp [comp]
theorem comp_neg : g ∘[n] (-f) = -(g ∘[n] f) := by ext; simp [comp]
theorem comp_smul (a : A) : g ∘[n] (a • f) = a • g ∘[n] f := by ext; simp [comp]
theorem comp_zsmul (a : ℤ) : g ∘[n] (a • f) = a • g ∘[n] f := by ext; simp [comp]
@[simp] theorem comp_zero : g ∘[n] (0 : Mat X Y) = 0 := by ext; simp [comp]
theorem comp_sum {α : Type} (s : Finset α) (f : α → Mat X Y) : g ∘[n] (∑ a ∈ s, f a) = ∑ a ∈ s, g ∘[n] f a := by ext; simp [comp]

@[simp] theorem comp_mat_at (a : X ⟶ Y) (i j : ℤ) : (g ∘[0] mat a) i j = g i j ∘ₗ (a.f i).hom := by
  rw [comp_at _ _ i _ (add_zero i), mat_same]
theorem mat_comp_at (a : Y ⟶ Z) {i j : ℤ} (h : i + n = j) : (mat a ∘[n] f) i j = (a.f j).hom ∘ₗ f i j := by
  rw [comp_at _ _ j _ h, mat_same]
theorem mat_ne (a : X ⟶ Y) {i j : ℤ} (h : i ≠ j) : mat a i j = 0 := by simp [mat, h]
@[simp] theorem comp_mat_id : g ∘[0] mat (𝟙 Y) = g := by funext i j; simp
theorem mat_comp (a : X ⟶ Y) (b : Y ⟶ Z) : mat (a ≫ b) = mat b ∘[0] mat a := by
  funext i j; rcases eq_or_ne i j with rfl | h <;> simp [mat_ne, *]
theorem mat_add (a b : X ⟶ Y) : mat (a + b) = mat a + mat b := by
  funext i j; rcases eq_or_ne i j with rfl | h <;> simp [mat_ne, *]
theorem mat_sub (a b : X ⟶ Y) : mat (a - b) = mat a - mat b := by
  funext i j; rcases eq_or_ne i j with rfl | h <;> simp [mat_ne, *]
theorem mat_smul (c : A) (a : X ⟶ Y) : mat (c • a) = c • mat a := by
  funext i j; rcases eq_or_ne i j with rfl | h <;> simp [mat_ne, *]
@[simp] theorem mat_zero : mat (0 : X ⟶ Y) = 0 := by
  funext i j; rcases eq_or_ne i j with rfl | h <;> simp [mat_ne, *]
end Comp

variable {g g' : Mat Y Z} {f f' f'' : Mat X Y}

theorem IsChainMapMod.entry (h : IsChainMapMod 𝔟 n f) (i i' j j' : ℤ) (e : i + n = j ∧ i + 1 = i' ∧ j + 1 = j' := by omega) :
    f i' j' ∘ₗ dif X i i' - n.negOnePow • dif Y j j' ∘ₗ f i j ∈ 𝔟 • (⊤ : Submodule A (X.X i →ₗ[A] Y.X j')) := by
  obtain ⟨rfl, rfl, e⟩ := e; exact h i j' e
theorem IsChainMapMod.of_entry (h : ∀ i j, i + n = j → f (i + 1) (j + 1) ∘ₗ dif X i (i + 1) - n.negOnePow • dif Y j (j + 1) ∘ₗ f i j ∈
    𝔟 • (⊤ : Submodule A (X.X i →ₗ[A] Y.X (j + 1)))) : IsChainMapMod 𝔟 n f := by rintro i _ rfl; exact h i _ rfl
theorem IsChainMapMod.mono (h : IsChainMapMod 𝔟 n f) (l : 𝔟 ≤ 𝔠) : IsChainMapMod 𝔠 n f := fun i j e => small_mono l (h i j e)
theorem IsChainMapMod.congr (h : IsChainMapMod 𝔟 n f) (e : ∀ i j, i + n = j → f' i j = f i j) : IsChainMapMod 𝔟 n f' := .of_entry fun i j c => by
  rw [e i j c, e _ _ (by omega)]; exact h.entry i (i + 1) j (j + 1)
theorem isCh_zero_mat (a : X ⟶ Y) : IsChainMapMod 𝔟 0 (mat a) := .of_entry fun i j c => by
  obtain rfl : i = j := by omega
  convert Submodule.zero_mem _; ext x; simp [hom_dif]
theorem IsChainMapMod.zero : IsChainMapMod 𝔟 n (0 : Mat X Y) := .of_entry fun i j _ => by simp
theorem IsChainMapMod.add (h : IsChainMapMod 𝔟 n f) (h' : IsChainMapMod 𝔟 n f') : IsChainMapMod 𝔟 n (f + f') := fun i j c => by
  convert add_mem (h i j c) (h' i j c) using 1; simp [comm, add_comp, comp_add]; abel
theorem IsChainMapMod.smul (h : IsChainMapMod 𝔟 n f) (a : A) : IsChainMapMod 𝔟 n (a • f) := fun i j c => by
  convert Submodule.smul_mem _ a (h i j c) using 1; simp [comm, smul_comp, comp_smul, smul_sub, smul_comm a]
theorem IsChainMapMod.neg (h : IsChainMapMod 𝔟 n f) : IsChainMapMod 𝔟 n (-f) := (h.smul (-1)).congr (by simp)
theorem IsChainMapMod.sub (h : IsChainMapMod 𝔟 n f) (h' : IsChainMapMod 𝔟 n f') : IsChainMapMod 𝔟 n (f - f') := sub_eq_add_neg f f' ▸ h.add h'.neg
theorem IsChainMapMod.zsmul (h : IsChainMapMod 𝔟 n f) (a : ℤ) : IsChainMapMod 𝔟 n (a • f) := (h.smul a).congr fun i j _ => (Int.cast_smul_eq_zsmul A a (f i j)).symm
theorem IsChainMapMod.sum {α : Type} {s : Finset α} {f : α → Mat X Y} (h : ∀ a ∈ s, IsChainMapMod 𝔟 n (f a)) : IsChainMapMod 𝔟 n (∑ a ∈ s, f a) :=
  Finset.sum_induction f _ (fun _ _ => IsChainMapMod.add) IsChainMapMod.zero h
theorem IsChainMapMod.comp (hg : IsChainMapMod 𝔟 m g) (hf : IsChainMapMod 𝔟 n f) (e : n + m = k := by omega) : IsChainMapMod 𝔟 k (g ∘[n] f) := .of_entry fun i j c => by
  convert add_mem (small_post (hf.entry i (i + 1) (i + n) (i + 1 + n)) (g _ (j + 1)))
    (small_pre (hg.entry (i + n) (i + 1 + n) j (j + 1)) (n.negOnePow • f i _)) using 1
  ext x; simp [CyclicPatchedModules.comp, ← e, Int.negOnePow_add, mul_smul, smul_sub]

variable (X Y 𝔟) in
def nulls (i j : ℤ) : Submodule A (X.X i →ₗ[A] Y.X j) where
  carrier := {f | ∃ (a : X.X i →ₗ[A] Y.X (j - 1)) (b : X.X (i + 1) →ₗ[A] Y.X j),
    f - dif Y (j - 1) j ∘ₗ a - b ∘ₗ dif X i (i + 1) ∈ 𝔟 • (⊤ : Submodule A (X.X i →ₗ[A] Y.X j))}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun ⟨a, b, h⟩ ⟨a', b', h'⟩ => ⟨a + a', b + b', by convert add_mem h h' using 1; ext; simp; abel⟩
  smul_mem' := fun c _ ⟨a, b, h⟩ => ⟨c • a, c • b, by convert Submodule.smul_mem _ c h using 1; ext; simp [smul_sub]⟩

theorem null_iff : Null 𝔟 n f ↔ ∀ i j, i + n = j → f i j ∈ nulls X Y 𝔟 i j := Iff.rfl
theorem Null.entry (h : Null 𝔟 n f) (i j : ℤ) (e : i + n = j := by omega) : f i j ∈ nulls X Y 𝔟 i j := h i j e
theorem Null.mono (h : Null 𝔟 n f) (l : 𝔟 ≤ 𝔠) : Null 𝔠 n f := fun i j e => let ⟨a, b, h⟩ := h i j e; ⟨a, b, small_mono l h⟩
theorem Null.congr (h : Null 𝔟 n f) (e : ∀ i j, i + n = j → f' i j = f i j) : Null 𝔟 n f' := fun i j c => e i j c ▸ h i j c
theorem Null.zero : Null 𝔟 n (0 : Mat X Y) := fun i j _ => (nulls X Y 𝔟 i j).zero_mem
theorem Null.add (h : Null 𝔟 n f) (h' : Null 𝔟 n f') : Null 𝔟 n (f + f') := fun i j _ => add_mem (h.entry i j) (h'.entry i j)
theorem Null.sub (h : Null 𝔟 n f) (h' : Null 𝔟 n f') : Null 𝔟 n (f - f') := fun i j _ => sub_mem (h.entry i j) (h'.entry i j)
theorem Null.neg (h : Null 𝔟 n f) : Null 𝔟 n (-f) := fun i j _ => neg_mem (h.entry i j)
theorem Null.smul (h : Null 𝔟 n f) (a : A) : Null 𝔟 n (a • f) := fun i j _ => Submodule.smul_mem _ a (h.entry i j)
theorem Null.zsmul (h : Null 𝔟 n f) (a : ℤ) : Null 𝔟 n (a • f) := fun i j _ => zsmul_mem (h.entry i j) a
theorem Null.sum {α : Type} {s : Finset α} {f : α → Mat X Y} (h : ∀ a ∈ s, Null 𝔟 n (f a)) : Null 𝔟 n (∑ a ∈ s, f a) :=
  Finset.sum_induction f _ (fun _ _ => Null.add) Null.zero h
theorem Null.sum_deg {α : Type} (s : ℤ → Finset α) {f : α → Mat X Y} (h : ∀ a, Null 𝔟 n (f a)) :
    Null 𝔟 n fun i => ∑ a ∈ s i, f a i := null_iff.2 fun i j _ => by
  rw [Finset.sum_apply]; exact sum_mem fun a _ => (h a).entry i j
theorem Null.refl (f : Mat X Y) : Null 𝔟 n (f - f) := Null.zero.congr (by simp)
theorem Null.symm (h : Null 𝔟 n (f - f')) : Null 𝔟 n (f' - f) := h.neg.congr (by simp)
theorem Null.trans (h : Null 𝔟 n (f - f')) (h' : Null 𝔟 n (f' - f'')) : Null 𝔟 n (f - f'') := (h.add h').congr (by simp)

theorem IsChainMapMod.post_nulls (hg : IsChainMapMod 𝔟 m g) {i l : ℤ} {φ : X.X i →ₗ[A] Y.X l} (h : φ ∈ nulls X Y 𝔟 i l) (j : ℤ)
    (e : l + m = j := by omega) : g l j ∘ₗ φ ∈ nulls X Z 𝔟 i j := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨m.negOnePow • g _ _ ∘ₗ a, g _ _ ∘ₗ b, ?_⟩
  convert add_mem (small_post h (g l j)) (small_pre (hg.entry (l - 1) l (j - 1) j) a) using 1
  ext; simp; abel
theorem IsChainMapMod.pre_nulls (hf : IsChainMapMod 𝔟 n f) {l j : ℤ} {φ : Y.X l →ₗ[A] Z.X j} (h : φ ∈ nulls Y Z 𝔟 l j) (i : ℤ)
    (e : i + n = l := by omega) : φ ∘ₗ f i l ∈ nulls X Z 𝔟 i j := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨a ∘ₗ f _ _, n.negOnePow • b ∘ₗ f _ _, ?_⟩
  convert sub_mem (small_pre h (f i l)) (small_post (hf.entry i (i + 1) l (l + 1)) (n.negOnePow • b)) using 1
  ext; simp [smul_sub, smul_smul]
theorem IsChainMapMod.comp_null (hg : IsChainMapMod 𝔟 m g) (hf : Null 𝔟 n f) (e : n + m = k := by omega) : Null 𝔟 k (g ∘[n] f) :=
  fun i j _ => hg.post_nulls (hf.entry i (i + n)) j
theorem Null.comp (hg : Null 𝔟 m g) (hf : IsChainMapMod 𝔟 n f) (e : n + m = k := by omega) : Null 𝔟 k (g ∘[n] f) :=
  fun i j _ => hf.pre_nulls (hg.entry (i + n) j) i

section Inter
variable {a a' : X ⟶ X} {b b' : Y ⟶ Y} {c : Z ⟶ Z}
theorem inter_iff : Inter 𝔟 n f a b ↔ ∀ i j, i + n = j → f i j ∘ₗ (a.f i).hom - (b.f j).hom ∘ₗ f i j ∈ nulls X Y 𝔟 i j :=
  null_iff.trans (forall₃_congr fun i j e => by simp [mat_comp_at _ _ e])
theorem Inter.entry (h : Inter 𝔟 n f a b) (i j : ℤ) (e : i + n = j := by omega) :
    f i j ∘ₗ (a.f i).hom - (b.f j).hom ∘ₗ f i j ∈ nulls X Y 𝔟 i j := inter_iff.1 h i j e
theorem Inter.mono (h : Inter 𝔟 n f a b) (l : 𝔟 ≤ 𝔠) : Inter 𝔠 n f a b := Null.mono h l
theorem inter_mat {φ : X ⟶ Y} (h : a ≫ φ = φ ≫ b) : Inter 𝔟 0 (mat φ) a b := by
  rw [Inter, ← mat_comp, ← mat_comp, h]; exact .refl _
theorem Inter.one : Inter 𝔟 n f (𝟙 X) (𝟙 Y) := inter_iff.2 fun i j _ => by simp
theorem Inter.add (h : Inter 𝔟 n f a b) (h' : Inter 𝔟 n f a' b') : Inter 𝔟 n f (a + a') (b + b') := inter_iff.2 fun i j _ => by
  convert add_mem (h.entry i j) (h'.entry i j) using 1; ext; simp; abel
theorem Inter.smul (h : Inter 𝔟 n f a b) (t : A) : Inter 𝔟 n f (t • a) (t • b) := inter_iff.2 fun i j _ => by
  convert Submodule.smul_mem _ t (h.entry i j) using 1; ext; simp [smul_sub]
theorem Inter.mul (h : Inter 𝔟 n f a b) (h' : Inter 𝔟 n f a' b') : Inter 𝔟 n f (a ≫ a') (b ≫ b') := inter_iff.2 fun i j _ => by
  convert add_mem ((isCh_zero_mat a).pre_nulls (h'.entry i j) i) ((isCh_zero_mat b').post_nulls (h.entry i j) j) using 1; ext; simp
theorem Inter.comp (h' : Inter 𝔟 m g b c) (h : Inter 𝔟 n f a b) (hg : IsChainMapMod 𝔟 m g) (hf : IsChainMapMod 𝔟 n f) (e : n + m = k := by omega) :
    Inter 𝔟 k (g ∘[n] f) a c := inter_iff.2 fun i j _ => by
  convert add_mem (hg.post_nulls (h.entry i (i + n)) j) (hf.pre_nulls (h'.entry (i + n) j) i) using 1; ext; simp [CyclicPatchedModules.comp]
end Inter

@[simp] theorem capDeg_none : capDeg (none : Cap r) = 2 := rfl
@[simp] theorem capDeg_some (a : Fin (r + 1)) : capDeg (some a) = 1 := rfl
@[simp] theorem deg_nil : deg ([] : List (Cap r)) = 0 := rfl
@[simp] theorem deg_cons (c : Cap r) (η : List (Cap r)) : deg (c :: η) = capDeg c + deg η := by simp [deg]
@[simp] theorem deg_append (η η' : List (Cap r)) : deg (η ++ η') = deg η + deg η' := by simp [deg]
@[simp] theorem deg_map_some (η : List (Fin (r + 1))) : deg (η.map some) = η.length := by induction η <;> simp [*, add_comm]
theorem deg_eq (η : List (Cap r)) : deg η = η.length + η.count none := by
  induction η with
  | nil => rfl
  | cons c η ih => cases c <;> simp [ih] <;> ring
theorem deg_nonneg (η : List (Cap r)) : 0 ≤ deg η := by rw [deg_eq]; omega

section Word
variable {κ : Cap r → Mat X X} {κ' : Cap r → Mat Y Y}
@[simp] theorem word_nil_at (i : ℤ) : word κ [] i i = LinearMap.id := by simp [word]
@[simp] theorem word_singleton (c : Cap r) : word κ [c] = κ c := by simp [word]
theorem word_append_at (η' η : List (Cap r)) (i l j : ℤ) (e : i + deg η = l) (e' : l + deg η' = j) :
    word κ (η' ++ η) i j = word κ η' l j ∘ₗ word κ η i l := by
  induction η' generalizing j with
  | nil =>
    obtain rfl : l = j := by simpa using e'
    simp
  | cons c η' ih => rw [List.cons_append, word, comp_at _ _ (l + deg η') _ (by simp; omega), ih _ rfl]; rfl
theorem isCh_deg_word (h : ∀ c, IsChainMapMod 𝔟 (capDeg c) (κ c)) : ∀ η, IsChainMapMod 𝔟 (deg η) (word κ η)
  | [] => isCh_zero_mat _
  | c :: η => (h c).comp (isCh_deg_word h η) (by simp [add_comm])
theorem null_word {φ : X ⟶ Y} (h : ∀ c, IsChainMapMod 𝔟 (capDeg c) (κ c)) (h' : ∀ c, IsChainMapMod 𝔟 (capDeg c) (κ' c))
    (e : ∀ c, Null 𝔟 (capDeg c) (κ' c ∘[0] mat φ - mat φ ∘[capDeg c] κ c)) (η : List (Cap r)) :
    Null 𝔟 (deg η) (word κ' η ∘[0] mat φ - mat φ ∘[deg η] word κ η) := by
  induction η with
  | nil => simpa [word, ← mat_comp] using Null.zero
  | cons c η ih =>
    refine null_iff.2 fun i j d => ?_
    have d' : i + deg η + capDeg c = j := by rw [deg_cons] at d; omega
    convert add_mem ((h' c).post_nulls (ih.entry i (i + deg η)) j) ((isCh_deg_word h η).pre_nulls ((e c).entry (i + deg η) j) i) using 1
    simp only [Pi.sub_apply, comp_mat_at, mat_comp_at _ _ d, mat_comp_at _ _ d', mat_comp_at _ _ rfl]
    ext; simp [word, comp]
end Word

variable {i : ℤ} {x x' : X.X i}

theorem mem_cyc_iff {j : ℤ} (e : i + 1 = j) : x ∈ cyc X 𝔟 i ↔ dif X i j x ∈ 𝔟 • (⊤ : Submodule A (X.X j)) := by subst e; rfl
theorem mem_boundaries_iff_sub_mem_smul_top {j : ℤ} (e : j + 1 = i) : x ∈ boundary₂ X 𝔟 i ↔ ∃ y, x - dif X j i y ∈ 𝔟 • (⊤ : Submodule A (X.X i)) := by
  obtain rfl : j = i - 1 := by omega
  rw [boundary₂, Submodule.mem_sup]
  exact ⟨by rintro ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩; exact ⟨y, by simpa⟩, fun ⟨y, h⟩ => ⟨_, ⟨y, rfl⟩, _, h, by simp⟩⟩
theorem cyc_mono (l : 𝔟 ≤ 𝔠) : cyc X 𝔟 i ≤ cyc X 𝔠 i := Submodule.comap_mono (Submodule.smul_mono_left l)
theorem bdy_le_bdy_of_le (l : 𝔟 ≤ 𝔠) : boundary₂ X 𝔟 i ≤ boundary₂ X 𝔠 i := sup_le_sup_left (Submodule.smul_mono_left l) _
theorem boundaries_le_cycles₃ : boundary₂ X 𝔟 i ≤ cyc X 𝔟 i :=
  sup_le (by rintro _ ⟨y, rfl⟩; simp [cyc]) (Submodule.smul_top_le_comap_smul_top _ _)
theorem smul_mem_boundaries {a : A} (h : a ∈ 𝔟) (x : X.X i) : a • x ∈ boundary₂ X 𝔟 i := Submodule.mem_sup_right (Submodule.smul_mem_smul h trivial)

theorem IsChainMapMod.map_cyc (h : IsChainMapMod 𝔟 n f) (hx : x ∈ cyc X 𝔟 i) (j : ℤ) (e : i + n = j := by omega) : f i j x ∈ cyc Y 𝔟 j := by
  have := Submodule.smul_of_tower_mem _ n.negOnePow
    (sub_mem (small_map (f _ (j + 1)) ((mem_cyc_iff rfl).1 hx)) (small_apply (h.entry i (i + 1) j (j + 1)) x))
  rw [mem_cyc_iff rfl]; simpa [smul_smul] using this
theorem IsChainMapMod.map_mem_bdy_of_isCh (h : IsChainMapMod 𝔟 n f) (hx : x ∈ boundary₂ X 𝔟 i) (j : ℤ) (e : i + n = j := by omega) : f i j x ∈ boundary₂ Y 𝔟 j := by
  rw [mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel _ 1)] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  exact ⟨n.negOnePow • f _ _ y, by simpa using add_mem (small_map (f i j) hy) (small_apply (h.entry (i - 1) i (j - 1) j) y)⟩
theorem hom_cyc (φ : X ⟶ Y) (hx : x ∈ cyc X 𝔟 i) : φ.f i x ∈ cyc Y 𝔟 i := by simpa using (isCh_zero_mat φ).map_cyc hx i
theorem hom_apply_mem_boundaries₃ (φ : X ⟶ Y) (hx : x ∈ boundary₂ X 𝔟 i) : φ.f i x ∈ boundary₂ Y 𝔟 i := by simpa using (isCh_zero_mat φ).map_mem_bdy_of_isCh hx i
theorem Null.map_cyc (h : Null 𝔟 n f) (hx : x ∈ cyc X 𝔟 i) (j : ℤ) (e : i + n = j := by omega) : f i j x ∈ boundary₂ Y 𝔟 j := by
  obtain ⟨a, b, h⟩ := h i j e
  exact (mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel _ 1)).2 ⟨a x, by simpa using add_mem (small_apply h x) (small_map b ((mem_cyc_iff rfl).1 hx))⟩

variable (𝔟) in
def cl : X.X i →ₗ[A] X.X i ⧸ boundary₂ X 𝔟 i := Submodule.mkQ _

theorem cl_eq_zero : cl 𝔟 x = 0 ↔ x ∈ boundary₂ X 𝔟 i := Submodule.Quotient.mk_eq_zero _
theorem cl_eq : cl 𝔟 x = cl 𝔟 x' ↔ x - x' ∈ boundary₂ X 𝔟 i := Submodule.Quotient.eq _
theorem cl_eq_smul {a : A} : cl 𝔟 x = a • cl 𝔟 x' ↔ x - a • x' ∈ boundary₂ X 𝔟 i := by rw [← map_smul, cl_eq]
theorem smul_cl_eq_zero {a : A} : a • cl 𝔟 x = 0 ↔ a • x ∈ boundary₂ X 𝔟 i := by rw [← map_smul, cl_eq_zero]
theorem cl_mono (l : 𝔟 ≤ 𝔠) (h : cl 𝔟 x = cl 𝔟 x') : cl 𝔠 x = cl 𝔠 x' := cl_eq.2 (bdy_le_bdy_of_le l (cl_eq.1 h))
theorem cl_smul_mono {a : A} (l : 𝔟 ≤ 𝔠) (h : cl 𝔟 x = a • cl 𝔟 x') : cl 𝔠 x = a • cl 𝔠 x' := cl_eq_smul.2 (bdy_le_bdy_of_le l (cl_eq_smul.1 h))
theorem IsChainMapMod.cl_congr (h : IsChainMapMod 𝔟 n f) (hx : cl 𝔟 x = cl 𝔟 x') (j : ℤ) (e : i + n = j := by omega) :
    cl 𝔟 (f i j x) = cl 𝔟 (f i j x') := cl_eq.2 (by simpa using h.map_mem_bdy_of_isCh (cl_eq.1 hx) j)
theorem IsChainMapMod.cl_smul {a : A} (h : IsChainMapMod 𝔟 n f) (hx : cl 𝔟 x = a • cl 𝔟 x') (j : ℤ) (e : i + n = j := by omega) :
    cl 𝔟 (f i j x) = a • cl 𝔟 (f i j x') := cl_eq_smul.2 (by simpa using h.map_mem_bdy_of_isCh (cl_eq_smul.1 hx) j)
theorem IsChainMapMod.cl_zero (h : IsChainMapMod 𝔟 n f) (hx : cl 𝔟 x = 0) (j : ℤ) (e : i + n = j := by omega) : cl 𝔟 (f i j x) = 0 :=
  cl_eq_zero.2 (h.map_mem_bdy_of_isCh (cl_eq_zero.1 hx) j)
theorem IsChainMapMod.smul_cl_zero {a : A} (h : IsChainMapMod 𝔟 n f) (hx : a • cl 𝔟 x = 0) (j : ℤ) (e : i + n = j := by omega) :
    a • cl 𝔟 (f i j x) = 0 := smul_cl_eq_zero.2 (by simpa using h.map_mem_bdy_of_isCh (smul_cl_eq_zero.1 hx) j)
theorem hom_cl_congr (φ : X ⟶ Y) (hx : cl 𝔟 x = cl 𝔟 x') : cl 𝔟 (φ.f i x) = cl 𝔟 (φ.f i x') := by
  simpa using (isCh_zero_mat φ).cl_congr hx i
theorem hom_cl_smul {a : A} (φ : X ⟶ Y) (hx : cl 𝔟 x = a • cl 𝔟 x') : cl 𝔟 (φ.f i x) = a • cl 𝔟 (φ.f i x') := by
  simpa using (isCh_zero_mat φ).cl_smul hx i
theorem Null.cl_congr (h : Null 𝔟 n (f - f')) (hx : x ∈ cyc X 𝔟 i) (j : ℤ) (e : i + n = j := by omega) :
    cl 𝔟 (f i j x) = cl 𝔟 (f' i j x) := cl_eq.2 (h.map_cyc hx j)
theorem Null.square {φ : X ⟶ Z} {ψ : Y ⟶ T} {g : Mat Z T} (h : Null 𝔟 n (g ∘[0] mat φ - mat ψ ∘[n] f)) (hx : x ∈ cyc X 𝔟 i) (j : ℤ)
    (e : i + n = j := by omega) : cl 𝔟 (g i j (φ.f i x)) = cl 𝔟 (ψ.f j (f i j x)) := by
  simpa [mat_comp_at _ _ e] using h.cl_congr hx j
end ArtinAllFields.CyclicPatchedModules
