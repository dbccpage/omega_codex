import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.KoszulPermutation.PermTw
open CategoryTheory

universe v w
variable {C : Type w} [Category.{v} C] [Preadditive C] {R : Type} [CommRing R] [Linear R C] {W : C}
  {ι : Type} [Fintype ι] (X : ι → (W ⟶ W)) (p e b : ℕ) (y : ι → R)

def Rep (F : W ⟶ W) (n : ℕ) : Prop := ∃ (l : R) (s : ι → (W ⟶ W)), l ∣ (p : R) ^ (n * b) ∧
  (∀ a a', s a ≫ X a' = X a' ≫ s a) ∧ p ^ (n * e) • F = l • 𝟙 W + ∑ a, s a ≫ (p ^ e • X a - y a • 𝟙 W)

variable {X p e b y}

theorem rep_id : Rep X p e b y (𝟙 W) 0 :=
  ⟨1, 0, by simp, by simp, by simp⟩

theorem comp_aux {F G : W ⟶ W} {l l' : R} {s s' : ι → (W ⟶ W)}
    (hF : F = l • 𝟙 W + ∑ a, s a ≫ (p ^ e • X a - y a • 𝟙 W))
    (hG : G = l' • 𝟙 W + ∑ a, s' a ≫ (p ^ e • X a - y a • 𝟙 W)) (cG : ∀ a, G ≫ X a = X a ≫ G) :
    F ≫ G = (l * l') • 𝟙 W + ∑ a, (l • s' a + s a ≫ G) ≫ (p ^ e • X a - y a • 𝟙 W) := by
  have hD : ∀ a, (p ^ e • X a - y a • 𝟙 W) ≫ G = G ≫ (p ^ e • X a - y a • 𝟙 W) := fun a => by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.nsmul_comp, Preadditive.comp_nsmul, cG,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have e1 : l • G = (l * l') • 𝟙 W + ∑ a, (l • s' a) ≫ (p ^ e • X a - y a • 𝟙 W) := by
    rw [hG, smul_add, smul_smul, Finset.smul_sum]
    simp only [Linear.smul_comp]
  rw [hF, Preadditive.add_comp, Linear.smul_comp, Category.id_comp, Preadditive.sum_comp, e1, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Category.assoc, hD, Preadditive.add_comp, Category.assoc]

theorem rep_comp {F G : W ⟶ W} {n n' : ℕ} (hF : Rep X p e b y F n) (hG : Rep X p e b y G n')
    (cG : ∀ a, G ≫ X a = X a ≫ G) : Rep X p e b y (F ≫ G) (n + n') := by
  obtain ⟨l, s, hl, hs, hF⟩ := hF
  obtain ⟨l', s', hl', hs', hG⟩ := hG
  obtain ⟨G', hG'⟩ : ∃ G', G' = p ^ (n' * e) • G := ⟨_, rfl⟩
  have cG' : ∀ a, G' ≫ X a = X a ≫ G' := fun a => by
    rw [hG', Preadditive.nsmul_comp, Preadditive.comp_nsmul, cG]
  rw [← hG'] at hG
  refine ⟨l * l', fun a => l • s' a + s a ≫ G', ?_, ?_, ?_⟩
  · rw [add_mul, pow_add]; exact mul_dvd_mul hl hl'
  · intro a a'
    rw [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, hs', Category.assoc, cG',
      ← Category.assoc, hs, Category.assoc]
  · rw [show p ^ ((n + n') * e) • (F ≫ G) = (p ^ (n * e) • F) ≫ G' by
      rw [hG', Preadditive.nsmul_comp, Preadditive.comp_nsmul, smul_smul, ← pow_add, ← add_mul]]
    exact comp_aux hF hG cG'

theorem rep_factor (q : ℕ) (i j : ι) (hd : (q : R) * y i - y j ∣ (p : R) ^ b) : Rep X p e b y (q • X i - X j) 1 := by
  classical
  refine ⟨(q : R) * y i - y j, fun a => (Pi.single i ((q : R) • 𝟙 W) : ι → (W ⟶ W)) a - (Pi.single j (𝟙 W) : ι → (W ⟶ W)) a, by simpa using hd, ?_, ?_⟩
  · intro a a'
    simp only [Pi.single_apply]
    split_ifs <;> simp
  · have h1 : ∀ (k : ι) (c : W ⟶ W), ∑ a, (Pi.single k c : ι → (W ⟶ W)) a ≫ (p ^ e • X a - y a • 𝟙 W) = c ≫ (p ^ e • X k - y k • 𝟙 W) :=
      fun k c => (Fintype.sum_eq_single k fun a ha => by simp [ha]).trans (by simp)
    simp only [Preadditive.sub_comp, Finset.sum_sub_distrib, h1, Linear.smul_comp, Category.id_comp, one_mul]
    rw [← Nat.cast_smul_eq_nsmul R (p ^ e), ← Nat.cast_smul_eq_nsmul R q, ← Nat.cast_smul_eq_nsmul R (p ^ e)]
    module

omit [Fintype ι] in
theorem comm_factor {Z : W ⟶ W} (q : ℕ) (i j : ι) (hZ : ∀ a, Z ≫ X a = X a ≫ Z) :
    Z ≫ (q • X i - X j) = (q • X i - X j) ≫ Z := by
  rw [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.comp_nsmul, Preadditive.nsmul_comp, hZ, hZ]

end ArtinAllFieldsProofs.KoszulPermutation.PermTw
