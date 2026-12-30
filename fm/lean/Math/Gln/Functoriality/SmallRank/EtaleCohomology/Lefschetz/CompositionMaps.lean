import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
def lcomp {f : X ⟶ Y} {g : Y ⟶ Z} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L) (m k : ℤ) (M : D Λ Z) (fg : X ⟶ Z)
    (h : f ≫ g = fg) (hk : n + m = k) : DerivedArrowOver g m L M →ₗ[Λ] DerivedArrowOver fg k K M where
  toFun ψ := φ.comp ψ fg k h hk
  map_add' _ _ := comp_add _ _ _ _ _
  map_smul' _ _ := comp_smul _ _ _ _ _
@[simp] lemma lcomp_apply {f : X ⟶ Y} {g : Y ⟶ Z} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L) (m k : ℤ)
    (M : D Λ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (hk : n + m = k) (ψ : DerivedArrowOver g m L M) :
    φ.lcomp m k M fg h hk ψ = φ.comp ψ fg k h hk := rfl
def rightCompLinear {f : X ⟶ Y} {g : Y ⟶ Z} {m : ℤ} {L : D Λ Y} {M : D Λ Z} (ψ : DerivedArrowOver g m L M) (n k : ℤ) (K : D Λ X) (fg : X ⟶ Z)
    (h : f ≫ g = fg) (hk : n + m = k) : DerivedArrowOver f n K L →ₗ[Λ] DerivedArrowOver fg k K M where
  toFun φ := φ.comp ψ fg k h hk
  map_add' _ _ := add_comp _ _ _ _ _
  map_smul' _ _ := smul_comp _ _ _ _ _
@[simp] lemma rightCompLinear_apply {f : X ⟶ Y} {g : Y ⟶ Z} {m : ℤ} {L : D Λ Y} {M : D Λ Z} (ψ : DerivedArrowOver g m L M) (n k : ℤ)
    (K : D Λ X) (fg : X ⟶ Z) (h : f ≫ g = fg) (hk : n + m = k) (φ : DerivedArrowOver f n K L) :
    ψ.rightCompLinear n k K fg h hk φ = φ.comp ψ fg k h hk := rfl
theorem assoc1 {n m p a b c : ℤ} {K L M N : D Λ X} (α : DerivedArrowOver (𝟙 X) n K L) (β : DerivedArrowOver (𝟙 X) m L M) (γ : DerivedArrowOver (𝟙 X) p M N)
    (h₁ : n + m = a) (h₂ : m + p = b) (h₃ : a + p = c) :
    (α.comp β (𝟙 X) a).comp γ (𝟙 X) c = α.comp (β.comp γ (𝟙 X) b) (𝟙 X) c :=
  comp_assoc α β γ (by simp) (by simp) (by simp) h₁ h₂ h₃
theorem comp_sub' {f : X ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} (φ : DerivedArrowOver f n K L)
    (ψ ψ' : DerivedArrowOver g m L M) {fg k} (h hk) : φ.comp (ψ - ψ') fg k h hk = φ.comp ψ fg k h hk - φ.comp ψ' fg k h hk :=
  map_sub (φ.lcomp m k M fg h hk) ψ ψ'
theorem sub_comp' {f : X ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} (φ φ' : DerivedArrowOver f n K L)
    (ψ : DerivedArrowOver g m L M) {fg k} (h hk) : (φ - φ').comp ψ fg k h hk = φ.comp ψ fg k h hk - φ'.comp ψ fg k h hk :=
  map_sub (ψ.rightCompLinear n k K fg h hk) φ φ'
theorem sum_comp' {f : X ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} {ι : Type*}
    (s : Finset ι) (φ : ι → DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg k} (h hk) :
    (∑ i ∈ s, φ i).comp ψ fg k h hk = ∑ i ∈ s, (φ i).comp ψ fg k h hk :=
  map_sum (ψ.rightCompLinear n k K fg h hk) φ s
theorem comp_sum' {f : X ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} {ι : Type*}
    (s : Finset ι) (φ : DerivedArrowOver f n K L) (ψ : ι → DerivedArrowOver g m L M) {fg k} (h hk) :
    φ.comp (∑ i ∈ s, ψ i) fg k h hk = ∑ i ∈ s, φ.comp (ψ i) fg k h hk :=
  map_sum (φ.lcomp m k M fg h hk) ψ s
@[simp] lemma actL_apply' {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (h : m + n = k)
    (c : EtaleHypercohomology L n) : φ.actLinearMap n k h c = φ.act c k := rfl
end DerivedArrowOver
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {Y S : SmallScheme₂} (q : Y ⟶ S)
namespace DerivedArrowOver
theorem pull_ex {A B : D Λ S} {A' B' : D Λ Y} (cA : DerivedArrowOver q 0 A' A) (cB : DerivedArrowOver q 0 B' B) (hB : cB.IsCartesianOfDegree) {k : ℤ}
    (α : DerivedArrowOver (𝟙 S) k A B) : ∃ α' : DerivedArrowOver (𝟙 Y) k A' B', α'.comp cB q k = cA.comp α q k :=
  (hB.bij (𝟙 Y) q (by simp) k k (by omega) A').2 _
theorem pull_uniq {B : D Λ S} {A' B' : D Λ Y} (cB : DerivedArrowOver q 0 B' B) (hB : cB.IsCartesianOfDegree) {k : ℤ}
    {α' β' : DerivedArrowOver (𝟙 Y) k A' B'} (h : α'.comp cB q k = β'.comp cB q k) : α' = β' :=
  (hB.bij (𝟙 Y) q (by simp) k k (by omega) A').1 h
theorem pull_comp {A B C : D Λ S} {A' B' C' : D Λ Y} (cA : DerivedArrowOver q 0 A' A) (cB : DerivedArrowOver q 0 B' B) (cC : DerivedArrowOver q 0 C' C)
    {k m p : ℤ} {α : DerivedArrowOver (𝟙 S) k A B} {β : DerivedArrowOver (𝟙 S) m B C} {α' : DerivedArrowOver (𝟙 Y) k A' B'} {β' : DerivedArrowOver (𝟙 Y) m B' C'}
    (hα : α'.comp cB q k = cA.comp α q k) (hβ : β'.comp cC q m = cB.comp β q m) (hp : k + m = p) :
    (α'.comp β' (𝟙 Y) p).comp cC q p = cA.comp (α.comp β (𝟙 S) p) q p := by
  rw [comp_assoc (ef := 𝟙 Y) (fg := q) (efg := q) (a := p) (b := m) (c := p) α' β' cC (by simp) (by simp) (by simp) hp (by omega) (by omega), hβ,
    ← comp_assoc (ef := q) (fg := q) (efg := q) (a := k) (b := m) (c := p) α' cB β (by simp) (by simp) (by simp) (by omega) (by omega) hp, hα,
    comp_assoc (ef := q) (fg := 𝟙 S) (efg := q) (a := k) (b := p) (c := p) cA α β (by simp) (by simp) (by simp) (by omega) hp (by omega)]
theorem pull_smul_id {A : D Λ S} {A' : D Λ Y} (cA : DerivedArrowOver q 0 A' A) (r : Λ) :
    (r • id A').comp cA q 0 = cA.comp (r • id A) q 0 := by
  rw [smul_comp, comp_smul]
  erw [id_comp, comp_id]
theorem pull_zero {A B : D Λ S} {A' B' : D Λ Y} (cA : DerivedArrowOver q 0 A' A) (cB : DerivedArrowOver q 0 B' B) {k : ℤ} :
    (0 : DerivedArrowOver (𝟙 Y) k A' B').comp cB q k = cA.comp (0 : DerivedArrowOver (𝟙 S) k A B) q k := by
  rw [zero_comp, comp_zero]
theorem pull_sum {A B : D Λ S} {A' B' : D Λ Y} (cA : DerivedArrowOver q 0 A' A) (cB : DerivedArrowOver q 0 B' B) {k : ℤ} {ι : Type*}
    (s : Finset ι) {α : ι → DerivedArrowOver (𝟙 S) k A B} {α' : ι → DerivedArrowOver (𝟙 Y) k A' B'}
    (h : ∀ i ∈ s, (α' i).comp cB q k = cA.comp (α i) q k) :
    (∑ i ∈ s, α' i).comp cB q k = cA.comp (∑ i ∈ s, α i) q k := by
  rw [sum_comp', comp_sum']
  exact Finset.sum_congr rfl h
theorem act_pull {A : D Λ S} {A' : D Λ Y} (cA : DerivedArrowOver q 0 A' A) {k : ℤ} (a : EtaleHypercohomology A k) :
    (cA.act a k).comp (u q) q k = cA.comp a q k :=
  act_comp_u cA a (by omega)
end DerivedArrowOver
end EtaleCohomologyTheory
end
end
