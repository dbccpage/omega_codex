import Gln.AnabelianGeometry.ReciprocityLaw.LObject.WhiteheadGroupK1
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Statements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open Matrix KOne

namespace Transfer
variable {A B ι : Type} [Ring A] [Ring B] {π : A →+* B}

section exactness
variable (P : Resolution π)

theorem exists_lift (v : ι → B) : ∃ f : Matrix (Fin P.n₀) ι A, P.d₀ ᵥ* f.map π = v := by
  choose f hf using fun j => P.surjective (v j)
  exact ⟨.of fun i j => f j i, funext hf⟩

theorem exact₀ (f : Matrix (Fin P.n₀) ι A) :
    P.d₀ ᵥ* f.map π = 0 ↔ ∃ h : Matrix (Fin P.n₁) ι A, f = P.d₁ * h := by
  refine ⟨fun hf => ?_, ?_⟩
  · choose h hh using fun j => (P.exact₀ fun i => f i j).1 (congrFun hf j)
    exact ⟨.of fun i j => h j i, Matrix.ext fun i j => (congrFun (hh j) i).symm⟩
  · rintro ⟨h, rfl⟩
    exact funext fun j => P.exact₀.apply_apply_eq_zero fun i => h i j

theorem exact₁ (f : Matrix (Fin P.n₁) ι A) :
    P.d₁ * f = 0 ↔ ∃ h : Matrix (Fin P.n₂) ι A, f = P.d₂ * h := by
  refine ⟨fun hf => ?_, ?_⟩
  · choose h hh using fun j => (P.exact₁ fun i => f i j).1 (funext fun i => congrFun₂ hf i j)
    exact ⟨.of fun i j => h j i, Matrix.ext fun i j => (congrFun (hh j) i).symm⟩
  · rintro ⟨h, rfl⟩
    exact Matrix.ext fun i j => congrFun (P.exact₁.apply_apply_eq_zero fun i => h i j) i

theorem d₂_mul_cancel {f g : Matrix (Fin P.n₂) ι A} (h : P.d₂ * f = P.d₂ * g) : f = g :=
  Matrix.ext fun i j =>
    congrFun (@P.injective (f · j) (g · j) (funext fun i => congrFun₂ h i j)) i

theorem d₀_mul_d₁ : P.d₀ ᵥ* P.d₁.map π = 0 := (exact₀ P _).2 ⟨1, by simp⟩

theorem d₁_mul_d₂ : P.d₁ * P.d₂ = 0 := (exact₁ P _).2 ⟨1, by simp⟩

end exactness

structure ChainMap (P Q : Resolution π) (b : B) where
  f₀ : Matrix (Fin Q.n₀) (Fin P.n₀) A
  f₁ : Matrix (Fin Q.n₁) (Fin P.n₁) A
  f₂ : Matrix (Fin Q.n₂) (Fin P.n₂) A
  comm₀ : Q.d₀ ᵥ* f₀.map π = b • P.d₀
  comm₁ : f₀ * P.d₁ = Q.d₁ * f₁
  comm₂ : f₁ * P.d₂ = Q.d₂ * f₂

namespace ChainMap
variable {P Q R : Resolution π} {b c : B}

def id (P : Resolution π) : ChainMap P P 1 := ⟨1, 1, 1, by simp, by simp, by simp⟩

def add (f : ChainMap P Q b) (g : ChainMap P Q c) : ChainMap P Q (b + c) where
  f₀ := f.f₀ + g.f₀
  f₁ := f.f₁ + g.f₁
  f₂ := f.f₂ + g.f₂
  comm₀ := by rw [Matrix.map_add _ (map_add π), vecMul_add, f.comm₀, g.comm₀, add_smul]
  comm₁ := by rw [Matrix.add_mul, Matrix.mul_add, f.comm₁, g.comm₁]
  comm₂ := by rw [Matrix.add_mul, Matrix.mul_add, f.comm₂, g.comm₂]

def comp (f : ChainMap Q R b) (g : ChainMap P Q c) : ChainMap P R (b * c) where
  f₀ := f.f₀ * g.f₀
  f₁ := f.f₁ * g.f₁
  f₂ := f.f₂ * g.f₂
  comm₀ := by rw [Matrix.map_mul, ← vecMul_vecMul, f.comm₀, smul_vecMul, g.comm₀, mul_smul]
  comm₁ := by rw [Matrix.mul_assoc, g.comm₁, ← Matrix.mul_assoc, f.comm₁, Matrix.mul_assoc]
  comm₂ := by rw [Matrix.mul_assoc, g.comm₂, ← Matrix.mul_assoc, f.comm₂, Matrix.mul_assoc]

theorem nonempty (P Q : Resolution π) (b : B) : Nonempty (ChainMap P Q b) := by
  obtain ⟨f₀, h₀⟩ := exists_lift Q (b • P.d₀)
  obtain ⟨f₁, h₁⟩ := (exact₀ Q (f₀ * P.d₁)).1 <| by
    rw [Matrix.map_mul, ← vecMul_vecMul, h₀, smul_vecMul, d₀_mul_d₁, smul_zero]
  obtain ⟨f₂, h₂⟩ := (exact₁ Q (f₁ * P.d₂)).1 <| by
    rw [← Matrix.mul_assoc, ← h₁, Matrix.mul_assoc, d₁_mul_d₂, Matrix.mul_zero]
  exact ⟨f₀, f₁, f₂, h₀, h₁, h₂⟩

theorem exists_homotopy (f : ChainMap P Q b) (g : ChainMap P Q c) (h : b = c) :
    ∃ (h₀ : Matrix (Fin Q.n₁) (Fin P.n₀) A) (h₁ : Matrix (Fin Q.n₂) (Fin P.n₁) A),
      f.f₀ + Q.d₁ * h₀ = g.f₀ ∧ f.f₁ + h₀ * P.d₁ + Q.d₂ * h₁ = g.f₁ ∧ f.f₂ + h₁ * P.d₂ = g.f₂ := by
  obtain ⟨h₀, e₀⟩ := (exact₀ Q (g.f₀ - f.f₀)).1 <| by
    rw [Matrix.map_sub _ (map_sub π), vecMul_sub, f.comm₀, g.comm₀, h, sub_self]
  obtain ⟨h₁, e₁⟩ := (exact₁ Q (g.f₁ - (f.f₁ + h₀ * P.d₁))).1 <| by
    rw [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, ← e₀]
    simp [Matrix.sub_mul, f.comm₁, g.comm₁]
  refine ⟨h₀, h₁, by simp [← e₀], by simp [← e₁], d₂_mul_cancel Q ?_⟩
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← e₁]
  simp [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, f.comm₂, g.comm₂, d₁_mul_d₂]

end ChainMap
end Transfer

open Transfer in
theorem transferUnique : TransferUnique := by
  rintro A B _ _ π b _ _ ⟨P, g₀, g₁, g₂, c₀, c₁, c₂, rfl⟩ ⟨Q, g₀', g₁', g₂', c₀', c₁', c₂', rfl⟩
  obtain ⟨p⟩ := ChainMap.nonempty Q P (1 - b)
  obtain ⟨q⟩ := ChainMap.nonempty P Q 1
  let f := ChainMap.add ⟨g₀, g₁, g₂, c₀, c₁, c₂⟩ (p.comp q)
  let f' := ChainMap.add ⟨g₀', g₁', g₂', c₀', c₁', c₂'⟩ (q.comp p)
  obtain ⟨h₀, h₁, e₀, e₁, e₂⟩ := f.exists_homotopy (.id P) (by simp)
  obtain ⟨h₀', h₁', e₀', e₁', e₂'⟩ := (ChainMap.id Q).exists_homotopy f' (by simp)
  dsimp only [ChainMap.id] at e₀ e₁ e₂ e₀' e₁' e₂'
  have G₀ : HasClass (fromBlocks f.f₀ p.f₀ q.f₀ 1) _ := (hasClass_mk g₀).schur₁₁ _ _
  have G₁ : HasClass (fromBlocks f.f₁ p.f₁ q.f₁ 1) _ := (hasClass_mk g₁).schur₁₁ _ _
  have G₂ : HasClass (fromBlocks f.f₂ p.f₂ q.f₂ 1) _ := (hasClass_mk g₂).schur₁₁ _ _
  have G₀' : HasClass (fromBlocks 1 p.f₀ q.f₀ f'.f₀) _ := (hasClass_mk g₀').schur₂₂ _ _
  have G₁' : HasClass (fromBlocks 1 p.f₁ q.f₁ f'.f₁) _ := (hasClass_mk g₁').schur₂₂ _ _
  have G₂' : HasClass (fromBlocks 1 p.f₂ q.f₂ f'.f₂) _ := (hasClass_mk g₂').schur₂₂ _ _
  have H₁ := G₀.homotopy (d := fromBlocks P.d₁ 0 0 Q.d₁) (h := fromBlocks h₀ 0 0 h₀')
    (z := K₁.mk g₀') G₁ (by simp [fromBlocks_multiply, ChainMap.comm₁])
    (by simpa [fromBlocks_multiply, fromBlocks_add, e₀, e₀'] using G₀')
  have H₂ := H₁.homotopy (d := fromBlocks P.d₂ 0 0 Q.d₂) (h := fromBlocks h₁ 0 0 h₁')
    (z := K₁.mk g₁') G₂
    (by simp [fromBlocks_multiply, Matrix.add_mul, Matrix.mul_assoc, d₁_mul_d₂, ChainMap.comm₂])
    (by simpa [fromBlocks_multiply, fromBlocks_add, e₁, e₁'] using G₁')
  have : K₁.mk g₂' = K₁.mk g₁' / (K₁.mk g₀' / K₁.mk g₀ * K₁.mk g₁) * K₁.mk g₂ :=
    G₂'.unique (by simpa [fromBlocks_multiply, fromBlocks_add, e₂, e₂'] using H₂)
  rw [this, ← mul_assoc, div_mul_div_cancel, ← div_div, div_div_cancel]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
