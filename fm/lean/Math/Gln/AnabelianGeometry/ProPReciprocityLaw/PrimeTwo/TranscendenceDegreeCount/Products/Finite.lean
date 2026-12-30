import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Products.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Products
open Matrix ProP.Family ProP.Family.Varieties ProP.Count
open ProP.Motives.Subvarieties (intCast_mul)

variable {k m n : ℕ} {R : Type} [CommRing R]

structure Factor (m n : ℕ) where
  incl : Matrix (Fin n) (Fin m) ℤ
  proj : Matrix (Fin m) (Fin n) ℤ
  proj_mul_incl : proj * incl = 1

namespace Factor
variable (e : Factor m n)

def comp (e' : Factor k m) : Factor k n :=
  ⟨e.incl * e'.incl, e'.proj * e.proj, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc e.proj, e.proj_mul_incl, Matrix.one_mul, e'.proj_mul_incl]⟩

theorem proj_mul_incl_mul (X : Matrix (Fin m) (Fin k) R) :
    e.proj.map (Int.cast : ℤ → R) * (e.incl.map (Int.cast : ℤ → R) * X) = X := by
  simp [← Matrix.mul_assoc, ← intCast_mul, e.proj_mul_incl]

structure IsBlock (M : Mat n R) (X : Mat m R) : Prop where
  incl : M * e.incl.map (Int.cast : ℤ → R) = e.incl.map (Int.cast : ℤ → R) * X
  proj : e.proj.map (Int.cast : ℤ → R) * M = X * e.proj.map (Int.cast : ℤ → R)

namespace IsBlock
variable {e} {M M' : Mat n R} {X X' : Mat m R} (h : e.IsBlock M X)
include h

theorem comp {e' : Factor k m} {Y : Mat k R} (h' : e'.IsBlock X Y) : (e.comp e').IsBlock M Y := by
  constructor <;> simp only [Factor.comp, intCast_mul]
  · rw [← Matrix.mul_assoc, h.incl, Matrix.mul_assoc, h'.incl, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, h.proj, ← Matrix.mul_assoc, h'.proj, Matrix.mul_assoc]

theorem mul (h' : e.IsBlock M' X') : e.IsBlock (M * M') (X * X') :=
  ⟨by rw [Matrix.mul_assoc, h'.incl, ← Matrix.mul_assoc, h.incl, Matrix.mul_assoc],
    by rw [← Matrix.mul_assoc, h.proj, Matrix.mul_assoc, h'.proj, Matrix.mul_assoc]⟩

theorem inv (unit : IsUnit M) : e.IsBlock M⁻¹ X⁻¹ := by
  have := unit.invertible
  have : Invertible X := invertibleOfLeftInverse X
    (e.proj.map (Int.cast : ℤ → R) * M⁻¹ * e.incl.map (Int.cast : ℤ → R)) <| by
      simpa [Matrix.mul_assoc, ← h.incl] using e.proj_mul_incl_mul (1 : Mat m R)
  exact ⟨by simpa [Matrix.mul_assoc] using congr(M⁻¹ * $h.incl.symm * X⁻¹),
    by simpa [Matrix.mul_assoc] using congr(X⁻¹ * $h.proj.symm * M⁻¹)⟩

theorem conj {e' : Factor m n} (h' : e'.IsBlock M X') (unit : IsUnit M) (φ : Mat m ℤ) :
    M * (e.incl * φ * e'.proj).map (Int.cast : ℤ → R) * M⁻¹ =
      e.incl.map (Int.cast : ℤ → R) * (X * φ.map (Int.cast : ℤ → R) * X'⁻¹) * e'.proj.map (Int.cast : ℤ → R) := by
  simp only [intCast_mul, ← Matrix.mul_assoc, h.incl]
  simp only [Matrix.mul_assoc, (h'.inv unit).proj]

end IsBlock

theorem exists_left (a b : ℕ) : ∃ e : Factor (a + a) (a + b + (a + b)),
    (∀ A B, IsHom A (prod A B) e.incl ∧ IsHom (prod A B) A e.proj) ∧
    ∀ {R : Type} [CommRing R] (γ : Mat (a + a) R) (δ : Mat (b + b) R), e.IsBlock (prodMatrix γ δ) γ :=
  ⟨⟨_, _, (product 0 0).fst_mul_inl⟩, fun A B => ⟨(product A B).isHom_inl, (product A B).isHom_fst⟩,
    fun γ δ => ⟨prodMatrix_mul_inl 0 0 γ δ, fst_mul_prodMatrix 0 0 γ δ⟩⟩

theorem exists_right (a b : ℕ) : ∃ e : Factor (b + b) (a + b + (a + b)),
    (∀ A B, IsHom B (prod A B) e.incl ∧ IsHom (prod A B) B e.proj) ∧
    ∀ {R : Type} [CommRing R] (γ : Mat (a + a) R) (δ : Mat (b + b) R), e.IsBlock (prodMatrix γ δ) δ :=
  ⟨⟨_, _, (product 0 0).snd_mul_inr⟩, fun A B => ⟨(product A B).isHom_inr, (product A B).isHom_snd⟩,
    fun γ δ => ⟨prodMatrix_mul_inr 0 0 γ δ, snd_mul_prodMatrix 0 0 γ δ⟩⟩

end Factor

variable (ι : ℂ ≃+* ℂ_[2]) (g : ℕ) {I : Type}

structure FiniteProduct (s : Set I) where
  dim : ℕ
  variety : (I → Mat g ℂ) → Mat dim ℂ
  matrix : ∀ {R : Type} [CommRing R], (I → Mat (g + g) R) → Mat (dim + dim) R
  le_dim : g ≤ dim
  isPeriodMatrix : ∀ {X}, (∀ i, IsPeriodMatrix (X i)) → IsPeriodMatrix (variety X)
  isVarietyOver_iff : ∀ {X}, (∀ i, IsPeriodMatrix (X i)) →
    ∀ S, IsVarietyOver S (variety X) ↔ ∀ i ∈ s, IsVarietyOver S (X i)
  good : ∀ {X}, (∀ i, IsPeriodMatrix (X i)) → (∀ i, GoodReduction (ι : ℂ →+* ℂ_[2]) (X i)) →
    GoodReduction (ι : ℂ →+* ℂ_[2]) (variety X)
  frame : ∀ {X F}, (∀ i, IsPeriodMatrix (X i)) → (∀ i, IsDeRhamFrame (X i) (F i)) →
    IsDeRhamFrame (variety X) (matrix F)
  transport : ∀ {ε Ω X}, 0 ≤ ε → (∀ i, IsPeriodMatrix (Ω i)) → ∀ x : ∀ i, Transport ι ε (Ω i) (X i),
    ∃ z : Transport ι ε (variety Ω) (variety X),
      z.deRham = matrix (fun i => (x i).deRham) ∧ ∀ N, z.label N = matrix fun i => (x i).label N
  factor : ∀ i ∈ s, ∃ e : Factor (g + g) (dim + dim), (∀ X, IsHom (X i) (variety X) e.incl) ∧
    (∀ X, IsHom (variety X) (X i) e.proj) ∧
    ∀ {R : Type} [CommRing R] (M : I → Mat (g + g) R), e.IsBlock (matrix M) (M i)

namespace FiniteProduct

def singleton (i : I) : FiniteProduct ι g {i} where
  dim := g
  variety X := X i
  matrix M := M i
  le_dim := le_rfl
  isPeriodMatrix h := h i
  isVarietyOver_iff _ _ := by simp
  good _ h := h i
  frame _ h := h i
  transport _ _ x := ⟨x i, rfl, fun _ => rfl⟩
  factor := by
    rintro _ rfl
    exact ⟨⟨1, 1, one_mul 1⟩, fun _ => isHom_one _, fun _ => isHom_one _, fun _ => ⟨by simp, by simp⟩⟩

variable {ι g} in
def union {s t : Set I} (P : FiniteProduct ι g s) (Q : FiniteProduct ι g t) : FiniteProduct ι g (s ∪ t) where
  dim := P.dim + Q.dim
  variety X := prod (P.variety X) (Q.variety X)
  matrix M := prodMatrix (P.matrix M) (Q.matrix M)
  le_dim := P.le_dim.trans le_self_add
  isPeriodMatrix h := isPeriodMatrix_prod (P.isPeriodMatrix h) (Q.isPeriodMatrix h)
  isVarietyOver_iff h S := by
    simp only [isVarietyOver_prod_iff (P.isPeriodMatrix h) (Q.isPeriodMatrix h), P.isVarietyOver_iff h,
      Q.isVarietyOver_iff h, Set.mem_union, or_imp, forall_and]
  good h k := (P.good h k).prod (Q.good h k) (P.isPeriodMatrix h) (Q.isPeriodMatrix h)
  frame h k := isDeRhamFrame_prod (P.isPeriodMatrix h) (Q.isPeriodMatrix h) (P.frame h k) (Q.frame h k)
  transport hε h x :=
    let ⟨y, hy⟩ := P.transport hε h x
    let ⟨z, hz⟩ := Q.transport hε h x
    ⟨prodTransport hε (P.isPeriodMatrix h) (Q.isPeriodMatrix h) y z, congrArg₂ prodMatrix hy.1 hz.1,
      fun N => congrArg₂ prodMatrix (hy.2 N) (hz.2 N)⟩
  factor := by
    rintro i (hi | hi)
    · obtain ⟨e, incl, proj, block⟩ := P.factor i hi
      obtain ⟨e', hom, block'⟩ := Factor.exists_left P.dim Q.dim
      exact ⟨e'.comp e, fun X => isHom_mul (hom _ _).1 (incl X), fun X => isHom_mul (proj X) (hom _ _).2,
        fun M => (block' _ _).comp (block M)⟩
    · obtain ⟨e, incl, proj, block⟩ := Q.factor i hi
      obtain ⟨e', hom, block'⟩ := Factor.exists_right P.dim Q.dim
      exact ⟨e'.comp e, fun X => isHom_mul (hom _ _).1 (incl X), fun X => isHom_mul (proj X) (hom _ _).2,
        fun M => (block' _ _).comp (block M)⟩

theorem nonempty {s : Set I} (finite : s.Finite) (h : s.Nonempty) : Nonempty (FiniteProduct ι g s) := by
  induction s, finite using Set.Finite.induction_on with
  | empty => simp at h
  | @insert i s _ _ ih =>
    obtain rfl | hs := s.eq_empty_or_nonempty
    · simpa using Nonempty.intro (singleton ι g i)
    · exact (ih hs).map (singleton ι g i).union

end FiniteProduct

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Products
