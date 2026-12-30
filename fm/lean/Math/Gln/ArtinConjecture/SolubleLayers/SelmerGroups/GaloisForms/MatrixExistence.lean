import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GaloisForms.SquareModel

namespace ArtinSoluble.Lines
open Matrix

variable {p : ℕ} {A R N ι ι' ν m n m' n' : Type} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup N] [Module R N]
  [Fintype ν] [DecidableEq ν] [Fintype n] [Fintype n'] {E : ImagQuad p} {K : LimitField p} {ρ : MatRep K.toSubgroup ν R}
  {S T Z : Set (Place p)} {Q : ι → Marked p} {ℓ : ι → ν → R} {z z' : Place p}

theorem mvec_fromCols (D : Matrix m n R) (D' : Matrix m n' R) (x : n ⊕ n' → N) :
    mvec (fromCols D D') x = mvec D (x ∘ .inl) + mvec D' (x ∘ .inr) := funext fun _ => Fintype.sum_sum_type _

theorem cols_zero (D : Matrix m n R) (x : n ⊕ n' → N) : mvec (fromCols D 0) x = mvec D (x ∘ .inl) := by
  ext; simp [mvec]

variable [Fintype ι] [DecidableEq ι] {X Y : ι → R}

theorem exists_of_square {k : ℕ} {D : Matrix (Fin k) (Fin k) R} {C} (h : HasModel A ρ (S ∪ primes K Q) Z Q ℓ z D C) (hz : z ∈ Z)
    (L : Matrix ι (Fin k) R) (e : Matrix (Fin k) ι R) (h1 : L * e = 1)
    (h2 : ∀ i j, (L * D) i j = X i * C (.inr i) j + Y i * C (.inl i) j) : ∃ M, ρ.IsGalMat A S Z Q ℓ X Y M := by
  obtain ⟨u, P, hC⟩ := h
  refine ⟨⟨k, fromCols D e, fromCols C 0⟩, isGalMat_iff.2 ⟨z, hz, fun t => fromCols (u t) 0, ?_⟩⟩
  have : GalMat.rows ⟨k, fromCols D e, fromCols C 0⟩ X Y = fromCols (L * D) 0 := by
    ext i (j | j) <;> simp [GalMat.rows, h2]
  have key : ∀ (N : Type) [AddCommGroup N] [Module R N] (x : _ → N),
      mvec (fromRows (fromCols D e) (fromCols (L * D) 0)) x = 0 ↔ mvec D (x ∘ .inl) = 0 ∧ x ∘ .inr = 0 := fun N _ _ x => by
    rw [rows_eq_zero, cols_zero, mvec_fromCols]
    refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => by rw [matVec_mul, a, b]; simp only [← matVecLin_apply, map_zero]; simp⟩
    have c := congrArg (matVecLin N L) a
    rw [map_add, map_zero, matVecLin_apply, matVecLin_apply, ← matVec_mul, ← matVec_mul, h1, matVec_one,
      show mvec (L * D) (x ∘ .inl) = 0 from funext b, zero_add] at c
    rw [c, ← matVecLin_apply e, map_zero, add_zero] at a
    exact ⟨a, c⟩
  simp only [Presents, this, key, cols_zero]
  refine ⟨fun N _ _ _ _ => (P N).comp (f := (· ∘ Sum.inl)) ⟨fun _ a => a.1, fun x a y b c => ?_,
    fun x a => ⟨Sum.elim x 0, ⟨a, rfl⟩, rfl⟩⟩, fun N _ _ _ _ x a => hC N _ a.1⟩
  ext (j | j)
  exacts [congrFun c j, congrFun (a.2.trans b.2.symm) j]

variable [Fact p.Prime] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

theorem exists_galMat (hb : IsBalanced E K S Z) (hρ : ρ.IsRep A (S ∪ primes K Q)) (hQ : IsNew K S Q)
    (hℓ : ∀ i, IsLineMat (ρ (inK K (Q i).τ)) (ρ (inK K (Q i).φ)) (ℓ i) (X i) (Y i)) :
    ∃ M, ρ.IsGalMat A S Z Q ℓ X Y M := by
  classical
  obtain ⟨z, hz⟩ := E.nonempty_Pbar.mono hb.lower
  obtain ⟨k, _, s, f, D, u, hf, P, hD, hu⟩ := exists_koszulModel hb hρ hQ hz
  choose e he _ using fun i => (hℓ i).exists_unit
  let L (f : ι → k) (ℓ : ι → ν → R) : Matrix ι (k × ν) R := of fun i j => if j.1 = f i then ℓ i j.2 else 0
  have hL : ∀ (N : Type) [AddCommGroup N] [Module R N] f (x : k × ν → N) i,
      mvec (L f ℓ) x i = dot (ℓ i) fun a => x (f i, a) := by
    intros; simp [mvec, dot_apply, L, Fintype.sum_prod_type]
  have hL' : ∀ f (x : k × ν → R) i, (L f ℓ *ᵥ x) i = ℓ i ⬝ᵥ fun a => x (f i, a) := hL R
  have H : HasModel A ρ (S ∪ primes K Q) Z Q ℓ z D (fromRows (L s ℓ) (L f ℓ)) := ⟨u, P, fun N _ _ _ _ x hx => by
    ext (i | i)
    exacts [(hL N s x i).trans (congrArg _ (hu N x hx i).1.symm), (hL N f x i).trans (congrArg _ (hu N x hx i).2.symm)]⟩
  let g := (Fintype.equivFin (k × ν)).symm
  refine exists_of_square ((H.reindex g).congr (D' := D.submatrix g g) fun N _ _ x => ?_) hz ((L f ℓ).submatrix id g)
    ((L f e)ᵀ.submatrix g id) ?_ fun i j => ?_
  · simp only [funext_iff]; exact g.forall_congr fun _ => Iff.rfl
  · rw [submatrix_mul_equiv]
    ext i j
    refine (hL' f (L f e j) i).trans ?_
    by_cases h : i = j <;> simp [L, hf.eq_iff, h, he, Matrix.one_apply]
  · rw [submatrix_mul_equiv]
    have : ∀ x, ((L f ℓ * D) *ᵥ x) i = X i * (L f ℓ *ᵥ x) i + Y i * (L s ℓ *ᵥ x) i := fun x => by
      simp only [← mulVec_mulVec, hL', hD, dotProduct_sub, dotProduct_mulVec, vecMul_sub, vecMul_one, (hℓ i).vecMul_τ,
        (hℓ i).vecMul_φ, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    simpa using this (Pi.single (g j) 1)

end ArtinSoluble.Lines
