import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.Deficiency
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Presentations

namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function

variable {R I ν m n k M : Type} [CommRing R] [Fintype n] [AddCommGroup M] [Module R M]

@[simp] theorem mv_zero (D : Matrix m n R) : mvec D (0 : n → M) = 0 := map_zero (matVecLin M D)
theorem mv_add (D : Matrix m n R) (x y : n → M) : mvec D (x + y) = mvec D x + mvec D y := map_add (matVecLin M D) x y
theorem mv_sub (D : Matrix m n R) (x y : n → M) : mvec D (x - y) = mvec D x - mvec D y := map_sub (matVecLin M D) x y
@[simp] theorem zero_mv (x : n → M) : mvec (0 : Matrix m n R) x = 0 := by ext; simp [mvec]
theorem add_mv (D E : Matrix m n R) (x : n → M) : mvec (D + E) x = mvec D x + mvec E x := by
  ext; simp [mvec, add_smul, Finset.sum_add_distrib]
theorem sub_mv (D E : Matrix m n R) (x : n → M) : mvec (D - E) x = mvec D x - mvec E x := by
  ext; simp [mvec, sub_smul]

def dot (ℓ : n → R) : (n → M) →ₗ[R] M := LinearMap.proj () ∘ₗ matVecLin M (Matrix.of fun _ : Unit => ℓ)

theorem dot_apply (ℓ : n → R) (x : n → M) : dot ℓ x = ∑ j, ℓ j • x j := rfl
theorem dot_row (D : Matrix m n R) (i) (x : n → M) : dot (D i) x = mvec D x i := rfl
theorem dot_mv [Fintype m] (ℓ : m → R) (D : Matrix m n R) (x : n → M) : dot ℓ (mvec D x) = dot (ℓ ᵥ* D) x :=
  (congrFun (matVec_mul (Matrix.of fun _ : Unit => ℓ) D x) ()).symm

variable (M) in
def along (e : ν → R) : M →ₗ[R] ν → M := LinearMap.pi fun i => e i • .id

@[simp] theorem along_apply (e : ν → R) (x : M) (i) : along M e x i = e i • x := rfl
theorem dot_along (ℓ e : n → R) (x : M) : dot ℓ (along M e x) = (ℓ ⬝ᵥ e) • x := by
  simp [dot_apply, dotProduct, Finset.sum_smul, mul_smul]
theorem mv_along (D : Matrix m n R) (e : n → R) (x : M) : mvec D (along M e x) = along M (D *ᵥ e) x :=
  funext fun i => dot_along (D i) e x

theorem exists_eq_mul [Fintype m] {B : Matrix m n R} {A : Matrix k n R}
    (h : ∀ (M : Type) [AddCommGroup M] [Module R M] (x : n → M), mvec B x = 0 → mvec A x = 0) :
    ∃ U : Matrix k m R, A = U * B := by
  classical
  have := fun i => (Submodule.mem_span_range_iff_exists_fun R).1 ((Submodule.Quotient.mk_eq_zero _).1
    ((RowCoker.matVec_gen B A i).symm.trans (congrFun (h _ _ (RowCoker.rel B)) i)))
  choose U hU using this
  exact ⟨Matrix.of U, by ext i j; simp [← hU i, mul_apply]⟩

abbrev Fam (R I ν : Type) [CommRing R] : Type 1 := ∀ (M : Type) [AddCommGroup M] [Module R M], Submodule R (I → ν → M)

structure Pres (F : Fam R I ν) where
  (m n : ℕ)
  B : Matrix (Fin m) (Fin n) R
  u : I → Matrix ν (Fin n) R
  bij : ∀ (M : Type) [AddCommGroup M] [Module R M], Set.BijOn (fun (x : Fin n → M) t => mvec (u t) x) {x | mvec B x = 0} (F M)

def Fam.lined {ι : Type} (F : Fam R I ν) (t : ι → I) (e : ι → ν → R) : Fam R I ν := fun M _ _ =>
  { carrier := {b | b ∈ F M ∧ ∀ i, b (t i) ∈ LinearMap.range (along M (e i))}
    zero_mem' := ⟨zero_mem _, fun _ => zero_mem _⟩
    add_mem' a b := ⟨add_mem a.1 b.1, fun i => add_mem (a.2 i) (b.2 i)⟩
    smul_mem' r _ a := ⟨Submodule.smul_mem _ r a.1, fun i => Submodule.smul_mem _ r (a.2 i)⟩ }

namespace Pres
variable {F : Fam R I ν}

theorem exists_of [Fintype m] (B : Matrix m n R) (u : I → Matrix ν n R) (h : ∀ (M : Type) [AddCommGroup M] [Module R M],
    Set.BijOn (fun (x : n → M) t => mvec (u t) x) {x | mvec B x = 0} (F M)) : ∃ P : Pres F,
    ∀ (M : Type) [AddCommGroup M] [Module R M], Surjective (mvec (M := M) B) → Surjective (mvec (M := M) P.B) := by
  let e := Fintype.equivFin m
  let f := Fintype.equivFin n
  have key : ∀ {M a b : Type} [AddCommGroup M] [Module R M] (A : Matrix a n R) (g : b → a) (x : _ → M),
      mvec (A.submatrix g f.symm) x = mvec A (x ∘ f) ∘ g := fun A g x =>
    funext fun i => Fintype.sum_equiv f.symm _ _ (by simp)
  refine ⟨⟨_, _, B.submatrix e.symm f.symm, fun t => (u t).submatrix id f.symm, fun M _ _ => ?_⟩, fun M _ _ H y => ?_⟩
  · simp only [key]
    refine (h M).comp (f := (· ∘ f)) ((f.symm.arrowCongr (.refl M)).bijOn fun x => ?_)
    exact (e.symm.surjective.injective_comp_right.eq_iff' rfl).symm
  · obtain ⟨x, hx⟩ := H (y ∘ e)
    exact ⟨x ∘ f.symm, by simp [key, Function.comp_assoc, hx]⟩

variable (P : Pres F)

def ev : (Fin P.n → M) →ₗ[R] I → ν → M := LinearMap.pi fun t => matVecLin M (P.u t)

theorem ev_apply (x : Fin P.n → M) (t) : P.ev x t = mvec (P.u t) x := rfl
theorem ev_mem {x : Fin P.n → M} (h : mvec P.B x = 0) : P.ev x ∈ F M := (P.bij M).mapsTo h
theorem ev_inj {x y : Fin P.n → M} (hx : mvec P.B x = 0) (hy : mvec P.B y = 0) (h : P.ev x = P.ev y) : x = y :=
  (P.bij M).injOn hx hy h
theorem ev_surj {b} (h : b ∈ F M) : ∃ x, mvec P.B x = 0 ∧ P.ev x = b := (P.bij M).surjOn h

include P in
theorem map_mem {M' : Type} [AddCommGroup M'] [Module R M'] (φ : M →ₗ[R] M') {b} (h : b ∈ F M) :
    (fun t i => φ (b t i)) ∈ F M' := by
  obtain ⟨x, hx, rfl⟩ := P.ev_surj h
  convert P.ev_mem (x := fun j => φ (x j)) (by rw [mulVec_comp₂, hx]; ext; simp) using 1
  exact funext fun t => (mulVec_comp₂ φ (P.u t) x).symm

theorem exists_lift (B : Matrix m n R) (w : I → Matrix ν n R)
    (h : ∀ (M : Type) [AddCommGroup M] [Module R M] (x : n → M), mvec B x = 0 → (fun t => mvec (w t) x) ∈ F M) :
    ∃ φ : Matrix (Fin P.n) n R, ∀ (M : Type) [AddCommGroup M] [Module R M] (x : n → M), mvec B x = 0 →
      mvec P.B (mvec φ x) = 0 ∧ ∀ t, P.ev (mvec φ x) t = mvec (w t) x := by
  classical
  obtain ⟨y, hy, e⟩ := P.ev_surj (h _ _ (RowCoker.rel B))
  choose φ hφ using fun i => Submodule.mkQ_surjective _ (y i)
  have : mvec (Matrix.of φ) (RowCoker.gen B) = y := funext fun i => (RowCoker.matVec_gen B _ i).trans (hφ i)
  refine ⟨Matrix.of φ, fun M _ _ x hx => ?_⟩
  obtain ⟨f, -, rfl⟩ := (RowCoker.bijOn M B).surjOn hx
  simp only [ev_apply, mulVec_comp₂, this, hy]
  exact ⟨by ext; simp, fun t => by rw [← ev_apply, e]⟩

include P in
theorem nonempty_lined [Fintype ν] {ι : Type} [Fintype ι] (t : ι → I) {e ℓ : ι → ν → R} (h : ∀ i, ℓ i ⬝ᵥ e i = 1) :
    Nonempty (Pres (F.lined t e)) := by
  refine (exists_of (fromRows P.B (Matrix.of fun a : ι × ν =>
    (vecMulVec (e a.1) (ℓ a.1) * P.u (t a.1) - P.u (t a.1)) a.2)) P.u fun M _ _ => ?_).nonempty
  have k : ∀ i (y : ν → M), y ∈ LinearMap.range (along M (e i)) ↔ mvec (vecMulVec (e i) (ℓ i)) y - y = 0 := fun i y => by
    rw [sub_eq_zero, show mvec (vecMulVec (e i) (ℓ i)) y = along M (e i) (dot (ℓ i) y) by
      ext; simp only [along_apply, dot_apply, mvec, vecMulVec_apply, Finset.smul_sum, mul_smul]]
    exact ⟨by rintro ⟨x, rfl⟩; rw [dot_along, h, one_smul], fun H => ⟨_, H⟩⟩
  convert (P.bij M).subset_right (r := F.lined t e M) fun _ H => H.1 using 1
  ext x
  trans mvec P.B x = 0 ∧ ∀ i, mvec (P.u (t i)) x ∈ LinearMap.range (along M (e i))
  · simp only [k, ← matVec_mul, ← sub_mv]
    simp only [Set.mem_setOf, funext_iff, Sum.forall, Prod.forall]; rfl
  · exact and_congr_right fun H => (and_iff_right (P.ev_mem H)).symm

theorem card_eq : Nat.card {x : Fin P.n → M // mvec P.B x = 0} = Nat.card (F M) := Nat.card_congr (P.bij M).equiv

include P in
theorem exists_small [IsLocalRing R] [IsNoetherianRing R] [Finite (IsLocalRing.ResidueField R)] (e : ℕ)
    (h : ∀ (M M' : Type) [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup M'] [Module R M'] [Finite M']
      [Finite (F M)] [Finite (F M')] (π : M →ₗ[R] M'), Surjective π →
        Nat.card (F M') * Nat.card M ^ e ≤ Nat.card (F M) * Nat.card M' ^ e) : ∃ P : Pres F, P.m + e ≤ P.n := by
  obtain ⟨l, D, hD, hl⟩ := exists_deficiency P.B e fun M M' _ _ _ _ _ _ π hπ => by
    have : Finite (F M) := Finite.of_equiv _ (P.bij M).equiv
    have : Finite (F M') := Finite.of_equiv _ (P.bij M').equiv
    rw [P.card_eq, P.card_eq]; exact h M M' π hπ
  exact ⟨⟨l, P.n, D, P.u, fun M _ _ => by simpa only [hD M] using P.bij M⟩, by simpa using hl⟩

end Pres
end ArtinSoluble.R.ModelComparison₂
