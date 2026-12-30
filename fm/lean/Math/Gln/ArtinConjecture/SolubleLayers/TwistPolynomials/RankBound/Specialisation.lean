import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic

namespace ArtinSoluble.G.TwistRankBound
open Matrix Charts

structure Sp (K K' : Type) [Field K] [Field K'] where
  A : Type
  [ring : CommRing A]
  i : A →+* K
  f : A →+* K'
  inj : Function.Injective i
  unit : ∀ a, f a ≠ 0 → IsUnit a

attribute [instance] Sp.ring

variable {K K' σ l m n : Type} [Field K] [Field K'] {S : Sp K K'} {a b : K} {a' b' : K'}

namespace Sp

variable (S) in
def R (a : K) (a' : K') : Prop := ∃ y, S.i y = a ∧ S.f y = a'

variable (S) in
def M (G : Matrix m n K) (G' : Matrix m n K') : Prop := ∀ a b, S.R (G a b) (G' a b)

theorem of_spec {x : σ → K} {x' : σ → K'} (h : Spec x x') : ∃ S : Sp K K', ∀ s, S.R (x s) (x' s) :=
  let ⟨A, _, i, f, y, h1, h2, h3, h4⟩ := h.exists_hom
  ⟨⟨A, i, f, h1, h2⟩, fun s => ⟨y s, h3 s, h4 s⟩⟩

theorem lift {x : σ → K} {x' : σ → K'} (h : ∀ s, S.R (x s) (x' s)) :
    ∃ y : σ → S.A, (fun s => S.i (y s)) = x ∧ (fun s => S.f (y s)) = x' := by
  choose y h1 h2 using h; exact ⟨y, funext h1, funext h2⟩

variable (S) in
theorem spec {x : σ → K} {x' : σ → K'} (h : ∀ s, S.R (x s) (x' s)) : Spec x x' := by
  obtain ⟨y, rfl, rfl⟩ := lift h
  exact .of_hom _ _ (fun a e => by rw [(map_eq_zero_iff _ S.inj).1 e, map_zero]) y

theorem R.zero : S.R 0 0 := ⟨0, by simp⟩
theorem R.one : S.R 1 1 := ⟨1, by simp⟩
theorem R.int (n : ℤ) : S.R n n := ⟨n, by simp⟩

theorem R.add : S.R a a' → S.R b b' → S.R (a + b) (a' + b') := by
  rintro ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩; exact ⟨x + y, by simp⟩

theorem R.sub : S.R a a' → S.R b b' → S.R (a - b) (a' - b') := by
  rintro ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩; exact ⟨x - y, by simp⟩

theorem R.mul : S.R a a' → S.R b b' → S.R (a * b) (a' * b') := by
  rintro ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩; exact ⟨x * y, by simp⟩

theorem R.inv : S.R a a' → a' ≠ 0 → S.R a⁻¹ a'⁻¹ := by
  rintro ⟨x, rfl, rfl⟩ h
  obtain ⟨u, rfl⟩ := S.unit x h
  exact ⟨↑u⁻¹, by simp⟩

theorem R.div (h : S.R a a') (k : S.R b b') (n : b' ≠ 0) : S.R (a / b) (a' / b') := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv n)

theorem R.unique : S.R a a' → S.R b b' → a = b → a' = b' := by
  rintro ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩ e; rw [S.inj e]

theorem R.ne_zero (h : S.R a a') : a' ≠ 0 → a ≠ 0 := mt (h.unique .zero)

theorem M.lift {G : Matrix m n K} {G'} (h : S.M G G') : ∃ Y : Matrix m n S.A, Y.map S.i = G ∧ Y.map S.f = G' := by
  choose y h1 h2 using h; exact ⟨of y, Matrix.ext h1, Matrix.ext h2⟩

theorem M.sub {G H : Matrix m n K} {G' H'} (h : S.M G G') (k : S.M H H') : S.M (G - H) (G' - H') :=
  fun a b => (h a b).sub (k a b)

theorem M.add {G H : Matrix m n K} {G' H'} (h : S.M G G') (k : S.M H H') : S.M (G + H) (G' + H') :=
  fun a b => (h a b).add (k a b)

theorem M.submatrix {G : Matrix m n K} {G'} (h : S.M G G') (f : l → m) (g : σ → n) :
    S.M (G.submatrix f g) (G'.submatrix f g) := fun _ _ => h _ _

theorem M.diagonal [DecidableEq n] {x : n → K} {x' : n → K'} (h : ∀ s, S.R (x s) (x' s)) :
    S.M (diagonal x) (diagonal x') := fun a b => by
  simp only [diagonal_apply]; split_ifs; exacts [h a, .zero]

variable [Fintype n]

theorem M.mul {G : Matrix m n K} {H : Matrix n l K} {G' H'} (h : S.M G G') (k : S.M H H') : S.M (G * H) (G' * H') := by
  obtain ⟨X, rfl, rfl⟩ := h.lift
  obtain ⟨Y, rfl, rfl⟩ := k.lift
  rw [← Matrix.map_mul, ← Matrix.map_mul]; exact fun _ _ => ⟨_, rfl, rfl⟩

variable [DecidableEq n] {G : Matrix n n K} {G' : Matrix n n K'}

theorem M.det (h : S.M G G') : S.R G.det G'.det := by
  obtain ⟨X, rfl, rfl⟩ := h.lift; exact ⟨X.det, S.i.map_det X, S.f.map_det X⟩

theorem M.pminor (h : S.M G G') (J) : S.R (pminor G J) (pminor G' J) := (h.submatrix _ _).det

theorem M.inv (h : S.M G G') (k : G'.det ≠ 0) : S.M G⁻¹ G'⁻¹ := fun a b => by
  simp only [inv_def, Ring.inverse_eq_inv]
  refine (h.det.inv k).mul ?_
  obtain ⟨X, rfl, rfl⟩ := h.lift
  exact ⟨X.adjugate a b, congrFun₂ (S.i.map_adjugate X) a b, congrFun₂ (S.f.map_adjugate X) a b⟩

theorem M.rank_le [Fintype m] {G : Matrix m n K} {G'} (h : S.M G G') : G'.rank ≤ G.rank := by
  classical
  obtain ⟨a, b, e⟩ := (le_rank_iff G' _).1 le_rfl
  exact (le_rank_iff _ _).2 ⟨a, b, (h.submatrix a b).det.ne_zero e⟩

theorem ev {a : Finset n → K} {a' : Finset n → K'} {t : n → K} {t' : n → K'} (h : ∀ J, S.R (a J) (a' J))
    (k : ∀ i, S.R (t i) (t' i)) : S.R (ev a t) (ev a' t') := by
  obtain ⟨a, rfl, rfl⟩ := lift h
  obtain ⟨t, rfl, rfl⟩ := lift k
  exact ⟨_, map_ev _ a t, map_ev _ a t⟩

theorem slope {a : Finset n → K} {a' : Finset n → K'} {t : n → K} {t' : n → K'} (h : ∀ J, S.R (a J) (a' J))
    (k : ∀ i, S.R (t i) (t' i)) (e : ArtinSoluble.G.ev a' t' ≠ 0) (J) : S.R (slope a t J) (slope a' t' J) := by
  obtain ⟨a, rfl, rfl⟩ := lift h
  obtain ⟨t, rfl, rfl⟩ := lift k
  rw [← map_ev] at e
  exact ⟨_, map_slope _ (S.unit _ e) J, map_slope _ (S.unit _ e) J⟩

theorem exists_small [Uncountable K] [Finite σ] (y : σ → K) :
    ∃ (x : K) (S : Sp K K), x ≠ 0 ∧ S.R x 0 ∧ ∀ s, S.R (y s) (y s) := by
  obtain ⟨t, ht⟩ := exists_generic (σ' := Unit) y
  obtain ⟨S, hS⟩ := of_spec (ht K y 0 (.refl y))
  obtain ⟨S', hS'⟩ := of_spec (ht K y 1 (.refl y))
  exact ⟨t (), S, (hS' (.inr ())).ne_zero one_ne_zero, hS (.inr ()), fun s => hS (.inl s)⟩

end Sp
end ArtinSoluble.G.TwistRankBound
