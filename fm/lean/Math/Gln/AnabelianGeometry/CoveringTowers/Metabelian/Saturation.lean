import Mathlib

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Saturation

variable {G N A B M M' : Type} [Group G] [Group N] [Ring A] [Ring B] [AddCommGroup M] [AddCommGroup M']

def extend (f : N → M) : MonoidAlgebra ℤ N →ₗ[ℤ] M := (MonoidAlgebra.basis N ℤ).constr ℤ f

omit [Group N] in
@[simp]
theorem extend_single (f : N → M) (ν : N) : extend f (.single ν 1) = f ν :=
  (MonoidAlgebra.basis N ℤ).constr_basis ℤ f ν

omit [Group N] in
theorem eq_extend {f : N → M} (φ : MonoidAlgebra ℤ N →+ M) (h : ∀ ν, φ (.single ν 1) = f ν)
    (w : MonoidAlgebra ℤ N) : φ w = extend f w :=
  LinearMap.congr_fun (f := φ.toIntLinearMap) ((MonoidAlgebra.basis N ℤ).ext fun ν => by simp [h]) w

omit [Group N] in
theorem map_extend (φ : M →+ M') (f : N → M) (w : MonoidAlgebra ℤ N) :
    φ (extend f w) = extend (fun ν => φ (f ν)) w :=
  eq_extend (φ.comp (extend f).toAddMonoidHom) (by simp) w

theorem extend_eq_lift (σ : N →* A) (w : MonoidAlgebra ℤ N) : extend σ w = MonoidAlgebra.lift ℤ A N σ w :=
  (eq_extend (MonoidAlgebra.lift ℤ A N σ : MonoidAlgebra ℤ N →+ A) (by simp) w).symm

variable (p : ℕ) (a : G →* MulAut N) (σ : N →* A)

def conj : G →* MonoidAlgebra ℤ N ≃ₐ[ℤ] MonoidAlgebra ℤ N := MonoidAlgebra.domCongrAut.comp a

theorem extend_conj (f : N → M) (γ : G) (w : MonoidAlgebra ℤ N) :
    extend f (conj a γ w) = extend (fun ν => f (a γ ν)) w :=
  eq_extend ((extend f).toAddMonoidHom.comp (conj a γ : MonoidAlgebra ℤ N →+ MonoidAlgebra ℤ N))
    (by simp [conj]) w

def saturation : Submonoid (Multiplicative ℕ × MonoidAlgebra ℤ N) where
  carrier := {z | ∀ γ, ∃ x : A, p ^ z.1.toAdd • x = extend σ (conj a γ z.2)}
  one_mem' _ := ⟨_, one_smul _ _⟩
  mul_mem' {z z'} h h' γ := by
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := And.intro (h γ) (h' γ)
    rw [extend_eq_lift] at *
    exact ⟨x * x', by rw [Prod.snd_mul, map_mul, map_mul, ← hx, ← hx', smul_mul_smul, ← pow_add]; rfl⟩

def of : N →* saturation p a σ :=
  ((MonoidHom.inr _ _).comp (MonoidAlgebra.of ℤ N)).codRestrict _ fun _ _ => ⟨_, one_smul _ _⟩

def act : G →* MulAut (saturation p a σ) :=
  letI : MulDistribMulAction G (saturation p a σ) :=
    { smul γ z := ⟨(z.1.1, conj a γ z.1.2), fun δ => by simpa using z.2 (δ * γ)⟩
      one_smul z := Subtype.ext (Prod.ext rfl (DFunLike.congr_fun (conj a).map_one z.1.2))
      mul_smul γ δ z := Subtype.ext (Prod.ext rfl (DFunLike.congr_fun ((conj a).map_mul γ δ) z.1.2))
      smul_mul γ z z' := Subtype.ext (Prod.ext rfl (map_mul (conj a γ) z.1.2 z'.1.2))
      smul_one γ := Subtype.ext (Prod.ext rfl (map_one (conj a γ))) }
  MulDistribMulAction.toMulAut _ _

theorem act_of (γ : G) (ν : N) : act p a σ γ (of p a σ ν) = of p a σ (a γ ν) :=
  Subtype.ext (Prod.ext rfl (MonoidAlgebra.domCongr_single (R := ℤ) (a γ) ν 1))

variable {p a σ}

def Extends (f : N → M) (t : saturation p a σ → M) : Prop :=
  ∀ z, p ^ z.1.1.toAdd • t z = extend f z.1.2

namespace Extends

variable {f f' : N → M} {t t' : saturation p a σ → M}

theorem apply_of (h : Extends f t) (ν : N) : t (of p a σ ν) = f ν :=
  (one_smul ℕ _).symm.trans ((h (of p a σ ν)).trans (extend_single f ν))

theorem map (h : Extends f t) (φ : M →+ M') : Extends (fun ν => φ (f ν)) fun z => φ (t z) := fun z => by
  rw [← map_extend, ← h z, map_nsmul]

theorem comp_act (h : Extends f t) (γ : G) : Extends (fun ν => f (a γ ν)) fun z => t (act p a σ γ z) :=
  fun z => (h (act p a σ γ z)).trans (extend_conj a f γ z.1.2)

theorem unique [NeZero p] [IsAddTorsionFree M] (h : Extends f t) (h' : Extends f' t')
    (e : ∀ ν, f ν = f' ν) (z : saturation p a σ) : t z = t' z :=
  nsmul_right_injective (NeZero.ne (p ^ z.1.1.toAdd)) ((h z).trans (funext e ▸ (h' z).symm))

end Extends

theorem exists_monoidHom [NeZero p] [IsAddTorsionFree B] (r : N →* B)
    (h : ∀ z : saturation p a σ, ∃ x : B, p ^ z.1.1.toAdd • x = extend r z.1.2) :
    ∃ t : saturation p a σ →* B, Extends r t := by
  choose t h using h
  refine ⟨⟨⟨t, by simpa using Extends.apply_of h 1⟩, fun z z' => ?_⟩, h⟩
  refine nsmul_right_injective (NeZero.ne (p ^ (z * z').1.1.toAdd)) ((h _).trans ?_)
  rw [extend_eq_lift, Submonoid.coe_mul, Prod.snd_mul, map_mul, ← extend_eq_lift, ← extend_eq_lift, ← h,
    ← h, smul_mul_smul, ← pow_add]
  rfl

variable (p a σ) in
theorem exists_rep [NeZero p] [IsAddTorsionFree A] : ∃ t : saturation p a σ →* A, Extends σ t :=
  exists_monoidHom σ fun z => by simpa using z.2 1

theorem exists_smul_eq_commutator [NeZero p] [IsAddTorsionFree M] {t : saturation p a σ → A}
    (ht : Extends σ t) (φ : A →+ M) (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (h : ∀ z, φ (t z) = 0 → ∃ x : A, p • x = t z) (ν ν' : N) (k : ℕ) :
    ∃ x : A, p ^ k • x = σ ν * σ ν' - σ ν' * σ ν := by
  suffices (.ofAdd k, .single (ν * ν') 1 - .single (ν' * ν) 1) ∈ saturation p a σ by simpa using this 1
  induction k with
  | zero => exact fun _ => ⟨_, one_smul _ _⟩
  | succ k ih =>
    intro γ
    obtain ⟨x, hx⟩ := h (act p a σ γ ⟨_, ih⟩) <| nsmul_right_injective (NeZero.ne (p ^ k)) <|
      ((ht.comp_act γ).map φ ⟨_, ih⟩).trans (by simp [hφ (σ (a γ ν))])
    refine ⟨x, .trans ?_ (ht (act p a σ γ ⟨_, ih⟩))⟩
    rw [← hx, smul_smul]
    rfl

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Saturation
