import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.AdditiveIndependence

namespace ArtinSoluble.C
open MvPolynomial

variable (κ : Type) [Field κ] (V : Type) [Group V]

def PolyFn.additive : Submodule κ (V → κ) where
  carrier := {f | ∀ a b, f (a * b) = f a + f b}
  zero_mem' := by simp
  add_mem' f g a b := by simp only [Pi.add_apply, f a b, g a b]; ring
  smul_mem' c _ f a b := by simp [f a b, mul_add]

def PolyFn.sub : Subalgebra κ (V → κ) := Algebra.adjoin κ (PolyFn.additive κ V)

def PolyFn : Type := PolyFn.sub κ V

namespace PolyFn
instance instCommRing : CommRing (PolyFn κ V) := inferInstanceAs (CommRing (sub κ V))
instance instAlgebra : Algebra κ (PolyFn κ V) := inferInstanceAs (Algebra κ (sub κ V))

variable {κ V} {V' σ : Type} [Group V']

def ev (a : V) : PolyFn κ V →ₐ[κ] κ := (Pi.evalAlgHom κ _ a).comp (sub κ V).val

def mk (f : V → κ) (h : f ∈ sub κ V) : PolyFn κ V := (⟨f, h⟩ : sub κ V)

@[simp] theorem ev_mk (a : V) (f : V → κ) (h) : ev a (mk f h) = f a := rfl

theorem mem (f : PolyFn κ V) : (fun a => ev a f) ∈ sub κ V := (show sub κ V from f).2

@[ext] theorem ext {f g : PolyFn κ V} (h : ∀ a, ev a f = ev a g) : f = g := Subtype.ext (funext h)

theorem comp_mem (φ : V' →* V) {f : V → κ} (h : f ∈ sub κ V) : (fun a => f (φ a)) ∈ sub κ V' := by
  induction h using Algebra.adjoin_induction with
  | mem f h => exact Algebra.subset_adjoin fun a b => by simp [h _ _]
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b

variable (κ) in
def pull (φ : V' →* V) : PolyFn κ V →ₐ[κ] PolyFn κ V' where
  toFun f := mk _ (comp_mem φ (mem f))
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem ev_pull (φ : V' →* V) (a : V') (f : PolyFn κ V) : ev a (pull κ φ f) = ev (φ a) f := rfl

def lin : additive κ V →ₗ[κ] PolyFn κ V where
  toFun f := mk f (Algebra.subset_adjoin f.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem ev_lin (a : V) (f : additive κ V) : ev a (lin f) = f.1 a := rfl

variable [CharZero κ]

theorem aeval_bijective (b : Module.Basis σ κ (additive κ V)) :
    Function.Bijective (aeval (R := κ) fun i => lin (b i)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun P hP => ?_
    obtain ⟨n, f, hf, Q, rfl⟩ := exists_fin_rename P
    by_contra h
    obtain ⟨a, ha⟩ := Density.Additive.exists_eval_ne_zero (fun i => (b (f i)).1) (fun i => (b (f i)).2)
      ((b.linearIndependent.comp f hf).map' (additive κ V).subtype (by simp)) (by simp) 0 (P := Q)
      (by rintro rfl; simp at h)
    have := congrArg (ev a) hP
    rw [aeval_rename, comp_aeval_apply] at this
    exact ha (by simpa using this)
  · rintro ⟨f, h⟩
    change mk f h ∈ (aeval (R := κ) fun i => lin (b i)).range
    induction h using Algebra.adjoin_induction with
    | mem f h =>
      have : Submodule.span κ (Set.range b) ≤ (aeval (R := κ) fun i => lin (b i)).range.toSubmodule.comap lin :=
        Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨X i, by simp⟩)
      exact this (b.mem_span ⟨f, h⟩)
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b

instance instIsDomain : IsDomain (PolyFn κ V) :=
  (AlgEquiv.ofBijective _ (aeval_bijective (Module.Basis.ofVectorSpace κ (additive κ V)))).symm.toMulEquiv.isDomain _

theorem eq_of_isUnit {f : PolyFn κ V} (h : IsUnit f) : ∃ c : κ, c ≠ 0 ∧ f = algebraMap κ _ c := by
  let e := AlgEquiv.ofBijective _ (aeval_bijective (Module.Basis.ofVectorSpace κ (additive κ V)))
  obtain ⟨c, hc, h⟩ := isUnit_iff_eq_C_of_isReduced.1 (h.map e.symm)
  exact ⟨c, hc.ne_zero, e.symm.injective (by rw [h, AlgEquiv.commutes]; rfl)⟩

theorem prime_aeval {x : σ → additive κ V} (hx : LinearIndependent κ x) {P : MvPolynomial σ κ} (hP : Irreducible P) :
    Prime (aeval (fun i => lin (x i)) P) := by
  have hs := hx.linearIndepOn_id
  let b := Module.Basis.extend hs
  let f : σ → hs.extend (Set.subset_univ _) := fun i => ⟨x i, hs.subset_extend _ ⟨i, rfl⟩⟩
  have hf : Function.Injective f := fun i j h => hx.injective (congrArg Subtype.val h)
  have h1 := (prime_rename_iff (Set.range f)).2 ((MulEquiv.prime_iff (renameEquiv κ (Equiv.ofInjective f hf))).2 hP.prime)
  have h2 := (MulEquiv.prime_iff (AlgEquiv.ofBijective _ (aeval_bijective b))).2 h1
  simpa [aeval_rename, Function.comp_def, b, f] using h2

end PolyFn
end ArtinSoluble.C
