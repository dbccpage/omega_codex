import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.TwistedMatrixAlgebras
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.AlgebraUnits
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness
open ArtinSoluble Function Matrix Gal Polynomial

structure Frame (ν ι : Type) [DecidableEq ι] where
  b : ι → Matrix ν ν ℤ
  pos : ι → ν × ν
  dual : ∀ i j, b i (pos j).1 (pos j).2 = if i = j then 1 else 0

variable {R R' 𝒜 ν ι G : Type} [CommRing R] [CommRing R'] [Ring 𝒜] [Algebra R 𝒜] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Group G]

namespace Frame
variable (F : Frame ν ι) (T : TwistedMatrixAlgebra R 𝒜 ν)
def el (j : ι) : 𝒜 := T.co.symm ((F.b j).map Int.cast)
def co (j : ι) : 𝒜 →ₗ[R] R := entryLinearMap R R (F.pos j).1 (F.pos j).2 ∘ₗ T.co.toLinearMap
def ev : (ι → R) →ₗ[R] 𝒜 →ₗ[R] R := Fintype.linearCombination R (F.co T)
theorem ev_apply (x m) : F.ev T x m = ∑ j, x j * F.co T j m := by simp [ev, Fintype.linearCombination_apply]
theorem eval_basisElement (x j) : F.ev T x (F.el T j) = x j := by simp [ev_apply, co, el, F.dual]
theorem ev_single (j) : F.ev T (Pi.single j 1) = F.co T j := by simp [ev]

structure Fit (𝔫 : Submodule R 𝒜) : Prop where
  mem : ∀ j, F.el T j ∈ 𝔫
  zero : ∀ m ∈ 𝔫, (∀ j, F.co T j m = 0) → m = 0
  stable : ∀ {m a b}, m ∈ 𝔫 → b * a = 1 → b * (m * a) ∈ 𝔫

variable {F T} {𝔫 : Submodule R 𝒜}
theorem Fit.ev_eq (f : F.Fit T 𝔫) (z : 𝒜 →ₗ[R] R) (m) (h : m ∈ 𝔫) : F.ev T (fun j => z (F.el T j)) m = z m := by
  have d (i j) : F.co T i (F.el T j) = if j = i then 1 else 0 := by rw [← ev_single, eval_basisElement, Pi.single_apply]
  have := f.zero (∑ j, F.co T j m • F.el T j - m) (sub_mem (sum_mem fun j _ => 𝔫.smul_mem _ (f.mem j)) h) (by simp [d])
  simpa [ev_apply, mul_comm] using congrArg z (sub_eq_zero.1 this)

theorem Fit.exists_rep (f : F.Fit T 𝔫) (r : G →* 𝒜) (χ : G →* Rˣ) :
    ∃ ρ : MatRep G ι R, (∀ g i j, ρ g i j = χ g * F.co T j (r g⁻¹ * (F.el T i * r g))) ∧ TwistedMatrixFreeness.Model r χ 𝔫 ρ.lin (F.ev T) := by
  obtain ⟨ρ, e⟩ : ∃ ρ : G → Matrix ι ι R, ∀ g i j, ρ g i j = χ g * F.co T j (r g⁻¹ * (F.el T i * r g)) := ⟨fun _ => of fun _ _ => _, fun _ _ _ => of_apply ..⟩
  have st (g m) (h : m ∈ 𝔫) := f.stable h (can₂ r g)
  have act (g x m) (h : m ∈ 𝔫) : F.ev T (ρ g *ᵥ x) m = χ g * F.ev T x (r g⁻¹ * (m * r g)) := by
    refine Eq.trans (congrArg (F.ev T · m) (_root_.funext fun j => ?_)) (f.ev_eq ((χ g : R) • F.ev T x ∘ₗ .mulLeft R (r g⁻¹) ∘ₗ .mulRight R (r g)) m h)
    simp [mulVec, dotProduct, e, ev_apply, Finset.mul_sum, mul_assoc, mul_comm (x _)]
  have ext {x y} (h : ∀ m ∈ 𝔫, F.ev T x m = F.ev T y m) : x = y := _root_.funext fun j => by simpa only [eval_basisElement] using h _ (f.mem j)
  refine ⟨⟨⟨ρ, ?_⟩, fun g k => ?_⟩, e, st, act, ext, fun z => ⟨_, f.ev_eq z⟩⟩ <;> refine Matrix.ext_iff_mulVec.2 fun x => ext fun m h => ?_
  · simp [act _ _ m h]
  · dsimp only; rw [← mulVec_mulVec, act _ _ m h, act _ _ m h, act _ _ _ (st g m h)]; simp [mul_assoc]

variable (ν) in
def whole : Frame ν (ν × ν) := ⟨fun q => single q.1 q.2 1, id, fun i j => by simp [single_apply, Prod.ext_iff]⟩
theorem whole_fit_top : (whole ν).Fit T ⊤ := ⟨fun _ => trivial, fun _ _ h => T.co.map_eq_zero_iff.1 (Matrix.ext fun i k => h (i, k)), fun _ _ => trivial⟩

variable {I : Set ν} (o : I)
def part : Frame ν (Option {q : ν × ν // ¬ (q.1 ∈ I ↔ q.2 ∈ I)}) where
  b j := j.elim (diagonal (I.indicator 1)) fun q => single q.1.1 q.1.2 1
  pos j := j.elim (o, o) (·.1)
  dual := by rintro (_ | ⟨⟨i, k⟩, h⟩) (_ | ⟨⟨a, b⟩, h'⟩) <;> simp [single_apply, diagonal_apply] <;> grind
theorem part_off (q) : (part o).el T (some q) ∈ T.off I := fun i k h => by
  have : ¬ (q.1.1 = i ∧ q.1.2 = k) := fun e => q.2 (by rwa [e.1, e.2])
  simp [el, part, this]
theorem part_fit_acr_of_split (s : T.Split I) : (part o).Fit T (T.idempotentOffBlockSubmodule I) := by
  refine ⟨Option.forall.2 ⟨?_, fun q => Submodule.mem_sup_right (part_off o q)⟩, fun m h z => T.co.map_eq_zero_iff.1 (Matrix.ext fun i k => ?_), s.stable⟩
  · rw [show (part o).el T none = T.e I from T.ext fun i k => by by_cases m : i ∈ I <;> simp [el, part, TwistedMatrixAlgebra.e, TwistedMatrixAlgebra.dg, diagonal_apply, m]]; exact TwistedMatrixAlgebra.e_mem
  obtain ⟨a, h⟩ := TwistedMatrixAlgebra.mem_idempotentOffBlockSubmodule.1 h
  obtain rfl : a = 0 := by simpa [show T.co m o o = 0 from z none, TwistedMatrixAlgebra.co_e o.2] using h o o .rfl
  by_cases e : i ∈ I ↔ k ∈ I
  · simpa using h i k e
  · exact z (some ⟨(i, k), e⟩)
end Frame

def tracial (z : 𝒜 →ₗ[R] R) : Subalgebra R 𝒜 where
  carrier := {a | ∀ m, z (a * m) = z (m * a)}
  mul_mem' x y m := by rw [mul_assoc, x, mul_assoc, y, mul_assoc]
  add_mem' x y m := by simp only [mul_add, add_mul, map_add, x m, y m]
  algebraMap_mem' _ _ := congrArg z (Algebra.commutes _ _)

variable {J : Type} [Fintype J] {n : ℕ} {d : Exp J n} (ok : d.Ok) (t : Fin n → R) (l : J → R) (f : R →+* R') (y : Mat n R)

def tw : TwistedMatrixAlgebra R (ScaledMatrixAlgebra ok t l) (Fin (n + 1)) := ⟨(ScaledMatrixAlgebra.of ok t l).symm, scaledStructureConst d t l, rfl, fun _ _ _ _ => rfl⟩

def omap : ScaledMatrixAlgebra ok t l →+* ScaledMatrixAlgebra ok (f ∘ t) (f ∘ l) where
  toFun (y : Mat n R) := y.map f
  map_one' := (f.mapMatrix (m := Fin (n + 1))).map_one
  map_mul' _ _ := map_scaledMul f
  map_zero' := (f.mapMatrix (m := Fin (n + 1))).map_zero
  map_add' := (f.mapMatrix (m := Fin (n + 1))).map_add

theorem orderMap_aeval (a) (P : R[X]) : omap ok t l f (aeval a P) = aeval (omap ok t l f a) (P.map f) := by
  refine map_aeval_eq_aeval_map (RingHom.ext fun c => ?_) _ _
  simp only [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]
  rw [← (omap ok t l f).map_one]
  exact (tw ok _ _).ext fun i k => (f.map_mul c _).symm

theorem map_charpoly : (toMat t (scale d l y)).charpoly.map f = (toMat (f ∘ t) (scale d (f ∘ l) (y.map f))).charpoly := by
  rw [← charpoly_map, map_toMat, map_scale]

theorem cayley : aeval (ScaledMatrixAlgebra.of ok t l y) (toMat t (scale d l y)).charpoly = 0 := by
  obtain ⟨U, _, f, t, l, y, rt, rl, rfl, rfl, rfl⟩ : ∃ (U : Type) (_ : CommRing U) (f : U →+* R) (t' : Fin n → U) (l' : J → U) (y' : Mat n U),
      (∀ j, IsRegular (t' j)) ∧ (∀ j, IsRegular (l' j)) ∧ f ∘ t' = t ∧ f ∘ l' = l ∧ y'.map f = y :=
    ⟨MvPolynomial (Fin n ⊕ J) R, inferInstance, MvPolynomial.eval (Sum.elim t l), fun j => .X (.inl j), fun j => .X (.inr j), y.map MvPolynomial.C,
      fun _ => MvPolynomial.isRegular_X, fun _ => MvPolynomial.isRegular_X, by ext; simp, by ext; simp, by ext; simp⟩
  have inj : Injective ((Ot.mat t).comp (ScaledMatrixAlgebra.toTwistedAlgebra ok t l)) := fun a b e => (tw ok t l).ext fun i k =>
    (IsRegular.prod (s := .univ) fun j _ => (rl j).pow (d j i k)).1 <|
      (IsRegular.prod fun j _ => by split_ifs; exacts [rt j, isRegular_one] : IsRegular (wt t i k)).1 (congrFun₂ e i k)
  have : aeval (ScaledMatrixAlgebra.of ok t l y) (toMat t (scale d l y)).charpoly = 0 := inj (by rw [← aeval_algHom_apply, map_zero]; exact aeval_self_charpoly _)
  rw [← (omap ok t l f).map_zero, ← this, orderMap_aeval, map_charpoly]; rfl

theorem inj_of_sep {κ : Type} [Field κ] {t : Fin n → κ} {l : J → κ} {y : Mat n κ} (h : (tw ok t l).Nil) (s : (toMat t (scale d l y)).charpoly.Separable) :
    Injective fun i => y i i := by
  rw [Matrix.charpoly, h.det (w := fun i k => wt t i k * ∏ a, l a ^ d a i k) (fun i a b => ?_) _ fun i k n e => ?_] at s
  · exact separable_prod_X_sub_C_iff.1 (by simpa [toMat_apply, scale, ok.self] using s)
  · simp only [tw, scaledStructureConst]
    rw [mul_mul_mul_comm, wt_mul, mul_mul_mul_comm _ _ (wt t i b)]
    simp only [← Finset.prod_mul_distrib, ← pow_add, Nat.sub_add_cancel (ok.tri _ i a b)]
  · rw [charmatrix_apply_ne _ _ _ n, toMat_apply, scale, of_apply, ← mul_assoc, e]; simp

end ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness
