import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisFormsDefs
noncomputable section
namespace ArtinSoluble.L.CharacterCase.DL
open C.Gal (val)
variable {F Q Γ α X : Type} [Field F] [Field Q] [Algebra Q F] [Fintype α] [DecidableEq α] (c b : α → Γ →₀ F)

def tab (x : α → Γ → F) : Matrix α α F := .of fun i j => val (c i) (x j)

def cut (x : α → Γ → F) (i : α) : Γ →₀ F := (tab b x).det • c i - ∑ k, (tab c x * (tab b x).adjugate) i k • b k

def valLinearMap (c : Γ →₀ F) : (Γ → F) →ₗ[F] F := (Finsupp.bilinearCombination F F).flip c

theorem val_eq_valLinearMap (c : Γ →₀ F) (x) : val c x = valLinearMap c x := rfl

theorem val_cut (x i u) : val (cut c b x i) u = (tab b x).det * val (c i) u - ∑ k, (tab c x * (tab b x).adjugate) i k * val (b k) u := by
  simp [cut, val]

theorem cut_kill (y : α → Γ → F) (M : Matrix α α F) : tab (cut c b fun j => ∑ i, M i j • y i) y = 0 := by
  have e (c : α → Γ →₀ F) : (tab c fun j => ∑ i, M i j • y i) = tab c y * M := by ext; simp [tab, val_eq_valLinearMap, Matrix.mul_apply, mul_comm]
  have k (x) : tab (cut c b x) y = (tab b x).det • tab c y - tab c x * (tab b x).adjugate * tab b y := Matrix.ext fun _ _ => val_cut ..
  rw [k, e, e, Matrix.adjugate_mul_distrib]
  simp [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_adjugate, mul_smul]

theorem exists_cut {H : Type} [AddCommGroup H] [Module F H] [Module.Finite F H] {V : H →ₗ[F] Γ → F} (inj : Function.Injective V) {a : ℕ}
    (rk : Module.finrank F H = 2 * a) (c : Fin a → Γ →₀ F) : ∃ (x : Fin a → H) (b : _), cut c b (fun i => V (x i)) = c := by
  let f : H →ₗ[F] Fin a → F := .pi fun i => valLinearMap (c i) ∘ₗ V
  obtain ⟨x, li⟩ := exists_linearIndependent_of_le_finrank (R := F) (M := LinearMap.ker f) (n := a) (by
    have := f.finrank_range_add_finrank_ker; have := (LinearMap.range f).finrank_le; rw [Module.finrank_fin_fun] at this; omega)
  have top := (span_flip_eq_top_iff_linearIndependent (f := fun i => V (x i))).2
    ((li.map' _ (Submodule.ker_subtype _)).map' V (LinearMap.ker_eq_bot.2 inj))
  choose b hb using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (Submodule.eq_top_iff'.1 top ((1 : Matrix (Fin a) (Fin a) F) i))
  have one : tab b (fun i => V (x i)) = 1 := by
    ext i j; rw [← hb i]; simp [tab, val, Finsupp.linearCombination_apply, Finsupp.sum, flip]
  have zero : tab c (fun i => V (x i)) = 0 := Matrix.ext fun i j => congrFun (LinearMap.mem_ker.1 (x j).2) i
  exact ⟨fun i => x i, b, funext fun i => by simp [cut, one, zero]⟩

def Over (S : Subalgebra F (X → F)) (c : X → α → Γ →₀ F) : Prop :=
  ∀ i (u : X → Γ → F), (∀ g, (u · g) ∈ S) → (fun t => val (c t i) (u t)) ∈ S

theorem over_const (S : Subalgebra F (X → F)) : Over S fun _ => c := fun i u h => by
  convert S.sum_mem (t := (c i).support) fun g _ => S.smul_mem (h g) (c i g) using 1
  ext; simp [val, Finsupp.linearCombination_apply, Finsupp.sum]

theorem over_cut {S : Subalgebra F (X → F)} {x : X → α → Γ → F} (hx : ∀ i g, (x · i g) ∈ S) : Over S fun t => cut c b (x t) := fun i u h => by
  let T (c : α → Γ →₀ F) : Matrix α α S := .of fun i j => ⟨_, over_const c S i _ (hx j)⟩
  let U (c : α → Γ →₀ F) (i) : S := ⟨_, over_const c S i u h⟩
  convert ((T b).det * U c i - ∑ k, (T c * (T b).adjugate) i k * U b k).2 using 1
  ext t
  let f : S →+* F := (Pi.evalRingHom _ t).comp S.val.toRingHom
  have e (c) : tab c (x t) = f.mapMatrix (T c) := rfl
  change _ = f ((T b).det * U c i - _)
  rw [val_cut, e, e, ← f.map_adjugate, ← map_mul, ← f.map_det, map_sub, map_sum]; rfl

theorem descend [Infinite Q] (Z : (α → Γ →₀ F) → F) (pol : ∀ v w, ∃ P : Polynomial F, ∀ t, P.eval t = Z (v + t • w)) (e : X → Γ → Q)
    (h : ∀ c : α → Γ →₀ Q, (∀ i l, val (c i) (e l) = 0) → Z (fun i => (c i).mapRange (algebraMap Q F) (map_zero _)) = 0)
    (k : ∀ i l, val (c i) (fun g => algebraMap Q F (e l g)) = 0) : Z c = 0 := by
  classical
  let up : (α → Γ →₀ Q) →ₗ[Q] α → Γ →₀ F := (Finsupp.mapRange.linearMap (Algebra.linearMap Q F)).compLeft α
  obtain ⟨J, B⟩ := Module.Free.exists_basis Q F
  let d (j i) := (c i).mapRange (B.coord j) (map_zero _)
  have kill (j i l) : val (d j i) (e l) = 0 := by
    have := congrArg (B.coord j) (k i l)
    simp only [val, Finsupp.linearCombination_apply, map_finsuppSum, smul_eq_mul, ← Algebra.commutes, ← Algebra.smul_def, map_smul] at this
    simpa [d, val, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, mul_comm] using this
  have main (s : Finset J) : ∀ n : α → Γ →₀ Q, (∀ i l, val (n i) (e l) = 0) → Z (∑ j ∈ s, B j • up (d j) + up n) = 0 := by
    induction s using Finset.induction with
    | empty => intro n hn; rw [Finset.sum_empty, zero_add]; exact h n hn
    | insert j s hj ih =>
      intro n hn
      obtain ⟨P, hP⟩ := pol (∑ j ∈ s, B j • up (d j) + up n) (up (d j))
      have : P = 0 := P.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem (algebraMap Q F).injective fun t => (hP _).trans (by
        simpa [add_assoc] using ih (n + t • d j) fun i l => by simp only [val] at hn kill; simp [val, hn, kill]))
      rw [Finset.sum_insert hj, add_rotate, ← hP, this, Polynomial.eval_zero]
  convert main (Finset.univ.biUnion fun i => (c i).support.biUnion fun g => (B.repr (c i g)).support) 0 (by simp [val]) using 2
  ext i g
  rw [← B.linearCombination_repr (c i g), map_zero, add_zero, Finset.sum_apply, Finsupp.finset_sum_apply, Finsupp.linearCombination_apply]
  refine (Finsupp.sum_of_support_subset _ (fun j m => ?_) _ (by simp)).trans (Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).trans (mul_comm _ _))
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨g, Finsupp.mem_support_iff.2 fun o => by simp [o] at m, m⟩⟩

end ArtinSoluble.L.CharacterCase.DL
