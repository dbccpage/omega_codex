import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LinearDiagrams
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.TateDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.BrauerQuotients
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
open SmithTheory Finset
namespace pat
variable {p : ℕ} {ι κ : Type} {A : ι → Type} [∀ i, CommRing (A i)] [CommRing κ] (ξ : (∀ i, A i) →+* κ) {M N P M₀ N₀ : ∀ i, DGModule (A i)}
  {f f' h : ∀ i, M i →ₗ[A i] N i} {σ : ∀ i, Module.End (A i) (M i)} {τ : ∀ i, Module.End (A i) (N i)}

theorem map₀_mk (f : ∀ i, M i →ₗ[A i] N i) {n} {x : ∀ i, M i} (m : ∀ i, x i ∈ DifferentialGrading.X n) : map ξ 0 f (mk ξ M n x) = mk ξ N n fun i => f i (x i) := by
  rw [map_mk _ _ m, add_zero]

theorem map₀_comp (h : ∀ i, Deg 0 (f i)) (g : ∀ i, N i →ₗ[A i] P i) (x) : map ξ 0 (fun i => g i ∘ₗ f i) x = map ξ 0 g (map ξ 0 f x) :=
  (map_map (e' := 0) h g x).symm

theorem triangle {g : ∀ i, N i →ₗ[A i] P i} {k : ∀ i, M i →ₗ[A i] P i} (h : ∀ i, Deg 0 (f i)) (e : ∀ i x, g i (f i x) = k i x) (x) :
    map ξ 0 g (map ξ 0 f x) = map ξ 0 k x := (map₀_comp ξ h g x).symm.trans (map_congr rfl e x)

theorem retract {g : ∀ i, N i →ₗ[A i] M i} (h : ∀ i, Deg 0 (f i)) (e : ∀ i x, g i (f i x) = x) (x) : map ξ 0 g (map ξ 0 f x) = x :=
  (map₀_comp ξ h g x).symm.trans (map_eq_self e x)

theorem map₀_smul (a : ∀ i, A i) (f : ∀ i, M i →ₗ[A i] N i) (x) : map ξ 0 (fun i => a i • f i) x = ξ a • map ξ 0 f x := by
  refine LinearMap.congr_fun (ext (g := ξ a • map ξ 0 f) fun n x m => ?_) x
  rw [LinearMap.smul_apply, map₀_mk _ _ m, map₀_mk _ _ m, ← map_smulₛₗ]; rfl

theorem map₀_one : map ξ 0 (fun i => (1 : Module.End (A i) (M i))) = 1 := LinearMap.ext (map_eq_self fun _ _ => rfl)

theorem eqv {e} (hσ : ∀ i, Deg 0 (σ i)) (hf : ∀ i, Deg e (f i)) (k : ∀ i x, f i (σ i x) = τ i (f i x)) (x) :
    map ξ e f (map ξ 0 σ x) = map ξ 0 τ (map ξ e f x) := by
  rw [map_map hσ, map_map hf]; exact map_congr (add_comm _ _) k x

theorem bracket (deg : ∀ i, Deg 1 (h i)) (x) : d (map ξ 1 h x) + map ξ 1 h (d x) = map ξ 0 (fun i => (N i).D ∘ₗ h i + h i ∘ₗ (M i).D) x := by
  rw [d_eq, d_eq, map_map deg, map_map fun i => (M i).deg_D]; exact map_add_map 0 _ _ x

theorem htpy_eq (deg : ∀ i, Deg 1 (h i)) (k : ∀ i x, f i x - f' i x = d (h i x) + h i (d x)) (x) :
    map ξ 0 f x - map ξ 0 f' x = d (map ξ 1 h x) + map ξ 1 h (d x) := by
  rw [bracket ξ deg, sub_eq_iff_eq_add, map_add_map]; exact map_congr rfl (fun i x => sub_eq_iff_eq_add.1 (k i x)) x

theorem htpy (k : ∀ i, Htpy (A i) 0 (f i) (f' i)) : Htpy κ 0 (map ξ 0 f) (map ξ 0 f') := by
  choose h deg k using k
  exact ⟨map ξ 1 h, deg_map 1 h, htpy_eq ξ deg k⟩

theorem eqHtpy (hσ : ∀ i, Deg 0 (σ i)) (k : ∀ i, EqHtpy (A i) (σ i) (τ i) (f i) (f' i)) : EqHtpy κ (map ξ 0 σ) (map ξ 0 τ) (map ξ 0 f) (map ξ 0 f') := by
  choose h deg e k using k
  exact ⟨map ξ 1 h, deg_map 1 h, fun x => ⟨eqv ξ hσ deg e x, htpy_eq ξ deg k x⟩⟩

theorem eqHom (hσ : ∀ i, Deg 0 (σ i)) (k : ∀ i, EqHom (σ i) (τ i) (f i)) : EqHom (map ξ 0 σ) (map ξ 0 τ) (map ξ 0 f) :=
  ⟨isHom_map fun i => (k i).1, eqv ξ hσ (fun i => (k i).deg) fun i => (k i).eqv⟩

theorem isog {a : ∀ i, A i} (deg : ∀ i, Deg 0 (f i)) (k : ∀ i, Isog (a i) (f i)) : Isog (ξ a) (map ξ 0 f) := by
  choose g hg l r using k
  refine ⟨map ξ 0 g, isHom_map hg, (htpy ξ (f := fun i => g i ∘ₗ f i) (f' := fun i => a i • (1 : Module.End (A i) (M i))) l).congr fun x => ?_,
    (htpy ξ (f := fun i => f i ∘ₗ g i) (f' := fun i => a i • (1 : Module.End (A i) (N i))) r).congr fun x => ?_⟩
  · rw [map₀_comp ξ deg, map_eq_smul (f := fun i => a i • (1 : Module.End (A i) (M i))) a fun _ _ => rfl]; rfl
  · rw [map₀_comp ξ fun i => (hg i).deg, map_eq_smul (f := fun i => a i • (1 : Module.End (A i) (N i))) a fun _ _ => rfl]; rfl

theorem isEquiv (k : ∀ i, Ch.IsEquiv (A i) 0 (f i)) : Ch.IsEquiv κ 0 (map ξ 0 f) := by
  have := isog ξ (a := 1) (f := f) fun i => (k i).deg
  simp only [Isog, Pi.one_apply, map_one, one_smul] at this
  exact ⟨isHom_map fun i => (k i).1, this fun i => (k i).inv⟩

theorem bdd {b} (hσ : ∀ i, Deg 0 (σ i)) (k : ∀ i, Bdd (σ i) b) : Bdd (map ξ 0 σ) b := by
  choose h deg c k using k
  refine ⟨map ξ 1 h, deg_map 1 h, LinearMap.ext fun x => (eqv ξ hσ deg (fun i x => (LinearMap.congr_fun (c i).eq x).symm) x).symm, fun n l x m => ?_⟩
  rw [bracket ξ deg]
  refine induct_deg m (fun c x m => ?_) fun x y a b => by rw [map_add, a, b]
  rw [map_smul, map₀_mk _ _ m]
  exact congrArg (c • mk ξ M n ·) (funext fun i => k i n l _ (m i))

theorem bdd_one {b} (k : ∀ i, Bdd (1 : Module.End (A i) (M i)) b) : Bdd (1 : Module.End κ (Patched ξ M)) b :=
  map₀_one ξ (M := M) ▸ bdd ξ (fun _ => IsHom.id.deg) k

theorem deg_pow (hσ : ∀ i, Deg 0 (σ i)) (k : ℕ) (i) : Deg 0 ⇑(σ i ^ k) := by
  induction k with
  | zero => exact IsHom.id.deg
  | succ k ih => rw [pow_succ]; exact ih.comp (hσ i)

theorem map₀_pow (hσ : ∀ i, Deg 0 (σ i)) (k : ℕ) : map ξ 0 σ ^ k = map ξ 0 fun i => σ i ^ k := by
  induction k with
  | zero => exact (map₀_one ξ).symm
  | succ k ih => simp only [pow_succ, ih]; exact LinearMap.ext fun x => (map₀_comp ξ hσ _ x).symm

theorem map₀_sum (f : ℕ → ∀ i, M i →ₗ[A i] N i) (n : ℕ) (x) : ∑ k ∈ range n, map ξ 0 (f k) x = map ξ 0 (fun i => ∑ k ∈ range n, f k i) x := by
  induction n with
  | zero => exact (map_eq_zero (fun _ _ => rfl) x).symm
  | succ k ih => simp only [sum_range_succ, ih, map_add_map]

variable {r : ∀ i, M i →ₗ[A i] M₀ i} {r' : ∀ i, N i →ₗ[A i] N₀ i} (k : ∀ i, IsPerm p (σ i) (r i))
include k

theorem isSplit : IsSplit p (map ξ 0 σ) (map ξ 0 r) := by
  have hσ i := (k i).hom.deg
  choose j u dj du hj hu using fun i => (k i).exists_graded
  refine ⟨?_, ?_, LinearMap.ext (triangle ξ hσ fun i => (k i).isBrauerQuotient.inv), map ξ 0 j, map ξ 0 u, LinearMap.ext (triangle ξ dj fun i x => (hj i x).1),
    LinearMap.ext (retract ξ dj fun i x => (hj i x).2), LinearMap.ext fun x => ?_⟩
  · rw [← map_natCast ξ, show (p : ∀ i, A i) = 0 from funext fun i => (k i).char, map_zero]
  · simp only [map₀_pow ξ hσ, fun i => (k i).pow, map₀_one]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, Module.End.mul_apply, map₀_pow ξ hσ, ← map₀_comp ξ du]
    simp only [← map₀_comp ξ (deg_pow hσ _), ← map₀_comp ξ fun i => (k i).deg, map₀_sum, map_add_map]
    exact map_eq_self (fun i x => by simpa using hu i x) x

theorem induces {e} {f₀ : ∀ i, M₀ i →ₗ[A i] N₀ i} (k' : ∀ i, IsPerm p (τ i) (r' i)) (deg : ∀ i, Deg e (f i)) (c : ∀ i x, f i (σ i x) = τ i (f i x))
    (ind : ∀ i, Induces (σ i) (r i) (r' i) (f i) (f₀ i)) : Induces (map ξ 0 σ) (map ξ 0 r) (map ξ 0 r') (map ξ e f) (map ξ e f₀) := by
  choose j u dj du hj hu using fun i => (k i).exists_graded
  refine (isSplit ξ k).isBrauerQuotient.induces (fun x => ?_) fun y =>
    ⟨map ξ 0 j y, triangle ξ dj (fun i x => (hj i x).1) y, retract ξ dj (fun i x => (hj i x).2) y, ?_⟩
  · rw [eqv ξ (fun i => (k i).hom.deg) deg c, (isSplit ξ k').isBrauerQuotient.inv]
  · rw [map_map deg, map_map dj]
    exact map_congr (by simp) (fun i x => (ind i _ (hj i x).1).trans (congrArg _ (hj i x).2)) y

theorem isPerm : IsPerm p (map ξ 0 σ) (map ξ 0 r) := ⟨isSplit ξ k, isDifferentialGraded_patched ξ M, isDifferentialGraded_patched ξ M₀, isHom_map fun i => (k i).hom, deg_map 0 r,
  induces ξ k (f₀ := fun i => (M₀ i).D) k (fun i => (M i).deg_D) (fun i => (k i).hom.comm) fun i => (k i).comm⟩

end pat

end ArtinAllFields.SphereSpectrum.Pat
