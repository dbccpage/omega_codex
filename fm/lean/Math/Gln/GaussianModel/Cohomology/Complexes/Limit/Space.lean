import Gln.GaussianModel.Cohomology.Classes.BaseChange.Induced
import Gln.GaussianModel.Cohomology.Classes.Sheaf.CohomologyInDegree
import Gln.GaussianModel.Cohomology.Rank.Main
import Gln.GaussianModel.Cohomology.Rank.Ultraproduct

noncomputable section
namespace GaussianCohomology
open Filter Topology Function RamanujanBound.Variety.Rep

variable {k ι L : Type} [Field k] {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]
  [Ring L] [Algebra k L] [Norm L] [Neumann L] (U : Ultrafilter ι) (π : (∀ i, R i) →ₐ[k] L)

class IsUltra : Prop where
  surjective : Surjective π
  tendsto (x : ∀ i, R i) : Tendsto (‖x ·‖) U (𝓝 ‖π x‖)

instance : IsUltra U (Neumann.Ultra.alg U (R := R) k) := ⟨Neumann.Ultra.mk_surjective U, Neumann.Ultra.tendsto_norm U⟩

namespace Cut.Limit

theorem induced_free {Λ S : Type} [Ring Λ] [Ring S] (φ : Λ →+* S) (n : ℕ) : ∃ c : (Fin n → Λ) →ₛₗ[φ] Fin n → S, IsInduced c ∧ ∀ v, c v = fun a => φ (v a) :=
  ⟨⟨⟨fun v a => φ (v a), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩, .pi (fun _ => .self φ) fun _ _ => rfl, fun _ => rfl⟩

theorem exists_matrix {Λ M : Type} [Ring Λ] [RegularRing Λ] [AddCommGroup M] [Module Λ M] (s : Space Λ M) : ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) Λ),
    ∀ {S M' : Type} [Ring S] [Norm S] [Neumann S] [AddCommGroup M'] [Module S M'] {φ : Λ →+* S} {j : M → M'}, Induces φ j → rdim S M' = mrank (A.map φ) := by
  obtain ⟨_, _⟩ := s
  obtain ⟨n, f, g, o, i, -⟩ := Module.Finite.exists_comp_eq_id_of_projective Λ M
  obtain ⟨A, e⟩ : ∃ A : Matrix (Fin n) (Fin n) Λ, ∀ v, g (f v) = Matrix.vecMul v A :=
    ⟨_, fun v => congr($(LinearMap.toMatrixRight'.symm_apply_apply (g ∘ₗ f)) v).symm⟩
  refine ⟨n, A, fun {S M' _ _ _ _ _ φ j} H => ?_⟩
  obtain ⟨j, h, rfl⟩ := H.exists_lin
  obtain ⟨c, a, hc⟩ := induced_free φ n
  have w : h.map c g ∘ₗ a.map j f = (A.map φ).vecMulLinear := a.hom_ext fun v => by
    rw [LinearMap.comp_apply, a.map_apply, h.map_apply, e, hc, hc]
    exact funext (φ.map_vecMul A v)
  rw [mrank, ← w, linearMapRealRank, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (a.surjective h (a.map_apply f) o))]
  exact realModuleDim_congr (.ofInjective _ (h.injective a (h.map_apply g) i))

variable {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (R i) (V i)] {M W : Type} [AddCommGroup M] [Module (∀ i, R i) M] [AddCommGroup W] [Module L W]
  {p : ∀ i, M → V i}

theorem tendsto_realModuleDim [IsUltra U π] (s : Space (∀ i, R i) M) (h : ∀ i, Induces (Pi.evalRingHom R i) (p i)) {j : M → W} (h' : Induces (π : (∀ i, R i) →+* L) j) :
    Tendsto (fun i => rdim (R i) (V i)) U (𝓝 (rdim L W)) := by
  obtain ⟨n, A, e⟩ := exists_matrix s
  simp only [e h', fun i => e (h i)]
  exact tendsto_mrank U (π : (∀ i, R i) →+* L) IsUltra.tendsto fun i => A.map (Pi.evalRingHom R i)

theorem exists_realModuleDim_le (s : Space (∀ i, R i) M) (h : ∀ i, Induces (Pi.evalRingHom R i) (p i)) : ∃ n : ℕ, ∀ i, rdim (R i) (V i) ≤ n :=
  (exists_matrix s).imp fun _ ⟨_, e⟩ i => (e (h i)).trans_le ((mrank_le_height _).trans (by simp))

theorem space_pi (s : ∀ i, Space (R i) (V i)) {n : ℕ} (b : ∀ i, rdim (R i) (V i) ≤ n) : Space (∀ i, R i) (∀ i, V i) := by
  have _i i := (s i).1
  have _j i := (s i).2
  choose f h using fun i => exists_injective_of_realDim_le (R := R i) (M := V i) (N := Fin n → R i) (by simpa using b i)
  choose g e using fun i => exists_leftInverse (f i) (h i)
  let F : (∀ i, V i) →ₗ[∀ i, R i] Fin n → ∀ i, R i := ⟨⟨fun v a i => f i (v i) a, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  let G : (Fin n → ∀ i, R i) →ₗ[∀ i, R i] ∀ i, V i :=
    ⟨⟨fun v i => g i (v · i), fun v w => funext fun i => (g i).map_add (v · i) (w · i)⟩, fun r v => funext fun i => (g i).map_smul (r i) (v · i)⟩
  have w v : G (F v) = v := funext fun i => congr($(e i) (v i))
  exact ⟨.of_surjective G fun v => ⟨_, w v⟩, .of_split F G (LinearMap.ext w)⟩

omit [∀ i, Norm (R i)] [∀ i, Neumann (R i)]

theorem induces_eval (i : ι) : Induces (Pi.evalRingHom R i) fun v : ∀ i, V i => v i := by
  classical
  refine .of_universal (fun _ _ => rfl) (fun _ _ => rfl) (fun T _ _ f => ?_) fun f g e => LinearMap.ext fun v => by simpa using e (Pi.single i v)
  have e (r : R i) (v : ∀ i, V i) : f (Pi.single i (r • v i)) = r • f v := by
    rw [show Pi.single i (r • v i) = (Pi.single i r : ∀ i, R i) • v by ext j; obtain rfl | n := eq_or_ne j i <;> simp [*], map_smulₛₗ]; simp
  exact ⟨⟨⟨fun v => f (Pi.single i v), by simp [Pi.single_add]⟩, fun r v => by simpa using e r (Pi.single i v)⟩, fun v => by simpa using e 1 v⟩

theorem bijective_pi (s : Space (∀ i, R i) M) (h : ∀ i, Induces (Pi.evalRingHom R i) (p i)) : Bijective fun m i => p i m := by
  obtain ⟨_, _⟩ := s
  obtain ⟨n, f, g, o, inj, -⟩ := Module.Finite.exists_comp_eq_id_of_projective (∀ i, R i) M
  choose c a hc using fun i => induced_free (Pi.evalRingHom R i) n
  refine ⟨fun m m' e => inj (funext₂ fun b i => ?_), fun v => ?_⟩
  · obtain ⟨w, z⟩ := (h i).exists_map (a i).induces g
    simpa [z, hc] using congr(w ($e i) b)
  · choose w z using fun i => (a i).induces.exists_map (h i) f
    choose x e using fun i => (a i).surjective (h i).induced (z i) o (v i)
    exact ⟨f fun b i => x i b, funext fun i => (z ..).symm.trans (by rw [hc]; exact e i)⟩

end Cut.Limit
end GaussianCohomology
