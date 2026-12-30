import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.Transposition
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ} (a b : ℕ)
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

variable (N) in
theorem isMeas : IsMeas F s S Λ (meas (N := N) F s S Λ) := LocalMeasure.spec N F s S Λ

variable {f : GL (Fin N) K → E.𝔸 Λ}

theorem mk_mu (hf : IsCont (E.𝕀 Λ) f) (e : ℕ) (α) :
    Ideal.Quotient.mk (E.𝕀 Λ ^ e) (mu F s S Λ f α) = Cx.integ (meas F s S Λ α) (Ideal.Quotient.mk (E.𝕀 Λ ^ e) ∘ f) := mk_adic ((isMeas F s N S Λ).dist α) hf e

open scoped Weak

theorem LocalMeasure.null_mu (hf : IsCont (E.𝕀 Λ) f) : Null (mu F s S Λ f) := Weak.hasBasis_zero.tendsto_right_iff.2 fun n _ => by
  have m := isMeas F s N S Λ
  refine hf.induction n.1 (P := fun f => ∀ᶠ α in cofinite, mu F s S Λ f α ∈ Weak.weakNeighbourhood _ _ n.1 n.2)
    (fun g c k => .of_forall fun α => Weak.mem_nbd_of_mem_ideal_pow (adic_mem_pow (m.dist α) c k)) (fun f g c d h k => (h.and k).mono fun α h => ?_) fun U b t => ?_
  · rw [mu, adic_add (m.dist α) c d]; exact add_mem h.1 h.2
  · simp only [mu, adic_ite (m.dist _) t]
    exact Weak.hasBasis_zero.tendsto_right_iff.1 (zero_mul b ▸ (LocalMeasure.null_of (m.null U)).mul_const b) n trivial

theorem existsUnique_wSum_smul_mu (hf : IsCont (E.𝕀 Λ) f) (D : Pole p (F.Idx N) → Λ) : ∃! y, HasAdicSumModPowers (fun α => D α • mu F s S Λ f α) y :=
  existsUnique_of_exists_of_unique ⟨_, .of_tendsto (IsLinearTopology.tendsto_smul_zero Λ D _ (LocalMeasure.null_mu F s S Λ hf))⟩ fun _ _ => HasAdicSumModPowers.unique

theorem mu_act (hf : IsCont (E.𝕀 Λ) f) (g h : GL (Fin N) K) (β) : HasAdicSumModPowers (fun α => algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 h.1) α β) • mu F s S Λ f α)
    (E.univ Λ (S.π (g * h).det)⁻¹ * mu F s S Λ (fun x => f (g * x * h)) β) := fun e j => by
  have d := (isMeas F s N S Λ).dist
  have d' := LocalMeasure.dist_pre (O := .univ) g h (d β)
  have su U := LocalMeasure.hasSum_meas F s S Λ g h U β
  generalize (E.univ Λ (S.π (g * h).det)⁻¹).1 = u at su ⊢
  generalize 𝔈.mat (F.mulMat g.1 h.1) = M at su ⊢
  refine hf.induction e (P := fun f => ∀ᶠ t in atTop, u * adic (E.𝕀 Λ) (fun U => meas F s S Λ β (LocalMeasure.pre g h U)) f -
    ∑ α ∈ t, algebraMap (Z2 p) Λ (M α β) • mu F s S Λ f α ∈ Weak.weakNeighbourhood _ _ e j) (fun f c k => .of_forall fun t => ?_) (fun f f' c c' h k => (h.and k).mono fun t h => ?_) fun U b t => ?_
  · exact Weak.mem_nbd_of_mem_ideal_pow (sub_mem (Ideal.mul_mem_left _ _ (adic_mem_pow d' c k)) (sum_mem fun α _ => Submodule.smul_of_tower_mem _ _ (adic_mem_pow (d α) c k)))
  · simp only [mu, adic_add (d _) c c', adic_add d' c c', mul_add, smul_add, Finset.sum_add_distrib, add_sub_add_comm]
    exact add_mem h.1 h.2
  · simp only [mu, adic_ite (d _) t, adic_ite d' t, ← mul_assoc, ← smul_mul_assoc]
    exact Weak.tendsto_iff.1 ((su U).mul_right b) e j

theorem mu_unit {f : GL (Fin N) K → Λ} (hf : IsCont (maximalIdeal Λ) f) (su : support f ⊆ cpt K N) {g} (u : IsUnit (f g)) :
    ∃ α, IsUnit (mu F s S Λ (algebraMap Λ _ ∘ f) α) := by
  have m := isMeas F s N S Λ
  obtain ⟨f', c, k, -⟩ := hf.approx 1
  rw [pow_one] at k
  refine (((vecs F N).isVectors S Λ).unit s ⟨f', LocalMeasure.mem_lat_triv.2 (c.mono su)⟩ g
    (notMem_maximalIdeal.1 fun h => (Submodule.sub_mem_iff_left _ h).1 (k g) u)).imp fun α h => Bdry.isUnit_of_sub_mem h ?_
  rw [← m.eq]
  refine (pow_one (E.𝕀 Λ)).le (adic_sub_integ (m.dist α) (hf.map _ (Weak.max_le Λ E)) (c.comp (algebraMap Λ (E.𝔸 Λ)) (map_zero _)) fun x => ?_)
  rw [pow_one, ← map_sub]; exact Weak.max_le Λ E (k x)

theorem mu_transpose (hf : IsCont (E.𝕀 Λ) f) {f' : GL (Fin N) K → E.𝔸 Λ} (e : ∀ g h, g.valᵀ = h.val → f' g = f h) (α) :
    mu F s S Λ f' α = mu F s S Λ f (subPole (Prod.map id Prod.swap) α) := by
  rw [show f' = _ from funext fun g => e g (LocalMeasure.tr g) rfl]
  exact adic_congr (m := fun U => meas F s S Λ α (LocalMeasure.tr ⁻¹' U)) hf fun U t => LocalMeasure.meas_tr F s S Λ t.univ α

variable {G' Λ' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} (S' : Site K E') [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ']
  [IsAdicComplete (maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] {φ : G →ₜ* G'} (hφ : E.IsHom E' φ) (j : Λ →+* Λ') [IsLocalHom j]

theorem meas_map (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (S.π z) = S'.π z) (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) {U : Set (GL (Fin N) K)}
    (hU : ∀ g ∈ U, φ (S.π g.det) = S'.π g.det) (α) : Edge.map hφ j (meas F s S Λ α U) = meas F s S' Λ' α U := LocalMeasure.map_meas F s S Λ S' hφ j hS hj hU α

end ArtinAllFields.EF.Op
