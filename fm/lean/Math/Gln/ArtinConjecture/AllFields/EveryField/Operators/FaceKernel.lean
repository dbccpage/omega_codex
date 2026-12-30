import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Theta
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} [Fact (7 ≤ p)]

theorem KernelFaces.part_prod {K : Type} [Field K] [NumberField K] {T : Set (Pl K)} (x : P → (Af K)ˣ) (h : ∀ i, ∀ v ∈ T, ev v (x i).val = 1) : part T (∏ i, x i) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ => Units.ext (ArtinSoluble.Z.K.Ad.ev_ext fun v => by simpa [Lc.ev_part] using h i v)

theorem KernelFaces.isCen (𝔰 : Stage Q K F) {A : Type} [CommRing A] {m : Set (P → (Z2 p)ˣ × (Z2 p)ˣ) → A} (d : Kron.IsDist .univ m) :
    KernelFaceDefs.IsCen p fun U => m ((fun z => (𝔰.cen (Prod.fst ∘ z), 𝔰.cen (Prod.snd ∘ z))) ⁻¹' U) := by
  have c : Continuous 𝔰.cen := continuous_finsetProd _ fun v _ => (𝔰.X.inc v).continuous.comp <|
    (Continuous.units_map (ArtinSoluble.L.Vec.ofUnramifiedQuadraticIntegers (F v)).toMonoidHom (continuous_induced_rng.2 continuous_subtype_val)).comp (continuous_apply v)
  have w (z) : part (wild p K)ᶜ (𝔰.cen z) = 1 := KernelFaces.part_prod (K := K) _ fun v w h => by
    rw [𝔰.X.inc_eq]; exact ArtinSoluble.L.Op.AdelicRules.ev_idele_ne (fun e => 𝔰.X.range_place.le ⟨v, e.symm⟩ h) _
  exact ⟨P → (Z2 p)ˣ × (Z2 p)ˣ, inferInstance, inferInstance, inferInstance, fun z => (𝔰.cen (Prod.fst ∘ z), 𝔰.cen (Prod.snd ∘ z)), m, by fun_prop, fun _ => ⟨w _, w _⟩, d, rfl⟩

theorem Stage.isFace (𝔰 : Stage Q K F) (X : Side p K) (s : Bool) : ∃ (w : (Witt p)ˣ) (u : ℕ → ℕ → ℤˣ), ∀ (a b : ℕ) [NeZero a] [NeZero b] (Λ A : Type) [CommRing Λ]
    [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A]
    (τ : 𝔰.Twist Λ A), τ.s = s → ∀ S, 𝔰.IsModulus S → IsFace X S τ.χ (τ.κ a b ((u a b : ℤ) * w.val ^ (a * b))) (τ.ker X (a + b)) (τ.ker X a) (τ.ker X b) := by
  obtain ⟨w, u, H⟩ := Stage.Twist.onCycles 𝔰 X.mu
  refine ⟨w, fun a b => (KernelFaces.faceSgn K a b)⁻¹ * u a b, fun a b _ _ Λ A _ _ _ _ _ _ _ _ _ τ _ S h => ?_⟩
  have := Fact.mk 𝔰.prime
  have L (N : ℕ) [NeZero N] := Classical.epsilon_spec (τ.exists_isLift X.mu N)
  have nil : IsNilpotent (p : A) := by
    obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
    have 𝔟 := τ.𝔟 (𝔰.X.emb.symm σ).1
    exact 𝔟.nil.imp fun e le => by simpa using le (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ (𝔟.E.natCast_mem_I 𝔟.Λ₀)) e)
  have d := (isUnitDist_kappaAll Q F a b τ.𝔟 τ.s fun v => ⟨_, X.mu.choose_spec.map_of_injective ((𝔰.X.π v).comp (algebraMap K _)).injective⟩).dist
  refine KernelFaces.isFace_of_onCycles X nil (L a).1 (L b).1 𝔰.coprime Q.rank h.lt (L _).1 (KernelFaces.isCen 𝔰 (d.smul (algebraMap (Witt p) Λ _))) ?_
  refine (congrArg (OnCycles p 𝔰.j · _ _ _) (funext fun U => ?_)).mp (H a b Λ A τ _ _ _ (L _) (L a) (L b))
  rcases Int.units_eq_one_or (KernelFaces.faceSgn K a b) with e | e <;> simp [e, Stage.Twist.κ]

end ArtinAllFields.EF.Op
