import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Family
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.TripodMap

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology Markings
open scoped unitInterval

inductive IsArithmetic : ∀ N, Aut (ProSurface 0 N) → Prop
  | intro {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
    [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] [IsAlgClosed k] [CharZero k] [Countable k]
    {r j μ τ α} {S : Fin r → k} {e : Ω ≃+* Ω} (T : IsTopological j S μ) (hα : Acts μ τ e α)
    (hS : ∀ i, τ (S i) ∈ Set.range S) : IsArithmetic (r + 1) α

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] [IsAlgClosed k] [CharZero k] [RiemannLine] {r : ℕ}

theorem IsArithmetic.exists_step {N α} (h : IsArithmetic N α) : ∃ β, IsArithmetic (N + 1) β ∧ IsStep α β := by
  obtain @⟨k, Ω, _, _, _, _, _, _, _, _, _, r, j, μ, τ, α, S, e, T, hα, hS⟩ := h
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc k)
  have : CharZero Ω := (Family.constants k Ω).charZero_iff (RingHom.injective _) |>.1 ‹_›
  have : FaithfulSMul k[X] Ω := (faithfulSMul_iff_algebraMap_injective ..).2 Markings.algebraMap_injective
  have : Countable k[X] := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans (by simp))
  have : Countable Ω := Set.countable_univ_iff.1 <|
    (Algebraic.countable k[X] Ω).mono fun x _ => Family.isAlgebraic.1 x
  obtain ⟨j, rfl⟩ := Family.exists_extension Ω j
  obtain ⟨J, ν, H⟩ := Family.exists_compatible (AlgebraicClosure (RatFunc Ω)) T
  obtain ⟨hS, E, β, hβ, step⟩ := H.exists_step hα hS
  exact ⟨β, .intro H.fibre hβ hS, step⟩

theorem actsOnTripod {μ τ α φ} {e : Functions ≃+* Functions} (T : IsTopological (.id ℂ) ![0, 1] μ)
    (hα : Acts μ τ e α) (hc : KeepsCusps α) (h : Extends α φ) : ActsOnTripod τ φ := by
  obtain ⟨ν, standard, hν, B⟩ := exists_isStandardMarking
  obtain ⟨f, hf, d, H⟩ := IsTopological.compare ⟨le_rfl, T.injective, hν, B⟩ T
  have hrot (i) : IsConj (c (i + 1)) (rotate (c i)) := by rw [rotate_c]
  obtain ⟨A, rfl, hA, cusps⟩ : ∃ A : Aut Tripod, μ = A.hom.comp ν ∧ Extends A 1 ∧ ∀ i, MapsCusp A i (i + 1) :=
    ⟨inn d * hatAut f * hatAut rotate, H,
      ((extends_hatAut f 1 hf).mul (extends_hatAut rotate (.addRight 1) hrot)).congr (by simp) (by simp),
      fun i => ((mapsCusp_innerAut ..).mul (mapsCusp_hatAut (hf _))).mul (mapsCusp_hatAut (hrot i))⟩
  have : Acts ν τ e (A⁻¹ * α * A) := ⟨hα.semilinear, fun γ γ' H => by simpa using congr(A⁻¹ $(hα.conj γ γ' H))⟩
  obtain ⟨e, he⟩ := this.congr (α₁ := φ) (.of_comp_left (f := A) T.marking.surjective (EquivLike.injective A))
    (by simpa using (((hA.inv.mul h).mul hA).outer_eq fun i => ((cusps i).inv.mul (hc _)).mul (cusps i)).symm)
  exact ⟨ν, e, standard, he.semilinear, he.conj⟩

variable (Ω) in
theorem exists_marking_extends [Countable k] (j : k →+* ℂ) {S : Fin (r + 2) → k} (hS : Injective S)
    (h₀ : S 0 = 0) (h₁ : S 1 = 1) : ∃ μ, IsMarking (Ω := Ω) (withInfinity S) μ ∧
      ∀ (τ : k ≃+* k) (e : Ω ≃+* Ω), Semilinear (τ : k →+* k) (e : Ω →+* Ω) → (∀ i, τ (S i) ∈ Set.range S) →
        ∃ α φ, Extends α φ ∧ (∀ γ γ' : Ω ≃ₐ[RatFunc k] Ω, (∀ x, e (γ x) = γ' (e x)) → α (μ γ) = μ γ') ∧
          ∀ τ' : ℂ ≃+* ℂ, (∀ x, τ' (j x) = j (τ x)) → ActsOnTripod τ' φ := by
  have hr := Nat.le_add_left 2 r
  obtain ⟨μ, p, hμ, B⟩ := exists_isBetti Ω j hr hS
  have T : IsTopological j S μ := ⟨hr, hS, hμ, p, B⟩
  refine ⟨μ, hμ, fun τ e he hτ => ?_⟩
  obtain ⟨α, hα, -⟩ := T.exists_acts he hτ
  obtain ⟨β, tower, rfl, -⟩ := exists_tower IsArithmetic (.intro T hα hτ) fun _ _ _ h => h.exists_step
  obtain ⟨φ, hφ⟩ := tower.exists_extends (by omega)
  refine ⟨_, φ, hφ, hα.conj, fun τ' hτ' => ?_⟩
  have T₃ := T.fill le_rfl hr
  rw [show S ∘ Fin.castLE hr = ![0, 1] from funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)] at T₃
  have fixed : ∀ i, τ (![0, 1] i) = ![0, 1] i := by simp
  obtain ⟨α₃, hα₃, -, infinity, finite⟩ := T₃.exists_acts he fun i => ⟨i, (fixed i).symm⟩
  obtain ⟨J, hJ⟩ := exists_semilinear Ω Functions j
  obtain ⟨E, hE, hEJ⟩ := exists_semilinear_extension he hJ hτ'
  have T' := IsTopological.comp_restrict (j' := .id ℂ) (ι := j) T₃ hJ
  rw [show j ∘ ![0, 1] = ![0, 1] from funext (by simp)] at T'
  exact actsOnTripod T' (hα₃.comp_restrict hJ hE hEJ) (Fin.cases infinity fun i => finite i (fixed i))
    (hφ.fill (by omega) _ ((hα.comp_iff hμ.surjective _ _).1 hα₃))

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
