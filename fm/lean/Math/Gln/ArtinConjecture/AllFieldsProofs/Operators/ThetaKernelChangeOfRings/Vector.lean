import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.BoundaryTwistMeasure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Function IsLocalRing
namespace ThetaMeasures
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.C.Rec (Pole)

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {N : ℕ} [NeZero N] [Fact (7 ≤ p)]
  {Λ A Λ' A' : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A]
  [CommRing Λ'] [IsLocalRing Λ'] [Algebra (Witt p) Λ'] [CommRing A'] [Algebra Λ' A'] {L : ArtinSoluble.L.PField p}

omit [Fact (7 ≤ p)] in
theorem map_mem_maximalIdeal (φ₀ : Λ →ₐ[Witt p] Λ') [IsLocalHom φ₀] {x : Λ} (h : x ∈ maximalIdeal Λ) : φ₀ x ∈ maximalIdeal Λ' :=
  (mem_maximalIdeal _).2 fun u => (mem_maximalIdeal _).1 h (isUnit_of_map_unit φ₀ x u)

def bdPush (φ₀ : Λ →ₐ[Witt p] Λ') [IsLocalHom φ₀] (φ : A →+* A') (comm : ∀ x, φ (algebraMap Λ A x) = algebraMap Λ' A' (φ₀ x))
    (𝔟 : Bd Λ A L) : Bd Λ' A' L where
  G := 𝔟.G
  Λ₀ := 𝔟.Λ₀
  E := 𝔟.E
  S := 𝔟.S
  φ := φ.comp 𝔟.φ
  φ₀ := φ₀.toRingHom.comp 𝔟.φ₀
  φ_eq x := by simp only [RingHom.comp_apply, 𝔟.φ_eq, comm]; rfl
  φ₀_witt w := by simp only [RingHom.comp_apply, 𝔟.φ₀_witt]; exact φ₀.commutes w
  small := map_mem_maximalIdeal φ₀ 𝔟.small
  nil := let ⟨e, he⟩ := 𝔟.nil; ⟨e, he.trans fun x hx => by simp only [RingHom.mem_ker, RingHom.comp_apply] at hx ⊢; rw [hx, map_zero]⟩

variable (φ₀ : Λ →ₐ[Witt p] Λ') [IsLocalHom φ₀] (φ : A →+* A') (comm : ∀ x, φ (algebraMap Λ A x) = algebraMap Λ' A' (φ₀ x))
  (𝔟 : Bd Λ A L)

omit [Fact (7 ≤ p)] in
theorem char_bdPush (u : Lˣ) : (bdPush φ₀ φ comm 𝔟).char u = Units.map φ.toMonoidHom (𝔟.char u) := Units.ext rfl

variable [FiniteDimensional ℚ_[p] L] (E : Model 𝔈 L) (s : Bool)

theorem mu_bdPush {χ : Lˣ →* Aˣ} (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u) {U : Set (GL (Fin N) L)} (t : Kron.IsTest .univ U)
    (α : Pole p (E.Idx N)) : (bdPush φ₀ φ comm 𝔟).mu E s ((Units.map φ.toMonoidHom).comp χ) (U.indicator fun _ => (1 : A')) α =
      φ (𝔟.mu E s χ (U.indicator fun _ => (1 : A)) α) := by
  have sch : IsSch .univ fun g : GL (Fin N) L => (𝔟.char g.det / χ g.det).val • U.indicator (fun _ => (1 : A)) g :=
    (IsSch.ite t 1).smul ((IsLocallyConstant.iff_eventually_eq _).2 fun g => (TestVectors₂.PartialKernel.near_det g).mono fun x h => by
      rw [← mul_inv_cancel_left g x, map_mul _ g, map_mul χ, map_mul 𝔟.char, hχ _ h, mul_div_mul_right_eq_div])
  have d : Kron.IsDist .univ (𝔟.φ ∘ meas E s 𝔟.S 𝔟.Λ₀ α) := ((isMeas E s N 𝔟.S 𝔟.Λ₀).dist α).map 𝔟.φ.toAddMonoidHom
  refine Eq.trans ?_ (integ_mapₛₗ d sch φ.toSemilinearMap)
  refine congrArg₂ integ rfl (funext fun g => ?_)
  show _ = φ _
  by_cases m : g ∈ U
  · simp only [Set.indicator_of_mem m, smul_eq_mul, mul_one, MonoidHom.comp_apply, char_bdPush, ← map_div]; rfl
  · simp [Set.indicator_of_notMem m]

variable [IsNoetherianRing Λ'] [IsAdicComplete (maximalIdeal Λ') Λ'] [ArtinSoluble.PComplete p Λ']
include comm

theorem mu_map (𝔠 : Bd Λ' A' L) {χ : Lˣ →* Aˣ} {χ' : Lˣ →* A'ˣ} (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u)
    (hχ' : ∀ u : Lˣ, ‖u.val‖ = 1 → χ' u = 𝔠.char u) (e : ∀ x, φ (χ x : A) = (χ' x : A')) {U : Set (GL (Fin N) L)}
    (t : Kron.IsTest .univ U) (α : Pole p (E.Idx N)) :
    φ (𝔟.mu E s χ (U.indicator fun _ => (1 : A)) α) = 𝔠.mu E s χ' (U.indicator fun _ => (1 : A')) α := by
  rw [← mu_bdPush φ₀ φ comm 𝔟 E s hχ t α]
  refine TestVectors₂.PartialKernel.map_setMeasure (𝔟 := bdPush φ₀ φ comm 𝔟) E s (χ := (Units.map φ.toMonoidHom).comp χ) (fun u h => ?_) hχ' (AlgHom.id Λ' A')
    (fun x => e x) t α
  rw [MonoidHom.comp_apply, hχ u h, char_bdPush]

end ThetaMeasures
