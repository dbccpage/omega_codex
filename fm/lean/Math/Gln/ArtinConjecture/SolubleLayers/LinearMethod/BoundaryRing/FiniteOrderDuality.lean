import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LocalHolomorphy
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem

open Filter Topology IsLocalRing

namespace ArtinSoluble.L.Edge.LocalScalarQuotient
open Iwasawa Chars

variable {p : ℕ} [Fact p.Prime] {G Λ C : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] [IsAlgClosed C]

theorem exists_point [CompactSpace G] [CharZero C] {N : Type} [CommGroup N] (f : N →* Chars G C) (inj : Function.Injective f)
    (fin : ∀ ν, IsOfFinOrder (f ν)) (ζ : N →* Cˣ) : ∃ g, ∀ ν, f ν g = ζ ν := by
  refine Set.nonempty_iInter.1 (CompactSpace.iInter_nonempty (t := fun ν => {g | f ν g = ζ ν})
    (fun ν => isClosed_eq (f ν).continuous continuous_const) fun s => ?_)
  let N₀ := Subgroup.closure (s : Set N)
  have : Finite N₀ := CommGroup.finite_of_fg_torsion _ fun ν => N₀.subtype_injective.isOfFinOrder_iff.1 (inj.isOfFinOrder_iff.1 (fin _))
  let e : G →* N₀ →* Cˣ := .flip (.mk' (fun ν => (f ν).toMonoidHom) fun a b => by rw [N₀.coe_mul, map_mul]; rfl)
  obtain ⟨g, hg⟩ := (CommGroup.forall_monoidHom_apply_eq_one_iff C e.range (ζ.comp N₀.subtype)).1 fun φ h => by
    obtain ⟨ν, rfl⟩ := (CommGroup.monoidHomMonoidHomEquiv N₀ C).symm.surjective φ
    obtain rfl : ν = 1 := Subtype.ext ((map_eq_one_iff f inj).1 (DFunLike.ext _ _ fun g => h _ ⟨g, rfl⟩))
    simp
  exact ⟨g, Set.mem_iInter₂.2 fun ν hν => DFunLike.congr_fun hg (⟨ν, Subgroup.subset_closure hν⟩ : N₀)⟩

set_option linter.unusedSectionVars false
variable [IsFiniteZpModule p G] [IsMulTorsionFree G] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] {E : Edge p G}
  {x y : E.𝔸 Λ} {ι : Λ →+* C} {f g : Chars G C → C}

theorem mem (hx : x.IsOver) (ν : Chars G C) : (fun χ => E.val ι x (ν * χ)) ∈ E.valAlg C ι :=
  Algebra.subset_adjoin ⟨x, ν, hx, rfl⟩

theorem mem₁ (hx : x.IsOver) : E.val ι x ∈ E.valAlg C ι := by simpa using mem (ι := ι) hx 1

variable (hι : IsPoint ι)
include hι

theorem holNear (hf : f ∈ E.valAlg C ι) : E.HolNear f := by
  induction hf using Algebra.adjoin_induction with
  | mem f h => obtain ⟨x, ν, hx, rfl⟩ := h; exact (E.overFun_val hι hx).1.translate ν
  | algebraMap c => exact .const c
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b

theorem zero_or_zero (hf : f ∈ E.valAlg C ι) (hg : g ∈ E.valAlg C ι) (h : ∀ᶠ χ in E.near C, f χ * g χ = 0) :
    (∀ᶠ χ in E.near C, f χ = 0) ∨ ∀ᶠ χ in E.near C, g χ = 0 := by
  have z : Roots p C := Classical.arbitrary _
  refine Or.imp (E.eventually_eq_zero hι z hf 1) (E.eventually_eq_zero hι z hg 1) ?_
  by_contra! k
  obtain ⟨⟨a, -, ha⟩, b, -, hb⟩ := k
  obtain ⟨r, r0, r1, hr⟩ := exists_ball (1 * a)
  obtain ⟨s, -, s1, hs⟩ := exists_ball (1 * b)
  have U : Affinoid (ball C (.univ : Set G) (max r s)) := affinoid_ball (max_lt r1 s1)
  refine Nat.frequently_even ?_
  filter_upwards [ha, hb, E.far_of_near z h _ (max_lt r1 s1), (E.tendsto_θ z).eventually ((holNear hι hf).approx U),
    (E.tendsto_θ z).eventually ((holNear hι hg).approx U)] with n ha hb h af ag ev
  exact hb (ag.eq_zero_of_mul af (lt_max_of_lt_left r0) (ball_mono (le_max_left _ _) hr) ha
    (fun χ hχ => (mul_eq_zero.1 (h ev χ fun d _ => hχ d trivial)).resolve_left) _ (ball_mono (le_max_right _ _) hs))

theorem of_pow (hf : f ∈ E.valAlg C ι) (hg : g ∈ E.valAlg C ι) {m : ℕ} (m0 : 0 < m)
    (h : ∀ᶠ χ in E.near C, f χ ^ m - g χ ^ m = 0) : ∃ c, ∀ᶠ χ in E.near C, f χ - c * g χ = 0 := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have := NeZero.of_pos m0
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C m
  simp only [hζ.pow_sub_pow_eq_prod_sub_mul _ _ m0] at h
  generalize Polynomial.nthRootsFinset m (1 : C) = s at h
  have k (c : C) : f - c • g ∈ E.valAlg C ι := sub_mem hf (Subalgebra.smul_mem _ hg c)
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, h.mono (by simp)⟩
  | cons c s _ ih =>
    rcases zero_or_zero hι (k c) (prod_mem (t := s) fun c _ => k c) (by simpa using h) with h | h
    exacts [⟨c, h⟩, ih (by simpa using h)]

theorem exists_element_twist_eq_value_mul (hx : x.IsOver) (hy : y.IsOver) {N : Type} [CommGroup N] (f : N →* Chars G C) (inj : Function.Injective f)
    (h : ∀ ν, ∃ m, 0 < m ∧ f ν ^ m = 1 ∧ ∀ᶠ χ in E.near C,
      (E.val ι y (f ν * χ) * E.val ι x χ) ^ m - (E.val ι x (f ν * χ) * E.val ι y χ) ^ m = 0) :
    ∃ g, ∀ ν, ∀ᶠ χ in E.near C, E.val ι y (f ν * χ) * E.val ι x χ = f ν g * (E.val ι x (f ν * χ) * E.val ι y χ) := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have tr {P : Chars G C → Prop} (h : ∀ᶠ χ in E.near C, P χ) (ν) : ∀ᶠ χ in E.near C, P (ν * χ) := (E.tendsto_mul ν).eventually h
  by_cases x0 : ∀ᶠ χ in E.near C, E.val ι x χ = 0
  · exact ⟨1, fun ν => (x0.and (tr x0 (f ν))).mono fun χ h => by simp [h]⟩
  by_cases y0 : ∀ᶠ χ in E.near C, E.val ι y χ = 0
  · exact ⟨1, fun ν => (y0.and (tr y0 (f ν))).mono fun χ h => by simp [h]⟩
  replace x0 (ν) : ¬ ∀ᶠ χ in E.near C, E.val ι x (ν * χ) = 0 := fun h => x0 (by simpa using tr h ν⁻¹)
  have cancel (ν μ) {a b : C} (h : ∀ᶠ χ in E.near C, (a - b) * (E.val ι x (ν * χ) * E.val ι x (μ * χ) * E.val ι y χ) = 0) :
      a = b := by_contra fun n => (zero_or_zero hι (mem hx ν) (mem hx μ) ((zero_or_zero hι (mul_mem (mem hx ν) (mem hx μ)) (mem₁ hy)
    (h.mono fun _ e => (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 n))).resolve_right y0)).elim (x0 _) (x0 _)
  choose m m0 m1 h using h
  choose c hc using fun ν => of_pow hι (mul_mem (mem hy (f ν)) (mem₁ hx)) (mul_mem (mem hx (f ν)) (mem₁ hy)) (m0 ν) (h ν)
  simp only [sub_eq_zero, Pi.mul_apply] at hc
  generalize E.val (C := C) ι x = X at hc cancel
  generalize E.val (C := C) ι y = Y at hc cancel
  have c1 : c 1 = 1 := cancel 1 1 <| (hc 1).mono fun χ e => by
    simp only [map_one, one_mul] at e ⊢; linear_combination -X χ * e
  have c2 (a b) : c (a * b) = c a * c b := cancel (f a * f b) (f b) <| by
    filter_upwards [hc (a * b), tr (hc a) (f b), hc b] with χ e1 e2 e3
    simp only [map_mul, mul_assoc] at e1 ⊢
    linear_combination -X (f b * χ) * e1 + X χ * e2 + c a * X (f a * (f b * χ)) * e3
  obtain ⟨g, hg⟩ := exists_point f inj (fun ν => isOfFinOrder_iff_pow_eq_one.2 ⟨_, m0 ν, m1 ν⟩) (.toHomUnits ⟨⟨c, c1⟩, c2⟩)
  exact ⟨g, fun ν => by rw [hg]; exact hc ν⟩

end ArtinSoluble.L.Edge.LocalScalarQuotient
