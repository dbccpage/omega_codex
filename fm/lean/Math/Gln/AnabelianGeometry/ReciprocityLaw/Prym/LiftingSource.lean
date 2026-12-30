import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.EquivariantMapsBound

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
open Module Function ProPGrothendieck.AbsoluteGenusZero.N
open Polynomial (aeval cyclotomic)

variable {p : ℕ} [Fact p.Prime] {G E M : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E]
  [AddCommGroup M] [Module ℚ_[p] M]

structure IsSource (C : Cy p G E) (g : G → End ℚ_[p] M) (L : Submodule (RationalSubfieldOfPadics p) (M →ₗ[ℚ_[p]] E))
    (S : Set G) (d : G) (N n : ℕ) : Prop where
  bijective : ∀ σ ∈ C.H, Bijective (g σ)
  one : g 1 = 1
  mul : ∀ σ ∈ C.I, ∀ σ' ∈ C.I, g (σ * σ') = g σ * g σ'
  subset : S ⊆ C.I
  mem : d ∈ S
  deck : C.t d = 1
  irreducible : Irreducible (cyclotomic N ℚ_[p])
  root : aeval (g d) (cyclotomic N ℚ_[p]) = 0
  commute : ∀ σ ∈ C.I, Commute (g σ) (g d)
  finrank_le : finrank ℚ_[p] M ≤ n * N.totient
  equivariant : ↑L ⊆ C.EquivariantMaps₂ g
  stable : C.IsStableMapSet g S L
  tails : ∃ j ∈ L, j ≠ 0 ∧ ToldApart S d N n fun δ => δ ∈ C.I → j ∘ₗ g δ = C.t δ ∘ₗ j

structure IsSimpleSpace (C : Cy p G E) (g : G → End ℚ_[p] M) (S : Set G) (d : G)
    (D : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] E)) : Prop where
  stable : C.IsStableMapSet g S D
  simple : ∀ D' ≤ D, C.IsStableMapSet g S D' → D' = ⊥ ∨ D' = D
  commutant : ∀ f : End ℚ_[p] (M →ₗ[ℚ_[p]] E),
    (∀ j ∈ D, f j ∈ D ∧ (∀ i, f (C.q i ∘ₗ j) = C.q i ∘ₗ f j) ∧
      ∀ σ ∈ S, f (C.t σ⁻¹ ∘ₗ j ∘ₗ g σ) = C.t σ⁻¹ ∘ₗ f j ∘ₗ g σ) →
    ∃ P : Polynomial ℚ_[p], ∀ j ∈ D, f j = j ∘ₗ aeval (g d) P

variable {C : Cy p G E} {L : Submodule (RationalSubfieldOfPadics p) (M →ₗ[ℚ_[p]] E)} {S : Set G} {d : G} {N n : ℕ}

theorem period_inv_eq_one (hd : d ∈ C.I) (h : C.t d = 1) : C.t d⁻¹ = 1 := by
  simpa [C.mul.1, h] using (C.mul.2 _ hd _ (inv_mem hd)).symm

theorem stable_span {g : G → End ℚ_[p] M} {s : Set (M →ₗ[ℚ_[p]] E)} (h : C.IsStableMapSet g S s) :
    C.IsStableMapSet g S (Submodule.span ℚ_[p] s) := by
  have key (f : End ℚ_[p] (M →ₗ[ℚ_[p]] E)) (hf : ∀ j ∈ s, f j ∈ s) :
      Submodule.span ℚ_[p] s ≤ (Submodule.span ℚ_[p] s).comap f :=
    Submodule.span_le.2 fun j hj => Submodule.subset_span (hf j hj)
  exact fun j hj => ⟨fun i => key (.llcomp ℚ_[p] M E E (C.q i)) (fun j hj => (h j hj).1 i) hj,
    fun σ hσ => key (twistedActionOnMaps C g σ) (fun j hj => (h j hj).2 σ hσ) hj⟩

namespace IsSource
variable {g : G → End ℚ_[p] M} (h : IsSource C g L S d N n)
include h

theorem twist_conjugate {δ γ σ : G} (hδ : δ ∈ C.I) (hγ : γ ∈ C.I) (hσ : σ ∈ C.I) {j : M →ₗ[ℚ_[p]] E}
    (hj : δ * (γ * σ * γ⁻¹) ∈ C.I → j ∘ₗ g (δ * (γ * σ * γ⁻¹)) = C.t (δ * (γ * σ * γ⁻¹)) ∘ₗ j) :
    twistedActionOnMaps C g σ (twistedActionOnMaps C g γ (twistedActionOnMaps C g δ j)) = twistedActionOnMaps C g γ j := by
  have mem := mul_mem hδ (mul_mem (mul_mem hγ hσ) (inv_mem hγ))
  have fixed : twistedActionOnMaps C g (δ * (γ * σ * γ⁻¹)) j = j := by
    rw [twistedActionOnMaps_apply, hj mem, ← LinearMap.comp_assoc, ← End.mul_eq_comp,
      ← C.mul.2 _ (inv_mem mem) _ mem, inv_mul_cancel, C.mul.1]
    rfl
  conv_rhs => rw [← fixed]
  rw [← twistedActionOnMaps_mul C g h.mul mem hγ, ← twistedActionOnMaps_mul C g h.mul hγ hσ, ← twistedActionOnMaps_mul C g h.mul hδ (mul_mem hγ hσ)]
  congr 2
  group

theorem isSimpleSpace (D : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] E)) [FiniteDimensional ℚ_[p] D]
    (hL : ∀ j ∈ L, j ∈ D) (hD : C.IsStableMapSet g S D) (le : finrank ℚ_[p] D ≤ 2 * (n * N.totient)) :
    finrank ℚ_[p] D = 2 * (n * N.totient) ∧ IsSimpleSpace C g S d D := by
  obtain ⟨j, hj, hj₀, γ, apart⟩ := h.tails
  have hd := h.subset h.mem
  let T (σ : S) : End ℚ_[p] D := (twistedActionOnMaps C g σ).restrict fun x hx => (hD x hx).2 σ σ.2
  let Q (i : Fin 2) : End ℚ_[p] D :=
    (LinearMap.llcomp ℚ_[p] M E E (C.q i)).restrict fun x hx => (hD x hx).1 i
  have hT (σ x) : (T σ x).1 = twistedActionOnMaps C g σ x := rfl
  have deck (x) : (T ⟨d, h.mem⟩ x).1 = x.1 ∘ₗ g d := by
    rw [hT, twistedActionOnMaps_apply, period_inv_eq_one hd h.deck]
    rfl
  have root : aeval (T ⟨d, h.mem⟩) (cyclotomic N ℚ_[p]) = 0 := by
    ext x : 2
    rw [s1_aeval D _ _ deck, h.root]
    simp
  have commute (σ) : Commute (T σ) (T ⟨d, h.mem⟩) := by
    ext x : 2
    rw [End.mul_apply, End.mul_apply, hT, deck, deck]
    exact congrArg (C.t σ.1⁻¹ ∘ₗ x.1 ∘ₗ ·) (h.commute σ (h.subset σ.2)).eq.symm
  have pow (a : ℕ) (x) : ((T ⟨d, h.mem⟩ ^ a) x).1 = twistedActionOnMaps C g (d ^ a) x := by
    induction a with
    | zero => rw [pow_zero, pow_zero, twistedActionOnMaps_one C g h.one, End.one_apply]
    | succ a ih =>
      rw [pow_succ', End.mul_apply, hT, ih, pow_succ, twistedActionOnMaps_mul C g h.mul (pow_mem hd _) hd]
  have inverse (σ x) : twistedActionOnMaps C g σ.1⁻¹ (T σ x) = x := by
    have hσ := h.subset σ.2
    rw [hT, ← twistedActionOnMaps_mul C g h.mul hσ (inv_mem hσ), mul_inv_cancel, twistedActionOnMaps_one C g h.one]
  have injective (i) : Injective (Q i) := fun x y e =>
    Subtype.ext ((LinearMap.cancel_left ((End.isUnit_iff _).1 (C.anticommutingUnits.1 i).1).1).1
      (congrArg Subtype.val e))
  have anticommute : Q 0 * Q 1 = -(Q 1 * Q 0) := by
    ext x y
    exact LinearMap.congr_fun C.anticommutingUnits.2 (x.1 y)
  have commuteQ (i σ) : Commute (Q i) (T σ) := by
    ext x y
    exact LinearMap.congr_fun ((C.anticommutingUnits.1 i).2 _ (inv_mem (h.subset σ.2))).eq.symm (x.1 (g σ y))
  obtain ⟨rank, simple, commutant⟩ := s1_mid N n
    (Nat.pos_of_ne_zero (ne_zero_of_irreducible_cyclotomic h.irreducible)) h.irreducible T
    ⟨d, h.mem⟩ Q root commute injective anticommute
    (fun σ x y e => Subtype.ext (by rw [← inverse σ x, e, inverse])) commuteQ le ⟨j, hL j hj⟩
    (fun e => hj₀ (congrArg Subtype.val e)) γ fun i k hik => by
      obtain ⟨σ, hσ, a, ha, acts⟩ := apart i k hik
      refine ⟨⟨σ, hσ⟩, a, ha, fun s => Subtype.ext ?_⟩
      rw [← End.mul_apply _ (T (γ s)), ← ((commute (γ s)).pow_right (a s)).eq, End.mul_apply, hT, hT,
        pow, hT]
      exact h.twist_conjugate (pow_mem hd _) (h.subset (γ s).2) (h.subset hσ) (acts s)
  refine ⟨rank, hD, fun D' le' hD' => ?_, fun f hf => ?_⟩
  · refine (simple (D'.comap D.subtype) fun x hx =>
      ⟨(hD' x hx).1, fun σ => (hD' x hx).2 σ σ.2⟩).imp (fun e => ?_) fun e => ?_
    · exact (Submodule.disjoint_iff_comap_eq_bot.2 e).eq_bot_of_ge le'
    · exact le'.antisymm (Submodule.comap_subtype_eq_top.1 e)
  · obtain ⟨P, hP⟩ := commutant (f.restrict fun x hx => (hf x hx).1)
      (fun i => LinearMap.ext fun x => Subtype.ext ((hf x x.2).2.1 i).symm)
      fun σ => LinearMap.ext fun x => Subtype.ext ((hf x x.2).2.2 σ σ.2).symm
    refine ⟨P, fun x hx => ?_⟩
    rw [← s1_aeval D _ _ deck P ⟨x, hx⟩, ← hP]
    rfl

theorem spans [FiniteDimensional ℚ_[p] M] : finrank ℚ_[p] M = n * N.totient ∧
    Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E)) = equivariantMapSubmodule C g ∧ IsSimpleSpace C g S d (equivariantMapSubmodule C g) ∧
      ∃ j : Fin (2 * finrank ℚ_[p] M) → M →ₗ[ℚ_[p]] E, (∀ i, j i ∈ L) ∧ LinearIndependent ℚ_[p] j := by
  obtain ⟨finite, bound⟩ := s1_bound C g h.bijective
  have le : Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E)) ≤ equivariantMapSubmodule C g :=
    Submodule.span_le.2 h.equivariant
  have := Submodule.finiteDimensional_of_le le
  have mono := Submodule.finrank_mono le
  have small := h.finrank_le
  obtain ⟨rank, simple⟩ :=
    h.isSimpleSpace _ (fun _ hj => Submodule.subset_span hj) (stable_span h.stable) (by omega)
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  have hM : finrank ℚ_[p] M = n * N.totient := by omega
  obtain ⟨j, hj, -, independent⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E))
  refine ⟨hM, eq, eq ▸ simple, ?_⟩
  rw [hM, ← rank]
  exact ⟨j, hj, independent⟩

end IsSource

theorem IsSimpleSpace.isSimple [FiniteDimensional ℚ_[p] M] {g : G →* End ℚ_[p] M}
    (h : IsSimpleSpace C g S d (equivariantMapSubmodule C g)) (full : C.AttainsHomBound g) : IsSimple g d := by
  refine ⟨fun W hW => ?_, fun f hf => ?_⟩
  · let res := LinearMap.lcomp ℚ_[p] E W.subtype
    have mem (j) : j ∈ res.ker ↔ ∀ w ∈ W, j w = 0 := by simp [res, LinearMap.ext_iff]
    have stable : C.IsStableMapSet g S ↑(equivariantMapSubmodule C g ⊓ res.ker) := fun j hj =>
      ⟨fun i => ⟨(h.stable j hj.1).1 i, (mem _).2 fun w hw => by simp [(mem j).1 hj.2 w hw]⟩,
        fun σ hσ => ⟨(h.stable j hj.1).2 σ hσ,
          (mem _).2 fun w hw => by simp [(mem j).1 hj.2 _ (hW σ w hw)]⟩⟩
    refine (h.simple _ inf_le_left stable).symm.imp (fun e => ?_) fun e => ?_
    · exact eq_bot_iff.2 fun w hw => s1_sep C g full w fun j hj => (mem j).1 (e.ge hj).2 w hw
    obtain ⟨bijective, j, hj, independent⟩ := full
    have injective (σ) (hσ : σ ∈ C.H) : Injective ((g σ).restrict (hW σ)) := fun v w e =>
      Subtype.ext ((bijective σ hσ).1 (congrArg Subtype.val e))
    have bound := C.rb W (fun σ => (g σ).restrict (hW σ)) _ (res ∘ j)
      (fun σ hσ => ⟨⟨injective σ hσ, LinearMap.injective_iff_surjective.1 (injective σ hσ)⟩,
        fun i => LinearMap.ext fun w => LinearMap.congr_fun (hj i σ hσ) w.1⟩)
      (independent.map ((disjoint_iff.2 e).mono_left
        (Submodule.span_le.2 (Set.range_subset_iff.2 hj))))
    exact Submodule.eq_top_of_finrank_eq (W.finrank_le.antisymm (by omega))
  · obtain ⟨P, hP⟩ := h.commutant (LinearMap.lcomp ℚ_[p] E f) fun j hj =>
      ⟨fun σ hσ => (congrArg (j ∘ₗ ·) (hf σ).eq).trans (congrArg (· ∘ₗ f) (hj σ hσ)), fun _ => rfl,
        fun σ _ => congrArg (C.t σ⁻¹ ∘ₗ j ∘ₗ ·) (hf σ).eq.symm⟩
    have : f = aeval (g d) P := LinearMap.ext fun v => sub_eq_zero.1 <|
      s1_sep C g full _ fun j hj => by
        rw [map_sub, sub_eq_zero]
        exact LinearMap.congr_fun (hP j hj) v
    exact this ▸ Polynomial.aeval_mem_adjoin_singleton _ _

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
