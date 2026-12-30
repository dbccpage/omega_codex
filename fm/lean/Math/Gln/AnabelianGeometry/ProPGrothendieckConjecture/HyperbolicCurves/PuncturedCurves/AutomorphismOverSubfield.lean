import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {P : Set ℕ} {L : IntermediateField K Ω} {C : Set (ValuationSubring L)}
theorem not_hasInfiniteOuterImage_of_trivial_lifts (S : Finset Ω) (a : ∀ x ∈ S, IsAlgebraic K x)
    (h : ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ S, s x = x) → ∃ τ : Ω ≃ₐ[L] Ω, (∀ x, IsAlgebraic K x → τ x = s x) ∧ ActsTriviallyOnProGroup P L C τ.toRingEquiv) : ¬ HasInfiniteOuterImage₂ P L C := fun i => by
  have : FiniteDimensional L (adjoin L (S : Set Ω)) := finiteDimensional_adjoin fun x e => ((a x e).tower_top L).isIntegral
  obtain ⟨s, e, H⟩ := i ⟨_, (adjoin L (S : Set Ω)).fixingSubgroup_isOpen⟩
  obtain ⟨τ, b, c⟩ := h s fun x o => e ⟨x, subset_adjoin _ _ o⟩
  obtain ⟨u, o, n⟩ := H (τ * s⁻¹) fun x => by
    have := b (s⁻¹ x) (x.2.algHom ((s⁻¹).restrictScalars K).toAlgHom)
    simpa [AlgEquiv.smul_def] using this
  obtain ⟨v, w, q, r, -⟩ := c ⟨u, o⟩
  refine n ⟨_, r, ?_⟩
  have : v.1 * τ = τ * u := AlgEquiv.ext fun x => (q x).1
  simp [← this]
def algEquivRestrictToSubfield {F : IntermediateField K Ω} (h : L ≤ F) (s : Ω ≃ₐ[F] Ω) : Ω ≃ₐ[L] Ω := { s.toRingEquiv with commutes' := fun x => s.commutes ⟨x, h x.2⟩ }
end
def infiniteImageForAtLeastCusps (n : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] C (t : Ω) D,
  p ≠ 2 → P = {p} ∨ P = Set.univ → IsGaloisOverSubPadic p K → L.FG → Algebra.trdeg K L = 1 → C.Finite → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) → IsThreePointSet (K := K) t D → HasInfiniteOuterImage₂ P _ D → Cn' L C n → HasInfiniteOuterImage₂ P L C
theorem automorphism_over_subfield_case_two (u0 : U0) (pu : TrivialActionOnGenericPuncture) (pv : ExistsCentralizerField) (dj : GenericPunctureDegeneration) : infiniteImageForAtLeastCusps 2 := by
  intro p _ P K Ω _ _ _ _ _ L _ C t E p2 hP g fg td fi na tp iu cn
  have m : p ∈ P := by rcases hP with rfl | rfl <;> trivial
  by_contra n
  obtain ⟨F, le, -, ⟨S', a', og⟩, sa⟩ := pv p P K Ω L C p2 m g fg td fi na n
  obtain ⟨Ω', _, _, _, J, h⟩ := u0 p P K Ω L C p2 m g fg td fi na
  obtain ⟨M, D, u⟩ := h F le
  obtain ⟨S, a, d⟩ := dj p P K Ω L C p2 m g fg td fi na hP Ω' F J M D u cn t E tp
  classical
  refine not_hasInfiniteOuterImage_of_trivial_lifts (S ∪ S') (fun x e => (Finset.mem_union.1 e).elim (a x) (a' x)) (fun s e => ?_) iu
  obtain ⟨r, b⟩ := og (s.restrictScalars K) fun x o => e x (Finset.mem_union_right _ o)
  obtain ⟨τ, c, f⟩ := d (algEquivRestrictToSubfield le r) (fun x o => (b x (a x o)).trans (e x (Finset.mem_union_left _ o))) (sa r) (pu p P K Ω L C p2 m g fg td fi na hP Ω' F J M D u _ (sa r))
  exact ⟨τ, fun x o => (c x o).trans (b x o), f⟩
theorem infiniteImageForAtLeastCusps_of_succ (u0 : U0) (u4 : U4) (pu : TrivialActionOnGenericPuncture) (pv : ExistsCentralizerField) (tbp : TB') (k : ℕ) (ih : infiniteImageForAtLeastCusps (k + 1)) : infiniteImageForAtLeastCusps k := by
  intro p _ P K Ω _ _ _ _ _ L _ C t E p2 hP g fg td fi na tp iu cn
  have m : p ∈ P := by rcases hP with rfl | rfl <;> trivial
  by_contra n
  obtain ⟨F, le, gF, og, sa⟩ := pv p P K Ω L C p2 m g fg td fi na n
  obtain ⟨Ω', _, _, _, J, h⟩ := u0 p P K Ω L C p2 m g fg td fi na
  obtain ⟨M, D, u⟩ := h F le
  obtain ⟨fg', cn', na', -⟩ := u4 p P K Ω L C p2 m g fg td fi na hP Ω' F J M D u
  obtain ⟨E', tp', iu'⟩ := tbp p P K Ω L C p2 m g fg td fi na hP Ω' F J M D u og t E tp iu
  have := u.2.2.2.2.1
  have : CharZero F := algebraRat.charZero _
  refine not_hasInfiniteOuterImage_of_trivial_lifts ∅ (by simp) (fun s _ => ?_) (ih p P F Ω' M D (J t) E' p2 hP gF fg' u.2.2.2.1 u.2.2.2.2.2.1 na' tp' iu' (cn' k cn))
  have : Algebra.IsAlgebraic F Ω := by
    letI := (inclusion le).toAlgebra
    have : IsScalarTower L F Ω := .of_algebraMap_eq fun _ => rfl
    exact Algebra.IsAlgebraic.tower_top (K := L) F
  have : IsAlgClosure F Ω := ⟨‹_›, this⟩
  have : IsScalarTower F Ω Ω' := .of_algebraMap_eq fun _ => rfl
  let r := (s.restrictScalars F).restrictNormal Ω
  obtain ⟨τ, a, b, c⟩ := pu p P K Ω L C p2 m g fg td fi na hP Ω' F J M D u (algEquivRestrictToSubfield le r) (sa r)
  have a' : ∀ x, τ (algebraMap Ω Ω' x) = s (algebraMap Ω Ω' x) := fun x => (a x).trans ((s.restrictScalars F).restrictNormal_commutes Ω x)
  have f : ∀ x ∈ M, τ x = x := fun x e => by
    rw [u.2.2.1] at e
    induction e using adjoin_induction with
    | mem x e => obtain ⟨y, o, rfl⟩ := e; exact b y o
    | algebraMap x => exact (a' x).trans ((s.restrictScalars F).commutes x)
    | add _ _ _ _ a b => rw [map_add, a, b]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
    | inv _ _ a => rw [map_inv₀, a]
  refine ⟨{ τ with commutes' := fun x => f x x.2 }, fun x e => ?_, c⟩
  have i := (e.tower_top Ω).isIntegral
  obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one Ω x (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible i))
  exact a' y
theorem hyperbolicInfiniteImageOfTripod_of_puncture (gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) (cf : TrivialActionPreservesCusps) (u0 : U0) (u4 : U4) (pu : TrivialActionOnGenericPuncture) (pv : ExistsCentralizerField) (dj : GenericPunctureDegeneration) (tbp : TB') : HyperbolicInfiniteImageOfTripod :=
  fun p _ P K Ω _ _ _ _ _ L _ C t E p2 hP g fg td fi na tp iu =>
    infiniteImageForAtLeastCusps_of_succ u0 u4 pu pv tbp 0 (infiniteImageForAtLeastCusps_of_succ u0 u4 pu pv tbp 1 (automorphism_over_subfield_case_two u0 pu pv dj)) p P K Ω L C t E p2 hP g fg td fi na tp iu ⟨Fin.elim0, fun i => i.elim0⟩
end ProPGrothendieck.HyperbolicCurves
