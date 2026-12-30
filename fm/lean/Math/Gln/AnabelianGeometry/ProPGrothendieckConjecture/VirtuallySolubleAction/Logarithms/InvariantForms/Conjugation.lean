import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.FiniteIndex

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter LieAlgebra LieModule Module
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {C X : Type} [CommRing C] [AddCommGroup X] [Module C X] {g : LieSubalgebra C (End C X)} {T T' : End C X} (i : ∀ φ, T' (T φ) = φ)
def conjLieHom (m : ∀ A : g, T * A.1 * T' ∈ g) : g →ₗ⁅C⁆ g := ⟨⟨⟨fun A => ⟨T * A.1 * T', m A⟩, fun _ _ => Subtype.ext (by simp [mul_add, add_mul])⟩, fun _ _ => Subtype.ext (by simp)⟩, fun {A B} => Subtype.ext (LinearMap.ext fun φ =>
  show T (A.1 (B.1 _) - B.1 (A.1 _)) = T (A.1 (T' (T (B.1 _)))) - T (B.1 (T' (T (A.1 _)))) by rw [i, i, map_sub])⟩
theorem traceForm_conjLieHom (m) (i' : ∀ φ, T (T' φ) = φ) {Z Z' : LieSubmodule C g X} (s : ∀ φ ∈ Z, T φ ∈ Z') (s' : ∀ φ ∈ Z', T' φ ∈ Z) (A : g) : traceForm C g Z' (conjLieHom i m A) (conjLieHom i m A) = traceForm C g Z A A := by
  let E : Z ≃ₗ[C] Z' := .ofLinearMap (T.restrict (p := Z.toSubmodule) (q := Z'.toSubmodule) s) (T'.restrict (p := Z'.toSubmodule) (q := Z.toSubmodule) s') (LinearMap.ext fun φ => Subtype.ext (i' φ)) (LinearMap.ext fun φ => Subtype.ext (i φ))
  rw [traceForm_apply_apply, traceForm_apply_apply, ← LinearMap.trace_conj' _ E, LinearEquiv.conj_comp]
  rfl
end
theorem exists_derivedSeriesOfIdeal_le_ker {C X F K : Type} [NontriviallyNormedField C] [CompleteSpace C] [CharZero C] [AddCommGroup X] [Module C X] [AddCommGroup F] [Module C F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul C F] [T2Space F]
    [Group K] {g : LieSubalgebra C (End C X)} (Z : LieSubmodule C g X) [FiniteDimensional C Z] (j : X →ₗ[C] F) (ji : Function.Injective j) (τ : K →* End C X) (st : ∀ k, ∀ φ ∈ Z, τ k φ ∈ Z)
    (un : ∀ k ∈ commutator K, ∀ φ ∈ Z, ∃ n, (fun φ => τ k φ - φ)^[n] φ = 0) {s : Set (End C X)} (li : ∀ b ∈ s, ∃ (a : ℕ → C) (u : ℕ → End C X), (∀ᶠ n in atTop, u n ∈ Set.range τ) ∧ ∀ φ, Tendsto (fun n => a n • (j (u n φ) - j φ)) atTop (nhds (j (b φ))))
    (I : LieIdeal C g) (h : ∀ A ∈ I, ∃ B ∈ Submodule.span C s, ∀ φ ∈ Z, A.1 φ = B φ) : ∃ d, derivedSeriesOfIdeal C g d I ≤ LieModule.ker C g Z := by
  let ρ : K →* End C Z := ⟨⟨fun k => (τ k).restrict (p := Z.toSubmodule) (st k), LinearMap.ext fun φ => Subtype.ext (LinearMap.congr_fun τ.map_one φ.1)⟩, fun a b => LinearMap.ext fun φ => Subtype.ext (LinearMap.congr_fun (τ.map_mul a b) φ.1)⟩
  refine derivedSeriesOfIdeal_le_ker_of_unipotent_commutators ρ (fun k m => End.isNilpotent_iff_of_finite.2 fun φ => (un k m φ φ.2).imp fun n q => Subtype.ext (Eq.trans ?_ q)) _ _ fun A m => ?_
  · clear q
    induction n with
    | zero => rfl
    | succ n i => rw [Function.iterate_succ_apply', ← i, pow_succ']; rfl
  obtain ⟨B, u, v⟩ := h A m
  let ι : End C Z →ₗ[C] Z → F := ⟨⟨fun X φ => j (X φ), fun _ _ => funext fun _ => map_add j _ _⟩, fun _ _ => funext fun _ => map_smul j _ _⟩
  let ι' : End C X →ₗ[C] Z → F := ⟨⟨fun X φ => j (X φ), fun _ _ => funext fun _ => map_add j _ _⟩, fun _ _ => funext fun _ => map_smul j _ _⟩
  obtain ⟨D, i, e⟩ := (Submodule.span_le (p := ((Submodule.span C (Set.range ρ)).map ι).comap ι')).2 (fun b m => by
    obtain ⟨a, u, u1, u2⟩ := li b m
    refine (Submodule.closed_of_finiteDimensional ((Submodule.span C (Set.range ρ)).map ι)).mem_of_tendsto (tendsto_pi_nhds.2 fun φ : Z => u2 φ.1) (u1.mono fun n ⟨k, q⟩ =>
      ⟨_, Submodule.smul_mem _ (a n) (sub_mem (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)), ?_⟩)
    rw [map_smul, map_sub, map_one, ← q]
    rfl) u
  exact (show D = toEnd C g Z A from LinearMap.ext fun φ => Subtype.ext ((ji (congrFun e φ)).trans (v φ φ.2).symm)) ▸ i
variable {C g V W : Type} [Field C] [CharZero C] [IsAlgClosed C] [LieRing g] [LieAlgebra C g] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [LieRingModule g V] [LieModule C g V]
  {I : LieIdeal C g} (h : ∃ d, derivedSeriesOfIdeal C g d I ≤ LieModule.ker C g V) {A B A' B' : g}
include h
theorem traceForm_lie_lie_eq_of_sub_mem (a : A' - A ∈ I) (b : B' - B ∈ I) : traceForm C g V ⁅A', B'⁆ ⁅A', B'⁆ = traceForm C g V ⁅A, B⁆ ⁅A, B⁆ := by
  obtain ⟨d, h⟩ := h
  have m : ⁅A', B'⁆ - ⁅A, B⁆ ∈ I := by simpa using add_mem (lie_mem_left _ _ _ _ B' a) (lie_mem_right _ _ _ A _ b)
  have q := traceForm_lie_eq_zero_of_derivedSeries_le_ker h m
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at q
  rw [q, traceForm_comm, q]
theorem exists_sl2_relations_mod_ker_congr_mod_ideal (sl : SL) (l : LieModule.ker C g V ≤ I) {R : g → Prop} (r : ∀ X, ∃ X', R X' ∧ X' - X ∈ LieModule.ker C g V) (s : ⁅⁅A, B⁆, A⁆ - 2 • A ∈ I ∧ ⁅⁅A, B⁆, B⁆ + 2 • B ∈ I) :
    ∃ A' B', R A' ∧ R B' ∧ (⁅⁅A', B'⁆, A'⁆ - 2 • A' ∈ LieModule.ker C g V ∧ ⁅⁅A', B'⁆, B'⁆ + 2 • B' ∈ LieModule.ker C g V) ∧ A' - A ∈ I ∧ B' - B ∈ I := by
  obtain ⟨d, h⟩ := h
  let φ := (toEnd C g V).rangeRestrict
  have su : Function.Surjective φ := LieHom.surjective_rangeRestrict _
  have π : ∀ x, φ x = 0 ↔ x ∈ LieModule.ker C g V := fun _ => Subtype.ext_iff
  obtain ⟨x, y, u1, u2, u3, u4⟩ := (sl C _ (I.map φ) ⊥).2 (φ A) (φ B) (isSolvable_map_of_derivedSeriesOfIdeal_le_ker su fun x m => (π x).2 (h m)) (by simpa only [map_sub, map_nsmul, LieHom.map_lie] using LieIdeal.mem_map (f := φ) s.1)
    (by simpa only [map_add, map_nsmul, LieHom.map_lie] using LieIdeal.mem_map (f := φ) s.2)
  have li : ∀ x A, x - φ A ∈ I.map φ → ∃ A', R A' ∧ φ A' = x ∧ A' - A ∈ I := fun x A m => by
    obtain ⟨X, rfl⟩ := su x
    obtain ⟨B, u, v⟩ := r X
    obtain ⟨z, w⟩ := LieIdeal.mem_map_of_surjective su m
    rw [← π, map_sub, sub_eq_zero] at v
    exact ⟨B, u, v, by simpa using add_mem (l ((π (B - A - z)).1 (by rw [map_sub, map_sub, v, w, sub_self]))) z.2⟩
  obtain ⟨A', i, rfl, j⟩ := li x A u1
  obtain ⟨B', i', rfl, j'⟩ := li y B u2
  exact ⟨A', B', i, i', ⟨(π _).1 (by simp only [map_sub, map_nsmul, LieHom.map_lie, u3, sub_self]), (π _).1 (by simp only [map_add, map_nsmul, LieHom.map_lie, u4, neg_add_cancel])⟩, j, j'⟩
omit h in
theorem traceForm_brackets_preserved {Γ : Type} [Group Γ] [AddCommGroup W] [Module C W] [LieRingModule g W] [LieModule C g W] (σ : Γ → g →ₗ⁅C⁆ g) (h1 : ∀ x, σ 1 x = x) (hm : ∀ a b x, σ (a * b) x = σ a (σ b x))
    (hk : ∀ k, ∀ x ∈ LieModule.ker C g V, σ k x ∈ LieModule.ker C g V) : ∃ Δ : Subgroup Γ, Δ.index ≠ 0 ∧ (∀ k, (∀ x, σ k x - x ∈ LieModule.ker C g V) → k ∈ Δ) ∧ ∀ k ∈ Δ, ∀ Z : LieSubmodule C g W, FiniteDimensional C Z →
      (∃ d, derivedSeriesOfIdeal C g d (LieModule.ker C g V) ≤ LieModule.ker C g Z) → ∀ x y : g, traceForm C g Z (σ k ⁅x, y⁆) (σ k ⁅x, y⁆) = traceForm C g Z ⁅x, y⁆ ⁅x, y⁆ := by
  have π : (toEnd C g V).rangeRestrict.ker = LieModule.ker C g V := LieSubmodule.ext _ _ fun _ => Subtype.ext_iff
  refine (form_on_brackets_preserved_of_derivedSeries_le_ker _ (toEnd C g V).surjective_rangeRestrict σ h1 hm (π ▸ hk)).imp fun Δ q => ⟨q.1, fun k m => q.2.1 k fun x => by rw [← sub_eq_zero, ← map_sub]; exact π.ge (m x), fun k m Z _ ⟨d, hd⟩ => ?_⟩
  exact q.2.2 k m _ (traceForm_apply_lie_apply _ _ _) (traceForm_comm _ _ _) fun J n q x => traceForm_lie_eq_zero_of_derivedSeries_le_ker ((derivedSeriesOfIdeal_add _ d n).trans_le ((derivedSeriesOfIdeal_mono (q.trans π.le) d).trans hd))
end ProPGrothendieck.VirtuallySolubleAction
