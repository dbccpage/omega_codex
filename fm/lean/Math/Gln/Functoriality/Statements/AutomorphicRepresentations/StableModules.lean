import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.EquivariantMaps
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.CuspModule
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwistGrowth
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.InvariantPairing
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasimirStatements
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
namespace StableModules
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem fac {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
    (N : Submodule ℂ E) (A : E →ₗ[ℂ] F) (B : E →ₗ[ℂ] G) (h : ∀ x ∈ N, A x = 0 → B x = 0) :
    ∃ L : F →ₗ[ℂ] G, ∀ x ∈ N, L (A x) = B x := by
  obtain ⟨A', hA⟩ : ∃ A' : N →ₗ[ℂ] F, A' = A ∘ₗ N.subtype := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := A'.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict A')
  obtain ⟨p, hp⟩ := (LinearMap.range A').subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨(B ∘ₗ N.subtype) ∘ₗ s ∘ₗ p, fun x hx => ?_⟩
  have a : A' ⟨x, hx⟩ = A x := by rw [hA]; rfl
  have e1 : p (A x) = A'.rangeRestrict ⟨x, hx⟩ := by
    have := LinearMap.congr_fun hp (A'.rangeRestrict ⟨x, hx⟩)
    rw [← a]
    exact this
  have e2 : A' (s (A'.rangeRestrict ⟨x, hx⟩)) = A' ⟨x, hx⟩ :=
    congrArg Subtype.val (LinearMap.congr_fun hs (A'.rangeRestrict ⟨x, hx⟩))
  obtain ⟨x', hx'⟩ : ∃ x', x' = s (A'.rangeRestrict ⟨x, hx⟩) := ⟨_, rfl⟩
  rw [← hx'] at e2
  have e3 : A x'.1 = A x := by
    rw [← a, ← e2, hA]; rfl
  have e4 : B (x - x'.1) = 0 := h _ (N.sub_mem hx x'.2) (by rw [map_sub, e3, sub_self])
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  rw [e1, ← hx']
  rw [map_sub] at e4
  exact (sub_eq_zero.1 e4).symm

variable {V W M N Q : Submodule ℂ (Fa K n)} {A B L : Fa K n →ₗ[ℂ] Fa K n}
theorem isAdelicLieCompactSubmodule_inf (a : IsAdelicLieCompactSubmodule M) (b : IsAdelicLieCompactSubmodule N) : IsAdelicLieCompactSubmodule (M ⊓ N) := fun φ hφ => by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hφ
  have c := a φ h1
  have d := b φ h2
  exact ⟨End.atInfinitePlaces_imp (fun 𝕜 _ j h X => Submodule.mem_inf.2 ⟨h.1 X, h.2 X⟩) (End.atInfinitePlaces_and c.1 d.1),
    fun k hk => Submodule.mem_inf.2 ⟨c.2.1 k hk, d.2.1 k hk⟩, fun h => Submodule.mem_inf.2 ⟨c.2.2 h, d.2.2 h⟩⟩
def hull (φ : Fa K n) : Submodule ℂ (Fa K n) := sInf {U | IsAdelicLieCompactSubmodule U ∧ φ ∈ U}
theorem isAdelicLieCompactSubmodule_hull (φ : Fa K n) : IsAdelicLieCompactSubmodule (hull φ) := fun ψ hψ => by
  have m : ∀ U ∈ {U : Submodule ℂ (Fa K n) | IsAdelicLieCompactSubmodule U ∧ φ ∈ U}, ψ ∈ U := fun U hU => (Submodule.mem_sInf.1 hψ) U hU
  exact ⟨⟨fun w X => Submodule.mem_sInf.2 fun U hU => (hU.1 ψ (m U hU)).1.1 w X,
    fun w => ⟨fun X => Submodule.mem_sInf.2 fun U hU => ((hU.1 ψ (m U hU)).1.2 w).1 X,
      fun X => Submodule.mem_sInf.2 fun U hU => ((hU.1 ψ (m U hU)).1.2 w).2 X⟩⟩,
    fun k hk => Submodule.mem_sInf.2 fun U hU => (hU.1 ψ (m U hU)).2.1 k hk,
    fun h => Submodule.mem_sInf.2 fun U hU => (hU.1 ψ (m U hU)).2.2 h⟩
theorem mem_hull (φ : Fa K n) : φ ∈ hull φ := Submodule.mem_sInf.2 fun _ hU => hU.2
theorem hull_le {φ : Fa K n} (s : IsAdelicLieCompactSubmodule M) (h : φ ∈ M) : hull φ ≤ M := sInf_le ⟨s, h⟩
theorem eqv_mono (h : N ≤ V) (e : Eqv V A) : Eqv N A := fun φ hφ => e φ (h hφ)
theorem eqv_fac (hN : IsAdelicLieCompactSubmodule N) (hA : Eqv N A) (hB : Eqv N B) (hL : ∀ x ∈ N, L (A x) = B x) : Eqv (N.map A) L := by
  rintro _ ⟨φ, hφ, rfl⟩
  have a := hN φ hφ
  have c := hA φ hφ
  have b := hB φ hφ
  refine ⟨End.atInfinitePlaces_imp (fun 𝕜 _ j h X => ?_) (End.atInfinitePlaces_and (End.atInfinitePlaces_and a.1 c.1) b.1), fun k hk => ?_, fun h => ?_⟩
  · rw [← h.1.2 X, hL _ (h.1.1 X), hL φ hφ]; exact h.2 X
  · rw [← c.2.1 k hk, hL _ (a.2.1 k hk), hL φ hφ]; exact b.2.1 k hk
  · rw [← c.2.2 h, hL _ (a.2.2 h), hL φ hφ]; exact b.2.2 h

structure FiniteVectorMaps (V : Submodule ℂ (Fa K n)) (A : Set (Cusp K (Fin n))) (T : Cusp K (Fin n) → Fa K n →ₗ[ℂ] Fa K n) : Prop where
  eq : ∀ π ∈ A, Eqv V (T π)
  ran : ∀ π ∈ A, ∀ φ ∈ V, T π φ ∈ fin π
  irr : ∀ π : Cusp K (Fin n), IsIrreducibleAdelicModule (fin π)
  sub : ∀ (π : Cusp K (Fin n)), ∀ φ ∈ fin π, φ ∈ π.1
  m1 : ∀ (π π' : Cusp K (Fin n)) (T : Fa K n →ₗ[ℂ] Fa K n), Eqv (fin π) T →
    (∀ φ ∈ fin π, T φ ∈ π'.1 ∧ (T φ = 0 → φ = 0)) → π = π'
variable {A : Set (Cusp K (Fin n))} {T : Cusp K (Fin n) → Fa K n →ₗ[ℂ] Fa K n} {π π' : Cusp K (Fin n)}
theorem FiniteVectorMaps.full (F : FiniteVectorMaps V A T) (h : π ∈ A) (hN : N ≤ V) (sN : IsAdelicLieCompactSubmodule N) (ne : ∃ x ∈ N, T π x ≠ 0) :
    N.map (T π) = fin π := by
  refine ((F.irr π).2.2 _ ?_ (End.isAdelicLieCompactSubmodule_map sN (eqv_mono hN (F.eq π h)))).resolve_left fun e => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact F.ran π h x (hN hx)
  · obtain ⟨x, hx, q⟩ := ne
    have m : T π x ∈ N.map (T π) := ⟨x, hx, rfl⟩
    rw [e] at m
    exact q ((Submodule.mem_bot ℂ).1 m)
theorem FiniteVectorMaps.pair (F : FiniteVectorMaps V A T) (h : π ∈ A) (h' : π' ∈ A) (ne : π ≠ π') (hN : N ≤ V) (sN : IsAdelicLieCompactSubmodule N)
    (a : N.map (T π) = fin π) (b : N.map (T π') = fin π') : (N ⊓ LinearMap.ker (T π)).map (T π') = fin π' := by
  have eN := eqv_mono hN (F.eq π h)
  have sQ : IsAdelicLieCompactSubmodule (N ⊓ LinearMap.ker (T π)) := End.isAdelicLieCompactSubmodule_inf_ker sN eN
  by_contra c
  have kill : ∀ x ∈ N, T π x = 0 → T π' x = 0 := fun x hx e => by
    by_contra q
    exact c (F.full h' (inf_le_left.trans hN) sQ ⟨x, Submodule.mem_inf.2 ⟨hx, e⟩, q⟩)
  obtain ⟨L, hL⟩ := fac N (T π) (T π') kill
  have eL : Eqv (fin π) L := a ▸ eqv_fac sN eN (eqv_mono hN (F.eq π' h')) hL
  have mapL : ∀ φ ∈ fin π, L φ ∈ fin π' := fun φ hφ => by
    rw [← a] at hφ
    obtain ⟨x, hx, rfl⟩ := hφ
    rw [hL x hx]
    exact F.ran π' h' x (hN hx)
  have inj : ∀ φ ∈ fin π, L φ = 0 → φ = 0 := by
    rcases (F.irr π).2.2 (fin π ⊓ LinearMap.ker L) inf_le_left (End.isAdelicLieCompactSubmodule_inf_ker (F.irr π).1 eL) with z | z
    · exact fun φ hφ e => (Submodule.mem_bot ℂ).1 (z ▸ Submodule.mem_inf.2 ⟨hφ, e⟩)
    · exfalso
      refine (F.irr π').2.1 ?_
      rw [← b, Submodule.eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      have m : T π x ∈ fin π := F.ran π h x (hN hx)
      rw [← z] at m
      rw [← hL x hx]
      exact (Submodule.mem_inf.1 m).2
  exact ne (F.m1 π π' L eL fun φ hφ => ⟨F.sub π' _ (mapL φ hφ), inj φ hφ⟩)
theorem FiniteVectorMaps.elim (F : FiniteVectorMaps V A T) (S : Finset (Cusp K (Fin n))) : ∀ {π₀ : Cusp K (Fin n)} {N : Submodule ℂ (Fa K n)}, π₀ ∈ A →
    (∀ π ∈ S, π ∈ A) → π₀ ∉ S → N ≤ V → IsAdelicLieCompactSubmodule N → N.map (T π₀) = fin π₀ → (∀ π ∈ S, N.map (T π) = fin π) →
    ∃ N' ≤ N, IsAdelicLieCompactSubmodule N' ∧ (∀ π ∈ S, ∀ x ∈ N', T π x = 0) ∧ N'.map (T π₀) = fin π₀ := by
  induction S using Finset.induction_on with
  | empty =>
    intro π₀ N _ _ _ _ sN e _
    exact ⟨N, le_rfl, sN, by simp, e⟩
  | insert p S hp ih =>
    intro π₀ N h₀ hS no hN sN e hs
    have hpA := hS p (Finset.mem_insert_self _ _)
    have hsA : ∀ π ∈ S, π ∈ A := fun π h => hS π (Finset.mem_insert_of_mem h)
    have ep := hs p (Finset.mem_insert_self _ _)
    have n0 : p ≠ π₀ := fun c => no (c ▸ Finset.mem_insert_self _ _)
    obtain ⟨N', l, sN', k, e'⟩ := ih (N := N ⊓ LinearMap.ker (T p)) h₀ hsA
      (fun c => no (Finset.mem_insert_of_mem c)) (inf_le_left.trans hN) (End.isAdelicLieCompactSubmodule_inf_ker sN (eqv_mono hN (F.eq p hpA)))
      (F.pair hpA h₀ n0 hN sN ep e)
      (fun π h => F.pair hpA (hsA π h) (fun c => hp (c ▸ h)) hN sN ep (hs π (Finset.mem_insert_of_mem h)))
    refine ⟨N', l.trans inf_le_left, sN', fun π h x hx => ?_, e'⟩
    rcases Finset.mem_insert.1 h with rfl | h
    · exact (Submodule.mem_inf.1 (l hx)).2
    · exact k π h x hx
theorem FiniteVectorMaps.dens (F : FiniteVectorMaps V A T) (S : Finset (Cusp K (Fin n))) {N : Submodule ℂ (Fa K n)} (hN : N ≤ V) (sN : IsAdelicLieCompactSubmodule N) {m : Fa K n}
    (hm : m ∈ V) : (∀ π ∈ S, π ∈ A) → (∀ π ∈ S, N.map (T π) = fin π) → ∃ x ∈ N, ∀ π ∈ S, T π x = T π m := by
  induction S using Finset.induction_on with
  | empty => exact fun _ _ => ⟨0, N.zero_mem, by simp⟩
  | insert p S hp ih =>
    intro hS hs
    have hpA := hS p (Finset.mem_insert_self _ _)
    have hsA : ∀ π ∈ S, π ∈ A := fun π h => hS π (Finset.mem_insert_of_mem h)
    have hs' : ∀ π ∈ S, N.map (T π) = fin π := fun π h => hs π (Finset.mem_insert_of_mem h)
    obtain ⟨x₁, h₁, e₁⟩ := ih hsA hs'
    obtain ⟨N', l, sN', k, e⟩ := F.elim S hpA hsA hp hN sN (hs p (Finset.mem_insert_self _ _)) hs'
    have m₂ : T p (m - x₁) ∈ N'.map (T p) := by
      rw [e]; exact F.ran p hpA _ (V.sub_mem hm (hN h₁))
    obtain ⟨x₂, h₂, e₂⟩ := m₂
    refine ⟨x₁ + x₂, N.add_mem h₁ (l h₂), fun π h => ?_⟩
    rcases Finset.mem_insert.1 h with rfl | h
    · rw [map_add, show T π x₂ = T π (m - x₁) from e₂, map_sub]; abel
    · rw [map_add, e₁ π h, k π h x₂ h₂, add_zero]
theorem FiniteVectorMaps.key (F : FiniteVectorMaps V A T) (sW : IsAdelicLieCompactSubmodule W) (sM : IsAdelicLieCompactSubmodule M) (hM : M ≤ V) {φ : Fa K n} (hφM : φ ∈ M) (hφ : φ ∉ W)
    (S : Finset (Cusp K (Fin n))) (hS : ∀ π ∈ S, π ∈ A)
    (hall : ∀ m ∈ M, (∀ π ∈ S, T π m = 0) → m = 0) : ∃ π ∈ S, ∀ x ∈ M ⊓ W, T π x = 0 := by
  by_contra c
  push_neg at c
  have hs : ∀ π ∈ S, (M ⊓ W).map (T π) = fin π := fun π hπ =>
    F.full (hS π hπ) (inf_le_left.trans hM) (isAdelicLieCompactSubmodule_inf sM sW) (c π hπ)
  obtain ⟨x, hx, e⟩ := F.dens S (inf_le_left.trans hM) (isAdelicLieCompactSubmodule_inf sM sW) (hM hφM) hS hs
  obtain ⟨x1, x2⟩ := Submodule.mem_inf.1 hx
  have z : φ - x = 0 := hall _ (M.sub_mem hφM x1) fun π hπ => by rw [map_sub, e π hπ, sub_self]
  exact hφ (sub_eq_zero.1 z ▸ x2)
theorem rightTranslate_add₃ (a : GK K n) (f g : Fa K n) : rt a (f + g) = rt a f + rt a g := rfl
theorem glue (sV : IsAdelicLieCompactSubmodule V) (sW : IsAdelicLieCompactSubmodule W) (sM : IsAdelicLieCompactSubmodule M) (hs : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) (hW : W ≤ V) (hM : M ≤ V) (hsup : M ⊔ W = V)
    {T : Fa K n →ₗ[ℂ] Fa K n} (eT : Eqv V T) (k : ∀ x ∈ M ⊓ W, T x = 0) :
    ∃ T' : Fa K n →ₗ[ℂ] Fa K n, Eqv V T' ∧ (∀ x ∈ W, T' x = 0) ∧ ∀ x ∈ M, T' x = T x := by
  obtain ⟨L, hL⟩ := fac M W.mkQ T fun x hx e =>
    k x (Submodule.mem_inf.2 ⟨hx, (Submodule.Quotient.mk_eq_zero W).1 e⟩)
  obtain ⟨T', hT'⟩ : ∃ T' : Fa K n →ₗ[ℂ] Fa K n, T' = L ∘ₗ W.mkQ := ⟨_, rfl⟩
  have tW : ∀ x ∈ W, T' x = 0 := fun x hx => by
    have : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).2 hx
    rw [hT', LinearMap.comp_apply, this, map_zero]
  have tM : ∀ x ∈ M, T' x = T x := fun x hx => by rw [hT', LinearMap.comp_apply, hL x hx]
  refine ⟨T', fun v hv => ?_, tW, tM⟩
  obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ hv)
  have tv : T' (m + w) = T m := by rw [map_add, tW w hw, add_zero, tM m hm]
  have am := sM m hm
  have aw := sW w hw
  have cT := eT m (hM hm)
  refine ⟨End.atInfinitePlaces_imp (fun 𝕜 _ j h X => ?_) (End.atInfinitePlaces_and (End.atInfinitePlaces_and (End.atInfinitePlaces_and am.1 aw.1) cT.1)
    (End.atInfinitePlaces_and (End.differentiableAt_exp_of_smooth (hs _ hv)) (End.differentiableAt_exp_of_smooth (hs w (hW hw))))), fun c hc => ?_, fun c => ?_⟩
  · have l : lieDerivativeAlong j X (m + w) = lieDerivativeAlong j X m + lieDerivativeAlong j X w := by
      have := End.lie_sub (h.2.1 X) (h.2.2 X)
      rw [add_sub_cancel_right] at this
      rw [this]; abel
    rw [tv, l, map_add, tW _ (h.1.1.2 X), add_zero, tM _ (h.1.1.1 X), h.1.2 X]
  · rw [tv, rightTranslate_add₃, map_add, tW _ (aw.2.1 c hc), add_zero, tM _ (am.2.1 c hc), cT.2.1 c hc]
  · rw [tv, rightTranslate_add₃, map_add, tW _ (aw.2.2 c), add_zero, tM _ (am.2.2 c), cT.2.2 c]
end StableModules
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
open RankinSelbergTheory.S1 (eX dX)
namespace StableModules
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {V W M : Submodule ℂ (Fa K n)}

theorem isAdelicLieCompactSubmodule_sup (sM : IsAdelicLieCompactSubmodule M) (sW : IsAdelicLieCompactSubmodule W) (hM : ∀ φ ∈ M, RankinSelbergTheory.Sm φ) (hW : ∀ φ ∈ W, RankinSelbergTheory.Sm φ) : IsAdelicLieCompactSubmodule (M ⊔ W) := fun v hv => by
  obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
  have am := sM m hm
  have aw := sW w hw
  have hsv : RankinSelbergTheory.Sm (m + w) := fun g => (hM m hm g).add (hW w hw g)
  refine ⟨End.atInfinitePlaces_imp (fun 𝕜 _ j h X => ?_) (End.atInfinitePlaces_and (End.atInfinitePlaces_and am.1 aw.1)
    (End.atInfinitePlaces_and (End.differentiableAt_exp_of_smooth hsv) (End.differentiableAt_exp_of_smooth (hW w hw)))), fun c hc => ?_, fun c => ?_⟩
  · have l : lieDerivativeAlong j X (m + w) = lieDerivativeAlong j X m + lieDerivativeAlong j X w := by
      have := End.lie_sub (h.2.1 X) (h.2.2 X)
      rw [add_sub_cancel_right] at this
      rw [this]; abel
    rw [l]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (h.1.1 X)) (Submodule.mem_sup_right (h.1.2 X))
  · rw [rightTranslate_add₃]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (am.2.1 c hc)) (Submodule.mem_sup_right (aw.2.1 c hc))
  · rw [rightTranslate_add₃]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (am.2.2 c)) (Submodule.mem_sup_right (aw.2.2 c))

theorem core (hn : 0 < n) (C : End.Ctx K n)
    (b : ∀ (V : Submodule ℂ (Fa K n)) μ D, IsPeterssonData μ D → IsAdelicLieCompactSubmodule V → (∀ φ ∈ V, IsModerateCuspFunction φ ∧ Fin' φ) → HasUnitaryCentralCharacter V → ∀ φ ∈ V, IsCasimirFinite φ →
      {π : Cusp K (Fin n) | PairsWithCuspidal φ π μ D ∧ ∃ ψ ∈ π.fin, ipK μ D φ ψ ≠ 0}.Finite)
    (sW : IsAdelicLieCompactSubmodule W) (sV : IsAdelicLieCompactSubmodule V) (hWV : W ≤ V) (irr : ∀ U, IsAdelicLieCompactSubmodule U → W ≤ U → U ≤ V → U = W ∨ U = V)
    (hp : ∀ φ ∈ V, Pre φ ∧ IsCuspidalFunction φ) {om : Hecke K} (hom : HasHeckeCentralCharacter V om) (hu : ∀ z, ‖(om.χ z : ℂ)‖ = 1)
    {φ : Fa K n} (hφ : φ ∈ V) (hW : φ ∉ W) (hC : IsCasimirFinite φ) :
    ∃ (π : Cusp K (Fin n)) (T : Fa K n →ₗ[ℂ] Fa K n), Eqv V T ∧ V.map T = fin π ∧ ∀ f ∈ V, (T f = 0 ↔ f ∈ W) := by
  obtain ⟨μ, D, hPD⟩ := C.pd
  have cmV : ∀ a ∈ V, IsModerateCuspFunction a := fun a h => End.cm_of (hp a h).1 (hp a h).2 (hom a h) hu
  have hsm : ∀ a ∈ V, RankinSelbergTheory.Sm a := fun a h => (hp a h).1.sm
  have n0 : φ ≠ 0 := fun e => hW (e ▸ W.zero_mem)
  have pr_tr : ∀ (π : Cusp K (Fin n)) (a c : Fa K n), a ∈ V → c ∈ V → a ≠ 0 → PairsWithCuspidal a π μ D → PairsWithCuspidal c π μ D := by
    intro π a c ha hc a0 p
    obtain ⟨p1, p2, p3, s, hs, hCπ, hC0⟩ := p
    obtain ⟨g0, hg0⟩ := Function.ne_iff.1 a0
    have hom_s : ∀ t : ℝ, (om.χ (aI t) : ℂ) = Complex.exp (s * t) := fun t => by
      have a' := hC0 a (Submodule.mem_span_singleton_self _) t g0
      rw [hom a ha] at a'
      exact mul_right_cancel₀ hg0 a'
    exact ⟨p1, p2, p3, s, hs, hCπ, End.cen_span fun t g => by rw [hom c hc, hom_s]⟩
  obtain ⟨A, hA⟩ : ∃ A : Set (Cusp K (Fin n)), A = {π | PairsWithCuspidal φ π μ D} := ⟨_, rfl⟩
  have mA : ∀ {π}, π ∈ A ↔ PairsWithCuspidal φ π μ D := fun {π} => by rw [hA]; rfl
  have d4' : ∀ π : Cusp K (Fin n), ∃ T : Fa K n →ₗ[ℂ] Fa K n, π ∈ A → Eqv V T ∧
      ∀ f ∈ V, T f ∈ π.fin ∧ ∀ ψ ∈ π.fin, ipK μ D (T f) ψ = ipK μ D f ψ := fun π => by
    by_cases h : π ∈ A
    · obtain ⟨T, e, t⟩ := C.d4 V π μ D sV fun a ha =>
        ⟨cmV a ha, (hp a ha).1.toFin', pr_tr π φ a hφ ha n0 (mA.1 h)⟩
      exact ⟨T, fun _ => ⟨e, t⟩⟩
    · exact ⟨0, fun c => absurd c h⟩
  choose T hT using d4'
  have hfin := b V μ D hPD sV (fun a h => ⟨cmV a h, (hp a h).1.toFin'⟩) ⟨om, hom, hu⟩ φ hφ hC
  obtain ⟨S, hS⟩ : ∃ S : Finset (Cusp K (Fin n)), S = hfin.toFinset := ⟨_, rfl⟩
  have mS : ∀ {π}, π ∈ S ↔ PairsWithCuspidal φ π μ D ∧ ∃ ψ ∈ π.fin, ipK μ D φ ψ ≠ 0 := fun {π} => by
    rw [hS, Set.Finite.mem_toFinset]; rfl
  have mem' : ∀ π, ∀ a ∈ fin π, a ∈ π.fin := fun π a h => by
    have : a ∈ (fin π : Set (Fa K n)) := h
    rwa [C.fs π] at this
  have F : FiniteVectorMaps V A T :=
    { eq := fun π h => (hT π h).1
      ran := fun π h a ha => by
        have : T π a ∈ (fin π : Set (Fa K n)) := by rw [C.fs π]; exact ((hT π h).2 a ha).1
        exact this
      irr := C.irr
      sub := fun π a h => (mem' π a h).1
      m1 := C.m1 }
  have hM : hull φ ≤ V := hull_le sV hφ
  have killN : ∀ π ∈ A, π ∉ S → T π φ = 0 := fun π h h' => by
    have z : ∀ ψ ∈ π.fin, ipK μ D φ ψ = 0 := fun ψ hψ => by
      by_contra c
      exact h' (mS.2 ⟨mA.1 h, ψ, hψ, c⟩)
    obtain ⟨m, i⟩ := (hT π h).2 φ hφ
    exact InvariantPairing.pos_fin hn (mA.1 h) m (by rw [i _ m]; exact z _ m)
  have hall : ∀ m ∈ hull φ, (∀ π ∈ S, T π m = 0) → m = 0 := fun m hm h => by
    by_contra m0
    obtain ⟨π, hPr, ψ, hψ, hne⟩ := C.d3 m μ D hPD (cmV m (hM hm)) m0 (hp m (hM hm)).1.kf
    have hπ : π ∈ A := mA.2 (pr_tr π m φ (hM hm) hφ m0 hPr)
    have t : T π m ≠ 0 := fun e => hne (by
      rw [← ((hT π hπ).2 m (hM hm)).2 ψ hψ, e]
      exact End.innerProduct_zero_left _)
    by_cases hs : π ∈ S
    · exact t (h π hs)
    · have l : hull φ ≤ V ⊓ LinearMap.ker (T π) := hull_le (End.isAdelicLieCompactSubmodule_inf_ker sV (hT π hπ).1)
        (Submodule.mem_inf.2 ⟨hφ, killN π hπ hs⟩)
      exact t (Submodule.mem_inf.1 (l hm)).2
  obtain ⟨π, hπS, k⟩ := F.key sW (isAdelicLieCompactSubmodule_hull φ) hM (mem_hull φ) hW S (fun π h => mA.2 (mS.1 h).1) hall
  have hπ : π ∈ A := mA.2 (mS.1 hπS).1
  have tφ : T π φ ≠ 0 := fun e => by
    obtain ⟨_, ψ, hψ, hne⟩ := mS.1 hπS
    refine hne ?_
    rw [← ((hT π hπ).2 φ hφ).2 ψ hψ, e]
    exact End.innerProduct_zero_left _
  have hsup : hull φ ⊔ W = V := by
    refine (irr _ (isAdelicLieCompactSubmodule_sup (isAdelicLieCompactSubmodule_hull φ) sW (fun a h => hsm a (hM h)) fun a h => hsm a (hWV h)) le_sup_right
      (sup_le hM hWV)).resolve_left fun e => hW ?_
    rw [← e]
    exact Submodule.mem_sup_left (mem_hull φ)
  obtain ⟨T', eT', tW, tM⟩ := glue sV sW (isAdelicLieCompactSubmodule_hull φ) hsm hWV hM hsup (hT π hπ).1 k
  have t0 : T' φ ≠ 0 := by rwa [tM φ (mem_hull φ)]
  have le : V.map T' ≤ fin π := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ hv)
    rw [map_add, tW w hw, add_zero, tM m hm]
    exact F.ran π hπ m (hM hm)
  have ran : V.map T' = fin π := ((C.irr π).2.2 _ le (End.isAdelicLieCompactSubmodule_map sV eT')).resolve_left fun e => t0 (by
    have m : T' φ ∈ V.map T' := ⟨φ, hφ, rfl⟩
    rw [e] at m
    exact (Submodule.mem_bot ℂ).1 m)
  have ker : V ⊓ LinearMap.ker T' = W := (irr _ (End.isAdelicLieCompactSubmodule_inf_ker sV eT')
    (le_inf hWV fun x hx => tW x hx) inf_le_left).resolve_right fun e => t0 (by
      have m : φ ∈ V ⊓ LinearMap.ker T' := by rw [e]; exact hφ
      exact (Submodule.mem_inf.1 m).2)
  exact ⟨π, T', eT', ran, fun f hf => ⟨fun e => ker ▸ Submodule.mem_inf.2 ⟨hf, e⟩, tW f⟩⟩

theorem lie_tw (y : ℝ) {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {X : SquareMatrix₇ n 𝕜} {Y : ArchimedeanMatrixAlgebra₂ K n}
    (hY : ∀ t, j (matrixExpGL X t) = ((eX Y t, 1) : GK K n)) {ψ : Fa K n} (hs : RankinSelbergTheory.Sm ψ) :
    lieDerivativeAlong j X (mulFn (DeterminantTwist₂.cx y) ψ) = mulFn (DeterminantTwist₂.cx y) (lieDerivativeAlong j X ψ) + dX Y (DeterminantTwist₂.cx y) 1 • mulFn (DeterminantTwist₂.cx y) ψ := by
  funext g
  rw [DeterminantTwist₂.lie_of hY (DeterminantTwist₂.sm_mulFn_cx y hs), DeterminantTwist₂.dX_mulFn_cx y Y hs]
  show _ = DeterminantTwist₂.cx y g * lieDerivativeAlong j X ψ g + dX Y (DeterminantTwist₂.cx y) 1 * (DeterminantTwist₂.cx y g * ψ g)
  rw [DeterminantTwist₂.lie_of hY hs]
theorem mulFn_twist_mulFn_twist_neg (y : ℝ) (ψ : Fa K n) : mulFn (DeterminantTwist₂.cx y) (mulFn (DeterminantTwist₂.cx (-y)) ψ) = ψ := by
  have := DeterminantTwist₂.mulFn_cx_neg_mulFn_cx (-y) ψ
  rwa [neg_neg] at this
theorem twisted_map_rightTranslate (y : ℝ) (a : GK K n) {T : Fa K n →ₗ[ℂ] Fa K n} {f : Fa K n}
    (h : T (rt a (mulFn (DeterminantTwist₂.cx y) f)) = rt a (T (mulFn (DeterminantTwist₂.cx y) f))) :
    mulFn (DeterminantTwist₂.cx (-y)) (T (mulFn (DeterminantTwist₂.cx y) (rt a f))) = rt a (mulFn (DeterminantTwist₂.cx (-y)) (T (mulFn (DeterminantTwist₂.cx y) f))) := by
  have e : mulFn (DeterminantTwist₂.cx y) (rt a f) = DeterminantTwist₂.cx (-y) a • rt a (mulFn (DeterminantTwist₂.cx y) f) := by
    rw [DeterminantTwist₂.rt_mulFn_cx, smul_smul, DeterminantTwist₂.absDetPow_neg_mul_self, one_smul]
  rw [e, map_smul, h, map_smul, DeterminantTwist₂.rt_mulFn_cx]
theorem eqv_tw (y : ℝ) (hs : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) {T : Fa K n →ₗ[ℂ] Fa K n} (eT : Eqv (tw y V) T)
    (hT : ∀ f ∈ V, RankinSelbergTheory.Sm (T (mulFn (DeterminantTwist₂.cx y) f))) :
    Eqv V (mulFn (DeterminantTwist₂.cx (-y)) ∘ₗ T ∘ₗ mulFn (DeterminantTwist₂.cx y)) := fun f hf => by
  have c := eT (mulFn (DeterminantTwist₂.cx y) f) (show mulFn (DeterminantTwist₂.cx y) f ∈ tw y V from Submodule.mem_map_of_mem hf)
  refine ⟨DeterminantTwist₂.atInfinitePlaces_imp_two DeterminantTwist₂.flow c.1 fun 𝕜 _ j hfl hc X => ?_, fun k hk => twisted_map_rightTranslate y _ (c.2.1 k hk), fun h => twisted_map_rightTranslate y _ (c.2.2 h)⟩
  obtain ⟨Y, hY⟩ := hfl X
  simp only [LinearMap.comp_apply]
  obtain ⟨g, hg⟩ : ∃ g, g = T (mulFn (DeterminantTwist₂.cx y) f) := ⟨_, rfl⟩
  have sg : RankinSelbergTheory.Sm g := hg ▸ hT f hf
  have e1 := lie_tw y hY (hs f hf)
  have e2 := lie_tw y hY (DeterminantTwist₂.sm_mulFn_cx (-y) sg)
  rw [mulFn_twist_mulFn_twist_neg] at e2
  have e3 : mulFn (DeterminantTwist₂.cx y) (lieDerivativeAlong j X f) = lieDerivativeAlong j X (mulFn (DeterminantTwist₂.cx y) f) - dX Y (DeterminantTwist₂.cx y) 1 • mulFn (DeterminantTwist₂.cx y) f := by
    rw [e1]; abel
  have e4 : T (mulFn (DeterminantTwist₂.cx y) (lieDerivativeAlong j X f)) = mulFn (DeterminantTwist₂.cx y) (lieDerivativeAlong j X (mulFn (DeterminantTwist₂.cx (-y)) g)) := by
    rw [e3, map_sub, hc X, map_smul, ← hg, e2]; abel
  rw [e4, ← hg, DeterminantTwist₂.mulFn_cx_neg_mulFn_cx]
end StableModules
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
namespace StableModules
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem iso_comp {W V W' V' U : Submodule ℂ (Fa K n)} (sV : ∀ φ ∈ V', RankinSelbergTheory.Sm φ) (hW : W' ≤ V')
    (a : IsAdelicSubquotientIso W V W' V') (b : IsAdelicSubquotientIso W' V' ⊥ U) : IsAdelicSubquotientIso W V ⊥ U := by
  obtain ⟨A, a1, a2⟩ := a
  obtain ⟨B, b1, b2⟩ := b
  have kill : ∀ x ∈ W', B x = 0 := fun x hx => (Submodule.mem_bot ℂ).1 (((b2 x (hW hx)).1).2 hx)
  have mA : ∀ f ∈ V, A f ∈ V' := fun f hf => by
    rw [← a1]
    exact Submodule.mem_sup_left ⟨f, hf, rfl⟩
  have step : ∀ {p q : Fa K n}, p - q ∈ W' → B p = B q := fun {p q} h => by
    have := kill _ h
    rwa [map_sub, sub_eq_zero] at this
  refine ⟨B ∘ₗ A, ?_, fun f hf => ?_⟩
  · rw [sup_bot_eq, Submodule.map_comp]
    rw [sup_bot_eq] at b1
    rw [← b1, ← a1, Submodule.map_sup]
    refine le_antisymm le_sup_left (sup_le le_rfl ?_)
    rintro _ ⟨x, hx, rfl⟩
    rw [kill x hx]
    exact Submodule.zero_mem _
  · obtain ⟨c1, c2, c3, c4⟩ := a2 f hf
    obtain ⟨d1, d2, d3, d4⟩ := b2 (A f) (mA f hf)
    refine ⟨d1.trans c1, End.atInfinitePlaces_imp (fun 𝕜 _ j h X => ?_) (End.atInfinitePlaces_and c2 d2), fun k hk => ?_, fun h => ?_⟩
    · simp only [LinearMap.comp_apply]
      rw [step (h.1 X)]
      exact h.2 X
    · simp only [LinearMap.comp_apply]
      rw [step (c3 k hk)]
      exact d3 k hk
    · simp only [LinearMap.comp_apply]
      rw [step (c4 h)]
      exact d4 h
end StableModules

theorem o1c : O1c := by
  intro z b K _ _ n hn W V om hr hc hcc
  have C : End.Ctx K n :=
    { fs := fun π => (u1 K n hn π).1
      sc := fun π h ψ hψ => u2 K n hn π h ψ hψ
      irr := fun π => u4 u1 K n hn π
      cm := fun π => (u5 u1 u2 u4 twP K n hn π).1
      ucc := fun π h => (u5 u1 u2 u4 twP K n hn π).2.2.1 h
      pd := (d3 u1 u2 decM_holds convM_holds mgB pair K n hn).1
      d3 := (d3 u1 u2 decM_holds convM_holds mgB pair K n hn).2
      d4 := d4 u1 u2 mgB pair K n hn
      int := fun μ D h φ ψ a b c => (pair mgB K n hn μ D h φ ψ a b c).1
      inv := fun μ D h φ ψ a b c => (pair mgB K n hn μ D h φ ψ a b c).2.1
      m1 := m1 u1 u6 K n hn }
  obtain ⟨⟨sW, sV, lt, irr⟩, hpz⟩ := hr
  obtain ⟨φ, hφ, hW⟩ := SetLike.exists_of_lt lt
  have hne : V ≠ ⊥ := fun e => hW (by
    rw [e] at hφ
    rw [(Submodule.mem_bot ℂ).1 hφ]
    exact W.zero_mem)
  obtain ⟨y, om', hom', hu'⟩ := (twP K n hn 0 V).2.2 om hne hcc
  have hWV : W ≤ V := lt.le
  have hsm : ∀ a ∈ V, RankinSelbergTheory.Sm a := fun a h => (hpz a h).1.sm
  have sV' : IsAdelicLieCompactSubmodule (tw y V) := DeterminantTwist₂.isAdelicLieCompactSubmodule_twist y sV hsm
  have sW' : IsAdelicLieCompactSubmodule (tw y W) := DeterminantTwist₂.isAdelicLieCompactSubmodule_twist y sW fun a h => hsm a (hWV h)
  have hp' : ∀ a ∈ tw y V, Pre a ∧ IsCuspidalFunction a := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨DeterminantTwist₂.pre_mulFn_absDetPow y (hpz a ha).1, DeterminantTwist₂.csp_mulFn_cx y (hc a ha)⟩
  have irr' : ∀ U, IsAdelicLieCompactSubmodule U → tw y W ≤ U → U ≤ tw y V → U = tw y W ∨ U = tw y V := fun U sU l1 l2 => by
    have q0 : IsAdelicLieCompactSubmodule (tw (-y) U) := DeterminantTwist₂.isAdelicLieCompactSubmodule_twist (-y) sU fun a h => (hp' a (l2 h)).1.sm
    have q1 : W ≤ tw (-y) U := by
      have := DeterminantTwist₂.tw_mono (-y) l1
      rwa [DeterminantTwist₂.tw_tw] at this
    have q2 : tw (-y) U ≤ V := by
      have := DeterminantTwist₂.tw_mono (-y) l2
      rwa [DeterminantTwist₂.tw_tw] at this
    rcases irr _ q0 q1 q2 with e | e
    · left; rw [← DeterminantTwist₂.tw_tw' y U, e]
    · right; rw [← DeterminantTwist₂.tw_tw' y U, e]
  have mP : ∀ {a : Fa K n} {U : Submodule ℂ (Fa K n)}, a ∈ U → mulFn (DeterminantTwist₂.cx y) a ∈ tw y U :=
    fun h => Submodule.mem_map_of_mem h
  have inW : ∀ {a : Fa K n}, mulFn (DeterminantTwist₂.cx y) a ∈ tw y W → a ∈ W := fun {a} h => by
    obtain ⟨w, hw, e⟩ := h
    rwa [← DeterminantTwist₂.mulFn_absDetPow_injective y e]
  obtain ⟨π, T, eT, ran, ker⟩ := StableModules.core hn C (b K n hn) sW' sV' (DeterminantTwist₂.tw_mono y hWV) irr' hp' hom' hu' (mP hφ)
    (fun h => hW (inW h)) (z K n hn V sV hsm φ hφ (hpz φ hφ).2 y)
  have fT : ∀ f ∈ V, T (mulFn (DeterminantTwist₂.cx y) f) ∈ fin π := fun f hf => by
    rw [← ran]
    exact ⟨_, mP hf, rfl⟩
  have eq := StableModules.eqv_tw y hsm eT fun f hf => ((C.cm π).2 _ (fT f hf)).1.sm
  refine ⟨π.twAbs ((-y : ℝ) : ℂ), mulFn (DeterminantTwist₂.cx (-y)) ∘ₗ T ∘ₗ mulFn (DeterminantTwist₂.cx y), ?_, fun f hf => ?_⟩
  · rw [sup_bot_eq, (u1 K n hn π).2.2.2.2 (-y), ← ran, DeterminantTwist₂.tw_eq, Submodule.map_comp, Submodule.map_comp]
    rfl
  · obtain ⟨e1, e2, e3⟩ := eq f hf
    refine ⟨?_, End.atInfinitePlaces_imp (fun 𝕜 _ j h X => ?_) e1, fun k hk => ?_, fun h => ?_⟩
    · rw [Submodule.mem_bot]
      constructor
      · intro e
        have e' : T (mulFn (DeterminantTwist₂.cx y) f) = 0 := by
          rw [← StableModules.mulFn_twist_mulFn_twist_neg y (T (mulFn (DeterminantTwist₂.cx y) f))]
          simp only [LinearMap.comp_apply] at e
          rw [e, map_zero]
        exact inW ((ker _ (mP hf)).1 e')
      · intro h
        simp only [LinearMap.comp_apply]
        rw [(ker _ (mP h |> fun q => DeterminantTwist₂.tw_mono y hWV q)).2 (mP h), map_zero]
    · rw [h X, sub_self]; exact Submodule.zero_mem _
    · rw [e2 k hk, sub_self]; exact Submodule.zero_mem _
    · rw [e3 h, sub_self]; exact Submodule.zero_mem _

theorem o1d : O1d := by
  intro oa oz ob oc F _ _ n ρ hn hcu
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
  have E2 := e2 e0 F n e he
  have E1 := e1 e0 F n e he
  obtain ⟨W, hW⟩ := E2.1 ρ.W
  obtain ⟨V, hV⟩ := E2.1 ρ.V
  have hi : IsIrreducibleAdelicSubquotient W V := (E2.2 W V).2.1.1 (hW ▸ hV ▸ ρ.irr)
  have mV : ∀ φ ∈ V, φ ∘ e ∈ ρ.V := fun φ h => by
    rw [hV]
    exact Up.mem_pullbackSubmodule_iff.2 ⟨φ, h, rfl⟩
  have hPZ : ∀ φ ∈ V, Pre φ ∧ IsCapelliFinite φ := fun φ h => (E1 φ).2.1.1 (ρ.aut _ (mV φ h))
  have hr : IsRep W V := ⟨hi, hPZ⟩
  have hc : ∀ φ ∈ V, IsCuspidalFunction φ := fun φ h => ((E1 φ).2.2.2 (hPZ φ h).1).1 (hcu _ (mV φ h))
  obtain ⟨W', V', om, hr', hc', hcc, hiso⟩ := oa F n hn W V hr hc
  obtain ⟨π, h2⟩ := oc oz ob F n hn W' V' om hr' hc' hcc
  have h3 := StableModules.iso_comp (fun a h => (hr'.2 a h).1.sm) hr'.1.2.2.1.le hiso h2
  obtain ⟨ρ', hOf⟩ := upR F n e he hn π
  refine ⟨ρ', (ofR F n e he hn ρ' π hOf).1, ?_⟩
  have := ((E2.2 ⊥ (fin π)).2.2 ρ' (hOf.1.trans (Up.pullbackSubmodule_bot_eq_bot e).symm) hOf.2).2.2.2.1 W V
  rw [hW, hV]
  exact this.2 h3
end AutomorphicRepComparison
end
end
