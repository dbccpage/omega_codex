import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.CircleCocycles
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
section
open CategoryTheory EtaleCohomologyTheory Set
noncomputable section
namespace UniformisedCohomology
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {M : ModuleCat.{0} Λ}

theorem hc_empty {T : Type} [TopologicalSpace T] [IsEmpty T] {q : ℤ} (c : ConstantCohomology M T q) : c = 0 := by
  have hz : Limits.IsZero (ConstantCoefficientComplex M T) := isZero_of_small _ fun x _ => by
    exfalso
    have p := x.x (IsLocalRing.closedPoint x.Ω)
    haveI : Subsingleton C(T, ℂ) := ⟨fun f g => ContinuousMap.ext fun t => isEmptyElim t⟩
    exact p.isPrime.ne_top (Subsingleton.elim _ _)
  have hz' : Limits.IsZero ((ConstantCoefficientComplex M T)⟦q⟧) := (shiftFunctor _ q).map_isZero hz
  exact hz'.eq_of_tgt _ _

def fin (w : OnePoint ℂ) : ℂ := w.elim 0 id

@[simp] theorem fin_coe (c : ℂ) : fin (c : OnePoint ℂ) = c := rfl

theorem fin_contAt (c : ℂ) : ContinuousAt fin (c : OnePoint ℂ) := by
  rw [OnePoint.continuousAt_coe]; exact continuous_id.continuousAt

theorem fin_contOn {X : Type} [TopologicalSpace X] (Z : C(X, OnePoint ℂ)) (S : Set X)
    (hS : ∀ t ∈ S, Z t ≠ OnePoint.infty) : ContinuousOn (fun t => fin (Z t)) S := by
  intro t ht
  obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 (hS t ht)
  have : ContinuousAt fin (Z t) := by rw [← hc]; exact fin_contAt c
  exact (this.comp Z.continuous.continuousAt).continuousWithinAt

def LocTriv {X : Type} [TopologicalSpace X] (Z : X → OnePoint ℂ) (R : Set ℂ) (N : ℕ) : Prop :=
  ∀ c : ℂ, c ∉ R → ∃ U ∈ nhds c, ∃ σ : Fin N → U → X, (∀ k, Continuous (σ k)) ∧
    (∀ k u, Z (σ k u) = ((u : ℂ) : OnePoint ℂ)) ∧ ∀ (t : X) (u : U), Z t = ((u : ℂ) : OnePoint ℂ) → ∃! k, σ k u = t

theorem idx_cont {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {U : Set ℂ} {N : ℕ}
    (σ : Fin N → U → X) (hσ : ∀ k, Continuous (σ k)) (w : C(Y, U)) (e : C(Y, X))
    (hu : ∀ y, ∃! k, σ k (w y) = e y) : Continuous fun y => (hu y).exists.choose := by
  have hk : ∀ y i, (hu y).exists.choose = i ↔ σ i (w y) = e y := fun y i =>
    ⟨fun h => h ▸ (hu y).exists.choose_spec, fun h => (hu y).unique (hu y).exists.choose_spec h⟩
  have hcl : ∀ i, IsClosed ((fun y => (hu y).exists.choose) ⁻¹' {i}) := by
    intro i
    have : (fun y => (hu y).exists.choose) ⁻¹' {i} = {y | σ i (w y) = e y} := by
      ext y; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]; exact hk y i
    rw [this]; exact isClosed_eq ((hσ i).comp w.continuous) e.continuous
  refine continuous_discrete_rng.2 fun j => ?_
  have : (fun y => (hu y).exists.choose) ⁻¹' {j} = (⋃ i ∈ ({j}ᶜ : Set (Fin N)), (fun y => (hu y).exists.choose) ⁻¹' {i})ᶜ := by
    ext y; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, exists_prop, not_exists,
      not_and]
    exact ⟨fun h i hi h' => hi (h'.symm.trans h), fun h => by_contra fun h' => h _ h' rfl⟩
  rw [this]
  exact ((Set.toFinite _).isClosed_biUnion fun i _ => hcl i).isOpen_compl
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace FibreSquareComparison
variable {T T' Y : Type} [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace Y]
theorem fib_sq (φ : C(T', T)) (t : T) (ι : C(Y, T')) (hr : Set.range ι = φ ⁻¹' {t}) :
    spc ι ≫ spc φ = specStructureMap Y ≫ evalPoint t := by
  rw [spc_comp_spc]
  unfold spc specStructureMap evalPoint specMapOfRingHom₂
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext f y
  have : φ (ι y) = t := by
    have h := Set.mem_range_self (f := ι) y
    rw [hr] at h; exact h
  simp [this]
end FibreSquareComparison
open FibreSquareComparison
variable (Λ : Type) [CommRing Λ]
theorem topologicalProperBaseChange_of_stalkAcyclic (hPB : PushforwardStalkAcyclic Λ) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) : TopologicalProperBaseChange Λ := by
  intro T T' _ _ _ _ φ n K' K a hK' hK exists_place_above₆
  obtain ⟨m, hm⟩ := hK'
  obtain ⟨L, p, -, hp⟩ := DerivedArrowOver.exists_push (Λ := Λ) (spc φ) K' m
  obtain ⟨c, hc⟩ := (hp.bij (𝟙 _) (spc φ) (by simp) n n (by simp) K).2 a
  have hL : Bdd L := hp.bdd ⟨m, hm⟩
  have hcA : c.Acyc := by
    refine closedPointIsoCriterion₂ T n L K c hL hK fun t => ?_
    obtain ⟨Y, _, _, ι, hι, hr, hY⟩ := exists_place_above₆ t
    have h := fib_sq φ t ι hr
    obtain ⟨bL, hbL⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (evalPoint t) L).bij (specStructureMap Y) (specStructureMap Y ≫ evalPoint t) rfl 0 0 (by simp)
      ((derivedEtalePullback Λ (spc ι)).obj K')).2 ((DerivedArrowOver.cartesianArrow (spc ι) K').comp p (specStructureMap Y ≫ evalPoint t) 0 h)
    have hbA : bL.Acyc := hPB T T' φ 0 K' L p ⟨m, hm⟩ hp t Y ι hι hr h bL hbL
    obtain ⟨ct, hct⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (evalPoint t) K).bij (𝟙 _) (evalPoint t ≫ 𝟙 _) (by simp) n n (by simp)
      ((derivedEtalePullback Λ (evalPoint t)).obj L)).2 ((DerivedArrowOver.cartesianArrow (evalPoint t) L).comp c (evalPoint t ≫ 𝟙 _) n)
    have e : (bL.comp ct (specStructureMap Y) n).comp (DerivedArrowOver.cartesianArrow (evalPoint t) K) (specStructureMap Y ≫ evalPoint t) n =
        (DerivedArrowOver.cartesianArrow (spc ι) K').comp a (specStructureMap Y ≫ evalPoint t) n h := by
      simp only at hct hbL hc
      rw [DerivedArrowOver.comp_assoc (a := n) (b := n) (c := n) (fg := evalPoint t ≫ 𝟙 _) bL ct (DerivedArrowOver.cartesianArrow (evalPoint t) K)
          (by simp) (by simp) rfl (by simp) (by simp) (by simp), hct,
        ← DerivedArrowOver.comp_assoc (a := 0) (b := n) (c := n) (ef := specStructureMap Y ≫ evalPoint t) bL (DerivedArrowOver.cartesianArrow (evalPoint t) L) c
          rfl (by simp) (by simp) (by simp) (by simp) (by simp), hbL,
        DerivedArrowOver.comp_assoc (a := 0) (b := n) (c := n) (fg := spc φ) _ p c h (by simp) (by simp) (by simp) (by simp) (by simp), hc]
    have hA := hY h _ e
    have hctA : ct.Acyc := DerivedArrowOver.Acyc.of_comp_left _ _ hA hbA
    rw [← hct]
    exact DerivedArrowOver.IsCartesianOfDegree.comp ((DerivedArrowOver.isCartesianOfDegree_iff_acyc ct).2 hctA) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  rw [← hc]
  exact hp.acyc.comp hcA _ _
end UniformisedCohomology
end
end
