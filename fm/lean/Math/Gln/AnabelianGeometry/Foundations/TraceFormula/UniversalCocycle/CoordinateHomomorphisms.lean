import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.ExtensionByZero

noncomputable section

namespace PadicSections
namespace G
namespace UniversalCocycleSubgroupAction

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.FiniteLevelTraceDefs Classical

variable {l : ℕ} [Fact l.Prime] {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {U : Subgroup D} [hN : U.Normal] {d : ℕ} {x : Fin d → D} {ι : Type} [Fintype ι]

lemma toZModPow_prime_pow_eq_zero (m : ℕ) : PadicInt.toZModPow m ((l : ℤ_[l]) ^ m) = 0 := by
  rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]

def cocycleCoordinateHom (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l]))
    (b : Module.Basis ι ℤ_[l] (LinearMap.ker (generatorBoundaryMap l U x)))
    (hmem : ∀ u : U, Dc u ∈ LinearMap.ker (generatorBoundaryMap l U x)) (m : ℕ) (c : ι → ZMod (l ^ m)) :
    U → ZMod (l ^ m) :=
  fun u => ∑ i, c i * PadicInt.toZModPow m (b.repr ⟨Dc u, hmem u⟩ i)

lemma cocycleCoordinateHom_mem (hU : IsOpen (U : Set D)) (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l]))
    (hD : IsUniversalCocycle l U x Dc) (b : Module.Basis ι ℤ_[l] (LinearMap.ker (generatorBoundaryMap l U x)))
    (hmem : ∀ u : U, Dc u ∈ LinearMap.ker (generatorBoundaryMap l U x)) (m : ℕ) (c : ι → ZMod (l ^ m)) :
    cocycleCoordinateHom Dc b hmem m c ∈ ContinuousHomToZMod U (l ^ m) := by
  obtain ⟨hc, _, hVm⟩ := hD
  obtain ⟨V, hVo, hVz⟩ := hVm m
  refine ⟨fun a a' => ?_, V, hVo, fun u hu => ?_⟩
  · have e : (⟨Dc ((a * a' : U) : D), hmem (a * a')⟩ : LinearMap.ker (generatorBoundaryMap l U x)) =
        ⟨Dc a, hmem a⟩ + ⟨Dc a', hmem a'⟩ := Subtype.ext (universalCocycle_mul_of_mem hc a a' a.2)
    simp only [cocycleCoordinateHom, e, map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
  · obtain ⟨n', hn', hn⟩ := sat_N x m (Dc u) (hmem u) (hVz u hu)
    have e : (⟨Dc u, hmem u⟩ : LinearMap.ker (generatorBoundaryMap l U x)) = ((l : ℤ_[l]) ^ m) • ⟨n', hn'⟩ :=
      Subtype.ext hn
    simp only [cocycleCoordinateHom]; rw [e, map_smul]
    simp [Finsupp.smul_apply, toZModPow_prime_pow_eq_zero]

def psiL (hU : IsOpen (U : Set D)) (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l]))
    (hD : IsUniversalCocycle l U x Dc) (b : Module.Basis ι ℤ_[l] (LinearMap.ker (generatorBoundaryMap l U x)))
    (hmem : ∀ u : U, Dc u ∈ LinearMap.ker (generatorBoundaryMap l U x)) (m : ℕ) :
    (ι → ZMod (l ^ m)) →ₗ[ZMod (l ^ m)] ContinuousHomToZMod U (l ^ m) where
  toFun c := ⟨cocycleCoordinateHom Dc b hmem m c, cocycleCoordinateHom_mem hU Dc hD b hmem m c⟩
  map_add' c c' := by
    apply Subtype.ext; funext u
    simp [cocycleCoordinateHom, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    apply Subtype.ext; funext u
    simp [cocycleCoordinateHom, Finset.mul_sum, mul_assoc]

lemma cocycleCoordinateMap_injective [Finite (D ⧸ U)]
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (hU : IsOpen (U : Set D)) (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l]))
    (hD : IsUniversalCocycle l U x Dc) (b : Module.Basis ι ℤ_[l] (LinearMap.ker (generatorBoundaryMap l U x)))
    (hmem : ∀ u : U, Dc u ∈ LinearMap.ker (generatorBoundaryMap l U x)) (m : ℕ) :
    Function.Injective (psiL hU Dc hD b hmem m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc0
  have hz : ∀ u : U, ∑ i, c i * PadicInt.toZModPow m (b.repr ⟨Dc u, hmem u⟩ i) = 0 :=
    fun u => congrFun (congrArg Subtype.val hc0) u
  let K : Submodule ℤ_[l] (LinearMap.ker (generatorBoundaryMap l U x)) :=
    { carrier := {n | ∑ i, c i * PadicInt.toZModPow m (b.repr n i) = 0}
      add_mem' := by
        intro n n' hn hn'
        simp only [Set.mem_setOf_eq, map_add, Finsupp.add_apply, mul_add,
          Finset.sum_add_distrib] at *
        rw [hn, hn', add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro a n hn
        simp only [Set.mem_setOf_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] at *
        have : ∑ i, c i * (PadicInt.toZModPow m a * PadicInt.toZModPow m (b.repr n i)) =
            PadicInt.toZModPow m a * ∑ i, c i * PadicInt.toZModPow m (b.repr n i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [this, hn, mul_zero] }
  have hle : Submodule.span ℤ_[l] (Set.range fun u : U => Dc u) ≤
      K.map (LinearMap.ker (generatorBoundaryMap l U x)).subtype := by
    rw [Submodule.span_le]; rintro _ ⟨u, rfl⟩; exact ⟨⟨Dc u, hmem u⟩, hz u, rfl⟩
  funext j
  obtain ⟨n, hn, hnb⟩ := hle (N_le_span hx hU Dc hD (b j).2)
  have : n = b j := Subtype.ext hnb
  subst this
  have hn' : ∑ i, c i * PadicInt.toZModPow m (b.repr (b j) i) = 0 := hn
  simpa [Module.Basis.repr_self, Finsupp.single_apply] using hn'

lemma cocycleCoordinateMap_surjective [Fintype (D ⧸ U)]
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (hU : IsOpen (U : Set D)) (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l]))
    (hD : IsUniversalCocycle l U x Dc) (b : Module.Basis ι ℤ_[l] (LinearMap.ker (generatorBoundaryMap l U x)))
    (hmem : ∀ u : U, Dc u ∈ LinearMap.ker (generatorBoundaryMap l U x)) (m : ℕ) :
    Function.Surjective (psiL hU Dc hD b hmem m) := by
  intro φ
  set W : (D ⧸ U) × Fin d → ZMod (l ^ m) := fun c => zC m φ (x c.2) (c.1⁻¹ * 1)
  have hW : ∀ u : U, φ.1 u = ∑ c, PadicInt.toZModPow m (Dc u c) * W c :=
    fun u => hom_apply_eq_equivariantMapOfValues hx hU Dc hD m φ u
  refine ⟨fun i => ∑ c, PadicInt.toZModPow m ((b i : (D ⧸ U) × Fin d → ℤ_[l]) c) * W c, ?_⟩
  apply Subtype.ext; funext u
  show ∑ i, (∑ c, PadicInt.toZModPow m ((b i : (D ⧸ U) × Fin d → ℤ_[l]) c) * W c) *
    PadicInt.toZModPow m (b.repr ⟨Dc u, hmem u⟩ i) = φ.1 u
  rw [hW u]
  have hsum : Dc u = ∑ i, (b.repr ⟨Dc u, hmem u⟩ i) • (b i : (D ⧸ U) × Fin d → ℤ_[l]) := by
    have h1 := congrArg Subtype.val (b.sum_repr ⟨Dc u, hmem u⟩)
    rw [Submodule.coe_sum] at h1
    simpa using h1.symm
  conv_rhs => rw [hsum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun i _ => by ring))

lemma twistedConjAction_cocycleCoordinateMap (hU : IsOpen (U : Set D)) (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l]))
    (hD : IsUniversalCocycle l U x Dc) (b : Module.Basis ι ℤ_[l] (LinearMap.ker (generatorBoundaryMap l U x)))
    (hmem : ∀ u : U, Dc u ∈ LinearMap.ker (generatorBoundaryMap l U x)) (m : ℕ)
    (α : D ≃* D) (hα' : Continuous α.symm) (hS : Stable α U) (g : D)
    (f : ((D ⧸ U) × Fin d → ℤ_[l]) →ₗ[ℤ_[l]] ((D ⧸ U) × Fin d → ℤ_[l]))
    (hfU : ∀ u ∈ U, f (Dc u) = Dc (twConj α g u))
    (hf : ∀ p ∈ LinearMap.ker (generatorBoundaryMap l U x), f p ∈ LinearMap.ker (generatorBoundaryMap l U x))
    (c : ι → ZMod (l ^ m)) :
    twistedConjAction α hN hS g (l ^ m) hα' (psiL hU Dc hD b hmem m c) =
      psiL hU Dc hD b hmem m (Matrix.toLin'
        (Matrix.transpose ((LinearMap.toMatrix b b (f.restrict hf)).map (PadicInt.toZModPow m))) c) := by
  apply Subtype.ext; funext u
  show cocycleCoordinateHom Dc b hmem m c ⟨twConj α g u, twConj_mem hN hS g u⟩ =
    cocycleCoordinateHom Dc b hmem m (Matrix.toLin'
        (Matrix.transpose ((LinearMap.toMatrix b b (f.restrict hf)).map (PadicInt.toZModPow m))) c) u
  unfold cocycleCoordinateHom
  have e1 : (⟨Dc ((⟨twConj α g u, twConj_mem hN hS g u⟩ : U) : D), hmem _⟩ :
      LinearMap.ker (generatorBoundaryMap l U x)) = f.restrict hf ⟨Dc u, hmem u⟩ :=
    Subtype.ext (hfU u u.2).symm
  rw [e1, ← LinearMap.toMatrix_mulVec_repr b b]
  simp only [Matrix.mulVec, dotProduct, Matrix.toLin'_apply, Matrix.transpose_apply,
    Matrix.map_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun i _ => by ring))

end UniversalCocycleSubgroupAction
end G
end PadicSections
