import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Decomposition
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Homology

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.LocalCurve
open NumberField Polynomial Reduction Reduction.Decomposition

variable {K : Type} [Field K] [NumberField K]

theorem exists_level_model {k : Type} [Field k] [Algebra K k] {X : Extension K} (M : X.Model k)
    (Y : X.Level) : ∃ (k' : Type) (_ : Field k') (_ : Algebra k k') (_ : Algebra Y.L k'),
      FiniteDimensional k k' ∧
      (∀ x : K, algebraMap Y.L k' (algebraMap K _ x) = algebraMap k k' (algebraMap K k x)) ∧
      Nonempty (Y.toExtension.Model k') := by
  let B := Field.powerBasisOfFiniteOfSeparable K Y.L
  obtain ⟨k', _, _, _, _, _, splits⟩ : ∃ (k' : Type) (_ : Field k') (_ : Algebra k k')
      (_ : Algebra K k') (_ : IsScalarTower K k k') (_ : FiniteDimensional k k'),
      (((minpoly K B.gen).map (algebraMap K k)).map (algebraMap k k')).Splits :=
    ⟨_, _, _, inferInstance, inferInstance, inferInstance, SplittingField.splits _⟩
  rw [map_map, ← IsScalarTower.algebraMap_eq] at splits
  obtain ⟨M⟩ := M.nonempty_of_isAlgebraic k'
  let _ := ((algebraMap k' M.C.Ω).comp (algebraMap K k')).toAlgebra
  let i : k' →ₐ[K] M.C.Ω := ⟨algebraMap _ _, fun _ => rfl⟩
  let f : Y.L →ₐ[K] M.C.Ω :=
    .comp ⟨M.θ, M.θ_algebraMap⟩ (Y.τ.toAlgHom.comp (IsScalarTower.toAlgHom _ _ _))
  obtain ⟨y, root, hy⟩ := (splits.image_rootSet i).ge
    (mem_rootSet.2 ⟨minpoly.ne_zero B.isIntegral_gen, minpoly.aeval_algHom K f B.gen⟩)
  obtain ⟨g, rfl⟩ : ∃ g : Y.L →ₐ[K] k', g B.gen = y := ⟨_, B.lift_gen y (mem_rootSet.1 root).2⟩
  have : f = i.comp g := B.algHom_ext hy.symm
  let _ := g.toRingHom.toAlgebra
  exact ⟨k', _, ‹_›, _, ‹_›, fun x => (g.commutes x).trans (IsScalarTower.algebraMap_apply K k k' x),
    Y.nonempty_model_of_linear M (AlgHom.congr_fun this)⟩

variable {L : Type} [Field L] [NumberField L] [Algebra K L] (v : Place K)

theorem exists_frobenius_extension {κ : Type} [Field κ] [Algebra (v.adicCompletion K) κ]
    [IsAlgClosure (v.adicCompletion K) κ] (θ : AlgebraicClosure L →+* κ)
    (hθ : ∀ x : K, θ (algebraMap K _ x) = algebraMap (v.adicCompletion K) κ (algebraMap K _ x)) :
    ∃ (w : Place L) (σ : GaloisGroup L) (g : κ ≃ₐ[v.adicCompletion K] κ),
      w.asIdeal.LiesOver v.asIdeal ∧ IsFrobenius w σ ∧ ∀ y, θ (σ y) = g (θ y) := by
  let _ := Valued.toNontriviallyNormedField (v.adicCompletion K) (WithZero (Multiplicative ℤ))
  let _ := spectralNorm.normedField (v.adicCompletion K) κ
  let _ := spectralNorm.normedAlgebra (v.adicCompletion K) κ
  have : IsUltrametricDist κ := .of_normedAlgebra (v.adicCompletion K)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure L) := .trans ℚ L _
  have lies : ((prime θ).under (𝓞 L)).LiesOver v.asIdeal := ⟨Ideal.ext fun x => by
    change _ ↔ ‖θ (algebraMap K _ (x : K))‖ < 1
    rw [hθ, norm_algebraMap']
    exact (FinitePlace.norm_lt_one_iff_mem K v x).symm⟩
  let w : Place L := ⟨(prime θ).under (𝓞 L), inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _⟩
  have : (prime θ).LiesOver w.asIdeal := ⟨rfl⟩
  obtain ⟨σ, hσ⟩ := Galois.exists_frobenius_of_liesOver w (prime θ)
  have keeps : prime θ = prime (θ.comp (σ : AlgebraicClosure L →+* AlgebraicClosure L)) := by
    ext x
    rw [← isPrime_prime.pow_mem_iff_mem _ (NumberField.HeightOneSpectrum.one_lt_absNorm w).le,
      ← (prime θ).add_mem_iff_right (hσ x), sub_add_cancel]
    rfl
  obtain ⟨g, hg⟩ := exists_algEquiv (K := v.adicCompletion K) (φ := θ.comp (σ : _ →+* _))
    (v.denseRange_algebraMap K) hθ (fun x => (congrArg θ (σ.commutes (algebraMap K L x))).trans (hθ x))
    (norm_lt_one_of_prime_eq keeps)
  exact ⟨w, σ, g, lies, ⟨_, isPrime_prime, this, hσ⟩, fun y => (hg y).symm⟩

theorem exists_pow_eq_algEquiv {F κ : Type} (k : Type) [Field F] [Field k] [Field κ] [Algebra F k]
    [Algebra F κ] [Algebra k κ] [IsScalarTower F k κ] [FiniteDimensional F k] (g : κ ≃ₐ[F] κ) :
    ∃ n ≠ 0, ∃ h : κ ≃ₐ[k] κ, ⇑h = ⇑(g ^ n) := by
  obtain ⟨i, j, lt, h⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => (g ^ n).toAlgHom.comp (IsScalarTower.toAlgHom F k κ))
    fun _ => Set.mem_univ _
  obtain ⟨n, rfl⟩ := exists_add_of_le lt.le
  rw [pow_add] at h
  exact ⟨n, by omega, .ofRingEquiv (f := (g ^ n).toRingEquiv)
    fun x => (g ^ i).injective (AlgHom.congr_fun h x).symm, rfl⟩

theorem exists_frobenius_pow {k : Type} [Field k] [Algebra L k] [Algebra (v.adicCompletion K) k]
    [FiniteDimensional (v.adicCompletion K) k] {X : Extension L} (M : X.Model k)
    (hk : ∀ x : K,
      algebraMap L k (algebraMap K L x) = algebraMap (v.adicCompletion K) k (algebraMap K _ x)) :
    ∃ (w : Place L) (σ : GaloisGroup L), w.asIdeal.LiesOver v.asIdeal ∧ IsFrobenius w σ ∧
      ∃ n ≠ 0, ∃ s, X.proj (M.f s) = σ ^ n := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap L k).injective
  have j : AlgebraicClosure k →ₐ[k] M.C.Ω := IsAlgClosed.lift
  obtain ⟨θ, hθ⟩ := Homology.exists_factor j M.θ M.θ_algebraMap
  obtain ⟨w, σ, g, lies, frobenius, hg⟩ := exists_frobenius_extension v θ fun x =>
    j.injective ((hθ _).trans ((M.θ_algebraMap (algebraMap K L x)).trans
      ((congrArg _ (hk x)).trans (j.commutes _).symm)))
  obtain ⟨n, hn, h, hh⟩ := exists_pow_eq_algEquiv k g
  obtain ⟨s, hs⟩ := M.C.exists_lift j h
  refine ⟨w, σ, lies, frobenius, n, hn, s, AlgEquiv.ext fun y => M.θ.injective ?_⟩
  rw [M.proj_apply, ← hθ, ← hθ, ← hs, hh, AlgEquiv.coe_pow, AlgEquiv.coe_pow,
    Function.Semiconj.iterate_right hg n y]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.LocalCurve
