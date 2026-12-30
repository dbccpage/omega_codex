import Gln.GaussianModel.Cohomology.Defs

noncomputable section
namespace RamanujanBound.Variety
open Function

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Variety k} {Y : Variety K} {σ : Type}

variable (k) in
structure _root_.GaussianCohomology.Variables (t : σ → K) : Prop where
  indep : AlgebraicIndependent k t
  frac (c : K) : ∃ p q : MvPolynomial σ k, p.aeval t / q.aeval t = c

variable (k K σ) in
theorem _root_.GaussianCohomology.Variables.of_isFractionRing [Algebra (MvPolynomial σ k) K] [IsScalarTower k (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K] :
    GaussianCohomology.Variables k fun a => algebraMap (MvPolynomial σ k) K (.X a) := by
  have e : ⇑(MvPolynomial.aeval fun a => algebraMap (MvPolynomial σ k) K (.X a)) = algebraMap (MvPolynomial σ k) K :=
    congrArg DFunLike.coe (MvPolynomial.aeval_unique (IsScalarTower.toAlgHom k (MvPolynomial σ k) K)).symm
  refine ⟨by rw [AlgebraicIndependent, e]; exact IsFractionRing.injective .., fun c => ?_⟩
  obtain ⟨p, q, -, h⟩ := IsFractionRing.div_surjective (MvPolynomial σ k) c
  exact ⟨p, q, by rwa [e]⟩

instance (priority := 900) Map.linear_comp_right {Z : Variety K} (j : Map Y X) (g : Map Z Y) [j.Linear] [g.Linear] : (j.comp g).Linear :=
  ⟨fun c => by simp [Map.Linear.commutes]⟩

structure Map.GenericFibre (j : Map Y X) (x : X.System (Option σ)) (t : σ → K) : Prop where
  vars : GaussianCohomology.Variables k t
  ne_zero : x.deg ≠ 0
  deg_surjective : Surjective j.deg
  deg_eq_zero {g : X.G} : j.deg g = 0 ↔ ∃ n : ℤ, n • x.deg = g
  irr_le : X.irr.map j.ring ≤ Y.irr.radical
  ring_val (a) : j.ring (x.val a) = algebraMap K Y.A (a.elim 1 t)
  adjoin : Algebra.adjoin K (.range j.ring) = ⊤
  lift (B : Type) [CommRing B] [Algebra K B] (f : X.A →+* B) : (∀ c, f (algebraMap k X.A c) = algebraMap K B (algebraMap k K c)) →
    (∀ a, f (x.val a) = algebraMap K B (a.elim 1 t)) → ∃ g : Y.A →ₐ[K] B, ∀ a, g (j.ring a) = f a

end RamanujanBound.Variety
