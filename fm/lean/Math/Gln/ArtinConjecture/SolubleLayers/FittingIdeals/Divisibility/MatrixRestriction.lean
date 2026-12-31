import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.FittingIdeal
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.PresentedModule
namespace ArtinSoluble.R.Divides
open Bundle RelFitting
variable {R ℭ P G ι : Type} [CommRing R] [CommRing ℭ] [Algebra R ℭ] [Group G] [Preorder ι] {u : R}
  {Z : Cplx ℭ G ι} {L : ι} (M : Z.Matrix L) (W : Bundle u P G) (N : Subgroup G) (Q : Finset P) (T : Submonoid R)

def Restricts : Prop :=
  ∀ (m : ℕ) (A : Type) [CommRing A] [Algebra R A] [Algebra ℭ A] [IsScalarTower R ℭ A] (η : G →* A),
    algebraMap R A (u ^ m) = 0 → (∀ t ∈ T, IsUnit (algebraMap R A t)) → InFitt W N Q η (M.fittT (algebraMap ℭ A) η)

variable {M W N Q T}

theorem Restricts.mono {T'} (h : Restricts M W N Q T) (hT : T ≤ T') : Restricts M W N Q T' :=
  fun m A _ _ _ _ η hu h' => h m A η hu fun t ht => h' t (hT ht)

theorem restricts_enlarge {Q'} (h : W.EnlargeOn N Q Q' T) : Restricts M W N Q T ↔ Restricts M W N Q' T :=
  ⟨fun H m A _ _ _ _ η hu hT => (inFitt_enlarge h hu hT).1 (H m A η hu hT),
    fun H m A _ _ _ _ η hu hT => (inFitt_enlarge h hu hT).2 (H m A η hu hT)⟩

theorem Restricts.exists_mul_mem [Fintype (G ⧸ N)] [DecidableEq P] {B} (H : Restricts M W N Q T)
    (h : W.SplitOn B N Q T) {A₀ A : Type} [CommRing A₀] [Algebra R A₀] [CommRing A] [Algebra R A] [Algebra ℭ A]
    [IsScalarTower R ℭ A] (j : A₀ →ₐ[R] A) (η : G →* A₀) (hη : ∀ n ∈ N, η n = 1) {m : ℕ} {d θ : A₀}
    (hI : ∀ x : Q → Q ⊕ Q → G ⧸ N → R, (∀ i, Annihilates W N Q m (x i)) →
      d * (Matrix.of fun i j => ∑ g, x i (.inr j) g • η g.out).det ∈ Ideal.span {θ, algebraMap R A₀ (u ^ m)})
    {f : A} (hf : f ∈ M.fittT (algebraMap ℭ A) fun g => j (η g)) :
    ∃ t ∈ T, algebraMap R A t * (j d * f) ∈ Ideal.span {j θ, algebraMap R A (u ^ m)} := by
  have key : ∀ I : Ideal A, ∃ (A' : Type) (_ : CommRing A') (_ : Algebra R A') (_ : Algebra ℭ A')
      (_ : IsScalarTower R ℭ A') (ψ : A →ₐ[ℭ] A'), (∀ t ∈ T, IsUnit (ψ (algebraMap R A t))) ∧
      ∀ z, ψ z = 0 ↔ ∃ t ∈ T, algebraMap R A t * z ∈ I := fun I => by
    let T' := T.map (algebraMap R A)
    refine ⟨Localization T' ⧸ I.map (algebraMap A (Localization T')), inferInstance, inferInstance, inferInstance,
      inferInstance, (Ideal.Quotient.mkₐ ℭ _).comp (IsScalarTower.toAlgHom ℭ A _), fun t ht => ?_, fun z => ?_⟩
    · exact (IsLocalization.map_units (M := T') (Localization T') ⟨_, t, ht, rfl⟩).map (Ideal.Quotient.mk _)
    · refine Ideal.Quotient.eq_zero_iff_mem.trans
        ((IsLocalization.algebraMap_mem_map_algebraMap_iff T' _ _ z).trans ?_)
      simp [T']
  obtain ⟨A', _, _, _, _, ψ, hT, hψ⟩ := key (Ideal.span {j θ, algebraMap R A (u ^ m)})
  have hc : ∀ a, ψ (algebraMap R A a) = algebraMap R A' a := (ψ.restrictScalars R).commutes
  have h0 : ∀ z ∈ ({j θ, algebraMap R A (u ^ m)} : Set A), ψ z = 0 := fun z hz =>
    (hψ z).2 ⟨1, one_mem _, Ideal.mul_mem_left _ _ (Ideal.subset_span hz)⟩
  simp only [hc] at hT
  have hu := (hc _).symm.trans (h0 _ (.inr rfl))
  let φ : A₀ →ₐ[R] A' := (ψ.restrictScalars R).comp j
  replace hf := Ideal.mem_map_of_mem ψ.toRingHom hf
  rw [map_minorIdeal_twistRels, show ψ.toRingHom.comp (algebraMap ℭ A) = _ from ψ.comp_algebraMap] at hf
  rw [← hψ, map_mul]
  refine (H m A' (φ.toMonoidHom.comp η) hu hT).le h hu hT (fun n hn => by simp [hη n hn])
    (I' := LinearMap.ker (LinearMap.mulLeft A' (φ d))) (fun x hx => ?_) hf
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (hI x hx)
  replace hab := congrArg φ hab
  rw [map_add, map_mul, map_mul, map_mul, φ.commutes, hu, show φ θ = 0 from h0 _ (.inl rfl), mul_zero, mul_zero,
    add_zero, φ.map_det] at hab
  rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, hab]
  congr 2
  ext i k
  simp

end ArtinSoluble.R.Divides
