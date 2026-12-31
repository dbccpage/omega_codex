import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.Compare
import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.Irreducible

namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open NumberField IsDedekindDomain Statement Filter
open RankTwoForms.Statement (Eigenform)
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {v : HeightOneSpectrum (𝓞 F)}

theorem dihedral {L : Type} [Field L] [NumberField L] [Algebra F L] [IsGalois F L] {ρ : Gal(L/F) →* GL (Fin 2) ℂ}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), ¬v.asIdeal ∣ f.level → Fits f ρ v) {H : Subgroup Gal(L/F)} (index : H.index = 2) (z : ∀ g ∉ H, (ρ g).1.trace = 0) :
    IsDihedral f := by
  let E := IntermediateField.fixedField H
  have two : Module.finrank F E = 2 := by rwa [E.finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_fixedField]
  refine ⟨E, inferInstance, inferInstance, two, fun v out inert => ?_⟩
  let u := v.asIdeal.map (algebraMap _ (𝓞 E))
  have : u.IsMaximal := inert.isMaximal (Ideal.map_ne_bot_of_ne_bot v.ne_bot)
  obtain ⟨Q, _, _⟩ := u.nonempty_primesOver (S := 𝓞 L)
  have : u.LiesOver v.asIdeal := ⟨(Ideal.comap_map_eq_self_of_isMaximal _ inert.ne_top).symm⟩
  have := Ideal.LiesOver.trans Q u v.asIdeal
  obtain ⟨g, frob⟩ := exists_frob Q v.asIdeal
  refine ((h v out Q g).2 frob).1.symm.trans (z g fun m => ?_)
  obtain ⟨σ, k⟩ := Finset.card_pos.1 ((Finset.card_pos.2 ⟨g, by simpa using ⟨frob, m⟩⟩).trans_eq (card_frobeniusPowerElements_fixed (Q := Q) (n := v.asIdeal.absNorm ^ 1) H).symm)
  simpa using (mem_frobs.1 k).dvd (f := 2) u (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm v).one_lt (by
    rw [← Ideal.absNorm_relNorm (𝓞 F) _ u, Ideal.relNorm_algebraMap, map_pow, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E, two])

section
variable {r : GaloisGroup F →ₜ* GL (Fin 2) ℂ} (finite : (Set.range r).Finite) (large : ∀ᶠ v in cofinite, HasPolynomial r v (polynomial (satake f) 0 v))
include finite large

omit finite large in
theorem fits_factor {K : FiniteGaloisIntermediateField F (AlgebraicClosure F)} {ρ : Gal(K/F) →* GL (Fin 2) ℂ}
    (e : ρ.comp (AlgEquiv.restrictNormalHom K) = r.toMonoidHom) : Fits f ρ v ↔ HasPolynomial r v (polynomial (satake f) 0 v) :=
  (fits_comp K.1 ρ).symm.trans (e ▸ fits_iff r.toMonoidHom)

theorem every_prime (out : ¬v.asIdeal ∣ f.level) : HasPolynomial r v (polynomial (satake f) 0 v) := by
  have : Finite r.toMonoidHom.range := finite
  have p := Nat.card_pos (α := r.toMonoidHom.range)
  obtain ⟨m, eq⟩ := Nat.exists_eq_add_of_le' (Nat.one_lt_pow (mul_pos two_pos p).ne' (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm v).one_lt)
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (m + 1)
  obtain ⟨K, ρ, mem, e⟩ := exists_factor r finite ζ
  have := NumberField.of_module_finite F K
  exact (fits_factor e).1 (fits_of_root (ζ := ⟨ζ, mem⟩) (large.mono fun _ => (fits_factor e).2) out p
    ((AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)).forall.2 fun σ =>
      congrArg Subtype.val (pow_card_eq_one' (G := r.toMonoidHom.range) (x := ⟨_, σ, congr($e.symm σ)⟩)))
    (.of_map_of_injective (f := K.1.val) z Subtype.val_injective) eq)

theorem isIrreducible : Statement.IsIrreducible r := by
  obtain ⟨K, ρ, -, e⟩ := exists_factor r finite 0
  have := NumberField.of_module_finite F K
  refine fun V h => irreducible (large.mono fun _ => (fits_factor e).2) V ((AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)).forall.2 fun σ => ?_)
  rw [← MonoidHom.comp_apply, e]; exact h σ

theorem sizes : IsDihedral f ∨
    ∀ v : HeightOneSpectrum (𝓞 F), ¬v.asIdeal ∣ f.level → ‖f.α v + f.β v‖ ^ 2 ∈ ({0, 1, 2, 4, (3 + √5) / 2, (3 - √5) / 2} : Set ℝ) := by
  obtain ⟨K, ρ, -, e⟩ := exists_factor r finite 0
  have := NumberField.of_module_finite F K
  have all (v) (out) : Fits f ρ v := (fits_factor e).2 (every_prime finite large out)
  refine (dihedral_or_small (irreducible (large.mono fun _ => (fits_factor e).2))).imp (fun ⟨_, i, z⟩ => dihedral all i z) fun h v out => ?_
  obtain ⟨Q, _, _⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 K)
  obtain ⟨g, frob⟩ := exists_frob Q v.asIdeal
  obtain ⟨n, m, e⟩ := ((all v out Q g).2 frob).elim (h g _ _)
  exact six_sizes (ramanujan out).1 (ramanujan out).2 m e

end

theorem artinAtEveryPrime (h : ArtinRepresentations) : ArtinAtEveryPrime := fun F _ _ f a =>
  (h F f a).imp fun _ ⟨finite, large⟩ => ⟨finite, isIrreducible finite large, fun _ => every_prime finite large⟩

theorem finiteAtEveryPrime (h : ArtinRepresentations) : FiniteAtEveryPrime := fun F _ _ f a => by
  obtain ⟨r, finite, large⟩ := h F f a
  obtain ⟨K, ρ, -, e⟩ := exists_factor r finite 0
  have := NumberField.of_module_finite F K
  refine ⟨ρ.range, Set.finite_range ρ, fun v out => ?_⟩
  obtain ⟨Q, _, _⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 K)
  obtain ⟨g, frob⟩ := exists_frob Q v.asIdeal
  exact ⟨_, ⟨g, rfl⟩, charpoly_iff.2 (((fits_factor e).2 (every_prime finite large out) Q g).2 frob)⟩

theorem sixSizes (h : ArtinRepresentations) : SixSizes := fun F _ _ f a => (h F f a).elim fun _ h => sizes h.1 h.2

end FiniteCoverTheory.Forms.AllPrimesCuspForms
