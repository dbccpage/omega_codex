import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Existence.Ramification

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory
open scoped Classical IsMulCommutative

variable {K : Type} [Field K] [NumberField K]

theorem IsRayCharacter.exists_injective_galoisCharacter (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ) (hχ : IsRayCharacter m χ) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsAbelianGalois K M)
      (ψ : Gal(M/K) →* ℂˣ), Function.Injective ψ ∧ ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m →
        Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal ∧ ∀ σ : Gal(M/K), IsFrobeniusAbove v σ → ψ σ = χ v := by
  obtain ⟨M, _, _, _, _, _, ψ, hi, h⟩ := IsGaloisCofinitely.exists_isCyclic χ (IsRayCharacter.isGaloisCofinitely m hm χ hχ)
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, ψ, hi, fun v hv => ?_⟩
  have hu := isUnramifiedIn_of_matchesCofinitely m hm χ hχ ψ hi h v hv
  exact ⟨hu, fun σ hσ => MatchesCofinitely.apply_eq_of_isRayCharacter m hm χ hχ ψ h v hv hu σ hσ⟩

theorem exists_galoisCharacter_of_isRayCharacter (K : Type) [Field K] [NumberField K] (m : Ideal (𝓞 K))
    (χ : NonzeroPrime K → ℂˣ) : m ≠ ⊥ → IsRayCharacter m χ →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (ψ : Gal(L/K) →* ℂˣ), ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m →
        Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ ∀ σ : Gal(L/K), IsFrobeniusAbove v σ → ψ σ = χ v := by
  intro hm hχ
  obtain ⟨M, _, _, _, _, ψ, -, h⟩ := IsRayCharacter.exists_injective_galoisCharacter m hm χ hχ
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, ψ, h⟩

example : HeckeToGaloisStatement := exists_galoisCharacter_of_isRayCharacter

theorem existence_theorem (K : Type) [Field K] [NumberField K] (m : Ideal (𝓞 K)) (H : Subgroup (IdealGroup K)) :
    m ≠ ⊥ → rayIdeals m ≤ H → H ≤ coprimeIdeals m →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsAbelianGalois K L),
      (∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) ∧
      (coprimeIdeals m).map (artinMap L) = ⊤ ∧ (artinMap L).ker ⊓ coprimeIdeals m = H ∧ normGroup L m ≤ H := by
  intro hm hP hH
  let H' : Subgroup (coprimeIdeals m) := H.subgroupOf (coprimeIdeals m)
  have : H'.FiniteIndex := ⟨fun e => relIndex_rayIdeals_ne_zero m hm
    (Nat.eq_zero_of_zero_dvd (e ▸ Subgroup.relIndex_dvd_of_le_left (coprimeIdeals m) hP))⟩
  have : Finite (coprimeIdeals m ⧸ H') := Subgroup.finite_quotient_of_finiteIndex
  have : NeZero (Monoid.exponent (coprimeIdeals m ⧸ H') : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  choose c hc using fun φ : coprimeIdeals m ⧸ H' →* ℂˣ => exists_idealLift_eq (φ.comp (QuotientGroup.mk' H'))
  replace hc : ∀ φ d hd, idealLift (c φ) d = φ (QuotientGroup.mk ⟨d, hd⟩) := hc
  have hray : ∀ φ, IsRayCharacter m (c φ) := fun φ d hd => by
    rw [MonoidHom.mem_ker, hc φ d (hH (hP hd)),
      (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 (hP hd)), map_one]
  choose M iF iN iA iG ψ hψ hv using fun φ => IsRayCharacter.exists_injective_galoisCharacter m hm (c φ) (hray φ)
  obtain ⟨L, _, _, _, _, f, hsep⟩ := exists_isAbelianGalois_compositum (K := K) M
  let : ∀ φ, Algebra (M φ) L := fun φ => (f φ).toRingHom.toAlgebra
  have : ∀ φ, IsScalarTower K (M φ) L := fun φ =>
    IsScalarTower.of_algebraMap_eq fun y => ((f φ).commutes y).symm
  have hres : ∀ σ : Gal(L/K), (∀ φ, σ.restrictNormal (M φ) = 1) → σ = 1 := fun σ h =>
    hsep σ fun φ x => by
      have e := AlgEquiv.restrictNormal_commutes σ (M φ) x
      rw [h φ] at e
      exact e.symm
  have hr : UnramifiedOutside L m := by
    intro v hvm
    obtain ⟨w, rfl⟩ := exists_under_eq (L := L) v
    rw [isUnramifiedIn_under_iff_inertia_eq_bot, Subgroup.eq_bot_iff_forall]
    exact fun σ hσ => hres σ fun φ => restrictNormal_eq_one_of_mem_inertia w σ hσ (hv φ _ hvm).1
  have hart : ∀ φ (d : IdealGroup K) (hd : d ∈ coprimeIdeals m),
      ψ φ ((artinMap L d).restrictNormal (M φ)) = φ (QuotientGroup.mk ⟨d, hd⟩) := by
    intro φ d hd
    rw [← hc φ d hd]
    refine map_eq_of_mem_coprimeIdeals ((ψ φ).comp ((AlgEquiv.restrictNormalHom (M φ)).comp (artinMap L))) _ m
      (fun v hvm => ?_) d hd
    rw [idealLift_ofPrime]
    exact (hv φ v hvm).2 _ (IsFrobeniusAbove.restrictNormal v _ (artinMap_ofPrime (L := L) v ▸ isFrobeniusAbove_frobeniusElement v))
  have hker : (artinMap L).ker ⊓ coprimeIdeals m = H := by
    ext d
    refine ⟨fun ⟨h1, hd⟩ => ?_, fun hd => ⟨hres _ fun φ => hψ φ ?_, hH hd⟩⟩
    · by_contra hn
      have : (QuotientGroup.mk ⟨d, hd⟩ : coprimeIdeals m ⧸ H') ≠ 1 := fun e =>
        hn (Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 e))
      obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ this
      apply hφ
      rw [← hart φ d hd, MonoidHom.mem_ker.1 h1]
      exact (congrArg (ψ φ) (map_one (AlgEquiv.restrictNormalHom (M φ)))).trans (map_one _)
    · rw [hart φ d (hH hd), (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hd), map_one,
        map_one]
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hr, map_artinMap_coprimeIdeals m hm, hker, sup_le hP ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  rw [← hker]
  exact ⟨map_idealNorm_le_ker_artinMap m hr ⟨d, hd, rfl⟩, idealNorm_mem_coprimeIdeals m d hd⟩

example : ExistenceStatement := existence_theorem

end ClassFieldTheory
