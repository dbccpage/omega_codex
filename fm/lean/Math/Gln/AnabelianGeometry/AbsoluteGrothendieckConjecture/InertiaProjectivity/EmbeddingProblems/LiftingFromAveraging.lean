import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.CosetAveragingStatement
namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.InertiaProjectiveLifting

variable (p : ℕ) [Fact p.Prime]

theorem exists_isPrimitiveRoot_prime_Om : ∃ ζ : PadicAlgebraicClosure p, IsPrimitiveRoot ζ p := by
  have h := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgebraicClosure p) (p ^ 1)
  simpa using h

theorem zmod_unit_eq_one_of_pow_prime_pow (u : (ZMod p)ˣ) (k : ℕ) (hu : u ^ p ^ k = 1) : u = 1 := by
  have h1 : u ^ (p - 1) = 1 := ZMod.units_pow_card_sub_one_eq_one p u
  have hc : Nat.Coprime (p ^ k) (p - 1) := Nat.Coprime.pow_left k
    ((Nat.coprime_self_sub_right (Fact.out : p.Prime).one_le).2 (Nat.coprime_one_right p))
  have h2 := pow_gcd_eq_one.2 ⟨hu, h1⟩
  rwa [Nat.Coprime.gcd_eq_one hc, pow_one] at h2

theorem liftingAbelianPKernel_of_averaging (hAvg : AveragingOverCoprimeIndex) (hC : LiftingKernelOrderP p) : LiftingAbelianPKernel p := by
  intro H P' P _ _ _ q hH hq hker hab φ hφ
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_prime_Om p
  have : Finite P := Finite.of_surjective q hq
  have : CompactSpace H := compactSpace_openSubgroup_inertia p H hH
  let χ : H →* (ZMod p)ˣ := primitiveRootCharacter p hζ H
  let ψ : H →* P × (ZMod p)ˣ := φ.prod χ
  let S : Sylow p ψ.range := default
  let G₁ : Subgroup H := (S : Subgroup ψ.range).comap ψ.rangeRestrict
  have hpow : ∀ h ∈ G₁, ∃ k, φ h ^ p ^ k = 1 ∧ χ h ^ p ^ k = 1 := by
    intro h hh
    obtain ⟨k, hk⟩ := S.isPGroup' ⟨ψ.rangeRestrict h, hh⟩
    have h2 : ψ h ^ p ^ k = 1 :=
      congrArg (fun x : (S : Subgroup ψ.range) => ((x : ψ.range) : P × (ZMod p)ˣ)) hk
    exact ⟨k, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  have hG₁ : IsOpen (G₁ : Set H) := by
    have hle : φ.ker ⊓ χ.ker ≤ G₁ := by
      intro h hh
      have h1 : ψ.rangeRestrict h = 1 := Subtype.ext (Prod.ext hh.1 hh.2)
      show ψ.rangeRestrict h ∈ (S : Subgroup ψ.range)
      rw [h1]
      exact one_mem _
    exact Subgroup.isOpen_mono hle
      ((isOpen_ker_of_isLocallyConstant φ hφ).inter (primitiveRootCharacter_open p hζ H))
  have hidx : ¬ p ∣ G₁.index := by
    rw [Subgroup.index_comap_of_surjective _ ψ.rangeRestrict_surjective]
    exact S.not_dvd_index
  let H₁ : Subgroup (padicInertiaSubgroup p) := G₁.map H.subtype
  have hH₁ : IsOpen (H₁ : Set (padicInertiaSubgroup p)) := hH.isOpenMap_subtype_val _ hG₁
  have hle : H₁ ≤ H := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hmem : ∀ x : H₁, (⟨x.1, hle x.2⟩ : H) ∈ G₁ := by
    rintro ⟨_, x, hx, rfl⟩
    exact hx
  have hζ₁ : ζ ∈ InertiaFixedElements₂ p H₁ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, _, hk⟩ := hpow x hx
    exact (primitiveRootCharacter_one p hζ H x).1 (zmod_unit_eq_one_of_pow_prime_pow p _ k hk)
  let φ₀ : H₁ →* P := φ.comp (Subgroup.inclusion hle)
  have hφ₀ : IsLocallyConstant φ₀ :=
    hφ.comp_continuous (Continuous.subtype_mk continuous_subtype_val _)
  have hRp : IsPGroup p (G₁.map φ) := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨k, hk, _⟩ := hpow x hx
    exact ⟨k, Subtype.ext hk⟩
  obtain ⟨φ₁', hc, he⟩ := exists_lift_of_isPGroup_ker_image p hC H₁ ζ hH₁ hζ hζ₁ q hq hker φ₀ hφ₀ (G₁.map φ) hRp
    (fun x => ⟨_, hmem x, rfl⟩)
  let e : G₁ →* H₁ := H.subtype.subgroupMap G₁
  refine exists_lift_of_lift_coprime_index p hAvg q hq hker hab G₁ hG₁ hidx φ (φ₁'.comp e)
    (hc.comp_continuous
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
    (fun x => ?_)
  exact (he (e x)).trans (congrArg φ (Subtype.ext rfl))

theorem pGroupKernelLifting_of_averaging (hAvg : AveragingOverCoprimeIndex) : PGroupKernelLifting p := by
  intro hC H P' P _ _ _ q hH hq hker
  exact lifts_isPGroup_ker_of_abelian_ker p (liftingAbelianPKernel_of_averaging p hAvg hC) H hH _ P' P q rfl hq hker

end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
