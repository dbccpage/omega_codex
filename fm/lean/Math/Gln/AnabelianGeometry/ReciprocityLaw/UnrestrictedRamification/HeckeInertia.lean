import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.MultiplierStatements
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.CyclotomicFrobenius
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.LocalFields.PrimeOfEmbedding

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.Hecke
open NumberField Filter Weights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (cy jsW)

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem exists_units (δ : GaloisGroup K →ₜ* ℚ_[p]) :
    ∃ u : GaloisGroup K →* ℤ_[p]ˣ, Continuous u ∧ ∀ σ, δ σ = (u σ : ℤ_[p]) := by
  obtain ⟨C, hC⟩ := (isCompact_range (map_continuous δ)).isBounded.exists_norm_le
  have h (σ) : ‖δ σ‖ ≤ 1 := not_lt.1 fun h => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    exact hn.not_ge (by simpa using hC _ ⟨σ ^ n, rfl⟩)
  let f : GaloisGroup K →* ℤ_[p] :=
    { toFun σ := ⟨δ σ, h σ⟩
      map_one' := Subtype.ext (map_one δ)
      map_mul' σ τ := Subtype.ext (map_mul δ σ τ) }
  have hf : Continuous f := (map_continuous δ).subtype_mk _
  exact ⟨f.toHomUnits, Units.continuous_iff.2 ⟨hf, hf.comp continuous_inv⟩, fun _ => rfl⟩

theorem exists_local_inertia {ι : AlgebraicClosure K →+* PadicAlgCl p} {σ : GaloisGroup K}
    (hσ : σ ∈ (jsW p ι).inertia (GaloisGroup K)) : ∃ s : padicInertiaSubgroup p, ∀ y, ι (σ y) = s.1 (ι y) := by
  obtain ⟨s, hs⟩ : ∃ s : padicAbsGaloisGroup p, ∀ y, ι (σ y) = s (ι y) := by
    obtain ⟨z, hz, rfl⟩ := ProPGrothendieck.MeasureValuedCocycles.primeOfEmbedding_inertia_le_Dk p K ι hσ
    exact ⟨z.2, hz.1⟩
  refine ⟨⟨s, (IntermediateField.mem_fixingSubgroup_iff _ _).2 <|
    (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ_[p] s).2 ?_⟩, hs⟩
  rintro a ⟨m, hm, hpm, ha⟩
  have := NeZero.of_pos hm
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one ha
  obtain ⟨z, rfl, hz⟩ := ProPGrothendieck.MeasureValuedCocycles.exists_ringOfIntegers_coe_eq_rootOfUnity hm.ne' hζ.1
  have hmι : (m : 𝓞 (AlgebraicClosure K)) ∉ jsW p ι := by
    change ¬ ‖ι (algebraMap (𝓞 (AlgebraicClosure K)) _ m)‖ < 1
    rwa [map_natCast, map_natCast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      norm_algebraMap', Padic.norm_natCast_lt_one_iff]
  have hfix : σ z = z := congrArg RingOfIntegers.val <|
    ProPGrothendieck.MeasureValuedCocycles.rootOfUnity_eq_of_sub_mem_prime (ProPGrothendieck.MeasureValuedCocycles.primeOfEmbedding_isPrime₂ p ι) hm.ne' hmι (by rw [← smul_pow', hz, smul_one]) hz (hσ z)
  rw [AlgEquiv.smul_def, map_pow, ← hs, hfix]

theorem isOfFinOrder_of_mem_inertia (hp : p ≠ 2) {δ : GaloisGroup K →ₜ* ℚ_[p]}
    {u : GaloisGroup K →* ℤ_[p]ˣ} (hu : ∀ σ, δ σ = (u σ : ℤ_[p]))
    {ι : AlgebraicClosure K →+* PadicAlgCl p} {a : ℕ}
    (h : HasHodgeTateWeight δ ((algebraMap _ _).comp ι) a) {σ : GaloisGroup K}
    (hσ : σ ∈ (jsW p ι).inertia (GaloisGroup K)) : IsOfFinOrder (cy p K _ σ ^ a / u σ) := by
  let θ : GaloisGroup K →* ℤ_[p]ˣ := cy p K _ ^ a / u
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨U, hU, h⟩ := mem_comap.1 h
  obtain ⟨F, _, hF⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  have : NumberField F := .of_module_finite K F
  let G := (fixingSubgroup (padicAbsGaloisGroup p) (Set.range (ι.comp (algebraMap F _)))).subgroupOf (padicInertiaSubgroup p)
  have key : ∀ s ∈ G, ∃ g : GaloisGroup K, (∀ y, ι (g y) = s.1 (ι y)) ∧
      s • z = algebraMap ℚ_[p] ℂ_[p] (θ g : ℤ_[p]) * z := fun s hs => by
    have hsF (x : F) : s.1 (ι x) = ι x := hs ⟨_, x, rfl⟩
    obtain ⟨g, hg⟩ := Embedding.exists_restriction ι s.1.toRingEquiv fun x => hsF (algebraMap K F x)
    have hgz : algebraMap ℚ_[p] ℂ_[p] (δ g) * s • z =
        algebraMap ℚ_[p] ℂ_[p] (cy p K _ g : ℤ_[p]) ^ a * z :=
      @h ⟨(g, MulSemiringAction.toRingEquiv _ ℂ_[p] s.1), galoisExtendCompletion_continuous s.1, fun y =>
        (galoisExtendCompletion_coe s.1 (ι y)).trans (congrArg _ (hg y).symm)⟩
        (hF fun x => ι.injective ((hg x).trans (hsF x)))
    have hθ : u g * θ g = cy p K _ g ^ a := mul_div_cancel _ _
    refine ⟨g, hg, (((Group.isUnit g).map δ).map (algebraMap ℚ_[p] ℂ_[p])).mul_left_cancel ?_⟩
    rw [hgz, hu, ← mul_assoc, ← map_mul, ← PadicInt.coe_mul, ← Units.val_mul, hθ]
    simp
  choose! g hg hgz using key
  obtain ⟨H, hH, hHG, hθ⟩ := AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm.adm_main p hp G (fun s => θ (g s)) z
    ((Embedding.isOpen_fixingSubgroup _).preimage continuous_subtype_val) hz hgz
  obtain ⟨s, hs⟩ := exists_local_inertia hσ
  have := H.quotient_finite_of_isOpen hH
  obtain ⟨n, hn, -, hsn⟩ := H.exists_pow_mem_of_index_ne_zero H.index_ne_zero_of_finite s
  have hpow : σ ^ n = g (s ^ n) := AlgEquiv.ext fun y => ι.injective <| by
    rw [hg _ (hHG hsn), Subgroup.coe_pow, AlgEquiv.coe_pow, AlgEquiv.coe_pow]
    exact Function.Semiconj.iterate_right hs n y
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, (map_pow θ σ n).symm.trans ?_⟩
  exact hpow ▸ Units.ext (hθ _ hsn)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.Hecke
