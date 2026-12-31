import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.Embedding
open NumberField Filter Topology

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]

theorem norm_le_one (j : K →+* PadicAlgCl ℓ) (x : 𝓞 K) : ‖j x‖ ≤ 1 :=
  (Valuation.integer.integers (PadicAlgCl.valued ℓ).v).mem_of_integral
    (x.isIntegral_coe.map j.toIntAlgHom).tower_top

theorem norm_prime_lt_one : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] _), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem mem_iff_norm_lt_one [NumberField K] {j : K →+* PadicAlgCl ℓ} {v : Place K}
    (h : ∀ x ∈ v.asIdeal, ‖j x‖ < 1) (x : 𝓞 K) : x ∈ v.asIdeal ↔ ‖j x‖ < 1 := by
  refine ⟨h x, fun hx => by_contra fun hv => ?_⟩
  obtain ⟨y, z, hz, e⟩ := v.isMaximal.exists_inv hv
  have e' : j y * j x + j z = 1 := by simpa using congrArg (fun t : 𝓞 K => j t) e
  have h1 : ‖j y * j x‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one j y)).trans_lt hx
  simpa [e'] using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 (h z hz))

theorem exists_of_place [NumberField K] (v : Place K) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (j : K →+* PadicAlgCl ℓ), ∀ x ∈ v.asIdeal, ‖j x‖ < 1 := by
  obtain ⟨n, hn, α, hα⟩ : ∃ n ≠ 0, ∃ α, v.asIdeal ^ n = Ideal.span {α} := by
    obtain ⟨n, hn, h⟩ := (isOfFinOrder_of_finite
      (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)).exists_pow_eq_one
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at h
    exact ⟨n, hn.ne', h.1⟩
  obtain ⟨ℓ, hℓ, hd⟩ : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ (Algebra.norm ℤ α).natAbs := by
    refine Nat.exists_prime_and_dvd fun h => v.isPrime.ne_top ?_
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_eq_one_iff, ← hα] at h
    exact top_unique (h ▸ Ideal.pow_le_self hn)
  have := Fact.mk hℓ
  obtain ⟨j, hj⟩ : ∃ j : K →ₐ[ℚ] PadicAlgCl ℓ, ‖j α‖ < 1 := by
    by_contra! h
    have e := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ (PadicAlgCl ℓ) (α : K))
    rw [norm_prod, Finset.prod_eq_one fun j _ => le_antisymm (norm_le_one j.toRingHom α) (h j),
      ← Algebra.coe_norm_int, map_intCast, ← map_intCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)),
      norm_algebraMap'] at e
    exact (Padic.norm_intCast_lt_one_iff.2 (Int.natCast_dvd.2 hd)).ne e
  refine ⟨ℓ, this, j, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (hα ▸ Ideal.pow_mem_pow hx n)
  have e : ‖j x‖ ^ n = ‖j α‖ * ‖j y‖ := by simpa using congrArg (fun t : 𝓞 K => ‖j t‖) hy
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hn).1 <| e.trans_lt <|
    (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one j.toRingHom y)).trans_lt hj

theorem exists_extension (j : K →+* PadicAlgCl ℓ) :
    ∃ ι : AlgebraicClosure K →+* PadicAlgCl ℓ, ∀ x, ι (algebraMap K _ x) = j x :=
  letI := j.toAlgebra
  let ι : AlgebraicClosure K →ₐ[K] PadicAlgCl ℓ := IsAlgClosed.lift
  ⟨ι, ι.commutes⟩

theorem isLocallyConstant_apply (y : AlgebraicClosure K) :
    IsLocallyConstant fun σ : GaloisGroup K => σ y := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun σ => ⟨_, (stabilizer_isOpen_of_isIntegral
    (K := K) y).preimage (continuous_const (y := σ⁻¹).mul continuous_id), by simp, fun τ h => ?_⟩
  exact σ.symm_apply_eq.1 h

theorem isOpen_fixingSubgroup [NumberField K] (j : K →+* PadicAlgCl ℓ) :
    IsOpen (fixingSubgroup (GaloisGroup ℚ_[ℓ]) (Set.range j) : Set (GaloisGroup ℚ_[ℓ])) := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ K
  refine Subgroup.isOpen_mono (fun s hs => ?_)
    (stabilizer_isOpen_of_isIntegral (K := ℚ_[ℓ]) (j b.gen))
  rintro ⟨_, x, rfl⟩
  exact AlgHom.congr_fun (b.algHom_ext (f := (s.toRingHom.comp j).toRatAlgHom)
    (g := j.toRatAlgHom) hs) x

theorem exists_restriction {Ω : Type} [Field Ω] (ι : AlgebraicClosure K →+* Ω) (s : Ω ≃+* Ω)
    (hs : ∀ x : K, s (ι (algebraMap K _ x)) = ι (algebraMap K _ x)) :
    ∃ σ : GaloisGroup K, ∀ y, ι (σ y) = s (ι y) := by
  let _ := ι.toAlgebra
  let _ := (ι.comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) Ω := .of_algebraMap_eq' rfl
  exact ⟨_, (AlgEquiv.ofRingEquiv (R := K) (f := s) hs).restrictNormal_commutes (AlgebraicClosure K)⟩

theorem isClosed_compatible (ι : AlgebraicClosure K →+* PadicAlgCl ℓ) :
    IsClosed {z : GaloisGroup K × GaloisGroup ℚ_[ℓ] | ∀ y, ι (z.1 y) = z.2 (ι y)} := by
  have h (y) : IsClosed {z : GaloisGroup K × GaloisGroup ℚ_[ℓ] | ι (z.1 y) = z.2 (ι y)} :=
    isClosed_eq (((isLocallyConstant_apply y).comp ι).continuous.comp continuous_fst)
      ((isLocallyConstant_apply (ι y)).continuous.comp continuous_snd)
  convert isClosed_iInter h
  ext
  simp

theorem cyclotomicCharacter_eq {A B : Type} [Field A] [Field B] [IsAlgClosed A] [IsAlgClosed B]
    [CharZero B] (ι : A →+* B) {σ : A ≃+* A} {s : B ≃+* B} (h : ∀ y, ι (σ y) = s (ι y)) :
    cyclotomicCharacter A ℓ σ = cyclotomicCharacter B ℓ s := by
  have := ι.charZero
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ZMod.val_injective _ ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A (ℓ ^ n)
  have hζ' := hζ.map_of_injective ι.injective
  refine hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← cyclotomicCharacter.spec ℓ s _ hζ'.1, ← h, cyclotomicCharacter.spec ℓ σ _ hζ.1, map_pow]

theorem isometry_algEquiv (s : GaloisGroup ℚ_[ℓ]) : Isometry s :=
  AddMonoidHomClass.isometry_of_norm s fun x => (spectralNorm_eq_of_equiv s x).symm

theorem exists_continuous_extension (s : GaloisGroup ℚ_[ℓ]) :
    ∃ t : ℂ_[ℓ] ≃+* ℂ_[ℓ], Continuous t ∧ ∀ y : PadicAlgCl ℓ, t y = (s y : PadicAlgCl ℓ) :=
  ⟨UniformSpace.Completion.mapRingEquiv s.toRingEquiv (isometry_algEquiv s).continuous
    (isometry_algEquiv s.symm).continuous, UniformSpace.Completion.continuous_map,
    UniformSpace.Completion.map_coe (isometry_algEquiv s).uniformContinuous⟩

theorem map_algebraMap_of_continuous {t : ℂ_[ℓ] ≃+* ℂ_[ℓ]} (ht : Continuous t) (x : ℚ_[ℓ]) :
    t (algebraMap _ _ x) = algebraMap _ _ x :=
  (Padic.denseRange_ratCast ℓ).induction_on x
    (isClosed_eq (ht.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _))
    fun q => by rw [map_ratCast, map_ratCast]

theorem exists_restriction_of_continuous {t : ℂ_[ℓ] ≃+* ℂ_[ℓ]} (ht : Continuous t) :
    ∃ s : GaloisGroup ℚ_[ℓ], ∀ y : PadicAlgCl ℓ, t y = (s y : PadicAlgCl ℓ) :=
  (exists_restriction (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]) t
    (map_algebraMap_of_continuous ht)).imp fun _ h y => (h y).symm

theorem exists_factorization [NumberField K] (ι : AlgebraicClosure K →+* ℂ_[ℓ]) :
    ∃ ι' : AlgebraicClosure K →+* PadicAlgCl ℓ, ι = (algebraMap _ _).comp ι' := by
  have h (y) : ι y ∈ (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).range := by
    have hy : IsIntegral ℚ y := isIntegral_trans (A := K) y (Algebra.IsIntegral.isIntegral y)
    exact minpoly.mem_range_of_degree_eq_one _ _ <| IsAlgClosed.degree_eq_one_of_irreducible _ <|
      minpoly.irreducible (hy.map ι.toRatAlgHom).tower_top
  exact ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).rangeRestrictFieldEquiv.symm.toRingHom.comp
    (ι.codRestrict _ h), RingHom.ext fun y =>
    ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).rangeRestrictFieldEquiv_apply_symm_apply ⟨ι y, h y⟩).symm⟩

theorem denseRange_padicComplex {A : Type} [Field A] [IsAlgClosed A] (ι : A →+* ℂ_[ℓ]) :
    DenseRange ι := by
  let F := ι.fieldRange.topologicalClosure
  have hF : IsClosed (F : Set ℂ_[ℓ]) := isClosed_closure
  have hQ (x : ℚ_[ℓ]) : algebraMap _ ℂ_[ℓ] x ∈ F :=
    (Padic.denseRange_ratCast ℓ).induction_on x (hF.preimage (continuous_algebraMap _ _))
      fun q => by rw [map_ratCast]; exact SubfieldClass.ratCast_mem F q
  have : IsAlgClosed F := by
    let _ : NontriviallyNormedField F :=
      { (inferInstance : NormedField F) with
        non_trivial := by
          obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm ℚ_[ℓ]
          exact ⟨⟨_, hQ x⟩, hx.trans_eq (norm_algebraMap' ℂ_[ℓ] x).symm⟩ }
    have : CompleteSpace F := hF.completeSpace_coe
    let _ := (ι.codRestrict F fun y => subset_closure ⟨y, rfl⟩).toAlgebra
    refine IsAlgClosed.of_denseRange (K := A) fun x => closure_subtype.2 ?_
    rw [← Set.range_comp]
    exact x.2
  refine fun x => UniformSpace.Completion.induction_on x hF fun y => ?_
  have hy : IsIntegral F (algebraMap _ ℂ_[ℓ] y) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) y).map_of_comp_eq
      ((algebraMap ℚ_[ℓ] ℂ_[ℓ]).codRestrict F hQ) _ rfl
  obtain ⟨z, hz⟩ := minpoly.mem_range_of_degree_eq_one _ _ <|
    IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hy)
  rw [PadicComplex.coe_eq, ← hz]
  exact z.2

theorem denseRange {A : Type} [Field A] [IsAlgClosed A] (ι : A →+* PadicAlgCl ℓ) : DenseRange ι := by
  refine (UniformSpace.Completion.isUniformInducing_coe _).isInducing.dense_iff.2 fun x => ?_
  rw [← Set.range_comp]
  exact denseRange_padicComplex ((algebraMap _ _).comp ι) _

theorem algEquiv_ext (ι : AlgebraicClosure K →+* PadicAlgCl ℓ) {s t : GaloisGroup ℚ_[ℓ]}
    (h : ∀ y, s (ι y) = t (ι y)) : s = t :=
  DFunLike.coe_injective <| (denseRange ι).equalizer (isometry_algEquiv s).continuous
    (isometry_algEquiv t).continuous (funext h)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.Embedding
