import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MobiusNormalization.FunctionFieldClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.IntermediateStatements

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.PuncturedLineInertia AbsoluteGrothendieck.PuncturedLineInertia.In AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo IsPlaceOverPoint)
open AbsoluteGrothendieck.GenusZeroProLGluing (Can CanI Out)
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {d : Fin 3 → Option (Qb p)} {ζ : ℕ+ → Qb p}

def lb_eps (ζ : ℕ+ → Qb p) (k : ℕ) : Qb p := ζ ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos k⟩

theorem lb_eps_spec (h1 : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ))
    (h2 : ∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) : Eps p (lb_eps ζ) := fun k =>
  ⟨h1 _, h2 ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos k⟩ ⟨p, (Fact.out : p.Prime).pos⟩⟩

theorem lb_prim (h1 : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) (M : ℕ+) :
    IsPrimitiveRoot (cst p (ζ M)) (M : ℕ) := by
  rw [← algebraMap_eq_const]
  exact (h1 M).map_of_injective (algebraMap (Qb p) (RatFuncAlgClosure p)).injective

variable [Algebra (RatFunc ℚ_[p]) (RatFuncAlgClosure p)] [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) (RatFuncAlgClosure p)]

theorem lb_can (hd : Function.Injective d) (h : lb_Mob d (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X))
    (h1 : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) (h2 : ∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) (c : Fin 2) :
    ∃ (ν : Geo ℚ_[p] (RatFuncAlgClosure p)) (O : ValuationSubring (RatFuncAlgClosure p)), Can ℚ_[p] (fun M : ℕ+ => cst p (ζ M))
      (algebraMap ℚ_[p] (RatFuncAlgClosure p) ((![0, 1] : Fin 2 → ℚ_[p]) c)) (ν : RatFuncAlgClosure p ≃ₐ[RatFunc ℚ_[p]] RatFuncAlgClosure p) ∧
      ScalesUniformiserRootsAtPlace p (lb_eps ζ) O (d c.castSucc) (lb_phi hd h ν) := by
  have := isAlgClosure_ratFunc_of_mobius hd h
  obtain ⟨O, hO⟩ := ((w84_Nu p).2 (d c.castSucc)).1
  have hv : O.valuation (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X -
      algebraMap ℚ_[p] (RatFuncAlgClosure p) ((![0, 1] : Fin 2 → ℚ_[p]) c)) = O.valuation (un p (d c.castSucc)) := by
    fin_cases c
    · simpa using lb_z0 hd h hO
    · simpa using lb_z1 hd h hO
  have hA : IsPlaceOverPoint ℚ_[p] O (algebraMap ℚ_[p] (RatFuncAlgClosure p) ((![0, 1] : Fin 2 → ℚ_[p]) c)) :=
    ⟨isAlgebraic_algebraMap _, fun a => hO.1 _, by rw [ValuationSubring.mem_nonunits_iff, hv]; exact hO.2⟩
  obtain ⟨ν, hI, hν⟩ := AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.ge_can ℚ_[p] (RatFuncAlgClosure p) O _ (fun M : ℕ+ => cst p (ζ M)) hA (lb_prim h1)
    fun M N => by rw [← in_cst_pow, h2]
  refine ⟨⟨ν, hI.1⟩, O, ⟨O, hA, hI, hν⟩,
    lb_nu hO (ν := lb_phi hd h ⟨ν, hI.1⟩) hI.2 ?_ hv fun k r hr => hν ⟨p ^ k, _⟩ r hr⟩
  rw [lb_phi_apply, map_sub, AlgEquiv.commutes]
  exact congrArg _ (hI.1 _ hA.1)

theorem exists_canonicalGeneratorAtInfinity_mobius (hd : Function.Injective d) (h : lb_Mob d (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X))
    (h1 : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) (h2 : ∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) :
    ∃ (ν : Geo ℚ_[p] (RatFuncAlgClosure p)) (O : ValuationSubring (RatFuncAlgClosure p)), CanI ℚ_[p] (fun M : ℕ+ => cst p (ζ M))
      (ν : RatFuncAlgClosure p ≃ₐ[RatFunc ℚ_[p]] RatFuncAlgClosure p) ∧ ScalesUniformiserRootsAtPlace p (lb_eps ζ) O (d 2) (lb_phi hd h ν) := by
  have := isAlgClosure_ratFunc_of_mobius hd h
  obtain ⟨O, hO⟩ := ((w84_Nu p).2 (d 2)).1
  have hv := lb_z2 hd h hO
  have hX : algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X ∉ O := fun hm => by
    have h4 : algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X ≠ 0 := fun e => const_ne_mobiusCoord hd h 0 (lb_c0.trans e.symm)
    have h5 := mul_lt_one_of_lt_of_le (hv ▸ hO.2 : O.valuation (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X)⁻¹ < 1)
      ((O.valuation_le_one_iff _).2 hm)
    rw [← map_mul, inv_mul_cancel₀ h4, map_one] at h5
    exact lt_irrefl _ h5
  have hK : ∀ a : ℚ_[p], algebraMap ℚ_[p] (RatFuncAlgClosure p) a ∈ O := fun a => hO.1 _
  obtain ⟨ν, hI, hν⟩ := AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.exists_canonical_generator_at_infinity ℚ_[p] (RatFuncAlgClosure p) O (fun M : ℕ+ => cst p (ζ M)) ⟨hK, hX⟩ (lb_prim h1)
    fun M N => by rw [← in_cst_pow, h2]
  refine ⟨⟨ν, hI.1⟩, O, ⟨O, hK, hX, hI, hν⟩,
    lb_nu hO (ν := lb_phi hd h ⟨ν, hI.1⟩) hI.2 ?_ hv fun k r hr => hν ⟨p ^ k, _⟩ r hr⟩
  rw [lb_phi_apply, map_inv₀, AlgEquiv.commutes]
end

theorem lb_main (l : ℕ) [Fact l.Prime] : MobiusThreePointNormalization l := by
  intro F _ _ _ _ _ _ ρ x ζ hL h1 h2
  obtain ⟨d, π, ε, hP, hT⟩ := (isLine1_iff l ρ x).1 hL
  have hd := hP.1
  obtain ⟨t, h⟩ := exists_mobiusCoord_of_rational hd fun c a hc =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[l]) a).2 fun σ => (hT ⟨σ, Subgroup.mem_top _⟩).1 c a hc
  obtain ⟨i1, i2, rfl⟩ := lb_ex (lb_tr hd h)
  obtain ⟨u, hu⟩ := lb_mark l hP (lb_eps_spec h1 h2)
  let j : Qb l →ₐ[ℚ_[l]] RatFuncAlgClosure l := ⟨(algebraMap (RatFunc (Qb l)) (RatFuncAlgClosure l)).comp RatFunc.C, fun _ => rfl⟩
  refine ⟨u, RatFuncAlgClosure l, inferInstance, inferInstance, i1, i2, isAlgClosure_ratFunc_of_mobius hd h, j, π.comp (lb_phi hd h),
    hP.2.1.comp (lb_phi_cont hd h), hP.2.2.1.comp (lb_phi_surj hd h), ?_, fun σ => ?_, fun c => ?_, ?_⟩
  · rintro γ ⟨O, a, hA, ha, hI⟩
    obtain ⟨a, rfl⟩ := lb_alg.1 hA.1
    have hO : ∀ c : Qb l, cst l c ∈ O := fun c =>
      AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.ge_int_mem hA.2.1 (lb_alg.2 ⟨c, rfl⟩ : IsAlgebraic ℚ_[l] (cst l c)).isIntegral
    obtain ⟨e, he, hE⟩ := lb_out hd h hO (a := a)
      (by rintro rfl; exact ha 0 (by simpa using lb_c0)) (by rintro rfl; exact ha 1 (by simpa using lb_c1))
      ((O.mem_nonunits_iff).1 hA.2.2)
    exact LineKummerCharacters.unramified_of_isPi l hP e he O hE _ hI.2
  · obtain ⟨T, t1, t2, t3⟩ := (hT σ).2
    refine ⟨lb_psi h (σ := σ) ⟨t1, t2⟩, t2, fun γ γ' e => t3 _ _ fun z => ?_⟩
    rw [eq_mul_inv_iff_mul_eq] at e
    exact DFunLike.congr_fun e z
  · obtain ⟨ν, O, a1, a2⟩ := lb_can hd h h1 h2 c
    obtain ⟨f, y, b1, b2⟩ := hu _ O _ a2
    exact ⟨ν, f, y, a1, b1, b2⟩
  · obtain ⟨ν, O, a1, a2⟩ := exists_canonicalGeneratorAtInfinity_mobius hd h h1 h2
    obtain ⟨f, y, b1, b2⟩ := hu _ O _ a2
    exact ⟨ν, f, y, a1, b1, b2⟩

end
end AbsoluteGrothendieck.ThricePuncturedLine
