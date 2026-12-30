import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.GeometricGaloisGroup

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂

theorem exists_padic_field (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[p] E), (⊤ : IntermediateField ℚ_[p] E).FG ∧ Nonempty (K →+* E) := by
  let f : K →ₐ[ℚ] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift
  let b := Module.finBasis ℚ K
  let E := IntermediateField.adjoin ℚ_[p] (Set.range fun i => f (b i))
  have : FiniteDimensional ℚ_[p] E := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E, inferInstance, inferInstance, IntermediateField.fg_of_noetherian _, ⟨f.toRingHom.codRestrict E fun x => ?_⟩⟩
  rw [← b.sum_repr x, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem E _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)

variable {K F Y : Type} [Field K] [Field F] [Algebra K F] [Field Y] [Algebra K Y] {S : Set (ValuationSubring Y)}

theorem exists_generators (hY : IsCurve K Y) (hS : S.Finite) (hp : ∀ v ∈ S, IsPlace K v) :
    ∃ A : Finset (AlgebraicClosure Y), img K Y = IntermediateField.adjoin K (A : Set (AlgebraicClosure Y)) ∧
      ∀ V : ValuationSubring (AlgebraicClosure Y), (∀ c, algebraMap K _ c ∈ V) → (A : Set (AlgebraicClosure Y)) ⊆ V →
        ∀ s : AlgebraicClosure Y ≃ₐ[img K Y] AlgebraicClosure Y, (∀ x ∈ V, V.valuation (s x - x) < 1) → resPi K Y S s = 1 := by
  classical
  obtain ⟨A, hA⟩ := hY.fg_img
  have h (v : S) : ∃ y, y ∉ v.1 := by
    by_contra! h
    exact (hp v v.2).ne (top_le_iff.1 fun y _ => h y)
  choose y hy using h
  have := hS.fintype
  refine ⟨A ∪ Finset.univ.image fun v => algebraMap Y _ (y v), le_antisymm (hA ▸ IntermediateField.adjoin.mono _ _ _ (by simp))
    (IntermediateField.adjoin_le_iff.2 fun x hx => ?_), fun V hK hV s hs => ?_⟩
  · rcases Finset.mem_union.1 hx with hx | hx
    · exact hA ▸ IntermediateField.subset_adjoin _ _ hx
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨y v, rfl⟩
  · by_cases h : V = ⊤
    · subst h
      rw [show s = 1 from AlgEquiv.ext fun x => sub_eq_zero.1 (((ValuationSubring.mem_nonunits_iff_or _).1
        ((ValuationSubring.mem_nonunits_iff _).2 (hs x (ValuationSubring.mem_top x)))).resolve_right
          fun h => h (ValuationSubring.mem_top _)), map_one]
    · exact resPi_eq_one ⟨h, hK⟩ (fun hv => hy ⟨_, hv⟩ (hV (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))) hs

variable (ι : AlgebraicClosure K →ₐ[K] unr K F ∅) (ι' : AlgebraicClosure K →ₐ[K] unr K Y S) (α : FundamentalGroupOutside K Y S →* FundamentalGroupOutside K F ∅)

theorem constEquiv_trans_equivariant (h : ∀ γ a b, γ (ι' a) = ι' b → α γ (ι a) = ι b) (s : AlgebraicClosure Y ≃ₐ[img K Y] AlgebraicClosure Y)
    (t : AlgebraicClosure F ≃ₐ[img K F] AlgebraicClosure F) (hst : α (resPi K Y S s) = resPi K F ∅ t)
    (x y : algebraicClosure K (AlgebraicClosure F)) (hy : y.1 = t x.1) :
    ((constEquiv ι).symm.trans (constEquiv ι') y).1 = s ((constEquiv ι).symm.trans (constEquiv ι') x).1 := by
  obtain ⟨a, rfl⟩ := (constEquiv ι).surjective x
  have h1 := ι_pr ι' (resPi K Y S s) a
  have h2 := h _ _ _ h1.symm
  rw [hst] at h2
  have h3 : y = constEquiv ι (pr Y ι' (resPi K Y S s) a) :=
    Subtype.ext (hy.trans ((coe_resPi t (ι a)).symm.trans (congrArg Subtype.val h2)))
  simp only [h3, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, coe_constEquiv]
  rw [h1, coe_resPi]

theorem exists_equivariant (θ : AlgebraicClosure F →ₐ[K] AlgebraicClosure Y) (hθ : ∀ z : img K F, θ z ∈ img K Y)
    (h : ∀ (s : AlgebraicClosure Y ≃ₐ[img K Y] AlgebraicClosure Y) (t : AlgebraicClosure F ≃ₐ[img K F] AlgebraicClosure F),
      (∀ x, θ (t x) = s (θ x)) → resPi K F ∅ t = α (resPi K Y S s)) :
    ∃ φ : unr K F ∅ →ₐ[K] unr K Y S, ∀ γ x, φ (α γ x) = γ (φ x) := by
  have key (s : AlgebraicClosure Y ≃ₐ[img K Y] AlgebraicClosure Y) (x : unr K F ∅) : θ (α (resPi K Y S s) x).1 = s (θ x.1) := by
    let : Algebra (AlgebraicClosure F) (AlgebraicClosure Y) := θ.toRingHom.toAlgebra
    let : Algebra F (AlgebraicClosure Y) := (θ.toRingHom.comp (algebraMap F _)).toAlgebra
    have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure Y) := .of_algebraMap_eq fun _ => rfl
    let s' : AlgebraicClosure Y ≃ₐ[F] AlgebraicClosure Y := conj (.refl _) s fun b => s.commutes ⟨_, hθ ⟨_, b, rfl⟩⟩
    have ht (x) : θ (toImg K (s'.restrictNormal (AlgebraicClosure F)) x) = s (θ x) := s'.restrictNormal_commutes _ x
    rw [← h s _ ht, coe_resPi, ht]
  refine ⟨(θ.comp ((unr K F ∅).val.restrictScalars K)).codRestrict ((unr K Y S).toSubalgebra.restrictScalars K) fun x =>
    (mem_unr_iff K Y S _).2 fun w σ hw hS hσ => ?_, fun γ x => ?_⟩
  · have := key (toImg K σ) x
    rw [resPi_eq_one hw hS fun y hy => w.mem_nonunits_iff.1 (hσ.2 y hy), map_one] at this
    exact this.symm
  · obtain ⟨s, rfl⟩ := resPi_surjective γ
    refine Subtype.ext ((key s x).trans ?_)
    rw [coe_resPi]; rfl

end SectionsAndComplements.FunctionField₂
