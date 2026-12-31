import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteForm.CharacterNormalisedAtPlace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.GeometricIsomorphism.LocallyGeometric
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.PlaceOverThree

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology IntermediateField

theorem continuous_comp_algEquiv_apply {F L X : Type} [Field F] [Field L] [Algebra F L] [Algebra.IsIntegral F L] [TopologicalSpace X] (j : L → X) (x : L) :
    Continuous fun g : L ≃ₐ[F] L => j (g x) := by
  refine continuous_iff_continuousAt.2 fun g₀ => (continuousAt_const (y := j (g₀ x))).congr ?_
  have o := (stabilizer_isOpen_of_isIntegral (K := F) x).preimage (continuous_const_mul g₀⁻¹)
  filter_upwards [o.mem_nhds (show g₀ ∈ _ by simp)] with g hg
  have e : g₀⁻¹ (g x) = x := hg
  exact congrArg j ((congrArg g₀ e).symm.trans (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]))

theorem exists_image_eq_ringEquiv_apply_of_fixed {K k L : Type} [Field K] [Field k] [Field L] [Algebra K k] [IsAlgClosure K k] (ι : k →+* L) (h : L ≃+* L)
    (fx : ∀ c : K, h (ι (algebraMap K k c)) = ι (algebraMap K k c)) (y : k) : ∃ y', ι y' = h (ι y) := by
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have al : Algebra.IsAlgebraic K k := IsAlgClosure.isAlgebraic
  have i := (al.isAlgebraic y).isIntegral
  have e : (h : L →+* L).comp (ι.comp (algebraMap K k)) = ι.comp (algebraMap K k) := RingHom.ext fx
  have r : h (ι y) ∈ (((minpoly K y).map (algebraMap K k)).map ι).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (Polynomial.map_ne_zero (minpoly.ne_zero i))), Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, ← e]
    have := Polynomial.hom_eval₂ (minpoly K y) (ι.comp (algebraMap K k)) (h : L →+* L) (ι y)
    rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero, map_zero] at this
    exact this.symm
  rw [(IsAlgClosed.splits _).roots_map ι] at r
  obtain ⟨y', -, w⟩ := Multiset.mem_map.1 r
  exact ⟨y', w⟩

theorem exists_algEquiv_restrict_of_fixes_base₃ {K k L : Type} [Field K] [Field k] [Field L] [Algebra K k] [IsAlgClosure K k] (ι : k →+* L) (h : L ≃+* L)
    (fx : ∀ c : K, h (ι (algebraMap K k c)) = ι (algebraMap K k c)) : ∃ τ : k ≃ₐ[K] k, ∀ y, ι (τ y) = h (ι y) := by
  choose f hf using exists_image_eq_ringEquiv_apply_of_fixed ι h fx
  choose g hg using exists_image_eq_ringEquiv_apply_of_fixed ι h.symm fun c => h.symm_apply_eq.2 (fx c).symm
  exact ⟨{ toFun := f, invFun := g
           left_inv := fun y => ι.injective (by rw [hg, hf, h.symm_apply_apply])
           right_inv := fun y => ι.injective (by rw [hf, hg, h.apply_symm_apply])
           map_mul' := fun x y => ι.injective (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
           map_add' := fun x y => ι.injective (by rw [hf, map_add, map_add, map_add, hf, hf])
           commutes' := fun c => ι.injective (by rw [hf, fx]) }, hf⟩

section
variable {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} [Algebra.IsAlgebraic F Ω] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
theorem exists_continuous_action_algebraicClosure (ϖ : E →* (Ω ≃ₐ[F] Ω)) (c : Continuous ϖ) : ∃ r : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω), Continuous r ∧ ∀ e y, (r e y : Ω) = ϖ e y := by
  have mem : ∀ e (y : algebraicClosure K Ω), ϖ e y ∈ algebraicClosure K Ω := fun e y =>
    mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 y.2).algHom ((ϖ e).restrictScalars K).toAlgHom)
  let r : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω) := MonoidHom.mk' (fun e =>
    { toFun := fun y => ⟨ϖ e y, mem e y⟩
      invFun := fun y => ⟨ϖ e⁻¹ y, mem e⁻¹ y⟩
      left_inv := fun y => Subtype.ext (by
        show ϖ e⁻¹ (ϖ e y.1) = y.1
        rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply])
      right_inv := fun y => Subtype.ext (by
        show ϖ e (ϖ e⁻¹ y.1) = y.1
        rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply])
      map_mul' := fun x y => Subtype.ext (map_mul (ϖ e) x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add (ϖ e) x.1 y.1)
      commutes' := fun a => Subtype.ext (((ϖ e).restrictScalars K).commutes a) })
    fun a b => AlgEquiv.ext fun y => Subtype.ext (by
      show ϖ (a * b) y.1 = ϖ a (ϖ b y.1)
      rw [map_mul, AlgEquiv.mul_apply])
  refine ⟨r, TowerLocalElements.continuous_of_isOpen_point_stabilizers r fun y => ?_, fun _ _ => rfl⟩
  have : {e | r e y = y} = ϖ ⁻¹' {s | s y.1 = y.1} := Set.ext fun e => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [this]
  exact (isOpen_stabilizer_algEquiv F y.1).preimage c
end
theorem exists_match_on_fixingSubgroup {p : ℕ} [Fact p.Prime] {K Ω E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω]
    [Group E] [TopologicalSpace E] [CompactSpace E] (ϖ : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) (o : IsOpen (ϖ.range : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)))
    (r : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)) (cr : Continuous r) (hr : ∀ e y, (r e y : Ω) = ϖ e y) (ι : algebraicClosure K Ω →+* PadicAlgCl p)
    (fd : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c)))) :
    ∃ N : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] N ∧ ∀ h ∈ N.fixingSubgroup, ∃ e, ∀ y, ι (r e y) = h (ι y) := by
  have gal : IsGalois (adjoin K (A : Set Ω)) Ω := isGalois_of_isAlgClosed_of_charZero _
  obtain ⟨M, fM, sub⟩ := (krullTopology_mem_nhds_one_iff _ Ω _).1 (o.mem_nhds (one_mem ϖ.range))
  have fg : (M.restrictScalars K).FG := Birational₂.tw_fg ⟨A, rfl⟩ M (fun _ => Iff.rfl) ⊥ bot_le fun c => (⊥ : IntermediateField K Ω).algebraMap_mem c
  obtain ⟨K₁, -, f1, al⟩ := NumberFieldCase₂.W.exists_finiteDimensional_algebraic_subfield_of_fg fg
  have le : K₁ ≤ algebraicClosure K Ω := fun x hx => mem_algebraicClosure_iff.2
    ((Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨x, hx⟩ : K₁)).algHom K₁.val)
  let i₁ := IntermediateField.inclusion le
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule K K₁).FG)
  have f2 : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] ((fun s => ι (i₁ s)) '' (S : Set K₁))) :=
    have := (S.finite_toSet.image fun s => ι (i₁ s)).to_subtype
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let N₁ := adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))
  let N₂ := adjoin ℚ_[p] ((fun s => ι (i₁ s)) '' (S : Set K₁))
  have f3 : FiniteDimensional ℚ_[p] N₁ := fd
  have f4 : FiniteDimensional ℚ_[p] N₂ := f2
  have l1 : N₁ ≤ N₁ ⊔ N₂ := le_sup_left
  have l2 : N₂ ≤ N₁ ⊔ N₂ := le_sup_right
  refine ⟨N₁ ⊔ N₂, finiteDimensional_sup N₁ N₂, fun h hh => ?_⟩
  have hx := (mem_fixingSubgroup_iff _ h).1 hh
  obtain ⟨τ, hτ⟩ := exists_algEquiv_restrict_of_fixes_base₃ (K := K) ι h.toRingEquiv fun c => hx _ (l1 (subset_adjoin _ _ ⟨c, rfl⟩))
  have e2 : τ.toLinearMap ∘ₗ i₁.toLinearMap = i₁.toLinearMap := LinearMap.ext_on hS fun s m => ι.injective
    ((hτ _).trans (hx _ (l2 (subset_adjoin _ _ ⟨s, m, rfl⟩))))
  have gk : IsGalois K (algebraicClosure K Ω) := {}
  have cl := InfiniteGalois.fixingSubgroup_fixedField ⟨r.range, (isCompact_range cr).isClosed⟩
  have m : τ ∈ (fixedField r.range).fixingSubgroup := (mem_fixingSubgroup_iff _ _).2 fun y hy => by
    have yM : y.1 ∈ M := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup M]
      rintro ⟨g, hg⟩
      obtain ⟨e, rfl⟩ := sub hg
      exact (hr e y).symm.trans (congrArg Subtype.val (hy ⟨_, e, rfl⟩))
    exact DFunLike.congr_fun e2 ⟨y.1, al _ yM (mem_algebraicClosure_iff.1 y.2)⟩
  obtain ⟨e, he⟩ : τ ∈ r.range := (SetLike.ext_iff.1 cl τ).1 m
  exact ⟨e, fun y => by rw [he]; exact hτ y⟩
end ProPGrothendieck.SO.S
