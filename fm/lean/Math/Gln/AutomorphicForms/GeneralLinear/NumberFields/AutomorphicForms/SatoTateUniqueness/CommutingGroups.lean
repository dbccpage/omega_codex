import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Steps

open Matrix Function Module

noncomputable section
namespace GeneralLinearForms.Unique.Image
namespace TwoP
variable {d : ℕ}

theorem irr {s : Set (unitaryGroup (Fin d) ℂ)} (hs : ∀ g ∈ s, g⁻¹ ∈ s) (h : IrrOn s (ContinuousMonoidHom.id (unitaryGroup (Fin d) ℂ)))
    (V : Submodule ℂ (Fin d → ℂ)) (hV : ∀ g ∈ s, ∀ v ∈ V, g.1 *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := V.comap (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).toLinearMap
  let T := toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  let P := W.starProjection
  have a (g) (hg : g ∈ s) : P * T g.1 * P = T g.1 * P := by
    ext1 x
    exact Submodule.starProjection_eq_self_iff.2 (hV g hg _ (W.starProjection_apply_mem x))
  have t : star P = P := (isSelfAdjoint_starProjection W).star_eq
  obtain ⟨c, hc⟩ := h.2 (T.symm P) fun g hg => EquivLike.injective T (by
    have := congrArg star (a g⁻¹ (hs g hg))
    rw [show (g⁻¹).1 = star g.1 from rfl, map_star] at this
    simp only [star_mul, star_star, t, ← mul_assoc] at this
    simp only [map_mul, StarAlgEquiv.apply_symm_apply]
    exact this.symm.trans (a g hg))
  have e : P = c • 1 := by rw [← T.apply_symm_apply P, hc]; simp
  by_cases z : c = 0
  · refine .inl (eq_bot_iff.2 fun x hx => ?_)
    have : P (WithLp.toLp 2 x) = WithLp.toLp 2 x := Submodule.starProjection_eq_self_iff.2 hx
    rw [e, z] at this
    simpa using this.symm
  · refine .inr (eq_top_iff.2 fun x _ => ?_)
    have : P (WithLp.toLp 2 x) ∈ W := W.starProjection_apply_mem _
    rw [e] at this
    exact (V.smul_mem_iff z).1 this

theorem scal {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] End ℂ E)
    (L1 : L 1 = 1) (Lm : ∀ x y, L (x * y) = L x * L y) (N : Subgroup (unitaryGroup (Fin d) ℂ)) (W : Submodule ℂ E)
    (hW : ∀ g ∈ N, ∀ w ∈ W, L g.1 w ∈ W) : Scal N (finrank ℂ W) := by
  obtain ⟨π, hπ⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have p (w : W) : π w.1 = w := LinearMap.congr_fun hπ w
  let C : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] End ℂ W :=
    { toFun := fun x => π ∘ₗ L x ∘ₗ W.subtype
      map_add' := fun x y => by ext1 w; simp
      map_smul' := fun c x => by ext1 w; simp }
  have C1 : C 1 = 1 := by ext1 w; simpa [C, L1] using p w
  let b := finBasis ℂ W
  let B := (LinearMap.toMatrix b b).toLinearMap ∘ₗ C
  have cB : Continuous B := B.continuous_of_finiteDimensional
  have dB (x) : (B x).det = LinearMap.det (C x) := LinearMap.det_toMatrix b _
  let D : N →* ℂ :=
    { toFun := fun g => LinearMap.det (C g.1.1)
      map_one' := by simp [C1]
      map_mul' := fun g h => by
        rw [← map_mul]
        congr 1
        ext1 w
        have := congrArg Subtype.val (p ⟨_, hW h.1 h.2 w.1 w.2⟩)
        simp only at this
        simp [C, Lm, this] }
  have cl : IsClosed {x : unitaryGroup (Fin d) ℂ | (B x.1).det = 1} := isClosed_eq (cB.comp continuous_subtype_val).matrix_det continuous_const
  have sub : ((⁅N, N⁆ : Subgroup _) : Set (unitaryGroup (Fin d) ℂ)) ⊆ {x | (B x.1).det = 1} := by
    rw [← Subgroup.map_subtype_commutator]
    rintro _ ⟨g, hg, rfl⟩
    exact (dB _).trans (congrArg Units.val (Abelianization.commutator_subset_ker D.toHomUnits hg))
  intro x hx ζ e
  have : (B x.1).det = 1 := cl.closure_subset_iff.2 sub hx
  rw [dB, e, map_smul, C1, LinearMap.det_smul] at this
  simpa using this

theorem dim {R V : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V] [FiniteDimensional ℂ V]
    (U : Submodule R V) [IsSimpleModule R U] (h : isotypicComponent R V U = ⊤) : finrank ℂ V = finrank ℂ U * finrank ℂ (U →ₗ[R] V) := by
  have : Module.Finite R V := .of_restrictScalars_finite ℂ R V
  have : IsSemisimpleModule R V := .congr (M := isotypicComponent R V U) (LinearEquiv.ofTop _ h).symm
  have : FiniteDimensional ℂ U := .of_injective (U.subtype.restrictScalars ℂ) U.subtype_injective
  obtain ⟨n, ⟨e⟩⟩ := (IsIsotypicOfType.of_isotypicComponent_eq_top h).linearEquiv_fun
  have one : finrank ℂ (End R U) = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap ℂ (End R U)) (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ)).finrank_eq, finrank_self]
  have : FiniteDimensional ℂ (End R U) := .of_finrank_eq_succ one
  let f : (U →ₗ[R] V) ≃ₗ[ℂ] (Fin n → End R U) :=
    { toFun := fun φ i => LinearMap.proj i ∘ₗ e.toLinearMap ∘ₗ φ
      invFun := fun ψ => e.symm.toLinearMap ∘ₗ LinearMap.pi ψ
      map_add' := fun x y => by ext1 i; ext1 u; simp
      map_smul' := fun c x => by ext1 i; ext1 u; exact congrFun ((e.restrictScalars ℂ).map_smul c (x u)) i
      left_inv := fun φ => by ext1 u; exact e.symm_apply_apply (φ u)
      right_inv := fun ψ => by ext1 i; ext1 u; simp }
  rw [f.finrank_eq, (e.restrictScalars ℂ).finrank_eq, finrank_pi_fintype, finrank_pi_fintype]
  simp [one, mul_comm]

theorem hom {R : Type} [Ring R] [Algebra ℂ R] [Module R (Fin d → ℂ)] [IsScalarTower ℂ R (Fin d → ℂ)] (U : Submodule R (Fin d → ℂ))
    (N : Subgroup (unitaryGroup (Fin d) ℂ)) (l : ∀ y ∈ N, (Fin d → ℂ) →ₗ[R] (Fin d → ℂ)) (hl : ∀ y hy v, l y hy v = toLin' y.1 v) :
    Scal N (finrank ℂ (U →ₗ[R] (Fin d → ℂ))) := by
  have : FiniteDimensional ℂ U := .of_injective (U.subtype.restrictScalars ℂ) U.subtype_injective
  let j := LinearMap.restrictScalarsₗ ℂ R U (Fin d → ℂ) ℂ
  rw [← LinearMap.finrank_range_of_inj (f := j) (LinearMap.restrictScalars_injective _)]
  refine scal (LinearMap.llcomp ℂ U (Fin d → ℂ) (Fin d → ℂ) ∘ₗ toLin'.toLinearMap) ?_ ?_ N _ ?_
  · ext1 φ; ext1 u; simp
  · intro x y; ext1 φ; ext1 u; simp
  · rintro g hg _ ⟨φ, rfl⟩
    exact ⟨l g hg ∘ₗ φ, LinearMap.ext fun u => hl g hg _⟩

end TwoP
open _root_.GeneralLinearForms.Unique.Image.TwoP

theorem s_two : St_two := by
  intro e N₁ N₂ c h
  let R : Subalgebra ℂ (End ℂ (Fin e → ℂ)) := Subalgebra.centralizer ℂ {f | ∃ y ∈ N₂, toLin' y.1 = f}
  have m (x) (hx : x ∈ N₁) : toLin' x.1 ∈ R := by
    rintro _ ⟨y, hy, rfl⟩
    have : y.1 * x.1 = x.1 * y.1 := congrArg Subtype.val (c x hx y hy).eq.symm
    simp only [End.mul_eq_comp, ← toLin'_mul, this]
  let l (y : unitaryGroup (Fin e) ℂ) (hy : y ∈ N₂) : (Fin e → ℂ) →ₗ[R] (Fin e → ℂ) :=
    { toFun := toLin' y.1
      map_add' := map_add _
      map_smul' := fun r v => LinearMap.congr_fun (r.2 _ ⟨y, hy, rfl⟩) v }
  have : Nonempty (Fin e) := ⟨⟨0, h.1⟩⟩
  have : IsArtinian R (Fin e → ℂ) := isArtinian_of_tower ℂ inferInstance
  obtain ⟨U, hU⟩ := IsAtomic.exists_atom (Submodule R (Fin e → ℂ))
  have : IsSimpleModule R U := isSimpleModule_iff_isAtom.2 hU
  have top : isotypicComponent R (Fin e → ℂ) U = ⊤ := by
    rcases irr (fun g hg => hg.imp inv_mem inv_mem) h ((isotypicComponent R (Fin e → ℂ) U).restrictScalars ℂ) (by
      rintro g (hg | hg) v hv
      · exact (isotypicComponent R (Fin e → ℂ) U).smul_mem ⟨_, m g hg⟩ hv
      · exact LinearMap.le_comap_isotypicComponent U (l g hg) hv) with k | k
    · exact absurd ((Submodule.restrictScalars_eq_bot_iff _ _ _).1 k) (bot_lt_isotypicComponent U).ne'
    · exact (Submodule.restrictScalars_eq_top_iff _ _ _).1 k
  refine ⟨finrank ℂ U, finrank ℂ (U →ₗ[R] (Fin e → ℂ)), by simpa using dim U top, ?_, ?_⟩
  · exact scal toLin'.toLinearMap toLin'_one toLin'_mul N₁ (U.restrictScalars ℂ) fun g hg w hw => U.smul_mem ⟨_, m g hg⟩ hw
  · exact hom U N₂ l fun _ _ _ => rfl

end GeneralLinearForms.Unique.Image
