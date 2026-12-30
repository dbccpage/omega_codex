import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
variable {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)

theorem mem_geometricGroup_iff_fixes_algebraic (s : Ω ≃ₐ[L] Ω) : s ∈ Ge L ↔ ∀ x, IsAlgebraic K x → s x = x := by
  rw [Ge, mem_fixingSubgroup_iff]; rfl

theorem geometricGroup_normal : (Ge L).Normal := ⟨fun x hx s => by
  rw [mem_geometricGroup_iff_fixes_algebraic] at hx ⊢
  intro y hy
  have : IsAlgebraic K (s⁻¹ y) := hy.algHom ((s⁻¹).restrictScalars K : Ω →ₐ[K] Ω)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hx _ this, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl⟩

theorem isGalois_of_isAlgClosed_of_isAlgebraic₂ [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] : IsGalois L Ω := by
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero L := algebraRat.charZero _
  infer_instance

theorem isClosed_geometricGroup [Algebra.IsAlgebraic L Ω] : IsClosed (Ge L : Set (Ω ≃ₐ[L] Ω)) := by
  have : (Ge L : Set (Ω ≃ₐ[L] Ω)) = ⋂ x ∈ {x : Ω | IsAlgebraic K x}, (MulAction.stabilizer (Ω ≃ₐ[L] Ω) x : Set _) := by
    ext s
    simp only [SetLike.mem_coe, mem_geometricGroup_iff_fixes_algebraic, Set.mem_iInter, Set.mem_ofPred_eq, MulAction.mem_stabilizer_iff]
    rfl
  rw [this]
  exact isClosed_biInter fun x _ => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral x)

theorem exists_continuous_conj_on_stableUnramifiedQuotient [CharZero K] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [T2Space Q] {C : Set (ValuationSubring L)} {p : ℕ}
    (hc : Cv L C) (h : Ge L →* Q) (hq : IsStableUnramifiedProPQuotient L C p h) (s : Ω ≃ₐ[L] Ω) :
    ∃ c : Q →* Q, Continuous c ∧ ∀ x y : Ge L, y.1 = s * x.1 * s⁻¹ → h y = c (h x) := by
  obtain ⟨h1, h2, -, h4⟩ := hq
  have := hc.2.2.2.1
  have := isGalois_of_isAlgClosed_of_isAlgebraic₂ L
  have := geometricGroup_normal L
  have : CompactSpace (Ge L) := isCompact_iff_compactSpace.1 (isClosed_geometricGroup L).isCompact
  let d : Ge L →* Ge L := (MulAut.conjNormal s : MulAut (Ge L))
  have hd : ∀ x, (d x).1 = s * x.1 * s⁻¹ := fun x => rfl
  have hk : h.ker ≤ (h.comp d).ker := by
    intro x hx
    obtain ⟨y, hy, e⟩ := h4.conj_mem _ (Subgroup.mem_map_of_mem _ hx) s
    have : d x = y := Subtype.ext e.symm
    show h (d x) = 1
    rw [this]; exact hy
  have hcd : Continuous d := by
    refine Continuous.subtype_mk (f := fun x : Ge L => s * x.1 * s⁻¹) ?_ _
    fun_prop
  let c : Q →* Q := h.liftOfRightInverse _ (Function.rightInverse_surjInv h2) ⟨_, hk⟩
  have e : ∀ x, c (h x) = h (d x) := fun x => h.liftOfRightInverse_comp_apply _ _ _ x
  refine ⟨c, ?_, fun x y hy => ?_⟩
  · rw [(h1.isClosedMap.isQuotientMap h1 h2).continuous_iff]
    exact (h1.comp hcd).congr fun x => (e x).symm
  · rw [e]; exact congrArg h (Subtype.ext hy)
end FinitelyGeneratedFields
end ProPGrothendieck
