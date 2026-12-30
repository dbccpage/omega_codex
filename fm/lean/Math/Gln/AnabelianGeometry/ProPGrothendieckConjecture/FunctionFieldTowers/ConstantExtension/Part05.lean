import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
open scoped TensorProduct

theorem exists_injective_tensorProduct_ringHom {F F' K U : Type} [Field F] [Field F'] [Algebra F F'] [Field K] [Algebra F K] [Field U]
    (α : F' →+* U) (β : K →+* U) (h : ∀ c, β (algebraMap F K c) = α (algebraMap F F' c))
    (H : ∀ (n : ℕ) (z : Fin n → K), LinearIndependent F z → ∀ c : Fin n → F', ∑ i, α (c i) * β (z i) = 0 → ∀ i, c i = 0) :
    ∃ φ : F' ⊗[F] K →+* U, Function.Injective φ ∧ ∀ c z, φ (c ⊗ₜ z) = α c * β z := by
  let _ : Algebra F' U := α.toAlgebra
  let _ : Algebra F U := (α.comp (algebraMap F F')).toAlgebra
  have : IsScalarTower F F' U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let β' : K →ₐ[F] U := { β with commutes' := h }
  let φ : F' ⊗[F] K →ₐ[F'] U := Algebra.TensorProduct.lift (Algebra.ofId F' U) β' fun _ _ => Commute.all _ _
  have hφ : ∀ c z, φ (c ⊗ₜ z) = α c * β z := fun c z => Algebra.TensorProduct.lift_tmul _ _ _ _ _
  refine ⟨φ.toRingHom, ?_, hφ⟩
  let B := Module.Basis.ofVectorSpace F K
  refine LinearMap.injective_of_linearIndependent (f := φ.toLinearMap) (Algebra.TensorProduct.basis F' B).span_eq ?_
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  rw [← linearIndependent_equiv s.equivFin.symm, Fintype.linearIndependent_iff]
  intro c hc
  refine H _ (fun i => B (s.equivFin.symm i).1)
    (B.linearIndependent.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)) c ?_
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Algebra.TensorProduct.basis_apply, AlgHom.toLinearMap_apply, hφ, map_one, one_mul]
  rfl

theorem subfieldClosure_range_union_eq_top {F' K U : Type} [Field F'] [Field K] [Field U] [Algebra F' U] (J : K →+* U)
    (h : adjoin F' (Set.range J) = ⊤) : Subfield.closure (Set.range (algebraMap F' U) ∪ Set.range J) = ⊤ := by
  rw [← adjoin_toSubfield, h, top_toSubfield]

omit [CharZero k] [IsAlgClosed k] [CharZero k'] [IsAlgClosed k'] in
theorem constantExtension_map : ConstantExtensionMap k k' := by
  intro ι K U _ _ _ _ J hJ ι1 K1 U1 _ _ _ _ J1 hJ1 hι τ σ0 σ hτ hσ
  subst hι
  let _ : Algebra k k' := ι1.toAlgebra
  obtain ⟨φ1, i1, e1⟩ := exists_injective_tensorProduct_ringHom (F := k) (algebraMap k' U1) J1 hJ1.cst fun n z hz c hc =>
    Fintype.linearIndependent_iff.1 (hJ1.ld n z hz) c (by simpa only [Algebra.smul_def] using hc)
  obtain ⟨φ, i, e⟩ := exists_injective_tensorProduct_ringHom (F := k) ((algebraMap k' U).comp σ.toRingHom) (J.comp τ)
    (fun c => by
      change J (τ _) = algebraMap k' U (σ (ι1 c))
      rw [hτ, hJ.cst, hσ])
    fun n z hz c hc => by
      have hz' : LinearIndependent k fun i => τ (z i) := by
        rw [Fintype.linearIndependent_iff] at hz ⊢
        intro d hd j
        have := hz (fun i => σ0.symm (d i)) (τ.injective (by
          rw [map_zero, map_sum, ← hd]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, hτ, σ0.apply_symm_apply])) j
        simpa using this
      intro j
      have := Fintype.linearIndependent_iff.1 (hJ.ld n _ hz') (fun i => σ (c i))
        (by simp only [Algebra.smul_def]; exact hc) j
      simpa using this
  have hc := subfieldClosure_range_union_eq_top J1 hJ1.gen
  let _ : Algebra (k' ⊗[k] K1) U1 := φ1.toAlgebra
  have : IsDomain (k' ⊗[k] K1) := i1.isDomain φ1
  have : FaithfulSMul (k' ⊗[k] K1) U1 := (faithfulSMul_iff_algebraMap_injective _ _).2 i1
  have hle : Subring.closure (Set.range (algebraMap k' U1) ∪ Set.range J1) ≤ φ1.range := by
    rw [Subring.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨c ⊗ₜ 1, by simp [e1]⟩
    · exact ⟨1 ⊗ₜ z, by simp [e1]⟩
  have : IsFractionRing (k' ⊗[k] K1) U1 := IsFractionRing.of_field _ _ fun x => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 (hc ▸ Subfield.mem_top x)
    obtain ⟨y, rfl⟩ := hle hy
    obtain ⟨z, rfl⟩ := hle hz
    exact ⟨y, z, rfl⟩
  have hl : ∀ x, IsFractionRing.lift (K := U1) i (φ1 x) = φ x := fun x => IsFractionRing.lift_algebraMap i x
  refine existsUnique_of_exists_of_unique ⟨IsFractionRing.lift i, fun z => ?_, fun c => ?_⟩ ?_
  · simpa [e, e1] using hl (1 ⊗ₜ z)
  · simpa [e, e1] using hl (c ⊗ₜ 1)
  · rintro t1 t2 ⟨a1, b1⟩ ⟨a2, b2⟩
    refine RingHom.eq_of_eqOn_of_field_closure_eq_top hc ?_
    rintro _ (⟨c, rfl⟩ | ⟨z, rfl⟩)
    · rw [b1, b2]
    · rw [a1, a2]
end ProPGrothendieck
