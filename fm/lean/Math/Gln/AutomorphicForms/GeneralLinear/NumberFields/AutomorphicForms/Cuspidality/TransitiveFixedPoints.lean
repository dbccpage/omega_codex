import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Steps
open MulAction Matrix
open SteinbergRankThree.Full.Input (Mean)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Cuspidal.PrimeDeg
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted
section
variable {Γ : Type} (X : Type) [Group Γ] [MulAction Γ X]
def fx (σ : Γ) : ℕ := Nat.card (fixedBy X σ)

theorem fixedPointCount_of_normal_stabilizer [IsPretransitive Γ X] (x : X) (C : Subgroup Γ) (hC : C.Normal) (h : ∀ σ, σ • x = x ↔ σ ∈ C) (σ : Γ) : fx X σ = if σ ∈ C then Nat.card X else 0 := by
  have : ∀ y, y ∈ fixedBy X σ ↔ σ ∈ C := fun y => by
    obtain ⟨τ, rfl⟩ := exists_smul_eq Γ x y
    rw [mem_fixedBy, ← inv_smul_eq_iff, smul_smul, smul_smul, h, hC.mem_comm_iff]; simp
  unfold fx
  split_ifs with a
  · rw [Set.eq_univ_of_forall fun y => (this y).2 a]; simp
  · rw [Set.eq_empty_of_forall_notMem fun y b => a ((this y).1 b)]; simp

theorem mean_avg [Fintype Γ] (f : Γ → ℂ) (m : ℂ) (h : ∑ σ, f σ = m * Fintype.card Γ) : Mean f m := by
  have c : (Fintype.card Γ : ℂ) ≠ 0 := by simp
  refine ⟨Γ, Finset.univ, fun _ => (Fintype.card Γ : ℂ)⁻¹, id, by simp, fun x y => ?_⟩
  rw [← Finset.mul_sum, Fintype.sum_equiv ((Equiv.mulLeft x).trans (Equiv.mulRight y)) (fun i => f (x * id i * y)) f fun _ => rfl, h]
  field_simp

theorem sum_fixedPointCount [Fintype Γ] [Finite X] [Nonempty X] [IsPretransitive Γ X] : ∑ σ : Γ, (fx X σ : ℂ) = Fintype.card Γ := by
  have := Fintype.ofFinite X
  obtain ⟨u⟩ := (pretransitive_iff_unique_quotient_of_nonempty Γ X).1 inferInstance
  have := sum_card_fixedBy_eq_card_orbits_mul_card_group Γ X
  simp only [← Nat.card_eq_fintype_card, Nat.card_unique, one_mul] at this
  rw [← Nat.card_eq_fintype_card, ← this]; simp [fx]

variable (Γ) in
def off : SubMulAction Γ (X × X) := ⟨{p | p.1 ≠ p.2}, fun σ _ h e => h (smul_left_cancel σ e)⟩

theorem fx_off_eq_mul_self_sub [Finite X] (σ : Γ) : (fx (off Γ X) σ : ℂ) = fx X σ * fx X σ - fx X σ := by
  have := Fintype.ofFinite X
  have e : fixedBy (off Γ X) σ ≃ (fixedBy X σ).toFinset.offDiag :=
    ⟨fun p => ⟨p.1.1, by simpa [Subtype.ext_iff, Prod.ext_iff, and_assoc] using And.intro (mem_fixedBy.1 p.2) (show p.1.1.1 ≠ p.1.1.2 from p.1.2)⟩,
      fun p => ⟨⟨p.1, (Finset.mem_offDiag.1 p.2).2.2⟩, Subtype.ext (Prod.ext (by simpa using (Finset.mem_offDiag.1 p.2).1) (by simpa using (Finset.mem_offDiag.1 p.2).2.1))⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [fx, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.offDiag_card, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.cast_sub (Nat.le_mul_self _)]
  simp only [fx, Nat.cast_mul]

theorem effective_fixedPointCount [Finite X] [TopologicalSpace Γ] [DiscreteTopology Γ] : Eff fun σ : Γ => (fx X σ : ℂ) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  refine ⟨n, permMatrixHom.comp (e.permCongrHom.toMonoidHom.comp (toPermHom Γ X)), continuous_of_discreteTopology, fun σ => ?_, fun σ => ?_⟩
  · simp only [mem_unitaryGroup_iff, MonoidHom.comp_apply, permMatrixHom_apply, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul]
    simp
  · simp only [MonoidHom.comp_apply, permMatrixHom_apply, trace_permutation, fx, ← Nat.card_coe_set_eq]
    refine congrArg _ (Nat.card_congr (e.symm.subtypeEquiv fun i => ?_))
    simp [Function.IsFixedPt, Equiv.eq_symm_apply]

theorem irr (c : St_char) [Finite Γ] [Finite X] [Nontrivial X] [IsPretransitive Γ X] (h : ∀ x y x' y' : X, x ≠ y → x' ≠ y' → ∃ σ : Γ, σ • x = x' ∧ σ • y = y') :
    ∃ (d : ℕ) (r : Γ →* UnitaryMatrixGroup₂ d), 0 < d ∧ (LanglandsGroupStatements.IsIrreducible fun σ => Unitary.toUnits (r σ)) ∧ ∀ σ, 1 + (r σ).val.trace = fx X σ := by
  let : TopologicalSpace Γ := ⊥
  have := DiscreteTopology.mk (α := Γ) rfl
  have := Fintype.ofFinite Γ
  have : IsPretransitive Γ (off Γ X) := ⟨fun p q => (h _ _ _ _ p.2 q.2).imp fun _ a => Subtype.ext (Prod.ext a.1 a.2)⟩
  have : Nonempty (off Γ X) := (exists_pair_ne X).elim fun x a => a.elim fun y a => ⟨⟨(x, y), a⟩⟩
  have s1 := sum_fixedPointCount (Γ := Γ) X
  have s2 := sum_fixedPointCount (Γ := Γ) (off Γ X)
  have e1 : Eff (1 : Γ → ℂ) := ⟨1, 1, continuous_of_discreteTopology, fun _ => one_mem _, fun _ => by simp⟩
  obtain ⟨m, -, a, b⟩ := (c Γ).pair 1 _ e1 (effective_fixedPointCount X)
  have m1 : (m : ℂ) = 1 := a.unique (mean_avg _ _ (by simpa using s1))
  have ef := (b ⟨e1, mean_avg _ _ (by simp)⟩ 1).1 (Nat.cast_eq_one.1 m1).ge
  have ir : Irred _ := ⟨ef, mean_avg _ _ (by
    rw [Finset.sum_congr rfl (g := fun σ => (fx (off Γ X) σ : ℂ) - fx X σ + 1) fun σ _ => by simp [fx_off_eq_mul_self_sub]; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, s1, s2]; simp)⟩
  obtain ⟨d, ρ, -, u, t⟩ := ef
  let r : Param Γ d := ⟨ρ.codRestrict _ u, continuous_of_discreteTopology⟩
  have k := (c Γ).schur d r
  have k := k.2 (k.1.1 ((funext t : trc r = _) ▸ ir))
  exact ⟨d, r.toMonoidHom, k.1, k.2, fun σ => by rw [show (r.toMonoidHom σ).val.trace = _ from t σ]; simp⟩
end

variable (K E N : Type) [Field K] [Field E] [Field N] [Algebra K E] [Algebra K N]
scoped instance act : MulAction Gal(N/K) (E →ₐ[K] N) where
  smul σ x := σ.toAlgHom.comp x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
scoped instance trans [Normal K N] : IsPretransitive Gal(N/K) (E →ₐ[K] N) := ⟨fun x y => by
  let := x.toAlgebra
  have := IsScalarTower.of_algHom x
  exact ⟨AlgEquiv.ofBijective (y.liftNormal N) (AlgHom.normal_bijective K N N _), AlgHom.ext fun a => y.liftNormal_commutes N a⟩⟩
theorem card [FiniteDimensional K E] [Algebra.IsSeparable K E] [Normal K N] (x : E →ₐ[K] N) : Nat.card (E →ₐ[K] N) = Module.finrank K E :=
  AlgHom.natCard_of_splits K E N fun a => minpoly.algHom_eq x x.injective a ▸ Normal.splits inferInstance (x a)
end GeneralLinearForms.Cuspidal.PrimeDeg
