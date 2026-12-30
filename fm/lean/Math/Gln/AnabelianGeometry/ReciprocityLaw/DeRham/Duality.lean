import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GeometricStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Classes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.AutomorphismActionOnForm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Matrix

namespace Duality

section matrices
variable {k l n : Type} [Field k] [Fintype l] [DecidableEq l] [Fintype n] [DecidableEq n]

theorem mul_J_mul_transpose_apply (M : Matrix (l ⊕ l) (l ⊕ l) k) (i j : l ⊕ l) :
    (M * J l k * Mᵀ) i j = -∑ m, (M i (.inl m) * M j (.inr m) - M i (.inr m) * M j (.inl m)) := by
  simp [mul_apply, J, one_apply, sub_eq_add_neg, Finset.sum_add_distrib]

theorem transpose_mul_inverse_mul (R : GL n k) {W W' : Matrix n n k} (hW : W * W' = 1) {z : k}
    (h : R.val * W * R.valᵀ = z • W) : R.valᵀ * W' * R.val = z • W' := by
  apply (R.isUnit.mul (.of_mul_eq_one _ hW)).mul_left_cancel
  rw [← mul_assoc, ← mul_assoc, h, smul_mul_assoc, hW, mul_smul_comm, mul_assoc, hW]
  simp

end matrices

variable (p : ℕ) [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {g : ℕ} {a b : Fin g → F}
  {c : Fin 0 → F}

omit [Fact p.Prime] in
theorem surfSys (hg : 2 ≤ g) (h : IsSurfacePresentation a b c) :
    AbsoluteGrothendieck.SecondMomentDistributions.SurfSys p (⊤ : Subgroup F) g (Subgroup.topEquiv.symm ∘ a) (Subgroup.topEquiv.symm ∘ b) := by
  refine ⟨hg, Subtype.ext ?_, fun Q _ _ _ α β hQ => ?_⟩
  · simpa [surfaceWord, Function.comp_def] using h.1
  obtain ⟨f, ⟨hf, ha, hb, -⟩, hu⟩ := h.2 Q α β Fin.elim0 (by simpa [surfaceWord] using hQ)
  refine ⟨f.comp (Subgroup.subtype ⊤),
    ⟨hf.comp_continuous continuous_subtype_val, congrFun ha, congrFun hb⟩, fun t ⟨ht, ha, hb⟩ => ?_⟩
  rw [← hu (t.comp (Subgroup.topEquiv (G := F)).symm.toMonoidHom)
    ⟨ht.comp_continuous (continuous_id.subtype_mk _), funext ha, funext hb, Subsingleton.elim _ _⟩]
  rfl

variable [CompactSpace F]

theorem exists_integral {f : F → ℚ_[p]} (hc : Continuous f) (ha : ∀ x y, f (x * y) = f x + f y) :
    ∃ (d : ℚ_[p]) (l : F → ℤ_[p]), AbsoluteGrothendieck.SecondMomentDistributions.IsHom p ⊤ l ∧ ∀ x, f x = d * l x := by
  obtain ⟨r, hr⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨d, hd⟩ := NormedField.exists_lt_norm ℚ_[p] r
  have hlt (x) : ‖f x‖ < ‖d‖ := (hr x trivial).trans_lt hd
  have h0 : 0 < ‖d‖ := (norm_nonneg _).trans_lt (hlt 1)
  have hle (x) : ‖f x / d‖ ≤ 1 := by simpa [div_le_one h0] using (hlt x).le
  exact ⟨d, fun x => ⟨f x / d, hle x⟩,
    ⟨((hc.div_const d).subtype_mk hle).continuousOn,
      fun x _ y _ => Subtype.ext ((congrArg (· / d) (ha x y)).trans (add_div _ _ _))⟩,
    fun x => (mul_div_cancel₀ _ (norm_pos_iff.1 h0)).symm⟩

variable [IsTopologicalGroup F] [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_symplectic_basis (hg : 2 ≤ g) (h : IsSurfacePresentation a b c) :
    ∃ (x : Fin g ⊕ Fin g → F) (π : Fin g ⊕ Fin g → F → ℚ_[p]),
      (∀ i, Continuous (π i) ∧ ∀ y z, π i (y * z) = π i y + π i z) ∧
      of (fun i j => π i (x j)) = 1 ∧
      (∀ f : F → ℚ_[p], Continuous f → (∀ y z, f (y * z) = f y + f z) →
        ∀ y, f y = ∑ i, f (x i) * π i y) ∧
      ∀ T : MulAut F, ∃ z : ℚ_[p], of (fun i j => π i (T (x j))) * J (Fin g) ℚ_[p] *
        (of fun i j => π i (T (x j)))ᵀ = z • J (Fin g) ℚ_[p] := by
  obtain ⟨a, b, hS⟩ : ∃ a b, AbsoluteGrothendieck.SecondMomentDistributions.SurfSys p (⊤ : Subgroup F) g a b := ⟨_, _, surfSys p hg h⟩
  obtain ⟨π, hπ, hdual⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p hS
  have hone : of (fun i j => (π i (Sum.elim a b j).1 : ℚ_[p])) = 1 := by
    ext i j
    obtain rfl | hij := eq_or_ne i j
    · simp [hdual]
    · simp [hdual, hij, hij.symm]
  refine ⟨fun j => (Sum.elim a b j).1, fun i y => π i y,
    fun i => ⟨continuous_subtype_val.comp (continuousOn_univ.1 (hπ i).1),
      fun y z => congrArg Subtype.val ((hπ i).2 y trivial z trivial)⟩, hone, fun f hc ha y => ?_,
    fun T => ?_⟩
  · obtain ⟨d, l, hl, hf⟩ := exists_integral p hc ha
    rw [hf, AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_rep p hS hπ hdual hl y trivial]
    simp only [hf, PadicInt.coe_sum, PadicInt.coe_mul, Finset.mul_sum, mul_assoc]
  · obtain ⟨z, hz⟩ := AbsoluteGrothendieck.CharacterOnH2FromWeights.SecondHomologyWeight.wt_by p hS T
    refine ⟨z, .trans (b := (z : ℚ_[p]) • (1 * J (Fin g) ℚ_[p] * 1ᵀ)) ?_ (by simp)⟩
    ext i j
    rw [← hone, Matrix.smul_apply, mul_J_mul_transpose_apply, mul_J_mul_transpose_apply, smul_neg,
      neg_inj]
    simpa [AbsoluteGrothendieck.SecondMomentModules.om, PadicInt.coe_sum] using congrArg ((↑) : ℤ_[p] → ℚ_[p]) (hz _ _ (hπ i) (hπ j))

end Duality

theorem poincareDuality : PoincareDuality := by
  intro K _ _ X p _ V _ hX
  have hcusp := hX.cuspGroups
  obtain ⟨g, hg, a, b, c, h, -⟩ := hX
  obtain ⟨x, π, hπ, hone, hspan, hT⟩ := Duality.exists_symplectic_basis p hg h
  have hgeom (y : X.Δ) : y.1 ∈ X.topLevel.geom := ⟨trivial, y.2⟩
  let A : Matrix (Fin V.N) (Fin g ⊕ Fin g) ℚ_[p] := of fun i j => V.cls (x j) i
  have hA (y : X.Δ) : V.cls y = A *ᵥ (π · y) := funext fun i => hspan (V.cls · i)
    ((continuous_apply i).comp (V.continuousOn_cls.comp_continuous continuous_subtype_val hgeom))
    (fun y z => congrFun (V.cls_mul (hgeom y) (hgeom z)) i) y
  obtain ⟨B, hB⟩ : ∃ B : Matrix _ (Fin V.N) ℚ_[p], ∀ y : X.Δ, (π · y) = B *ᵥ V.cls y := by
    let e (y : X.topLevel.proj.ker) : X.Δ := ⟨y.1.1, y.2⟩
    let f (i) : X.topLevel.H1 p := ⟨π i ∘ e, (hπ i).1.comp (by fun_prop),
      fun y z => (hπ i).2 (e y) (e z), by simp [Extension.cuspidal, hcusp]⟩
    refine ⟨of fun i => V.basis.repr (f i), fun y => funext fun i => ?_⟩
    refine (congrArg (·.1 ⟨⟨y, trivial⟩, y.2⟩) (V.basis.sum_repr (f i))).symm.trans ?_
    rw [Extension.Level.Layer.cls, dif_pos (hgeom y), Submodule.coe_sum]
    exact Finset.sum_apply _ _ _
  have hBA : B * A = 1 := hone ▸ Matrix.ext fun i j => (congrFun (hB (x j)) i).symm
  have hAB : A * B = 1 := toLin'.injective <| LinearMap.ext_on V.span_cls <| by
    rintro _ ⟨y, hy, rfl⟩
    simpa [hB] using (hA ⟨y, hy.2⟩).symm
  have hW : A * J (Fin g) ℚ_[p] * Aᵀ * -(Bᵀ * J (Fin g) ℚ_[p] * B) = 1 :=
    calc _ = -(A * (J (Fin g) ℚ_[p] * (B * A)ᵀ * J (Fin g) ℚ_[p]) * B) := by simp [Matrix.mul_assoc]
      _ = 1 := by simp [hBA, J_squared, hAB]
  refine ⟨fun hN => ?_, _, det_ne_zero_of_left_inverse hW, fun σ => ?_⟩
  · have : IsEmpty (Fin V.N) := hN ▸ Fin.isEmpty
    simpa [mul_apply] using congrFun₂ hBA (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩)
  obtain ⟨r, rfl⟩ := X.topLevel.surjective σ
  obtain ⟨z, hz⟩ := hT (MulAut.conjNormal r.1)
  have hr : (V.ρ (X.topLevel.proj r)).val * A = A * of fun i j => π i (MulAut.conjNormal r.1 (x j)) :=
    Matrix.ext fun i j => congrFun ((V.cls_conj r (x j)).symm.trans (hA (MulAut.conjNormal r.1 (x j)))) i
  refine ⟨z, Duality.transpose_mul_inverse_mul _ hW ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Aᵀ, ← transpose_mul, hr]
  simpa [Matrix.mul_assoc] using congrArg (A * · * Aᵀ) hz

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
