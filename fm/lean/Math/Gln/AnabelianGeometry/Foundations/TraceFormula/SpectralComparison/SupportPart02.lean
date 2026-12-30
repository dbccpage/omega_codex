import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.Eigenvalues
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open HeckeRootBoundMain B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k m : ℕ} {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {pi : P ka K → Kˣ} {D : WeightData ka K Om (k + 1)} {v x : P ka K} {ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {Ψ : AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {sq : Om} {A : Sat ka K Om}
  {l l' : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ} {φ : Fam ka K (k + 1) → Om}

theorem spectralSupport_second_of_howe : HoweIwahoriTypeLine → MultiplicityOneAndUniqueness := by
  intro hw ka K Om _ _ _ _ gen K0 om ψ k fr pi T un hK sq m D v ω hsq ok hT ty A a
  subst hT
  obtain ⟨Ψ, E⟩ := exists_affineGenericHypotheses fr un hK ok ty
  beta_reduce
  intro h
  rw [E.ys] at h
  obtain ⟨φ, ⟨h1, h2⟩, g₀, h0⟩ := exists_apply_ne_zero_of_span_ne_bot h
  have qi : ∀ a φ, TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ (LastCoordUnit k a)) φ → IsMirabolicEquivariantAt om ψ (pi v) v φ := fun a φ t g hg u hu mir hl => by
    have hj := E.iv'.2 ⟨hu, hl⟩
    have : (u.val - 1) (Fin.last k) 0 = 0 := by simp [mir 0, Matrix.one_apply, eq_comm]
    rw [t v ty.1 g hg u hj, E.xl a hj, this, zero_div, mul_zero, add_zero]
  have key : ∀ a' φ', IsCuspidalEigenform D sq A φ' → TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ (LastCoordUnit k a')) φ' → ∃ c : Om, c • φ = φ' := fun a' φ' g1 g2 => by
    by_cases z : φ' = 0
    · exact ⟨0, by simp [z]⟩
    obtain ⟨g, hg⟩ := Function.ne_iff.1 z
    obtain ⟨c, hc⟩ := (hw ka K Om gen K0 om ψ k fr pi D.T un hK sq A v ty.1 hsq).1 m ty.2.2.1 φ φ' (E.eig h1 h0) (E.eig g1 hg) (E.transformsByCharacter_iff_howeAt.1 h2).1 (E.transformsByCharacter_iff_howeAt.1 g2).1 (qi _ _ h2) (qi _ _ g2)
    refine ⟨c, funext fun g => ?_⟩
    by_cases e : IsAdelicFamily g
    · exact (hc g e).symm
    · simp [h1.2.1 g e, g1.2.1 g e]
  refine ⟨?_, fun a' h' => ?_⟩
  · have : Ys om ψ pi m D sq A v a = Submodule.span Om {φ} := by
      rw [E.ys]
      exact le_antisymm (Submodule.span_le.2 fun φ' h => Submodule.mem_span_singleton.2 (key a φ' h.1 h.2)) (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨h1, h2⟩))
    rw [this]
    exact finrank_span_singleton (Function.ne_iff.2 ⟨g₀, h0⟩)
  rw [E.ys] at h'
  obtain ⟨φ', ⟨g1, g2⟩, g, hg⟩ := exists_apply_ne_zero_of_span_ne_bot h'
  obtain ⟨c, rfl⟩ := key a' φ' g1 g2
  have ad : IsAdelicFamily g := by_contra fun e => hg (g1.2.1 g e)
  refine Units.ext (AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one E.ne) (AddChar.ext _ _ fun r => ?_))
  have hy : ∀ a b, v.1.valuation ((Matrix.of fun _ _ => FunctionFieldLFunctionRoots.resLift v r * pi v : Matrix (Fin (k + 1)) (Fin (k + 1)) K) a b) ≤ v.1.valuation (pi v : K) ^ (1 : ℤ) := fun _ _ => by
    simpa using mul_le_mul' ((v.1.valuation_le_one_iff _).2 (residueClass_resLift r).1) (le_refl (v.1.valuation (pi v : K)))
  obtain ⟨u, hu, e⟩ := exists_cong_eq_one_add_of_mem_boundedValuationMatrices (un v) le_rfl hy
  have hj := E.iv'.2 ⟨hu.1, fun a b _ => (hu.2 _ (un v) a b).trans_lt (by simpa using (un v).1)⟩
  have e1 := g2 v ty.1 g ad u hj
  simp only [Pi.smul_apply, smul_eq_mul] at e1 hg
  rw [h2 v ty.1 g ad u hj, mul_left_comm] at e1
  have e2 := mul_right_cancel₀ hg e1
  have e3 : ResidueClassAtPlace v (AffineSimpleCoord (pi v) u (Fin.last k)) = r := by simp [affineSimpleCoord_last, e, (residueClass_resLift r).2]
  simp only [LocalTypeCharacter, if_true, LastCoordUnit, Fin.sum_univ_castSucc, if_neg (Fin.castSucc_lt_last _).ne, e3, AddChar.map_add_eq_mul] at e2
  exact (mul_left_cancel₀ (Ψ.val_isUnit _).ne_zero e2).symm
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
