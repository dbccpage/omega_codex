import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.Eigenvalues
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open HeckeRootBoundMain B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k m : ℕ} {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {pi : P ka K → Kˣ} {D : WeightData ka K Om (k + 1)} {v x : P ka K} {ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {Ψ : AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {sq : Om} {A : Sat ka K Om}
  {l l' : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ} {φ : Fam ka K (k + 1) → Om}

theorem finite_integral_cosets_det_valuation (br : ClosureApproximationDescent) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {V : P ka K} {t : K} (ht : B.IsUnif V t) (n : ℕ) :
    {c : GL (Fin (k + 1)) K ⧸ Kx (k + 1) V | (∀ i j, (Quotient.out c).val i j ∈ V.1) ∧ V.1.valuation (Quotient.out c).val.det = V.1.valuation t ^ n}.Finite := by
  have ok := (local_hyp_one_of_isUnif fr ht).ok
  have b := fun N hN => br ka K (one ka K) ℚ (k + 1) ok (by omega) V N hN
  have t0 := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  have : Finite (Kb (k := k + 1) (one ka K) V 0 ⧸ (Kb (one ka K) V (n + 1 : ℕ)).subgroupOf _) := Nat.finite_of_card_ne_zero (b _ (by omega)).2.2.2
  have ex : ∀ c : {c : GL (Fin (k + 1)) K ⧸ Kx (k + 1) V | (∀ i j, (Quotient.out c).val i j ∈ V.1) ∧ V.1.valuation (Quotient.out c).val.det = V.1.valuation t ^ n},
      ∃ g : GL (Fin (k + 1)) K, Cong V 1 g ∧ g.val = 1 + t • c.1.out.val := fun c => exists_cong_eq_one_add_of_mem_boundedValuationMatrices ht le_rfl fun i j => by
    simpa using mul_le_mul' (le_refl (V.1.valuation t)) ((V.1.valuation_le_one_iff _).2 (c.2.1 i j))
  choose g g1 g2 using ex
  refine Set.finite_coe_iff.1 (Finite.of_injective (β := Kb (k := k + 1) (one ka K) V 0 ⧸ (Kb (one ka K) V (n + 1 : ℕ)).subgroupOf _)
    (fun c => QuotientGroup.mk ⟨g c, ((b 0 le_rfl).1 _).2 fun W hW => ov_one_iff.1 hW ▸ cong_zero_of_mem_Kx₂ (g1 c).1⟩) fun c c' e => Subtype.ext ?_)
  have h1 : Cong V (n + 1 : ℕ) ((g c)⁻¹ * g c') := ((b _ (by omega)).1 _).1 (QuotientGroup.eq.1 e :) V rfl
  have h2 := mul_mem_boundedValuationMatrices (mem_boundedValuationMatrices_one_of_mem_Kx (g1 c).1) (h1.2 t ht)
  rw [mul_sub, ← Units.val_mul, mul_inv_cancel_left, mul_one, g2, g2, add_sub_add_left_eq_sub, ← smul_sub, one_mul, zpow_natCast, pow_succ'] at h2
  have h3 : c'.1.out.val - c.1.out.val ∈ BoundedValuationMatrices (k + 1) V (V.1.valuation t ^ n) := fun i j => by
    have := h2 i j
    rw [Matrix.smul_apply, smul_eq_mul, map_mul] at this
    exact le_of_mul_le_mul_left this t0
  have h4 : c.1.out⁻¹.val ∈ BoundedValuationMatrices (k + 1) V (V.1.valuation t ^ n)⁻¹ := fun i j => by
    obtain ⟨Y, hY⟩ := exists_mapMatrix_eq_of_mem_boundedValuationMatrices (V := V) (y := c.1.out.val) fun a b => (V.1.valuation_le_one_iff _).2 (c.2.1 a b)
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv, map_inv₀, c.2.2, ← hY, ← RingHom.map_adjugate]
    exact mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 (Y.adjugate i j).2)
  have h5 := add_mem (inv_mul_cancel₀ (pow_pos t0 n).ne' ▸ mul_mem_boundedValuationMatrices h4 h3) (one_mem_boundedValuationMatrices V)
  rw [mul_sub, Units.inv_mul, sub_add_cancel] at h5
  rw [← c.1.out_eq, ← c'.1.out_eq]
  refine QuotientGroup.eq.2 (mem_kx_of_entries_mem_of_det (fun i j => (V.1.valuation_le_one_iff _).1 (h5 i j)) ?_)
  simp [c.2.2, c'.2.2, (pow_pos t0 n).ne']

theorem isCuspidalEigenform_smul_add (br : ClosureApproximationDescent) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {φ'} (h : IsCuspidalEigenform D sq A φ) (h' : IsCuspidalEigenform D sq A φ') (c : Om) : IsCuspidalEigenform D sq A (c • φ + φ') := by
  refine ⟨c0_lin h.1 h'.1 c, fun g hg => by simp [h.2.1 g hg, h'.2.1 g hg], fun g => by simp [h.2.2.1, h'.2.2.1], fun V hV => ⟨(h.2.2.2 V hV).1, fun n t ht g hg => ?_⟩⟩
  have e := fun F : GL (Fin (k + 1)) K ⧸ Kx (k + 1) V → Om => finsum_mem_eq_finite_toFinset_sum F (finite_integral_cosets_det_valuation br fr ht n)
  have a' := (e _).symm.trans ((h.2.2.2 V hV).2 n t ht g hg)
  have b' := (e _).symm.trans ((h'.2.2.2 V hV).2 n t ht g hg)
  refine (e _).trans ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, a', b']
  ring

theorem eq_zero_or_isCuspidalEigenform_of_mem_span (br : ClosureApproximationDescent) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (h : φ ∈ Submodule.span Om {φ | IsCuspidalEigenform D sq A φ}) : φ = 0 ∨ IsCuspidalEigenform D sq A φ := by
  induction h using Submodule.span_induction with
  | mem f h => exact .inr h
  | zero => exact .inl rfl
  | add a b _ _ h h' =>
    rcases h with rfl | h
    · simpa using h'
    rcases h' with rfl | h'
    · exact .inr (by simpa using h)
    exact .inr (by simpa using isCuspidalEigenform_smul_add br fr h h' 1)
  | smul c a _ h =>
    rcases h with rfl | h
    · simp
    exact .inr (by simpa [sub_smul] using isCuspidalEigenform_smul_add br fr h h (c - 1))

theorem finite_span_isCuspidalEigenform_affineGeneric (fs : CuspFormsFiniteSupport) (br : ClosureApproximationDescent) (E : AffineGenericHypotheses gen K0 om ψ pi m D v ω Ψ) : Module.Finite Om (Submodule.span Om {φ | IsCuspidalEigenform D sq A φ}) := by
  have hB := E.hB
  let b : ℤ := D.M * (k + 1 : ℕ) * D.z.deg
  have b0 : 0 < b := mul_pos (mul_pos (Nat.cast_pos.2 E.ok.2.2.1) (by omega)) (Nat.cast_pos.2 (hB.2.2.2.2.2.2.1 D.z).1)
  have X := (Set.finite_Ico 0 b).biUnion fun d _ => fs ka K Om gen K0 om ψ (k + 1) E.fr D.N d
  refine Module.Finite.of_injective ((LinearMap.funLeft Om Om fun c : X.toFinset => Quot.out c.1) ∘ₗ Submodule.subtype _) ((injective_iff_map_eq_zero _).2 fun φ h0 => Subtype.ext ?_)
  obtain ⟨φ, hφ⟩ := φ
  refine (eq_zero_or_isCuspidalEigenform_of_mem_span br E.fr hφ).elim id fun h => funext fun g => by_contra fun hg => ?_
  have az : ∀ g, φ (CentralElementAtPlace D.z D.t D.M * g) = φ g := az_one_eq_centralElementAtPlace (D := D) ▸ h.2.2.1
  have z : ∀ j : ℤ, φ (CentralElementAtPlace D.z D.t (D.M * j) * g) = φ g := fun j => by
    induction j using Int.induction_on with
    | zero => rw [mul_zero, centralElementAtPlace_zero, one_mul]
    | succ j ih => rw [← ih, ← az (CentralElementAtPlace _ _ (_ * j) * g), ← mul_assoc, centralElementAtPlace_add]; congr 3; ring
    | pred j ih => rw [← ih, ← az, ← mul_assoc, centralElementAtPlace_add]; congr 3; ring
  have ad : IsAdelicFamily g := by_contra fun e => hg (h.2.1 g e)
  have d := (deg_mul_of_isDeg hB ad (isDeg_centralElementAtPlace _ _ E.ok.2.1 (D.M * -(dg g / b)))).2
  have z := z (-(dg g / b))
  have ad := ad_mul (isAdelicFamily_centralElementAtPlace D.z D.t (D.M * -(dg g / b))) ad
  generalize CentralElementAtPlace D.z D.t (D.M * -(dg g / b)) * g = u at d z ad
  have d' : dg u = dg g % b := by rw [d, Int.emod_def]; ring
  let F : Cls D.N (k + 1) → Option (ℤ × Om) := Quot.lift (fun g => if IsAdelicFamily g then some (dg g, φ g) else none) (by
    rintro g _ ⟨γ, s, hs, rfl⟩
    have c := affineSimpleCoord_cst hB γ
    by_cases a : IsAdelicFamily g
    · have : dg (cst γ * g * s) = dg (cst γ * g) := by simp only [dg, isDeg_mul_of_mem_Kx _ fun V => (hs V).1]
      simp only [a, ad_mul (ad_mul c.1 a) (isAdelicFamily_of_KN hs), if_true, this, (deg_mul_of_isDeg hB a c.2).2, add_zero, h.1.2.2.1 _ _ (ad_mul c.1 a) hs, h.1.2.1 g a]
    · have : ¬ IsAdelicFamily (cst γ * g * s) := fun e => a (by simpa using ad_mul (ad_inv c.1) ((ad_iff (isAdelicFamily_of_KN hs)).1 e))
      simp only [a, this, if_false])
  let c : Cls D.N (k + 1) := Quot.mk _ u
  have e : (if IsAdelicFamily (Quot.out c) then some (dg (Quot.out c), φ (Quot.out c)) else none) = if IsAdelicFamily u then some (dg u, φ u) else none := congrArg F (Quot.out_eq c)
  rw [if_pos ad] at e
  split_ifs at e with a
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  have n : φ (Quot.out c) ≠ 0 := by rw [e.2, z]; exact hg
  exact n (congrFun h0 ⟨c, X.mem_toFinset.2 (Set.mem_biUnion (x := dg (Quot.out c)) (by rw [e.1, d']; exact ⟨Int.emod_nonneg _ b0.ne', Int.emod_lt_of_pos _ b0⟩)
    ⟨a, isDeg_dg_of_ad hB a, φ, h.1, n⟩)⟩)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
