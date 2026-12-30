import Gln.AnabelianGeometry.Foundations.TraceFormula.TwistedConjugacy.TwistMap
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.RegularElements
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {F F' E : Type} [Field F] [Field F'] [Field E] [Algebra F F'] [Algebra F E] (s : F' ≃ₐ[F] F')

theorem baseChange_stable_iff_exists_descent [Finite F'] (hs : Subgroup.zpowers s = ⊤) (Y : Submodule F' (F' ⊗[F] E)) :
    (∀ y, tt s y ∈ Y ↔ y ∈ Y) ↔ ∃ Y₀ : Submodule F E, ∀ y, y ∈ Y ↔ y ∈ Y₀.baseChange F' := by
  obtain ⟨tr, b, b', κ, D⟩ := exists_cyclicCoverData_tensor (E := E) s hs
  have D := D ⊤
  have pw : (∀ y ∈ Y, tt s y ∈ Y) → ∀ y ∈ Y, ∀ a : ℕ, (TensorTwistAlgHom s ^ a) y ∈ Y := fun h y hy a => by
    induction a with
    | zero => exact hy
    | succ a ih => rw [← apply_pow_apply]; exact h _ ih
  refine ⟨fun h => ⟨(Y.restrictScalars F).comap (TensorProduct.mk F F' E 1), fun y => ⟨fun hy => ?_, baseChange_submodule_induction (fun a y h => ?_) (fun _ _ => add_mem) y⟩⟩,
    fun ⟨Y₀, h⟩ => ?_⟩
  · rw [← D.sum_trace_smul_dual_basis y]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    refine Submodule.tmul_mem_baseChange_of_mem _ (show algebraMap E (F' ⊗[F] E) _ ∈ Y from ?_)
    rw [D.sum]
    exact sum_mem fun a _ => pw (fun y => (h y).2) _ (by have := Y.smul_mem (b' j) hy; rwa [Algebra.smul_def] at this) a
  · simpa [smul_tmul'] using Y.smul_mem a h
  have h1 : ∀ y ∈ Y, tt s y ∈ Y := fun y hy => (h _).2 (baseChange_submodule_induction (p := fun y => tt s y ∈ _)
    (fun a y h => Submodule.tmul_mem_baseChange_of_mem _ h) (fun y z a b => map_add (tt s) y z ▸ add_mem a b) y ((h y).1 hy))
  refine fun y => ⟨fun hy => ?_, h1 y⟩
  have := pw h1 _ hy (Module.finrank F F' - 1)
  rwa [show (TensorTwistAlgHom s ^ (Module.finrank F F' - 1)) (tt s y) = (TensorTwistAlgHom (E := E) s ^ (Module.finrank F F' - 1 + 1)) y from rfl,
    Nat.sub_add_cancel D.n1, D.ord] at this

theorem map_nm_of_semiconj {M N H : Type} [Monoid M] [Monoid N] [FunLike H M N] [MonoidHomClass H M N] (f : H) {t t'} (h : Function.Semiconj f t t') (n : ℕ) (a) :
    f (nm t n a) = nm t' n (f a) := by
  induction n with
  | zero => simp [nm]
  | succ n ih => rw [twistedNorm_succ, twistedNorm_succ, map_mul, ih, h.iterate_right n a]

theorem unitDescent_isSupercuspidalEigensystem {A B : Type} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B] (g : A →ₐ[F] B) :
    Function.Semiconj (Algebra.TensorProduct.map (AlgHom.id F F') g) (Algebra.TensorProduct.map (s : F' →ₐ[F] F') (AlgHom.id F A))
      (Algebra.TensorProduct.map (s : F' →ₐ[F] F') (AlgHom.id F B)) := fun y => by
  induction y with
  | zero => simp
  | tmul => rfl
  | add a b h h' => simp only [map_add, h, h']

theorem exists_nm_sub_one_tmul_unit_eq_tmul_mul [Finite F'] (hN : Lo.Nrm) (hs : Subgroup.zpowers s = ⊤) (A : Subalgebra F E) (c : A) [Finite (A ⧸ Ideal.span {c})] (γ : Aˣ) :
    ∃ η ∈ A.baseChange F', ∃ r ∈ A.baseChange F', nm (tt s) (Module.finrank F F') η - 1 ⊗ₜ γ.1.1 = 1 ⊗ₜ c.1 * r := by
  let q := Ideal.Quotient.mkₐ F (Ideal.span {c})
  have hq := Ideal.Quotient.mkₐ_surjective F (Ideal.span {c})
  obtain ⟨e, he⟩ := ((hN F F' (A ⧸ Ideal.span {c}) s hs).1 Commute.all).1 (Units.map q γ)
  obtain ⟨e, rfl⟩ := Algebra.TensorProduct.map_surjective (AlgHom.id F F') q Function.surjective_id hq e
  have : nm (Algebra.TensorProduct.map (s : F' →ₐ[F] F') (AlgHom.id F A)) (Module.finrank F F') e - 1 ⊗ₜ γ.1 ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id F F') q) := by
    rw [RingHom.mem_ker, map_sub, map_nm_of_semiconj _ (unitDescent_isSupercuspidalEigensystem s q), sub_eq_zero]; exact he
  rw [Algebra.TensorProduct.lTensor_ker _ hq, show RingHom.ker q = Ideal.span {c} from Ideal.mk_ker, Ideal.map_span, Set.image_singleton] at this
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 this
  have := congrArg (Algebra.TensorProduct.map (AlgHom.id F F') A.val) hr
  rw [map_sub, map_nm_of_semiconj _ (unitDescent_isSupercuspidalEigensystem s A.val), map_mul] at this
  exact ⟨_, ⟨e, rfl⟩, _, ⟨r, rfl⟩, this⟩

theorem twistedInvariantModuleDescent_of_localNorm : Lo.Nrm → HilbertNinetyModulo → TwistedInvariantModuleDescent := by
  intro hN _ F F' E _ _ _ _ _ _ s A hs ⟨h1, h2, h3⟩ h4 γ δ h
  by_cases hf : ∀ p : MaximalSpectrum A, ∃ c ∈ p.asIdeal, c ≠ 0
  swap
  · push Not at hf
    obtain ⟨p, hp⟩ := hf
    have hA := IsFractionRing.surjective_iff_isField (R := A) (K := E).2
      (Ring.isField_iff_maximal_bot.2 ((Submodule.eq_bot_iff _).2 hp ▸ p.2))
    refine ⟨1, isUnit_one, fun Y ⟨a, c, c0, b, _⟩ => ?_⟩
    have : ∀ y, y ∈ Y := fun y => by
      induction y with
      | zero => exact zero_mem _
      | tmul u y =>
        obtain ⟨z, hz⟩ := hA (y / c)
        simpa [smul_tmul', show z.1 = _ from hz, c0] using Y.smul_mem u (a _ z.2 _ b)
      | add _ _ h h' => exact add_mem h h'
    exact iff_of_true (by simp [this]) ⟨⊤, by simp [this]⟩
  choose c hc c0 using hf
  have := Fintype.ofFinite (MaximalSpectrum A)
  have j1 : ∀ p : MaximalSpectrum A, ∏ q, c q ∈ p.asIdeal := fun p => Ideal.prod_mem _ (Finset.mem_univ p) (hc p)
  have j0 : ∏ q, c q ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => c0 _
  generalize ∏ q, c q = c at j0 j1
  have jA : c ∈ (⊥ : Ideal A).jacobson := Ideal.mem_sInf.2 fun _ h => j1 ⟨_, h.2⟩
  obtain ⟨d, d0, hd⟩ := exists_common_denominator_integralClosure A E
  have jR : algebraMap A _ (c * d) ∈ (⊥ : Ideal (integralClosure A E)).jacobson := Ideal.mem_sInf.2 fun {I} h =>
    have := h.2; Ideal.mul_mem_right d _ (j1 ⟨I.under A, inferInstance⟩)
  have : Ring.HasFiniteQuotients A := ⟨fun {I} hI => by
    obtain ⟨a, ha, a0⟩ := I.ne_bot_iff.1 hI
    have := h3 a a0
    exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem _).2 ha))⟩
  have : Algebra.IsAlgebraic A E := IsLocalization.isAlgebraic E (nonZeroDivisors A)
  obtain ⟨p1, p2⟩ := integralClosure_semilocal_and_principal A E
  have := h3 _ (mul_ne_zero j0 d0)
  obtain ⟨η, hη, r, hr, e1⟩ := exists_nm_sub_one_tmul_unit_eq_tmul_mul s hN hs A (c * d) γ
  obtain ⟨tr, b, b', κ, D⟩ := exists_cyclicCoverData_tensor (E := E) s hs
  let R := (integralClosure A E).restrictScalars F
  have le : ∀ y ∈ A.baseChange F', y ∈ R.baseChange F' := fun y hy =>
    Submodule.baseChange_mono F' (show A.toSubmodule ≤ R.toSubmodule from fun a h => (integralClosure A E).algebraMap_mem ⟨a, h⟩) hy
  have cd : ∀ y ∈ R.toSubmodule.baseChange F', 1 ⊗ₜ d.1 * y ∈ A.baseChange F' := baseChange_submodule_induction (fun a y h => by
    obtain ⟨w, hw⟩ := hd y h
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← show w.1 = d.1 * y from hw]
    exact Subalgebra.tmul_mem_baseChange w.2 _) fun _ _ h h' => by rw [mul_add]; exact add_mem h h'
  have g1 := Subalgebra.tmul_mem_baseChange γ⁻¹.1.2 (1 : F')
  have e2 : (1 : F') ⊗ₜ[F] γ.1.1 * 1 ⊗ₜ γ⁻¹.1.1 = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, show γ.1.1 * γ⁻¹.1.1 = 1 from congrArg Subtype.val γ.mul_inv]; rfl
  obtain ⟨v, hv, e3⟩ := (D A).unit (c := c * d) (Ideal.mul_mem_right _ _ jA) (mul_mem g1 hr)
  have e3 : (1 + 1 ⊗ₜ (c * d).1 * (1 ⊗ₜ γ⁻¹.1.1 * r)) * v = 1 := e3
  obtain ⟨η', hη', e4⟩ : ∃ η' ∈ A.baseChange F', η * η' = 1 := by
    refine ⟨_, mul_mem ((D A).th _ ((D A).nm hη (Module.finrank F F' - 1))) (mul_mem g1 hv), ?_⟩
    rw [← mul_assoc, ← partialNorm_succ_left, Nat.sub_add_cancel (D A).n1]
    show nm (tt s) _ _ * _ = _
    linear_combination (1 ⊗ₜ γ⁻¹.1.1 * v) * e1 + v * e2 + e3
  have e5 : nm (tt s) (Module.finrank F F') η * nm (tt s) (Module.finrank F F') η' = 1 :=
    (partialNorm_mul (θ := TensorTwistAlgHom s) η η' _).symm.trans (by rw [e4, partialNorm_one])
  obtain ⟨u, r', hr', hu, e6⟩ := @CyclicCoverData.h90 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (D R) p2 p1 (@exists_denominator_baseChange _ _ _ _ _ _ _ _ R (integralClosure_isFractionRing_isIntegrallyClosed A E).1) _ jR
    (δ * η') _ (le _ (neg_mem (mul_mem hr ((D A).nm hη' (Module.finrank F F'))))) (by
      rw [partialNorm_mul]
      show nm (tt s) _ _ * nm (tt s) _ _ = 1 + 1 ⊗ₜ (c * d).1 * -(r * nm (tt s) _ _)
      linear_combination nm (tt s) (Module.finrank F F') η' * (h - e1) + e5)
  have e6 : δ * η' * tt s u = u * (1 + 1 ⊗ₜ c.1 * (1 ⊗ₜ d.1 * r')) := e6.trans (by
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl)
  obtain ⟨w, hw, e7⟩ := (D A).unit (c := c) jA (cd _ hr')
  have e7 : (1 + 1 ⊗ₜ c.1 * (1 ⊗ₜ d.1 * r')) * w = 1 := e7
  have hn := mul_mem hη (add_mem (one_mem _) (mul_mem (Subalgebra.tmul_mem_baseChange c.2 (1 : F')) (cd _ hr')))
  generalize 1 + 1 ⊗ₜ c.1 * (1 ⊗ₜ d.1 * r') = z at *
  refine ⟨u, hu, fun Y hY => Iff.trans ?_ (baseChange_stable_iff_exists_descent s hs (Y.comap (LinearMap.mulLeft F' u)))⟩
  have ac : ∀ a ∈ A.toSubmodule.baseChange F', ∀ y ∈ Y, a * y ∈ Y := baseChange_submodule_induction (fun a z h y hy => by
    simpa only [← smul_mul_assoc, smul_tmul', smul_eq_mul, mul_one] using Y.smul_mem a (hY.1 z h y hy))
    fun _ _ h h' y hy => by rw [add_mul]; exact add_mem (h y hy) (h' y hy)
  rw [hu.smul_bijective.2.forall]
  refine forall_congr' fun y => iff_congr (⟨fun k => ?_, fun k => ?_⟩ : _ ↔ u * tt s y ∈ Y) Iff.rfl
  · convert ac _ (mul_mem hη' hw : _ ∈ A.baseChange F') _ k using 1
    rw [smul_eq_mul, map_mul]
    linear_combination -(w * tt s y) * e6 - u * tt s y * e7
  · convert ac _ hn _ k using 1
    rw [smul_eq_mul, map_mul]
    linear_combination η * tt s y * e6 - δ * tt s u * tt s y * e4
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
