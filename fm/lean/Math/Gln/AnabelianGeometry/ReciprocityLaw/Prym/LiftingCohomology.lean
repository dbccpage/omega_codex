import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part08.Part04

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting.Scalars
open Module IntermediateField TensorProduct
open ProPGrothendieck (Ge Cv MaxProPUnramifiedKernel)
open ProPGrothendieck.AbsoluteGenusZero (PadicComplexHoms completeCurveMapsFreeValues_holds hc_mem h1_mem ringAut_eq_of_mem_adjoin)
open ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] {L : Subfield F}
  {C : IntermediateField (PadicAlgCl p) F} {π : (F ≃ₐ[L] F) →* padicAbsGaloisGroup p} {d : F ≃ₐ[L] F} {N : ℕ}

theorem isCyclicCover (hN : N ≠ 0) (form : ∃ B, L = padicSubfield p B) (curve : Cv C ∅)
    (hπ : ∀ (γ : F ≃ₐ[L] F) c, γ (algebraMap _ F c) = algebraMap _ F (π γ c)) (deck : π d = 1)
    {y : F} (hC : C = adjoin _ (insert y L)) (ne_zero : y ≠ 0) (root : y ^ N ∈ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) (hd : d y = ζ * y) : IsCyclicCover C π d N := by
  have : NeZero N := ⟨hN⟩
  have fixes (γ : F ≃ₐ[L] F) (c : L) : γ c = c := γ.commutes c
  have multiplies (γ : F ≃ₐ[L] F) : ∃ c : L, γ y = c * y := by
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective L.subtype.injective).eq_pow_of_pow_eq_one
      (ξ := γ y / y) (by rw [div_pow, ← map_pow, fixes γ ⟨_, root⟩, div_self (pow_ne_zero _ ne_zero)])
    exact ⟨ζ ^ i, (div_eq_iff ne_zero).1 hi.symm⟩
  have agree (γ δ : F ≃ₐ[L] F) (h : π γ = π δ) (hy : γ y = δ y) (z) (hz : z ∈ C) : γ z = δ z :=
    ringAut_eq_of_mem_adjoin γ.toRingEquiv δ.toRingEquiv (insert y L)
      (Set.forall_mem_insert.2 ⟨hy, fun c hc => (fixes γ ⟨c, hc⟩).trans (fixes δ ⟨c, hc⟩).symm⟩)
      (fun c => (hπ γ c).trans (h ▸ (hπ δ c).symm)) z (hC.le hz)
  have pow_root (i : ℕ) : (d ^ i) y = (ζ ^ i : L) * y := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, fixes, hd, pow_succ, Subfield.coe_mul,
        mul_assoc]
  refine ⟨hN, form, curve, ⟨y, hC, root⟩, hπ, fun γ z hz => ?_, deck, fun γ => ?_,
    agree _ 1 (by simp [deck]) (by rw [pow_root, hζ.pow_eq_one]; simp)⟩
  all_goals obtain ⟨c, hc⟩ := multiplies γ
  · subst hC
    induction hz using adjoin_induction with
    | mem x hx =>
      obtain rfl | hx := hx
      · exact hc ▸ mul_mem (subset_adjoin _ _ (.inr c.2)) (subset_adjoin _ _ (.inl rfl))
      · rw [fixes γ ⟨x, hx⟩]; exact subset_adjoin _ _ (.inr hx)
    | algebraMap c => rw [hπ]; exact _root_.algebraMap_mem _ _
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv _ _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  · exact agree (γ * d) (d * γ) (by simp [deck])
      (by simp only [AlgEquiv.mul_apply, hd, hc, map_mul, fixes, mul_left_comm])

variable [IsAlgClosed F]

theorem exists_action (h : IsCyclicCover C π d N) : ∃ T : (F ≃ₐ[L] F) →* End ℚ_[p] (PadicH1OfSubfield p C),
    (∀ (γ : F ≃ₐ[L] F) l, CarriesFunctionTo γ l.1 (T γ l).1) ∧ ∀ γ, Commute (T γ) (T d) := by
  choose r hr using fun γ : F ≃ₐ[L] F => exists_conj_of_mapsTo (C := C) (C' := C) γ.toRingEquiv (h.map_mem γ)
  choose f hf using fun (γ : F ≃ₐ[L] F) (l : PadicH1OfSubfield p C) => (ge_mv h.curve h.curve
    ⟨(γ.toRingEquiv, (π γ).toRingEquiv), h.map_constant γ⟩ (h.map_mem γ) l (gof_groupMapGerm l.1)).1
  have value (γ l u) : (f γ l).1 u = l.1 (r γ u) := hf γ l _ u (hr γ u)
  have fixed (γ : F ≃ₐ[L] F) (hγ : ∀ z ∈ C, γ z = z) (l) : f γ l = l := Subtype.ext
    (j1_mv γ.toRingEquiv (h.map_mem γ) (hf γ l) (ProPGrothendieck.CurveTowers.N.additive_function_fixed_of_forall_apply_eq hγ (h1_mem.1 l.2).2.1))
  let T : (F ≃ₐ[L] F) →* End ℚ_[p] (PadicH1OfSubfield p C) :=
    { toFun γ :=
        { toFun := f γ
          map_add' _ _ := by ext; simp [value]
          map_smul' _ _ := by ext; simp [value] }
      map_one' := LinearMap.ext (fixed 1 fun _ _ => rfl)
      map_mul' γ δ := by
        ext l u
        exact (hf (γ * δ) l _ u fun z => (hr γ u _).trans (congrArg γ (hr δ _ z))).trans
          ((value γ _ u).trans (value δ l _)).symm }
  refine ⟨T, hf, fun γ => ?_⟩
  have commutator : T ((d * γ)⁻¹ * (γ * d)) = 1 :=
    LinearMap.ext (fixed _ fun z hz => (d * γ).symm_apply_eq.2 (h.commute γ z hz))
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← mul_inv_cancel_left (d * γ) (γ * d), map_mul,
    commutator, mul_one]

theorem finiteDimensional_cohomology (curve : Cv C ∅) : FiniteDimensional ℚ_[p] (PadicH1OfSubfield p C) :=
  have ⟨_, x, _, bijective, _⟩ := completeCurveMapsFreeValues_holds p _ F C ⟨RingHom.id _⟩ curve
  .of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] x ∘ₗ (PadicH1OfSubfield p C).subtype) bijective.1

theorem range_baseChange (curve : Cv C ∅) : LinearMap.range (functionsBaseChange ℂ_[p] (PadicH1OfSubfield p C).subtype) =
    Submodule.span ℂ_[p] (PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C))) := by
  have mem (x) : functionsBaseChange ℂ_[p] (PadicH1OfSubfield p C).subtype x ∈
      Submodule.span ℂ_[p] (PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C))) := by
    induction x with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul c l => exact Set.mem_of_eq_of_mem (funext (functionsBaseChange_tmul _ c l)) (j1_up l.2 c)
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  refine le_antisymm (Set.range_subset_iff.2 mem) fun w hw => ?_
  obtain ⟨_, x, -, rational, complex⟩ := completeCurveMapsFreeValues_holds p _ F C ⟨RingHom.id _⟩ curve
  choose l hl using fun i => rational.2 (Pi.single i 1)
  have dual (i k) : (l i).1 (x k) = (Pi.single i 1 : _ → ℚ_[p]) k := congrFun (hl i) k
  refine ⟨∑ i, w (x i) ⊗ₜ l i, complex.injOn (hc_mem.1 (mem _)) (hc_mem.1 hw) (funext fun k => ?_)⟩
  simp [functionsBaseChange_tmul, dual, Pi.single_apply, -Fintype.sum_sum_type]

theorem exists_baseChange (curve : Cv C ∅) {W : Type} [AddCommGroup W] [Module ℂ_[p] W]
    {J : W →ₗ[ℂ_[p]] Ge C → ℂ_[p]} (injective : Function.Injective J)
    (range : J.range = Submodule.span ℂ_[p] (PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C)))) :
    ∃ e : ℂ_[p] ⊗[ℚ_[p]] PadicH1OfSubfield p C ≃ₗ[ℂ_[p]] W, (∀ c l u, J (e (c ⊗ₜ l)) u = l.1 u • c) ∧
      ∀ (γ : RingAut F) (T : End ℚ_[p] (PadicH1OfSubfield p C)) (τ : W → W), (∀ z ∈ C, γ z ∈ C) →
        (∀ l, CarriesFunctionTo γ l.1 (T l).1) → (∀ w, CarriesFunctionTo γ (J w) (J (τ w))) →
        ∀ x, e (T.baseChange ℂ_[p] x) = τ (e x) := by
  have := finiteDimensional_cohomology curve
  obtain ⟨e, he⟩ : ∃ e : ℂ_[p] ⊗[ℚ_[p]] PadicH1OfSubfield p C ≃ₗ[ℂ_[p]] W,
      ∀ x, J (e x) = functionsBaseChange ℂ_[p] (PadicH1OfSubfield p C).subtype x :=
    ⟨.ofInjective _ (functionsBaseChange_injective _ (PadicH1OfSubfield p C).injective_subtype) ≪≫ₗ
      .ofEq _ _ ((range_baseChange curve).trans range.symm) ≪≫ₗ
      (LinearEquiv.ofInjective J injective).symm,
      fun _ => congrArg Subtype.val ((LinearEquiv.ofInjective J injective).apply_symm_apply _)⟩
  refine ⟨e, fun c l u => (congrFun (he _) u).trans (functionsBaseChange_tmul _ c l u), fun γ T τ keeps hT hτ x =>
    injective (funext fun u => ?_)⟩
  choose r hr using exists_conj_of_mapsTo (C := C) (C' := C) γ keeps
  rw [hτ (e x) _ u (hr u), he, he]
  exact congrFun (functionsBaseChange_baseChange_comp _ (D := r) (fun l => funext fun u => hT l _ u (hr u)) x) u

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting.Scalars
