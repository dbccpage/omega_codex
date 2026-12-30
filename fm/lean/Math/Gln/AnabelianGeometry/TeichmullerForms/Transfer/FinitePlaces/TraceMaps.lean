import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Gauss
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Lifting
open Filter

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}
  {Ω : Type} [Field Ω] [Algebra Qbar Ω]
variable {x y : Fin d → W} {b : W}

theorem const_mem_polynomials {c : Qbar} (hc : v c ≤ 1) : algebraMap Qbar W c ∈ polynomials v x :=
  Subring.subset_closure (.inl ⟨c, hc, rfl⟩)

theorem var_mem_polynomials (i : Fin d) : x i ∈ polynomials v x :=
  Subring.subset_closure (.inr ⟨i, rfl⟩)

theorem polynomials_le_of {R : Subring W} (hc : ∀ c, v c ≤ 1 → algebraMap Qbar W c ∈ R)
    (hx : ∀ i, x i ∈ R) : polynomials v x ≤ R :=
  Subring.closure_le.2 <| by
    rintro _ (⟨c, h, rfl⟩ | ⟨i, rfl⟩)
    exacts [hc c h, hx i]

theorem integer_of_polynomial (h : b ∈ polynomials v x) : b ∈ integers v x :=
  isIntegral_algebraMap (x := (⟨b, h⟩ : polynomials v x))

theorem rational_of_polynomial (h : b ∈ polynomials v x) :
    b ∈ IntermediateField.adjoin Qbar (Set.range x) :=
  polynomials_le_of (R := (IntermediateField.adjoin Qbar (Set.range x)).toSubfield.toSubring)
    (fun c _ => IntermediateField.algebraMap_mem _ c)
    (fun i => IntermediateField.subset_adjoin Qbar _ ⟨i, rfl⟩) h

theorem aeval_rational (x : Fin d → W) (Q : MvPolynomial (Fin d) Qbar) :
    MvPolynomial.aeval x Q ∈ IntermediateField.adjoin Qbar (Set.range x) :=
  (IntermediateField.mem_adjoin_range_iff _ _ _).2 ⟨Q, 1, by simp⟩

theorem integer_map (f : W →ₐ[Qbar] Ω) {x' : Fin d → Ω} (hx : ∀ i, f (x i) ∈ integers v x')
    (hb : b ∈ integers v x) : f b ∈ integers v x' := by
  have h : polynomials v x ≤ (integers v x').comap f.toRingHom := polynomials_le_of
    (fun c hc => by simpa using integer_of_polynomial (const_mem_polynomials hc)) hx
  exact isIntegral_trans (R := polynomials v x') (A := integralClosure (polynomials v x') Ω) _
    (IsIntegral.map_of_comp_eq (R := polynomials v x)
      (f.toRingHom.restrict (polynomials v x) (integralClosure (polynomials v x') Ω) h) f.toRingHom rfl hb)

theorem integer_var (x : Fin d → W) (i : Fin d) : x i ∈ integers v x :=
  integer_of_polynomial (var_mem_polynomials i)

theorem integer_trans (h : ∀ i, x i ∈ integers v y) (hb : b ∈ integers v x) : b ∈ integers v y :=
  integer_map (.id Qbar W) h hb

theorem regular_map (hv : IsAbove v ℓ) (f : W →ₐ[Qbar] Ω) {x' : Fin d → Ω}
    (hx : ∀ i, f (x i) ∈ integers v x') (hb : b ∈ regular x) : f b ∈ regular x' := by
  obtain ⟨c, hc, h⟩ := exists_smul_mem_integers hv hb
  simpa [hc] using (regular x').smul_mem (mem_regular_of_mem_integers (integer_map f hx h)) c⁻¹

theorem integer_of_pow {m : ℕ} (hm : 0 < m) (h : b ^ m ∈ integers v x) : b ∈ integers v x :=
  IsIntegral.of_pow (R := polynomials v x) hm h

theorem regular_of_pow {m : ℕ} (hm : 0 < m) (h : b ^ m ∈ regular x) : b ∈ regular x :=
  IsIntegral.of_pow (R := Algebra.adjoin Qbar (Set.range x)) hm h

variable {z z' : Point W}

theorem ring_of_regular (hz : InPolydisc v x 1 z) (hb : b ∈ regular x) : b ∈ z.ring :=
  z.mem_of_isIntegral (A := Algebra.adjoin Qbar (Set.range x))
    (Algebra.adjoin_le (Set.range_subset_iff.2 fun i => (hz i).1)) hb

theorem value_integer (hv : IsAbove v ℓ) (C : Coordinates W d) (hz : InPolydisc v C.x 1 z)
    (hb : b ∈ integers v C.x) : b ∈ z.ring ∧ v (z b) ≤ 1 := by
  obtain ⟨h, h'⟩ := (mem_integers_iff C hv).1 hb
  exact ⟨ring_of_regular hz h, (gaussLE_iff C hv h).1 h' z hz⟩

theorem value_sub_le (hv : IsAbove v ℓ) (C : Coordinates W d) (hz : InPolydisc v C.x 1 z)
    (hz' : InPolydisc v C.x 1 z') {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, v (z' (C.x i) - z (C.x i)) ≤ ε)
    (hb : b ∈ polynomials v C.x) : v (z' b - z b) ≤ ε := by
  have h₁ {a} (ha : a ∈ polynomials v C.x) := value_integer hv C hz (integer_of_polynomial ha)
  have h₂ {a} (ha : a ∈ polynomials v C.x) := value_integer hv C hz' (integer_of_polynomial ha)
  induction hb using Subring.closure_induction with
  | mem a ha =>
    obtain ⟨c, -, rfl⟩ | ⟨i, rfl⟩ := ha
    · simpa using hε
    · exact h i
  | zero => simpa using hε
  | one => simpa using hε
  | add a b ha hb ia ib =>
    rw [z.value_add (h₁ ha).1 (h₁ hb).1, z'.value_add (h₂ ha).1 (h₂ hb).1, add_sub_add_comm]
    exact (hv.isNonarchimedean _ _).trans (max_le ia ib)
  | neg a _ ia => rwa [z.value_neg, z'.value_neg, neg_sub_neg, v.map_sub]
  | mul a b ha hb ia ib =>
    rw [z.value_mul (h₁ ha).1 (h₁ hb).1, z'.value_mul (h₂ ha).1 (h₂ hb).1,
      show z' a * z' b - z a * z b = z' b * (z' a - z a) + z a * (z' b - z b) by ring]
    refine (hv.isNonarchimedean _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_of_le_one_left (v.nonneg _) (h₂ hb).2).trans ia
    · exact (mul_le_of_le_one_left (v.nonneg _) (h₁ ha).2).trans ib

theorem eventually_lt_root {g : W} (hg : z g ≠ 0) {π : Qbar} (hπ : v π < 1) :
    ∀ᶠ m in atTop, ∀ γ : W, γ ^ m = g → z γ ≠ 0 ∧ v (π / z γ) < 1 := by
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg π) hπ).eventually
    (gt_mem_nhds (v.pos hg))] with m hm γ hγ
  rw [← hγ, z.value_pow, map_pow] at hm
  have h := lt_of_pow_lt_pow_left₀ m (v.nonneg _) hm
  have h₀ := (v.nonneg π).trans_lt h
  exact ⟨v.pos_iff.1 h₀, by rwa [map_div₀, div_lt_one h₀]⟩

theorem trace_eq (x : Fin d → W) (b : W) :
    trace x b = Algebra.trace (IntermediateField.adjoin Qbar (Set.range x)) W b := rfl

theorem trace_rational_mul {e : W} (he : e ∈ IntermediateField.adjoin Qbar (Set.range x)) (b : W) :
    trace x (e * b) = e * trace x b :=
  congrArg Subtype.val
    ((Algebra.trace (IntermediateField.adjoin Qbar (Set.range x)) W).map_smul ⟨e, he⟩ b)

theorem eq_of_trace_eq [Algebra.EssFiniteType Qbar W] (C : Coordinates W d) {a a' : W}
    (h : ∀ b, trace C.x (b * a) = trace C.x (b * a')) : a = a' := by
  have := finiteDimensional C
  have := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  refine ((Algebra.traceForm (IntermediateField.adjoin Qbar (Set.range C.x)) W).toDual
    (traceForm_nondegenerate _ _)).injective (LinearMap.ext fun b => Subtype.ext ?_)
  change trace C.x (a * b) = trace C.x (a' * b)
  rw [mul_comm, h, mul_comm]

variable [Algebra W Ω]

omit [Algebra Qbar W] [Algebra Qbar Ω] in
theorem apply_mul (ρ : Ω →ₗ[W] W) (b : W) (s : Ω) : ρ (algebraMap W Ω b * s) = b * ρ s := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

omit [Algebra Qbar Ω] in
theorem exists_trace_eq [Algebra.EssFiniteType Qbar W] (C : Coordinates W d)
    (φ : Module.Dual (IntermediateField.adjoin Qbar (Set.range C.x)) Ω) :
    ∃ ρ : Ω →ₗ[W] W, ∀ s, trace C.x (ρ s) = φ s := by
  have := finiteDimensional C
  have := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  have key (s : Ω) : ∃ δ : W, ∀ b, trace C.x (b * δ) = φ (b • s) := by
    obtain ⟨δ, h⟩ := ((Algebra.traceForm (IntermediateField.adjoin Qbar (Set.range C.x)) W).toDual
      (traceForm_nondegenerate _ _)).surjective
        (φ ∘ₗ (LinearMap.toSpanSingleton W Ω s).restrictScalars _)
    exact ⟨δ, fun b => by rw [mul_comm]; exact congrArg Subtype.val (LinearMap.congr_fun h b)⟩
  choose ρ h using key
  refine ⟨⟨⟨ρ, fun s t => eq_of_trace_eq C fun b => ?_⟩, fun a s => eq_of_trace_eq C fun b => ?_⟩,
    fun s => by simpa using h s 1⟩
  · simp [mul_add, h]
  · simp [← mul_assoc, h, mul_smul]

theorem eventually_polynomial {s : Ω} (hs : s ∈ integers v (algebraMap W Ω ∘ x)) :
    ∀ᶠ ρ in bounded v x Ω, trace x (ρ s) ∈ polynomials v x :=
  mem_iInf_of_mem s (mem_iInf_of_mem hs (mem_principal_self _))

theorem tendsto_bounded_of {α : Type} {l : Filter α} {f : α → Ω →ₗ[W] W}
    (h : ∀ s ∈ integers v (algebraMap W Ω ∘ x), ∀ᶠ a in l, trace x (f a s) ∈ polynomials v x) :
    Tendsto f l (bounded v x Ω) :=
  tendsto_iInf.2 fun s => tendsto_iInf.2 fun hs => tendsto_principal.2 (h s hs)

variable [IsScalarTower Qbar W Ω]

theorem integer_algebraMap (hb : b ∈ integers v x) :
    algebraMap W Ω b ∈ integers v (algebraMap W Ω ∘ x) :=
  integer_map (IsScalarTower.toAlgHom Qbar W Ω) (integer_var (algebraMap W Ω ∘ x)) hb

theorem regular_algebraMap (hv : IsAbove v ℓ) (hb : b ∈ regular x) :
    algebraMap W Ω b ∈ regular (algebraMap W Ω ∘ x) :=
  regular_map hv (IsScalarTower.toAlgHom Qbar W Ω) (integer_var (algebraMap W Ω ∘ x)) hb

variable (Ω) in
theorem exists_point_above (hz : InPolydisc v x 1 z) :
    ∃ z' : Point Ω, InPolydisc v (algebraMap W Ω ∘ x) 1 z' ∧ ∀ b, z' (algebraMap W Ω b) = z b := by
  obtain ⟨z', rfl⟩ := Point.comap_surjective (IsScalarTower.toAlgHom Qbar W Ω) z
  exact ⟨z', fun i => by simpa using hz i, by simp⟩

theorem tendsto_integer_smul (hb : b ∈ integers v x) :
    Tendsto (b • ·) (bounded v x Ω) (bounded v x Ω) :=
  tendsto_bounded_of fun s hs =>
    (eventually_polynomial (mul_mem (integer_algebraMap hb) hs)).mono fun ρ h => by
      rwa [apply_mul] at h

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Lifting
