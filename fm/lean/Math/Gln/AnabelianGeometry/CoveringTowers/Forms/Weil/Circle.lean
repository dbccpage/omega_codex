import Gln.AnabelianGeometry.CoveringTowers.Forms.Weil.Embeddings
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.CuspForms

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Weil

open Filter Topology

variable {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ']

variable (Γ) in
def HasCircleCoboundaries : Prop :=
  ∀ c : Γ → Γ → Circle, Continuous (Function.uncurry c) →
    (∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) →
    ∃ b : Γ → Circle, Continuous b ∧ ∀ x y, c x y * b (x * y) = b x * b y

theorem HasCircleCoboundaries.of_equiv (h : HasCircleCoboundaries Γ) (e : Γ ≃ₜ* Γ') :
    HasCircleCoboundaries Γ' := by
  intro c hc hcoc
  obtain ⟨b, hb, h⟩ := h (fun x y => c (e x) (e y)) (hc.comp (e.continuous.prodMap e.continuous))
    fun x y z => by simpa only [map_mul] using hcoc _ _ _
  exact ⟨fun x => b (e.symm x), hb.comp e.symm.continuous,
    fun x y => by simpa using h (e.symm x) (e.symm y)⟩

theorem isLocallyConstant_cochain [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
    {c : Γ → Γ → ℂ} {b : Γ → ℂ} (hc : IsLocallyConstant (Function.uncurry c)) (hb : Continuous b)
    (h0 : ∀ x, b x ≠ 0) (h : ∀ x y, c x y * b (x * y) = b x * b y) : IsLocallyConstant b := by
  have h1 (x) : c x 1 = b 1 := mul_right_cancel₀ (h0 x) (by simpa [mul_comm] using h x 1)
  have hβ : Continuous fun y => ‖b y / b 1 - 1‖ := by fun_prop
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := {y | ‖b y / b 1 - 1‖ < 1 ∧ c y y = b 1})
    ((isOpen_lt hβ continuous_const).inter
      ((hc.comp_continuous (continuous_id.prodMk continuous_id)).isOpen_fiber _)) (by simp [h0, h1])
  obtain ⟨x, hx, hmax⟩ := N.toOpenSubgroup.isClosed.isCompact.exists_isMaxOn ⟨1, N.one_mem⟩
    hβ.continuousOn
  have hzero : ‖b x / b 1 - 1‖ ≤ 0 := by
    have h₁ : ‖b (x * x) / b 1 - 1‖ ≤ ‖b x / b 1 - 1‖ := hmax (N.mul_mem hx hx)
    have h₂ : b (x * x) / b 1 - 1 = (b x / b 1 - 1) * (b x / b 1 + 1) := by
      have := h x x
      rw [(hN hx).2] at this
      field_simp [h0 1]
      linear_combination this
    have h₃ := norm_sub_le (b x / b 1 + 1) (b x / b 1 - 1)
    rw [add_sub_sub_cancel, one_add_one_eq_two, Complex.norm_two] at h₃
    rw [h₂, norm_mul] at h₁
    nlinarith [(hN hx).1]
  have near : ∀ᶠ y in 𝓝 1, b y = b 1 := mem_of_superset N.toOpenSubgroup.mem_nhds_one fun y hy =>
    eq_of_div_eq_one (sub_eq_zero.1 (norm_le_zero_iff.1 (le_trans (hmax hy) hzero)))
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
  rw [← map_mul_left_nhds_one z, eventually_map]
  filter_upwards [near, (hc.comp_continuous (Continuous.prodMk_right z)).eventually_eq 1]
    with y hy (hz : c z y = c z 1)
  have := h z y
  rw [hz, h1, hy, mul_comm] at this
  exact mul_right_cancel₀ (h0 1) this

theorem satisfiesTate_of_circle (p : ℕ) [Fact p.Prime] {G : ProfiniteGrp.{0}}
    (h : ∀ H : OpenSubgroup G, HasCircleCoboundaries H.toSubgroup) : SatisfiesTate p G := by
  intro H c n hn hpow hc hcoc
  obtain ⟨ι⟩ := AnabelianReciprocityLaw.Galois.nonempty_ringEquiv_complex p
  have : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.1 H.isClosed.isCompact
  have hι := hc.comp fun u : (PadicAlgCl p)ˣ => ι u
  obtain ⟨b, hb, h⟩ := h H
    (fun x y => ⟨ι (c x y), mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one
      (by rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow x y, Units.val_one, map_one]) hn.ne')⟩)
    (hι.continuous.subtype_mk _) fun x y z => Circle.ext <| by
      have := congrArg (fun u : (PadicAlgCl p)ˣ => ι u) (hcoc x y z)
      simp only [Units.val_mul, map_mul] at this
      exact this
  replace h (x y : H) : ι (c x y) * b (x * y : H) = b x * b y := congrArg Subtype.val (h x y)
  have := isLocallyConstant_cochain (Γ := H.toSubgroup) (c := fun x y => ι (c x y))
    (b := fun x => b x) hι (continuous_subtype_val.comp hb) (fun x => (b x).coe_ne_zero) h
  refine ⟨fun x => .mk0 (ι.symm (b x)) (by simp), .desc _ Units.val (this.comp ι.symm)
    Units.val_injective, fun x y => Units.ext (ι.injective ?_)⟩
  simpa using h x y

theorem exists_equiv_fixingSubgroup (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra ℚ Ω]
    [IsAlgClosure ℚ Ω] : ∃ k : IntermediateField ℚ Ω, NumberField k ∧
      Nonempty (AnabelianReciprocityLaw.GaloisGroup L ≃ₜ* k.fixingSubgroup) := by
  obtain ⟨e⟩ : Nonempty (AlgebraicClosure L ≃ₐ[ℚ] Ω) :=
    have : IsAlgClosure ℚ (AlgebraicClosure L) := ⟨inferInstance, .trans ℚ L _⟩
    ⟨IsAlgClosure.equiv ℚ _ _⟩
  obtain ⟨f, hf⟩ := exists_hom (K := ℚ) (L := L) e.toRingEquiv fun σ x => by simp
  replace hf : ∀ σ x, f σ (e x) = e (σ x) := hf
  let i := e.toAlgHom.comp (IsScalarTower.toAlgHom ℚ L (AlgebraicClosure L))
  have mem (σ) : f σ ∈ i.fieldRange.fixingSubgroup := by
    rintro ⟨_, y, rfl⟩
    exact (hf σ _).trans (congrArg e (σ.commutes y))
  have bijective : Function.Bijective fun σ => (⟨f σ, mem σ⟩ : i.fieldRange.fixingSubgroup) := by
    refine ⟨fun σ τ h => AlgEquiv.ext fun x => e.injective ?_, fun τ => ?_⟩
    · rw [← hf, ← hf, Subtype.mk.inj h]
    · refine ⟨.ofRingEquiv (f := (e.trans (τ.1.trans e.symm)).toRingEquiv)
        fun y => e.symm_apply_eq.2 (τ.2 ⟨_, y, rfl⟩), ?_⟩
      exact Subtype.ext (AlgEquiv.ext (e.surjective.forall.2 fun x =>
        (hf _ x).trans (e.apply_symm_apply _)))
  exact ⟨i.fieldRange, .of_ringEquiv L _ i.toRingHom.rangeRestrictFieldEquiv,
    ⟨{ Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ bijective) (f.continuous.subtype_mk _) with
      map_mul' := fun σ τ => Subtype.ext (map_mul f σ τ) }⟩⟩

theorem satisfiesTate_of_subfields (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (h : ∀ (k : IntermediateField ℚ Ω) [NumberField k], HasCircleCoboundaries k.fixingSubgroup)
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : SatisfiesTate p (galoisGroup K) :=
  satisfiesTate_of_circle p fun H => by
    obtain ⟨k, _, ⟨e⟩⟩ := exists_equiv_fixingSubgroup (fieldOf H) Ω
    exact (h k).of_equiv (e.symm.trans (groupEquiv H))

end MainClauses.AnabelianReciprocity.Tower.Forms.Weil
