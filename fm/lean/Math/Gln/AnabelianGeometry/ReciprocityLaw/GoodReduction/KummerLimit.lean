import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.KummerLimitTate
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Kummer
open Matrix Filter Topology

variable {k : Type} [Field k] {C : FieldCurve k}

def IsUnramified (χ : C.geometric →* C.Ωˣ) : Prop :=
  IsOpen (χ.ker : Set C.geometric) ∧ ∀ V ∈ C.places, ∀ x : C.geometric, x.1 ∈ C.inertia V → χ x = 1

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {ψ : ℚ_[ℓ] →+ Additive C.Ωˣ}

theorem IsTate.mem_cohomology_iff (h : IsTate ℓ ψ) (f : C.geometric → ℚ_[ℓ]) :
    f ∈ cohomology C ℓ ↔ ∀ a : ℚ_[ℓ], ∃ χ : C.geometric →* C.Ωˣ, IsUnramified χ ∧
      ∀ x, ψ (a * f x) = .ofMul (χ x) := by
  constructor
  · rintro ⟨hc, hm, hi⟩ a
    refine ⟨.mk' (fun x => (ψ (a * f x)).toMul) fun x y => by simp [hm, mul_add],
      ⟨?_, fun V hV x hx => by simp [hi V hV x hx]⟩, fun _ => rfl⟩
    exact ((isLocallyConstant_of_eventually h.eventually).isOpen_fiber 0).preimage
      (f := fun x => a * f x) (continuous_const.mul hc)
  · intro H
    choose χ hχ hf using H
    refine ⟨Metric.continuous_iff'.2 fun x ε hε => ?_,
      fun x y => h.ext fun a => by simp [mul_add, hf],
      fun V hV x hx => h.ext fun a => by simp [hf, (hχ a).2 V hV x hx]⟩
    obtain ⟨a, ha⟩ := h.exists_dist_lt hε
    filter_upwards [((hχ a).1.preimage (f := fun y => x⁻¹ * y) (by fun_prop)).mem_nhds
      (x := x) (by simp)] with y hy
    exact ha _ _ (by simp only [smul_eq_mul, hf, (χ a).eq_iff.2 hy])

theorem IsTate.eventually_forall [CharZero k] (h : IsTate ℓ ψ) (f : cohomology C ℓ) :
    ∀ᶠ a in 𝓝 0, ∀ x, ψ (a * f.1 x) = 0 := by
  have : CompactSpace C.geometric := isCompact_iff_compactSpace.1 C.isClosed_geometric.isCompact
  refine ((isCompact_range f.2.1).eventually_forall_of_forall_eventually
    (P := fun a y => ψ (a * y) = 0) fun y _ => ?_).mono fun a ha x => ha _ ⟨x, rfl⟩
  exact (continuous_mul.tendsto' (0, y) 0 (zero_mul y)).eventually h.eventually

end

theorem exists_equiv_cohomology [CharZero k] {ℓ N : ℕ} [Fact ℓ.Prime] {T : Type} [AddCommGroup T]
    (b : (Fin N → ℚ_[ℓ]) →+ T) (hker : ∀ v, b v = 0 ↔ ∀ j, ‖v j‖ ≤ 1)
    (hrange : ∀ x (n : ℕ), ℓ ^ n • x = 0 → x ∈ b.range) (c : T → C.geometric →* C.Ωˣ)
    (hadd : ∀ x y, c (x + y) = c x * c y) (hinj : ∀ x, c x = 1 → x = 0)
    (hc : ∀ χ, IsUnramified χ ↔ ∃ x, c x = χ) :
    ∃ e : (Fin N → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] cohomology C ℓ,
      ∀ (s : C.Ω ≃+* C.Ω) (M : Matrix (Fin N) (Fin N) ℚ_[ℓ]) (x y : C.geometric),
        (∀ v, (c (b (M *ᵥ v)) y : C.Ω) = s (c (b v) x)) → ∀ v, (e (M *ᵥ v)).1 y =
          ((cyclotomicCharacter C.Ω ℓ s : ℤ_[ℓ]) : ℚ_[ℓ]) * (e v).1 x := by
  have : CharZero C.Ω := charZero_of_injective_algebraMap (algebraMap k C.Ω).injective
  obtain ⟨ψ, hψ⟩ := exists_isTate ℓ C.Ω
  have hb : IsTate ℓ b := ⟨fun v => by rw [hker, pi_norm_le_iff_of_nonneg zero_le_one], hrange⟩
  let p (x : C.geometric) : T →+ Additive C.Ωˣ := .mk' (fun t => .ofMul (c t x)) (by simp [hadd])
  have hp {t u : T} (h : ∀ x, p x t = p x u) : t = u :=
    sub_eq_zero.1 <| hinj _ <| MonoidHom.ext fun x =>
      show p x (t - u) = 0 by rw [map_sub, h, sub_self]
  have hex (v x) : ∃ z, ∀ a, ψ (a * z) = p x (b (a • v)) :=
    hψ.exists_eq ((p x).comp (b.comp ((smulAddHom ℚ_[ℓ] _).flip v)))
      ((hb.eventually_smul v).mono fun a ha => by simp [ha])
  choose f hf using hex
  let e : (Fin N → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] cohomology C ℓ :=
    { toFun v := ⟨f v, (hψ.mem_cohomology_iff _).2 fun a =>
        ⟨c (b (a • v)), (hc _).2 ⟨_, rfl⟩, fun x => hf v x a⟩⟩
      map_add' v w := Subtype.ext <| funext fun x => hψ.ext fun a => by simp [mul_add, hf]
      map_smul' r v := Subtype.ext <| funext fun x => hψ.ext fun a => by
        simp [← mul_assoc, hf, mul_smul] }
  refine ⟨.ofBijective e ⟨fun v w h => hb.ext fun a => hp fun x => ?_, fun g => ?_⟩,
    fun s M x y h v => hψ.ext fun a => ?_⟩
  · rw [← hf, ← hf, show f v = f w from congrArg Subtype.val h]
  · have hex (a) : ∃ t, ∀ x, p x t = ψ (a * g.1 x) := by
      obtain ⟨χ, hχ, h⟩ := (hψ.mem_cohomology_iff _).1 g.2 a
      obtain ⟨t, rfl⟩ := (hc χ).1 hχ
      exact ⟨t, fun x => (h x).symm⟩
    choose φ hφ using hex
    obtain ⟨v, hv⟩ := hb.exists_eq (.mk' φ fun a a' => hp fun x => by simp [hφ, add_mul])
      ((hψ.eventually_forall g).mono fun a ha => hp fun x => by simp [hφ, ha])
    exact ⟨v, Subtype.ext <| funext fun x => hψ.ext fun a =>
      (hf v x a).trans (by rw [hv]; exact hφ a x)⟩
  · change ψ (a * f (M *ᵥ v) y) = ψ (a * (_ * f v x))
    refine Additive.toMul.injective (Units.ext ?_)
    rw [mul_left_comm, ← hψ.map_eq, hf, hf, ← mulVec_smul]
    exact h _

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Kummer
