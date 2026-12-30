import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

namespace AbsoluteGrothendieck.PuncturedLineInertia.TwoCocycles
noncomputable section

theorem hc_mu (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M]
    [Algebra (RatFunc k) M] (Ω : Type) [Field Ω] [Algebra M Ω] (C : Type) [Group C] (hC : Nat.card C = p) :
    ∃ e : C →* M, Function.Injective e ∧ (∀ x : C, e x ^ p = 1) ∧
      ∀ w : Ω, w ^ p = 1 → ∃ x : C, algebraMap M Ω (e x) = w := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ0, h0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k p
  have hζ := h0.map_of_injective ((algebraMap (RatFunc k) M).comp RatFunc.C).injective
  set ζ := ((algebraMap (RatFunc k) M).comp RatFunc.C) ζ0
  let ψ : C ≃* rootsOfUnity p M := mulEquivOfPrimeCardEq hC hζ.card_rootsOfUnity
  refine ⟨((Units.coeHom M).comp (rootsOfUnity p M).subtype).comp ψ.toMonoidHom,
    (Units.val_injective.comp Subtype.val_injective).comp ψ.injective, fun x => ?_, fun w hw => ?_⟩
  · rw [← map_pow, show x ^ p = 1 from hC ▸ pow_card_eq_one', map_one]
  · obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective (algebraMap M Ω).injective).eq_pow_of_pow_eq_one hw
    refine ⟨ψ.symm (rootsOfUnity.mkOfPowEq (ζ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])), ?_⟩
    simp

theorem hc_fin {M Ω Q : Type} [Field M] [Field Ω] [Algebra M Ω] [IsGalois M Ω] [Group Q]
    (t : (Ω ≃ₐ[M] Ω) →* Q) (ht : IsLocallyConstant t) :
    ∃ (E : IntermediateField M Ω) (_ : FiniteDimensional M E) (_ : IsGalois M E) (t' : (E ≃ₐ[M] E) →* Q),
      Function.Injective t' ∧ ∀ γ : Ω ≃ₐ[M] Ω, t' (AlgEquiv.restrictNormalHom E γ) = t γ := by
  have hχ : IsOpen (t.ker : Set (Ω ≃ₐ[M] Ω)) := ht.isOpen_fiber 1
  let E := IntermediateField.fixedField t.ker
  have hE : E.fixingSubgroup = t.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨t.ker, t.ker.isClosed_of_isOpen hχ⟩
  have h1 : FiniteDimensional M E := (InfiniteGalois.isOpen_iff_finite E).mp (by rw [hE]; exact hχ)
  have h2 : IsGalois M E := (InfiniteGalois.normal_iff_isGalois E).mp (by rw [hE]; infer_instance)
  have hs : Function.Surjective (AlgEquiv.restrictNormalHom (F := M) (K₁ := Ω) E) :=
    AlgEquiv.restrictNormalHom_surjective Ω
  have hk : (AlgEquiv.restrictNormalHom (F := M) (K₁ := Ω) E).ker = t.ker := E.restrictNormalHom_ker.trans hE
  let t' := (AlgEquiv.restrictNormalHom (F := M) (K₁ := Ω) E).liftOfSurjective hs ⟨t, hk.le⟩
  have h3 : ∀ γ : Ω ≃ₐ[M] Ω, t' (AlgEquiv.restrictNormalHom E γ) = t γ := fun γ =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ γ
  refine ⟨E, h1, h2, t', (injective_iff_map_eq_one t').mpr fun σ hσ => ?_, h3⟩
  obtain ⟨γ, rfl⟩ := hs σ
  rw [h3] at hσ
  exact hk.ge hσ

theorem hc_fac {P Q : Type} [Group P] [Group Q] (q : P →* Q) (hq : Function.Surjective q)
    (hc : q.ker ≤ Subgroup.center P) : ∃ (s : Q → P) (a : Q → Q → q.ker), (∀ x : Q, q (s x) = x) ∧
      (∀ x y : Q, s x * s y = a x y * s (x * y)) ∧
      ∀ x y z : Q, a x y * a (x * y) z = a y z * a x (y * z) := by
  choose s hs using hq
  let a : Q → Q → q.ker := fun x y => ⟨s x * s y * (s (x * y))⁻¹, by simp [MonoidHom.mem_ker, hs, mul_assoc]⟩
  have ha : ∀ x y : Q, s x * s y = a x y * s (x * y) := fun x y => by simp [a]
  refine ⟨s, a, hs, ha, fun x y z => Subtype.ext (mul_right_cancel (b := s (x * y * z)) ?_)⟩
  have h1 := Subgroup.mem_center_iff.mp (hc (a y z).2) (s x)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc, ← ha, ← mul_assoc, ← ha, mul_assoc x, mul_assoc (a y z : P), ← ha,
    ← mul_assoc (a y z : P), ← h1, mul_assoc, mul_assoc, ← ha]

theorem hc_lift (p : ℕ) [Fact p.Prime] : H2ConditionOpenSubgroup p → LiftingStatement p := by
  intro hH k _ _ _ M _ _ _ P Q _ _ q ⟨_, hP, hq, hc, hcard⟩ t ht
  have hp : p.Prime := Fact.out
  have : CharZero M := charZero_of_injective_ringHom ((algebraMap (RatFunc k) M).comp RatFunc.C).injective
  have : IsGalois M (AlgebraicClosure M) := ⟨⟩
  obtain ⟨e, he1, he2, he3⟩ := hc_mu p k M (AlgebraicClosure M) q.ker hcard
  obtain ⟨E, _, _, t', ht1, ht2⟩ := hc_fin t ht
  obtain ⟨s, a, hs, ha, haa⟩ := hc_fac q hq hc
  have he0 : ∀ x, e x ≠ 0 := fun x h => by simpa [h, hp.ne_zero] using he2 x
  obtain ⟨b, hb0, hb⟩ := hH k M E ((hP.of_surjective q hq).of_injective t' ht1)
    (fun σ τ => algebraMap M E (e (a (t' σ) (t' τ)))) (fun σ τ => (map_ne_zero _).mpr (he0 _)) (fun σ τ υ => by
      rw [AlgEquiv.commutes, ← map_mul, ← map_mul, ← map_mul, ← map_mul, map_mul t', map_mul t', haa])
  obtain ⟨x, hx⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
    (fun σ : E ≃ₐ[M] E => Units.mk0 (b σ ^ p) (pow_ne_zero p (hb0 σ))) (fun σ τ => Units.ext (by
      show b (σ * τ) ^ p = σ (b τ ^ p) * b σ ^ p
      rw [map_pow, ← mul_pow, mul_comm, ← hb, mul_pow, ← map_pow, he2, map_one, one_mul]))
  have hx' : ∀ σ : E ≃ₐ[M] E, σ x = b σ ^ p * x := fun σ =>
    congrArg Units.val (div_eq_iff_eq_mul.mp (hx σ))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((x : E) : AlgebraicClosure M) hp.pos
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hr
    exact x.ne_zero (Subtype.ext hr.symm)
  let ρ := AlgEquiv.restrictNormalHom (F := M) (K₁ := AlgebraicClosure M) E
  have hρ : ∀ (γ : AbsoluteGrothendieck.ClassGroupPTorsion.GaM M) (y : E), ((ρ γ y : E) : AlgebraicClosure M) = γ y := fun γ y =>
    AlgEquiv.restrictNormalHom_apply E γ y
  let B : AbsoluteGrothendieck.ClassGroupPTorsion.GaM M → AlgebraicClosure M := fun γ => (b (ρ γ) : E)
  have hB0 : ∀ γ, B γ ≠ 0 := fun γ h => hb0 _ (Subtype.ext h)
  have hB : ∀ γ δ, algebraMap M _ (e (a (t γ) (t δ))) * B (γ * δ) = B γ * γ (B δ) := fun γ δ => by
    have h := congrArg (Subtype.val : E → AlgebraicClosure M) (hb (ρ γ) (ρ δ))
    rw [← map_mul, ht2, ht2, MulMemClass.coe_mul, MulMemClass.coe_mul, hρ] at h
    exact h
  have hw : ∀ γ : AbsoluteGrothendieck.ClassGroupPTorsion.GaM M, (γ r / (r * B γ)) ^ p = 1 := fun γ => by
    have h := congrArg (Subtype.val : E → AlgebraicClosure M) (hx' (ρ γ))
    rw [hρ, MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← hr, map_pow, ← mul_pow, mul_comm] at h
    rw [div_pow, h]
    exact div_self (pow_ne_zero p (mul_ne_zero hr0 (hB0 γ)))
  choose u hu using fun γ => he3 _ (hw γ)
  have hinj := (algebraMap M (AlgebraicClosure M)).injective.comp he1
  have huu : ∀ γ δ, u (γ * δ) = u γ * u δ * a (t γ) (t δ) := fun γ δ => by
    apply hinj
    have h1 : algebraMap M (AlgebraicClosure M) (e (u δ)) = γ (δ r) / (γ r * γ (B δ)) := by
      rw [← γ.commutes, hu, map_div₀, map_mul]
    have h2 : γ (B δ) = algebraMap M _ (e (a (t γ) (t δ))) * B (γ * δ) / B γ := by
      rw [hB, mul_div_cancel_left₀ _ (hB0 γ)]
    have h3 : algebraMap M (AlgebraicClosure M) (e (a (t γ) (t δ))) ≠ 0 := (map_ne_zero _).mpr (he0 _)
    have h4 : γ r ≠ 0 := (map_ne_zero _).mpr hr0
    have h5 := hB0 γ
    have h6 := hB0 (γ * δ)
    simp only [Function.comp_apply, map_mul]
    rw [h1, h2, hu, hu, AlgEquiv.mul_apply]
    field_simp
  refine ⟨MonoidHom.mk' (fun γ => (u γ : P) * s (t γ)) fun γ δ => ?_, ?_, fun γ => ?_⟩
  · have h1 := Subgroup.mem_center_iff.mp (hc (u δ).2) (s (t γ))
    rw [huu, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc, ← ha, mul_assoc, mul_assoc,
      ← mul_assoc (s (t γ)), h1, mul_assoc]
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun γ => ?_
    have h1 : IsOpen ((fun δ : AbsoluteGrothendieck.ClassGroupPTorsion.GaM M => γ⁻¹ * δ) ⁻¹' (MulAction.stabilizer (AbsoluteGrothendieck.ClassGroupPTorsion.GaM M) r : Set _)) :=
      (stabilizer_isOpen_of_isIntegral r).preimage (continuous_const.mul continuous_id)
    filter_upwards [ht.eventually_eq γ, h1.mem_nhds (x := γ) (by simp)] with δ h2 h3
    have h4 : δ r = γ r := γ.symm_apply_eq.mp h3
    have h5 : ρ δ = ρ γ := ht1 (by rw [ht2, ht2, h2])
    have h6 : u δ = u γ := hinj (by
      show algebraMap M _ (e (u δ)) = algebraMap M _ (e (u γ))
      rw [hu, hu, h4]
      simp only [B, h5])
    show (u δ : P) * s (t δ) = u γ * s (t γ)
    rw [h6, h2]
  · show q ((u γ : P) * s (t γ)) = t γ
    rw [map_mul, hs, (u γ).2, one_mul]

end
end AbsoluteGrothendieck.PuncturedLineInertia.TwoCocycles
