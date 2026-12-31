import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.LiftOfKilledObstruction
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.UnramifiedCochains
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Filter IsLocalRing TensorProduct

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

section ModN
variable {R₀ C : Type} [CommRing R₀] [CommRing C] [Algebra O C] (φ : R₀ →+* 𝒰 O D.K n ⧸ 𝔶) (g : 𝒰 O D.K n →ₐ[O] C)
  (N : Ideal C) (h𝔶 : ∀ y ∈ 𝔶, ∀ z ∈ N, g y * z = 0)

def scalarPreimage (r : R₀) : 𝒰 O D.K n := (Ideal.Quotient.mk_surjective (φ r)).choose

omit [IsScal p O] in
include h𝔶 in
theorem act_eq (r : R₀) (u : 𝒰 O D.K n) (h : φ r = Ideal.Quotient.mk 𝔶 u) (z : C) (hz : z ∈ N) :
    g (scalarPreimage φ r) * z = g u * z := by
  have hm : scalarPreimage φ r - u ∈ 𝔶 := Ideal.Quotient.eq.1 (by rw [scalarPreimage, (Ideal.Quotient.mk_surjective (φ r)).choose_spec, h])
  have := h𝔶 _ hm z hz
  rw [map_sub, sub_mul] at this
  exact sub_eq_zero.1 this

omit [IsScal p O] in
@[reducible] def idealModuleViaPreimage : Module R₀ N where
  smul r z := ⟨g (scalarPreimage φ r) * z, N.mul_mem_left _ z.2⟩
  one_smul z := Subtype.ext (by
    show g (scalarPreimage φ 1) * z = z
    rw [act_eq φ g N h𝔶 1 1 (by simp) z z.2]; simp)
  mul_smul r s z := Subtype.ext (by
    show g (scalarPreimage φ (r * s)) * z = g (scalarPreimage φ r) * (g (scalarPreimage φ s) * z)
    rw [← mul_assoc, ← map_mul, act_eq φ g N h𝔶 (r * s) (scalarPreimage φ r * scalarPreimage φ s) (by
      rw [map_mul, map_mul, scalarPreimage, scalarPreimage, (Ideal.Quotient.mk_surjective (φ r)).choose_spec,
        (Ideal.Quotient.mk_surjective (φ s)).choose_spec]) z z.2])
  smul_zero r := Subtype.ext (by show g _ * 0 = 0; simp)
  smul_add r a b := Subtype.ext (by show g _ * (a + b : C) = g _ * a + g _ * b; ring)
  add_smul r s z := Subtype.ext (by
    show g (scalarPreimage φ (r + s)) * z = g (scalarPreimage φ r) * z + g (scalarPreimage φ s) * z
    rw [← add_mul, ← map_add, act_eq φ g N h𝔶 (r + s) (scalarPreimage φ r + scalarPreimage φ s) (by
      rw [map_add, map_add, scalarPreimage, scalarPreimage, (Ideal.Quotient.mk_surjective (φ r)).choose_spec,
        (Ideal.Quotient.mk_surjective (φ s)).choose_spec]) z z.2])
  zero_smul z := Subtype.ext (by
    show g (scalarPreimage φ 0) * z = 0
    rw [act_eq φ g N h𝔶 0 0 (by simp) z z.2]; simp)
end ModN

def AuxiliaryPrimeCondition₃ {R₀ : Type} [CommRing R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀) (g : D.K.G) : Submodule R₀ (MatrixVectorAlgebra n R₀) :=
  Submodule.span R₀ (Set.range (MatrixVectorAlgebra.z (R := R₀) (n := n))) ⊔ Submodule.span R₀ (Set.range fun a : ℕ => (X g - 1) ^ a)

section W
variable {R₀ : Type} [CommRing R₀] [IsCNL R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀)

omit [IsCNL R₀] [IsScal p O] in
theorem adjointAction_eq_one_of_mem_kernel (S₀ : D.K.Lev) (h : ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀ → X x = 1) :
    ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀ → adX X x = 1 := fun x hx => LinearMap.ext fun a => by
  rw [show adX X x = LinearMap.mulLeftRight R₀ (X x, X x⁻¹) from rfl, LinearMap.mulLeftRight_apply, h x hx, h x⁻¹ (inv_mem hx)]
  simp

theorem J_mul_left (J : Ideal R₀) (x : MatrixVectorAlgebra n R₀) {b : MatrixVectorAlgebra n R₀} (hb : b ∈ J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀))) :
    x * b ∈ J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)) := by
  have : J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)) ≤ (J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀))).comap (LinearMap.mulLeft R₀ x) :=
    Submodule.smul_le.2 fun r hr m _ => by
      simp only [Submodule.mem_comap, LinearMap.mulLeft_apply, mul_smul_comm]
      exact Submodule.smul_mem_smul hr trivial
  exact this hb

theorem J_mul_right (J : Ideal R₀) (x : MatrixVectorAlgebra n R₀) {b : MatrixVectorAlgebra n R₀} (hb : b ∈ J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀))) :
    b * x ∈ J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)) := by
  have : J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)) ≤ (J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀))).comap (LinearMap.mulRight R₀ x) :=
    Submodule.smul_le.2 fun r hr m _ => by
      simp only [Submodule.mem_comap, LinearMap.mulRight_apply, smul_mul_assoc]
      exact Submodule.smul_mem_smul hr trivial
  exact this hb

theorem comm_of_mem_Wc (g : D.K.G) : ∀ a ∈ AuxiliaryPrimeCondition₃ X g, X g * a = a * X g := by
  intro a ha
  have hle : AuxiliaryPrimeCondition₃ X g ≤ (Subalgebra.centralizer R₀ ({X g} : Set (MatrixVectorAlgebra n R₀))).toSubmodule := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff,
        forall_eq]
      exact (MatrixVectorAlgebra.central (a := MatrixVectorAlgebra.z (R := R₀) j) (MatrixVectorAlgebra.z_y j) (X g)).symm
    · rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff,
        forall_eq]
      exact (((Commute.refl (X g)).sub_right (Commute.one_right _)).pow_right k).eq
  have := hle ha
  simp only [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] at this
  exact this

theorem pow_sub_mem (J : Ideal R₀) (y d : MatrixVectorAlgebra n R₀) (hd : d ∈ J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀))) (a : ℕ) :
    (y + d) ^ a - y ^ a ∈ J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show (y + d) ^ (a + 1) - y ^ (a + 1) = ((y + d) ^ a - y ^ a) * (y + d) + y ^ a * d by noncomm_ring]
    exact add_mem (J_mul_right _ _ ih) (J_mul_left _ _ hd)

theorem auxiliaryPrimeCondition_le (J : Ideal R₀) (x x' : MatrixVectorAlgebra n R₀) (h : x' - x ∈ J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀))) :
    Submodule.span R₀ (Set.range (MatrixVectorAlgebra.z (R := R₀) (n := n))) ⊔ Submodule.span R₀ (Set.range fun a : ℕ => (x' - 1) ^ a) ⊔
      J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)) ≤
    Submodule.span R₀ (Set.range (MatrixVectorAlgebra.z (R := R₀) (n := n))) ⊔ Submodule.span R₀ (Set.range fun a : ℕ => (x - 1) ^ a) ⊔
      J • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)) := by
  refine sup_le (sup_le (le_sup_left.trans le_sup_left) (Submodule.span_le.2 ?_)) le_sup_right
  rintro _ ⟨a, rfl⟩
  have e : (x' - 1) ^ a = (x - 1) ^ a + (((x - 1) + (x' - x)) ^ a - (x - 1) ^ a) := by
    rw [show (x - 1) + (x' - x) = x' - 1 by abel]; abel
  show (x' - 1) ^ a ∈ _
  rw [e]
  exact add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨a, rfl⟩)))
    (Submodule.mem_sup_right (pow_sub_mem J _ _ h a))

theorem adjointAction_sub_mem_maximalIdeal_pow_smul (hc : ∀ k : ℕ, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U →
      X (g * u) - X g ∈ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀))) :
    ∀ k : ℕ, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U → ∀ a,
      adX X (g * u) a - adX X g a ∈ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)) := by
  intro k
  obtain ⟨U, hU⟩ := hc k
  refine ⟨U, fun g u hu a => ?_⟩
  set J := (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀))
  have h1 := hU g u hu
  have hu' : ((g * u⁻¹ * g⁻¹ : D.K.G) : 𝔾 p) ∈ U := by
    have h := U.isNormal'.conj_mem _ (inv_mem hu) (g : 𝔾 p)
    push_cast
    exact h
  have h2 : X (g * u)⁻¹ - X g⁻¹ ∈ J := by
    have := hU g⁻¹ (g * u⁻¹ * g⁻¹) hu'
    rwa [show g⁻¹ * (g * u⁻¹ * g⁻¹) = (g * u)⁻¹ by group] at this
  have hA : ∀ x y, adX X x y = X x * y * X x⁻¹ := fun x y => by
    rw [show adX X x = LinearMap.mulLeftRight R₀ (X x, X x⁻¹) from rfl, LinearMap.mulLeftRight_apply]
  rw [hA, hA]
  set d₁ := X (g * u) - X g
  set d₂ := X (g * u)⁻¹ - X g⁻¹
  have : X (g * u) * a * X (g * u)⁻¹ - X g * a * X g⁻¹ = d₁ * a * X g⁻¹ + X g * a * d₂ + d₁ * a * d₂ := by
    simp only [d₁, d₂]; noncomm_ring
  rw [this]
  exact add_mem (add_mem (J_mul_right _ _ (J_mul_right _ _ h1)) (J_mul_left _ _ h2)) (J_mul_left _ _ h2)

theorem adX_eq_self_of_mem_Wc : ∀ g ∈ (Set.univ : Set D.K.G), D.K.ε g = 1 → ∀ a ∈ AuxiliaryPrimeCondition₃ X g, adX X g a = a := by
  intro g _ _ a ha
  rw [show adX X g = LinearMap.mulLeftRight R₀ (X g, X g⁻¹) from rfl, LinearMap.mulLeftRight_apply, comm_of_mem_Wc X g a ha,
    mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
theorem Wc_conj_eq_map : ∀ g ∈ (Set.univ : Set D.K.G), ∀ h, AuxiliaryPrimeCondition₃ X (h * g * h⁻¹) = (AuxiliaryPrimeCondition₃ X g).map (adX X h) := by
  intro g _ h
  have hX1 : X h⁻¹ * X h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hX2 : X h * X h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hA : ∀ y, adX X h y = X h * y * X h⁻¹ := fun y => by
    rw [show adX X h = LinearMap.mulLeftRight R₀ (X h, X h⁻¹) from rfl, LinearMap.mulLeftRight_apply]
  have cp : ∀ (y : MatrixVectorAlgebra n R₀) (k : ℕ), X h * y ^ k * X h⁻¹ = (X h * y * X h⁻¹) ^ k := by
    intro y k
    induction k with
    | zero => simp [hX2]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih,
        show X h * y ^ k * X h⁻¹ * (X h * y * X h⁻¹) = X h * y ^ k * (X h⁻¹ * X h) * y * X h⁻¹ by noncomm_ring, hX1]
      noncomm_ring
  have e1 : X (h * g * h⁻¹) - 1 = X h * (X g - 1) * X h⁻¹ := by
    rw [map_mul, map_mul, mul_sub, sub_mul, mul_one, hX2]
  unfold AuxiliaryPrimeCondition₃
  rw [Submodule.map_sup, Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
  congr 3
  · funext j
    simp only [Function.comp, hA, (MatrixVectorAlgebra.central (a := MatrixVectorAlgebra.z (R := R₀) j) (MatrixVectorAlgebra.z_y j) (X h)).symm, mul_assoc, hX2, mul_one]
  · funext k
    simp only [Function.comp, hA, cp, e1]
theorem Wc_mul_sup_eq_of_mem (hc : ∀ k : ℕ, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U →
      X (g * u) - X g ∈ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀))) :
    ∀ k : ℕ, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g ∈ (Set.univ : Set D.K.G), ∀ u : D.K.G, (u : 𝔾 p) ∈ U →
      AuxiliaryPrimeCondition₃ X (g * u) ⊔ (maximalIdeal R₀ ^ k) • ⊤ = AuxiliaryPrimeCondition₃ X g ⊔ (maximalIdeal R₀ ^ k) • ⊤ := by
  intro k
  obtain ⟨U, hU⟩ := hc k
  refine ⟨U, fun g _ u hu => le_antisymm (auxiliaryPrimeCondition_le _ _ _ (hU g u hu)) (auxiliaryPrimeCondition_le _ _ _ ?_)⟩
  rw [show X g - X (g * u) = -(X (g * u) - X g) by abel]
  exact neg_mem (hU g u hu)
omit [IsCNL R₀] [IsScal p O] in
theorem Wc_mul_eq_of_mem_pKer (S₀ : D.K.Lev) (h : ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀ → X x = 1) :
    ∀ g ∈ (Set.univ : Set D.K.G), ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀ → AuxiliaryPrimeCondition₃ X (g * x) = AuxiliaryPrimeCondition₃ X g := fun g _ x hx => by
  simp [AuxiliaryPrimeCondition₃, map_mul, h x hx]
end W

end ArtinAllFieldsProofs.BasePointObstruction
