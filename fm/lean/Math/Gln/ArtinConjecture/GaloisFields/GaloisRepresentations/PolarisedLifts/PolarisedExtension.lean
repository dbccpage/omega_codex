import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.DeformationType

set_option autoImplicit false

open scoped Matrix Classical
open ArtinGalois.Lift

noncomputable section

namespace ArtinGaloisProofs.PolarisedRepresentationExtension

section basic

variable {N : ℕ} {R : Type} [CommRing R]

theorem invTranspose_mul₁₀ (X Y : GL (Fin N) R) : inverseTranspose₆ (X * Y) = inverseTranspose₆ X * inverseTranspose₆ Y :=
  Units.ext (by simp [inverseTranspose₆, Matrix.transpose_mul])

theorem invTranspose_invTranspose₈ (X : GL (Fin N) R) : inverseTranspose₆ (inverseTranspose₆ X) = X :=
  Units.ext (by simp [inverseTranspose₆])

theorem invTranspose_inv₅ (X : GL (Fin N) R) : inverseTranspose₆ X⁻¹ = (inverseTranspose₆ X)⁻¹ :=
  Units.ext (by simp [inverseTranspose₆])

theorem invTranspose_one₄ : inverseTranspose₆ (1 : GL (Fin N) R) = 1 :=
  Units.ext (by simp [inverseTranspose₆])

theorem map_invTranspose₃ {S : Type} [CommRing S] (f : R →+* S) (X : GL (Fin N) R) :
    Matrix.GeneralLinearGroup.map f (inverseTranspose₆ X) = inverseTranspose₆ (Matrix.GeneralLinearGroup.map f X) :=
  Units.ext (by
    show ((X⁻¹).valᵀ).map f = ((Matrix.GeneralLinearGroup.map f X)⁻¹).valᵀ
    rw [← map_inv]
    exact (Matrix.transpose_map).symm)

theorem scalar_of_commute (T : Set (Matrix (Fin N) (Fin N) R)) (hT : Submodule.span R T = ⊤)
    (Y : Matrix (Fin N) (Fin N) R) (hY : ∀ M ∈ T, Commute M Y) :
    ∃ u : R, Y = Matrix.scalar (Fin N) u := by
  have key : ∀ M : Matrix (Fin N) (Fin N) R, Commute M Y := by
    intro M
    have hM : M ∈ Submodule.span R T := hT ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem x hx => exact hY x hx
    | zero => exact Commute.zero_left Y
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul a x _ hx => exact hx.smul_left a
  obtain ⟨u, hu⟩ := Matrix.mem_range_scalar_of_commute_single
    (M := Y) (fun i j _ => key (Matrix.single i j 1))
  exact ⟨u, hu.symm⟩

end basic

section residue

variable {N : ℕ} {K A : Type} [Field K] [CommRing A] [IsLocalRing A] [Algebra K A] (π : A →ₐ[K] K)

omit [IsLocalRing A] in
theorem pi_surj : Function.Surjective π := fun k => ⟨algebraMap K A k, π.commutes k⟩

theorem isUnit_of_pi {a : A} (h : π a ≠ 0) : IsUnit a := by
  by_contra hu
  have : (RingHom.ker π.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (pi_surj π)
  have hk : RingHom.ker π.toRingHom = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal inferInstance
  have : a ∈ RingHom.ker π.toRingHom := hk ▸ (IsLocalRing.mem_maximalIdeal a).2 hu
  exact h this

theorem mem_max_of_pi {a : A} (h : π a = 0) : a ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact (hu.map π).ne_zero h

theorem span_top_of_residue {ι : Type} (M : ι → Matrix (Fin N) (Fin N) A)
    (h : Submodule.span K (Set.range fun i => (M i).map π) = ⊤) :
    Submodule.span A (Set.range M) = ⊤ := by
  set S := Submodule.span A (Set.range M) with hS
  apply eq_top_iff.2
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal A)
    Module.Finite.fg_top ?_ ?_
  · exact (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top).ge
  · intro Z _
    have hle : Submodule.span K (Set.range fun i => (M i).map π) ≤
        (S.restrictScalars K).map (π.toLinearMap.mapMatrix) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨M i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    rw [h] at hle
    obtain ⟨Z₀, hZ₀, he⟩ := hle (Submodule.mem_top (x := Z.map π))
    rw [show Z = Z₀ + (Z - Z₀) by abel]
    refine Submodule.add_mem_sup hZ₀ ?_
    rw [Matrix.matrix_eq_sum_single (Z - Z₀)]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    have hm : (Z - Z₀) i j ∈ IsLocalRing.maximalIdeal A := by
      apply mem_max_of_pi π
      have := congrFun (congrFun he i) j
      simp only [LinearMap.mapMatrix_apply, Matrix.map_apply, AlgHom.toLinearMap_apply] at this
      simp [this]
    have e : Matrix.single i j ((Z - Z₀) i j) = (Z - Z₀) i j • Matrix.single i j (1 : A) := by
      simp [Matrix.smul_single]
    rw [e]
    exact Submodule.smul_mem_smul hm Submodule.mem_top

end residue

variable {N : ℕ} {Γ : Type} [Group Γ]

theorem main (η : Γ →* ℤˣ) (c : Γ) (K : Type) [Field K] (A : Type) [CommRing A] [IsLocalRing A] [Algebra K A]
    (π : A →ₐ[K] K) (h2 : (2 : K) ≠ 0) (hc : η c = -1) (hcc : c * c = 1)
    (ρ : Γ → GL (Fin N) A) (r : Γ → GL (Fin N) K)
    (hρ : ∀ a b, η a = 1 → η b = 1 → ρ (a * b) = ρ a * ρ b) (hr : IsTwistedGroupHom (fun g => η g) ⊤ r)
    (hred : ∀ g, η g = 1 → Matrix.GeneralLinearGroup.map π.toRingHom (ρ g) = r g)
    (hsp : Submodule.span K ((fun g => (r g).val) '' {g | η g = 1}) = ⊤)
    (X : GL (Fin N) A) (hX : ∀ g, η g = 1 → ρ (c * g * c) = X * inverseTranspose₆ (ρ g) * X⁻¹) :
    ∃ ρ' : Γ → GL (Fin N) A, IsTwistedGroupHom (fun g => η g) ⊤ ρ' ∧ (∀ g, η g = 1 → ρ' g = ρ g) ∧
      ∀ g, Matrix.GeneralLinearGroup.map π.toRingHom (ρ' g) = r g := by
  set red := Matrix.GeneralLinearGroup.map (n := Fin N) π.toRingHom with hredd
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hcgc : ∀ g, η g = 1 → η (c * g * c) = 1 := fun g hg => by simp [hg, hc]
  have hmul : ∀ a b, η a = 1 → r (a * b) = r a * r b := fun a b ha => by
    have := hr a trivial b trivial
    simpa [th, ha] using this
  have hmul' : ∀ a b, η a = -1 → r (a * b) = r a * inverseTranspose₆ (r b) := fun a b ha => by
    have := hr a trivial b trivial
    simpa [th, ha, hne] using this
  have r1 : r 1 = 1 := by
    have := hmul 1 1 (map_one η)
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have rcc : r c * inverseTranspose₆ (r c) = 1 := by rw [← hmul' c c hc, hcc, r1]
  have rcgc : ∀ g, η g = 1 → r (c * g * c) = r c * inverseTranspose₆ (r g) * (r c)⁻¹ := fun g hg => by
    rw [mul_assoc, hmul' c _ hc, hmul g c hg, invTranspose_mul₁₀, ← mul_assoc, eq_inv_of_mul_eq_one_right rcc]
  obtain ⟨k, hk⟩ : ∃ k : Kˣ, (red X)⁻¹ * r c = Matrix.GeneralLinearGroup.scalar (Fin N) k := by
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (red X)⁻¹ * r c := ⟨_, rfl⟩
    rw [← hY]
    have hcomm : ∀ g, η g = 1 → Commute (r g) (inverseTranspose₆ Y) := fun g hg => by
      have e := congrArg red (hX g hg)
      rw [map_mul, map_mul, map_inv, hredd, map_invTranspose₃, hred g hg, hred _ (hcgc g hg), rcgc g hg] at e
      have e' : Commute (inverseTranspose₆ (r g)) Y := by
        show inverseTranspose₆ (r g) * Y = Y * inverseTranspose₆ (r g)
        rw [hY, ← mul_left_cancel_iff (a := red X), ← mul_right_cancel_iff (a := (r c)⁻¹), hredd]
        simpa [mul_assoc] using e.symm
      have := congrArg inverseTranspose₆ e'.eq
      rw [invTranspose_mul₁₀ (inverseTranspose₆ (r g)) Y, invTranspose_mul₁₀ Y (inverseTranspose₆ (r g)), invTranspose_invTranspose₈] at this
      exact this
    obtain ⟨k, hk⟩ := scalar_of_commute _ hsp (inverseTranspose₆ Y).val (by
      rintro _ ⟨g, hg, rfl⟩
      exact congrArg Units.val (hcomm g hg).eq)
    by_cases k0 : k = 0
    · subst k0
      have : (1 : Matrix (Fin N) (Fin N) K) = 0 := by
        rw [← (inverseTranspose₆ Y).inv_mul, hk, map_zero, mul_zero]
      have := subsingleton_of_zero_eq_one this.symm
      exact ⟨1, Units.ext (Subsingleton.elim _ _)⟩
    · refine ⟨(Units.mk0 k k0)⁻¹, ?_⟩
      have : inverseTranspose₆ Y = Matrix.GeneralLinearGroup.scalar (Fin N) (Units.mk0 k k0) := Units.ext (by simpa using hk)
      rw [← invTranspose_invTranspose₈ Y, this, map_inv]
      apply Units.ext
      show ((Matrix.GeneralLinearGroup.scalar (Fin N) (Units.mk0 k k0))⁻¹).valᵀ =
        ((Matrix.GeneralLinearGroup.scalar (Fin N) (Units.mk0 k k0))⁻¹).val
      rw [← map_inv]
      exact Matrix.diagonal_transpose _
  set Z : GL (Fin N) A := Matrix.GeneralLinearGroup.scalar (Fin N) (Units.map (algebraMap K A).toMonoidHom k) with hZ
  have hZc : ∀ M : GL (Fin N) A, Commute Z M := fun M => Units.ext (by
    simpa [hZ] using (Matrix.scalar_commute (algebraMap K A (k : K)) (fun r' => Commute.all _ r') M.val).eq)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X * Z := ⟨_, rfl⟩
  have hYr : red Y = r c := by
    rw [hY, map_mul, show red Z = (red X)⁻¹ * r c from ?_, mul_inv_cancel_left]
    rw [hk]
    exact Units.ext (by simp [hredd, hZ, Matrix.diagonal_map, π.commutes])
  have hYc : ∀ g, η g = 1 → ρ (c * g * c) * Y = Y * inverseTranspose₆ (ρ g) := fun g hg => by
    rw [hX g hg, hY, mul_assoc (X * inverseTranspose₆ (ρ g)), inv_mul_cancel_left, mul_assoc, ← (hZc _).eq, ← mul_assoc]
  obtain ⟨U, hU⟩ : ∃ U, U = Y * inverseTranspose₆ Y := ⟨_, rfl⟩
  have hspA : Submodule.span A (Set.range fun g : {g // η g = 1} => (ρ g.1).val) = ⊤ := by
    refine span_top_of_residue π _ ?_
    rw [← hsp]
    congr 1
    ext M
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact ⟨g, hg, (congrArg Units.val (hred g hg)).symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, congrArg Units.val (hred g hg)⟩
  have hUc : ∀ g, η g = 1 → Commute (ρ g) U := fun g hg => by
    have e1 := hYc _ (hcgc g hg)
    rw [show c * (c * g * c) * c = c * c * g * (c * c) by group, hcc, one_mul, mul_one] at e1
    have e2 := congrArg inverseTranspose₆ (hYc g hg)
    rw [invTranspose_mul₁₀ (ρ (c * g * c)) Y, invTranspose_mul₁₀ Y (inverseTranspose₆ (ρ g)), invTranspose_invTranspose₈] at e2
    rw [hU]
    show ρ g * (Y * inverseTranspose₆ Y) = Y * inverseTranspose₆ Y * ρ g
    rw [← mul_assoc, e1, mul_assoc, e2, mul_assoc]
  obtain ⟨u, hu⟩ := scalar_of_commute _ hspA U.val (by
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    exact congrArg Units.val (hUc g hg).eq)
  have hU1 : U = 1 := by
    have e1 : Y.val = U.val * Y.valᵀ := by
      rw [hU]
      show Y.val = Y.val * (Y⁻¹).valᵀ * Y.valᵀ
      rw [mul_assoc, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, mul_one]
    have e2 : Y.valᵀ = U.val * Y.val := by
      conv_lhs => rw [e1]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hu, Matrix.scalar_apply, Matrix.diagonal_transpose,
        ← Matrix.scalar_apply]
      exact ((Matrix.scalar_commute u (fun r' => Commute.all _ r') Y.val).eq).symm
    have e3 : U * U * Y = 1 * Y := Units.ext (by
      show U.val * U.val * Y.val = 1 * Y.val
      rw [mul_assoc, ← e2, ← e1, one_mul])
    have e4 : U.val * U.val = 1 := congrArg Units.val (mul_right_cancel e3)
    have hur : red U = 1 := by rw [hU, map_mul, hredd, map_invTranspose₃, ← hredd, hYr, rcc]
    have hun : IsUnit (U.val + 1) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      apply isUnit_of_pi π
      rw [show π (U.val + 1).det = π.toRingHom (U.val + 1).det from rfl, RingHom.map_det, map_add, map_one,
        show π.toRingHom.mapMatrix U.val = (red U).val from rfl, hur, Units.val_one, one_add_one_eq_two,
        show (2 : Matrix (Fin N) (Fin N) K) = Matrix.diagonal fun _ => (2 : K) from (Matrix.diagonal_ofNat 2).symm,
        Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ h2
    have e5 : (U.val - 1) * (U.val + 1) = 0 := by
      rw [sub_mul, mul_add, e4, mul_one, one_mul]
      abel
    exact Units.ext (sub_eq_zero.1 ((hun.mul_left_eq_zero).1 e5))
  refine ⟨fun g => if η g = 1 then ρ g else ρ (g * c) * Y, ?_, fun g hg => if_pos hg, ?_⟩
  · intro a _ b _
    rcases Int.units_eq_one_or (η a) with ha | ha <;> rcases Int.units_eq_one_or (η b) with hb | hb
    · simp [th, ha, hb, hρ a b ha hb]
    · have e := hρ a (b * c) ha (by simp [hb, hc])
      simp [th, ha, hb, hne, mul_assoc, e]
    · have e := hρ (a * c) (c * b * c) (by simp [ha, hc]) (hcgc b hb)
      rw [show a * c * (c * b * c) = a * (c * c) * b * c by group, hcc, mul_one] at e
      simp [th, ha, hb, hne, mul_assoc]
      rw [← mul_assoc a, e, mul_assoc, hYc b hb]
    · have hbc : η (b * c) = 1 := by simp [hb, hc]
      have e := hρ (a * c) (c * (b * c) * c) (by simp [ha, hc]) (hcgc _ hbc)
      rw [show a * c * (c * (b * c) * c) = a * (c * c) * b * (c * c) by group, hcc, mul_one, mul_one] at e
      have h4 : ρ (a * b) = ρ (a * c) * Y * inverseTranspose₆ (ρ (b * c) * Y) := by
        rw [e, invTranspose_mul₁₀ (ρ (b * c)) Y, mul_assoc (ρ (a * c)) Y, ← mul_assoc Y, ← hYc _ hbc,
          mul_assoc _ Y (inverseTranspose₆ Y), ← hU, hU1, mul_one]
      simpa [th, ha, hb, hne] using h4
  · intro g
    show red (if η g = 1 then ρ g else ρ (g * c) * Y) = _
    rcases Int.units_eq_one_or (η g) with hg | hg
    · rw [if_pos hg]
      exact hred g hg
    · have hgc : η (g * c) = 1 := by simp [hg, hc]
      rw [if_neg (hg ▸ hne), map_mul, hYr, hredd, hred _ hgc, ← hmul _ c hgc, mul_assoc, hcc, mul_one]

end ArtinGaloisProofs.PolarisedRepresentationExtension

namespace ArtinGalois.B8

theorem polExt_holds : PolExt := by
  intro N Γ _ η c K _ A _ _ _ π _ h2 hc hcc ρ r hρ hr hred hsp ⟨X, hX⟩
  exact ArtinGaloisProofs.PolarisedRepresentationExtension.main η c K A π h2 hc hcc ρ r hρ hr hred hsp X hX

end ArtinGalois.B8
