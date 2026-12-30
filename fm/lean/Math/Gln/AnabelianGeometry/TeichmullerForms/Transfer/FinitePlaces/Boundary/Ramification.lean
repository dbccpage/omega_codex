import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
open Filter
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {X K : IntermediateField Qbar F} {t : Set F} {s f g : F}
  {z : Point F} {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}

theorem finite_conjugates [IsGalois X F] (f : F) : (Set.range fun σ : F ≃ₐ[X] F => σ f).Finite :=
  ((minpoly X f).rootSet_finite F).subset <| Set.range_subset_iff.2 fun σ =>
    Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral f), by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩

variable {p : ℕ} [Fact p.Prime] (T : Tower p F) {a : Point F}

theorem exists_ramified (ha : a ∉ T.interior) {Z : IntermediateField Qbar F} (hZ : Z.FG) :
    ∃ W : IntermediateField Qbar F, W.FG ∧ ∀ z, Point.SameCentre T.X T.t a z → ¬ z.IsUnramified Z W T.t := by
  have ht := T.isLinearSystem.mono le_top
  have hfix : ∀ σ : F ≃ₐ[T.X] F, ∀ s ∈ T.t, σ.toRingEquiv s = s :=
    fun σ s hs => σ.commutes ⟨s, T.isLinearSystem.subset hs⟩
  have hiff := fun σ z => Point.isFixedBy_iff (z := z) ht (hfix σ) fun _ => Iff.rfl
  have hmap : ∀ (σ : F ≃ₐ[T.X] F) {z z' : Point F}, Point.SameCentre ⊤ T.t z z' →
      Point.SameCentre ⊤ T.t (z.map σ.toRingEquiv) (z'.map σ.toRingEquiv) :=
    fun σ _ _ h => h.map ht.finite (hfix σ) fun _ => Iff.rfl
  have hinv : ∀ (σ : F ≃ₐ[T.X] F) {z z' : Point F}, Point.SameCentre ⊤ T.t (z.map σ.toRingEquiv) z' →
      Point.SameCentre ⊤ T.t (z'.map σ⁻¹.toRingEquiv) z := fun σ z _ h => by
    have e : σ⁻¹.toRingEquiv * σ.toRingEquiv = 1 := RingEquiv.ext σ.symm_apply_apply
    simpa only [Point.map_map, e, Point.map_one] using (hmap σ⁻¹ h).symm
  obtain ⟨S, hS⟩ := hZ
  have := fun f : F => (finite_conjugates (X := T.X) f).to_subtype
  obtain ⟨σ, hσ, σ', hσ', hne, e⟩ := (T.ramified a ha).exists_ne_map_eq_of_mapsTo
    (f := fun (σ : F ≃ₐ[T.X] F) (f : S) (g : Set.range fun τ : F ≃ₐ[T.X] F => τ f.1) =>
      (⟨σ g.1, σ, rfl⟩ : Set.range fun τ : F ≃ₐ[T.X] F => τ g.1)) (Set.mapsTo_univ _ _) Set.finite_univ
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hne
  refine ⟨_, IntermediateField.fg_adjoin_of_finite (finite_conjugates (X := T.X) w), fun z hz h => ?_⟩
  obtain ⟨τ, hτ⟩ := hz.exists_map T.isLinearSystem
  let ρ := τ * (σ'⁻¹ * (σ * τ⁻¹))
  have hρ : ∀ f, ρ f = f ↔ σ (τ.symm f) = σ' (τ.symm f) := fun f =>
    τ.eq_symm_apply.symm.trans σ'.symm_apply_eq
  have hZ : ∀ f ∈ Z, ρ f = f := fun f hf => by
    rw [← hS] at hf
    induction hf using IntermediateField.adjoin_induction with
    | mem f hf => exact (hρ f).2 (congrArg Subtype.val (congrFun₂ e ⟨f, hf⟩ ⟨_, τ.symm, rfl⟩))
    | algebraMap c => exact ρ.commutes (algebraMap Qbar T.X c)
    | add _ _ _ _ h h' => rw [map_add, h, h']
    | inv _ _ h => rw [map_inv₀, h]
    | mul _ _ _ _ h h' => rw [map_mul, h, h']
  have h₁ := (hmap σ (hinv τ hτ)).trans ht ((hiff σ a).1 hσ)
  have h₂ := (hmap τ ((hmap σ'⁻¹ h₁).trans ht (hinv σ' ((hiff σ' a).1 hσ')))).trans ht hτ
  exact hw (by
    simpa using (hρ _).1 (h (.ofRingEquiv (f := ρ.toRingEquiv) fun f => hZ f f.2) ((hiff ρ z).2 h₂) (τ w)
      (IntermediateField.subset_adjoin _ _ ⟨τ, rfl⟩)))

theorem exists_vanishing (ha : a ∉ T.interior) (C : Coordinates F d) (hx : ∀ i, C.x i ∈ T.X) {e : Set F}
    (he : IsFree T.X T.t e) (hs : a.InChart e s) (hf : f ∈ C.topForms e) :
    ∃ A : PeriodMap p F, T.X ≤ A.X ∧ IsSmoothLevel A.X T.t ∧
      (∀ K, A.X ≤ K → ∀ z : Point F, z.stalk K A.t = z.stalk K T.t) ∧
      ∀ z, Point.SameCentre T.X T.t a z → ∀ C' : Coordinates F d, C'.IsEtaleAt A.X T.t z →
        f / (s * C.jacobian C'.x) ∈ z.stalk A.X T.t ∧ z (f / (s * C.jacobian C'.x)) = 0 := by
  obtain ⟨B, hfB, hXB, hB, -⟩ := T.exists_periodMap
    (IntermediateField.fg_adjoin_of_finite (F := Qbar) (Set.finite_singleton f))
  obtain ⟨W, hW, hram⟩ := exists_ramified T ha B.fg
  obtain ⟨A, hle, hXA, hA, hst⟩ := T.exists_periodMap (IntermediateField.fg_sup B.fg hW)
  obtain ⟨hBA, hWA⟩ := sup_le_iff.1 hle
  refine ⟨A, hXA, hA, hst, fun z hz C' hC' => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hB.exists_isEtaleAt C z
  have hx₁ := fun i => Point.stalk_mono hBA (hC₁.x_mem i)
  have h₁ := Point.stalk_mono hBA (hC₁.div_mem_stalk hB.isLinearSystem (fun i => hXB (hx i))
    (hXB (he.1.subset hs.1)) (fun s' hs' => Point.stalk_mono hXB
      (hz.stalk_eq T.isLinearSystem ▸ he.div_mem_stalk T.isLinearSystem hs hs')) hf
    (hfB (IntermediateField.subset_adjoin _ _ rfl)))
  have h₂ := hC'.jacobian_mem hA.isLinearSystem hx₁
  have h₃ : z (C'.jacobian C₁.x) = 0 := by_contra fun h => hram z hz
    ((((hC'.isEtaleAt_iff hA.isLinearSystem hx₁).2 h).isUnramified hB.isLinearSystem hBA
      fun i => Point.mem_of_mem_stalk (hC₁.x_mem i)).mono le_rfl hWA)
  have e : f / (s * C.jacobian C'.x) = f / (s * C.jacobian C₁.x) * C'.jacobian C₁.x := by
    rw [C.jacobian_eq_mul C' C₁.x, ← mul_assoc, ← div_div _ _ (C'.jacobian _),
      div_mul_cancel₀ _ (C'.jacobian_ne_zero C₁)]
  rw [e, z.value_mul (Point.mem_ring_of_mem_stalk h₁) (Point.mem_ring_of_mem_stalk h₂), h₃]
  exact ⟨(z.localRing hA.isLinearSystem).mul_mem h₁ h₂, mul_zero _⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
