import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ResidueDescent.RationalPoint
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Filter
noncomputable section
namespace ArtinGaloisProofs.NoetherDeuringDescent
variable {p : ℕ} [Fact p.Prime]

theorem down (E : Cf p) [FiniteDimensional ℚ_[p] E] {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]
    (hres : ∀ a : A, ∃ e : E, a - algebraMap E A e ∈ maximalIdeal A) (H : Set (ℕ → G)) (r₀ : Rep p (OE E))
    (ρ : (ℕ → G) → GL (Fin p) A)
    (hC : ∀ x : A →ₐ[E] E, ∃ Y : GL (Fin p) (Ql p), ∀ g ∈ H, ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b,
      ‖(Y.val * ((ρ g).val.map fun y => ((x y : E) : Ql p)) * (Y⁻¹).val) a b -
        (((r₀ (g n)).val a b : OE E) : Ql p)‖ ≤ ((p : ℝ)⁻¹) ^ j) :
    ∃ X : GL (Fin p) A, ∀ g ∈ H, ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b, ∃ o : OE E,
      o - (r₀ (g n)).val a b ∈ Ideal.span {(p : OE E) ^ j} ∧
      (X * ρ g * X⁻¹).val a b - algebraMap E A ⟨o, o.2.1⟩ ∈ maximalIdeal A := by
  obtain ⟨x⟩ := exists_pt hres
  obtain ⟨Y, hY⟩ := hC x
  let Mq : (ℕ → G) → Matrix (Fin p) (Fin p) (Ql p) := fun g =>
    Y.val * ((ρ g).val.map fun y => ((x y : E) : Ql p)) * (Y⁻¹).val
  have hmem : ∀ g ∈ H, ∀ a b, Mq g a b ∈ OE E := by
    intro g hg a b
    apply mem_integers_of_approx
    intro j
    obtain ⟨n, hn⟩ := (hY g hg j).exists
    exact ⟨_, ((r₀ (g n)).val a b).2, hn a b⟩
  let M : H → Matrix (Fin p) (Fin p) E := fun g => (ρ g.1).val.map x
  let N : H → Matrix (Fin p) (Fin p) E := fun g =>
    Matrix.of fun a b => ⟨Mq g.1 a b, ((mem_integers_iff_mem_and_norm_le_one E _).1 (hmem g.1 g.2 a b)).1⟩
  have hint : ∀ g : H, Y.val * (M g).map (algebraMap E (Ql p)) = (N g).map (algebraMap E (Ql p)) * Y.val := by
    intro g
    have hN : (N g).map (algebraMap E (Ql p)) = Mq g.1 := by ext a b; rfl
    have hM : (M g).map (algebraMap E (Ql p)) = (ρ g.1).val.map fun y => ((x y : E) : Ql p) := by ext a b; rfl
    rw [hN, hM]
    simp only [Mq, Matrix.mul_assoc]
    rw [Units.inv_mul, Matrix.mul_one]
  have hdet : Y.val.det ≠ 0 := (Matrix.isUnits_det_units Y).ne_zero
  obtain ⟨Xb, hXd, hX⟩ := nd M N Y.val hdet hint
  let Xg : GL (Fin p) E := Matrix.GeneralLinearGroup.mkOfDetNeZero Xb hXd
  refine ⟨Matrix.GeneralLinearGroup.map (algebraMap E A) Xg, ?_⟩
  intro g hg j
  filter_upwards [hY g hg j] with n hn
  intro a b
  have hxf : (x : A →+* E).comp (algebraMap E A) = RingHom.id E := by ext e; simp
  have key : Matrix.GeneralLinearGroup.map (x : A →+* E)
      (Matrix.GeneralLinearGroup.map (algebraMap E A) Xg * ρ g * (Matrix.GeneralLinearGroup.map (algebraMap E A) Xg)⁻¹)
      = Xg * Matrix.GeneralLinearGroup.map (x : A →+* E) (ρ g) * Xg⁻¹ := by
    have hXX : Matrix.GeneralLinearGroup.map (x : A →+* E) (Matrix.GeneralLinearGroup.map (algebraMap E A) Xg) = Xg := by
      ext a b
      rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply]
      exact congrArg Subtype.val (congrArg (fun f : E →+* E => f (Xg a b)) hxf)
    rw [map_mul, map_mul, map_inv, hXX]
  have keyv : (Xg * Matrix.GeneralLinearGroup.map (x : A →+* E) (ρ g) * Xg⁻¹).val = N ⟨g, hg⟩ := by
    rw [Units.val_mul, Units.val_mul]
    have h1 : (Matrix.GeneralLinearGroup.map (x : A →+* E) (ρ g)).val = M ⟨g, hg⟩ := by
      ext a b; rfl
    have hXv : Xg.val = Xb := rfl
    rw [h1, hXv, hX ⟨g, hg⟩, Matrix.mul_assoc, ← hXv, Units.mul_inv, Matrix.mul_one]
  have hent : x ((Matrix.GeneralLinearGroup.map (algebraMap E A) Xg * ρ g *
      (Matrix.GeneralLinearGroup.map (algebraMap E A) Xg)⁻¹).val a b) = N ⟨g, hg⟩ a b := by
    rw [← keyv, ← key]; rfl
  refine ⟨⟨Mq g a b, hmem g hg a b⟩, sub_mem_span E _ _ j (hn a b), ?_⟩
  have := sub_mem_max x ((Matrix.GeneralLinearGroup.map (algebraMap E A) Xg * ρ g *
      (Matrix.GeneralLinearGroup.map (algebraMap E A) Xg)⁻¹).val a b)
  rw [hent] at this
  exact this

end ArtinGaloisProofs.NoetherDeuringDescent
