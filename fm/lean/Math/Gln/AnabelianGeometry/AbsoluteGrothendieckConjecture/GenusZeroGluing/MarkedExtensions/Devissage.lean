import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements

namespace AbsoluteGrothendieck.GenusZeroProLGluing
variable {l : ℕ} [Fact l.Prime] {A : Type} [Group A] {w : A →* ℤ_[l]ˣ} {J : ℕ → Subgroup A} {I : ℕ → Type}
  {φ : ∀ m : ℕ, I m → A → ℤ_[l]}

theorem co_pow {u : ℤ_[l]ˣ} (hu : ¬ IsOfFinOrder u) {m : ℕ} (hm : 1 ≤ m) : (1 : ℤ_[l]) - (u : ℤ_[l]) ^ m ≠ 0 := by
  intro h
  apply hu
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact (sub_eq_zero.1 h).symm

theorem co_anti (hF : Filt l w J I φ) {j m : ℕ} (hj : 1 ≤ j) (h : j ≤ m) : J m ≤ J j := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact fun a ha => ih (((hF.2.2.2 m (hj.trans hm)).1 a).1 ha).1

theorem co_inv (hF : Filt l w J I φ) {m : ℕ} (hm : 1 ≤ m) (i : I m) {a : A} (ha : a ∈ J m) :
    φ m i a⁻¹ = - φ m i a := by
  have h1 := (hF.2.2.2 m hm).2.1 i 1 (J m).one_mem 1 (J m).one_mem
  rw [one_mul] at h1
  have h2 := (hF.2.2.2 m hm).2.1 i a ha a⁻¹ ((J m).inv_mem ha)
  rw [mul_inv_cancel, left_eq_add.1 h1] at h2
  linear_combination -h2

theorem co_comm (hF : Filt l w J I φ) {m : ℕ} (hm : 1 ≤ m) (i : I m) {a : A} (ha : a ∈ J m) (β : A) :
    φ m i (a * β * a⁻¹ * β⁻¹) = (1 - (w β : ℤ_[l]) ^ m) * φ m i a := by
  have e : a * β * a⁻¹ * β⁻¹ = a * (β * a⁻¹ * β⁻¹) := by group
  rw [e, (hF.2.2.2 m hm).2.1 i a ha _ ((hF.2.1 m).conj_mem _ ((J m).inv_mem ha) β),
    (hF.2.2.2 m hm).2.2 i β _ ((J m).inv_mem ha), co_inv hF hm i ha]
  ring

theorem co_uni (hF : Filt l w J I φ) {β a : A} (hβ : ¬ IsOfFinOrder (w β)) (ha : w a = 1) {m : ℕ}
    (h : a * β * a⁻¹ * β⁻¹ ∈ J m) {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) : a ∈ J j := by
  induction j, hj using Nat.le_induction with
  | base => rw [hF.1]; exact ha
  | succ j hj ih =>
    have h1 := ih (by omega)
    refine ((hF.2.2.2 j hj).1 a).2 ⟨h1, fun i => ?_⟩
    have h2 := (((hF.2.2.2 j hj).1 _).1 (co_anti hF (by omega) hjm h)).2 i
    rw [co_comm hF hj i h1] at h2
    exact (mul_eq_zero.1 h2).resolve_left (co_pow hβ hj)

variable (l) in
theorem co_core : Core_Cut l := by
  intro G _ _ _ χ A _ w J I φ hF
  refine ⟨fun β a hβ ha h => hF.2.2.1 a fun m hm => co_uni hF hβ ha (m := m) ?_ hm le_rfl, ?_⟩
  · have e : a * β * a⁻¹ * β⁻¹ = 1 := by rw [h]; group
    rw [e]; exact (J m).one_mem
  intro ρ ρ' G' 𝒟 hχ hρ hρ' hc hcov hloc ⟨D0, hD0, h0⟩
  have key : ∀ m : ℕ, 1 ≤ m → ∀ σ : G, ρ σ * (ρ' σ)⁻¹ ∈ J m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro σ; rw [hF.1, MonoidHom.mem_ker, map_mul, map_inv, hρ, hρ', mul_inv_cancel]
    | succ m hm ih =>
      suffices H : ∀ (i : I m) (σ : G), φ m i (ρ σ * (ρ' σ)⁻¹) = 0 from
        fun σ => ((hF.2.2.2 m hm).1 _).2 ⟨ih σ, fun i => H i σ⟩
      intro i
      obtain ⟨f, hf⟩ : ∃ f : G → ℤ_[l], ∀ σ, f σ = φ m i (ρ σ * (ρ' σ)⁻¹) := ⟨_, fun _ => rfl⟩
      obtain ⟨u, hu⟩ : ∃ u : G → ℤ_[l], ∀ σ, u σ = (χ σ : ℤ_[l]) ^ m := ⟨_, fun _ => rfl⟩
      have umul : ∀ σ τ, u (σ * τ) = u σ * u τ := fun σ τ => by simp only [hu, map_mul, Units.val_mul, mul_pow]
      have uone : u 1 = 1 := by simp [hu]
      have coc : ∀ σ τ, f (σ * τ) = u σ * f τ + f σ := fun σ τ => by
        have e : ρ (σ * τ) * (ρ' (σ * τ))⁻¹ = (ρ σ * (ρ τ * (ρ' τ)⁻¹) * (ρ σ)⁻¹) * (ρ σ * (ρ' σ)⁻¹) := by
          rw [map_mul, map_mul]; group
        rw [hf, hf, hf, hu, e, (hF.2.2.2 m hm).2.1 i _ ((hF.2.1 m).conj_mem _ (ih τ) _) _ (ih σ),
          (hF.2.2.2 m hm).2.2 i _ _ (ih τ), hρ]
      have fone : f 1 = 0 := by
        have := coc 1 1
        rw [one_mul, uone, one_mul] at this
        exact left_eq_add.1 this
      have hcl : IsClosed {σ : G | ‖f σ‖ ≤ ‖1 - u σ‖} := by
        have h1 : Continuous f := by rw [funext hf]; exact hc m i
        have h2 : Continuous u := by rw [funext hu]; exact (Units.continuous_val.comp hχ).pow m
        exact isClosed_le h1.norm (continuous_const.sub h2).norm
      have hsub : {σ : G | ∃ D ∈ 𝒟, ∃ τ : G, ∃ δ ∈ D, σ = τ * δ * τ⁻¹} ⊆ {σ : G | ‖f σ‖ ≤ ‖1 - u σ‖} := by
        rintro _ ⟨D, hD, τ, δ, hδ, rfl⟩
        obtain ⟨a, ha, hab⟩ := hloc D hD
        obtain ⟨s, hs, -, hsi⟩ := hcov.2.2 D hD
        have e : ∀ σ ∈ D, ρ σ * (ρ' σ)⁻¹ = a * ρ' σ * a⁻¹ * (ρ' σ)⁻¹ := fun σ hσ => by rw [← hab σ hσ]; group
        have haJ : a ∈ J m := co_uni hF (β := ρ' s) (by rw [hρ']; exact hsi) ha (e s hs ▸ ih s) hm le_rfl
        have fδ : f δ = (1 - u δ) * φ m i a := by rw [hf, e δ hδ, co_comm hF hm i haJ, hρ', hu]
        have h1 := coc τ τ⁻¹
        rw [mul_inv_cancel, fone] at h1
        have h2 := umul τ τ⁻¹
        rw [mul_inv_cancel, uone] at h2
        have e1 : u (τ * δ * τ⁻¹) = u δ := by rw [umul, umul]; linear_combination (- u δ) * h2
        have e2 : f (τ * δ * τ⁻¹) = (1 - u δ) * (f τ + u τ * φ m i a) := by
          rw [coc, coc, umul, fδ]; linear_combination (- u δ) * h1
        show ‖f _‖ ≤ ‖1 - u _‖
        rw [e1, e2, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
      have hker : ∀ κ ∈ G', χ κ = 1 → f κ = 0 := fun κ hκ h1 => by
        have h2 : ‖f κ‖ ≤ ‖1 - u κ‖ := closure_minimal hsub hcl (hcov.2.1 hκ)
        rw [hu, h1] at h2
        simpa using h2
      obtain ⟨γ, hγ, hγ', hγi⟩ := hcov.2.2 D0 hD0
      have fγ : f γ = 0 := by
        have := coc 1 1
        rw [hf, h0 γ hγ, mul_inv_cancel]
        have h3 := fone
        rwa [hf, map_one, map_one, mul_inv_cancel] at h3
      intro τ
      have hκ : γ * (τ * γ⁻¹ * τ⁻¹) ∈ G' := G'.mul_mem hγ' (hcov.1.conj_mem _ (G'.inv_mem hγ') τ)
      have hκ1 : χ (γ * (τ * γ⁻¹ * τ⁻¹)) = 1 := by
        simp only [map_mul, map_inv]
        rw [mul_comm (χ τ), mul_inv_cancel_right, mul_inv_cancel]
      have h4 := coc (γ * (τ * γ⁻¹ * τ⁻¹)) (τ * γ)
      have e : γ * (τ * γ⁻¹ * τ⁻¹) * (τ * γ) = γ * τ := by group
      rw [e, hker _ hκ hκ1, hu, hκ1, coc, coc, fγ] at h4
      have h5 : (1 - (χ γ : ℤ_[l]) ^ m) * f τ = 0 := by
        rw [← hu]
        simp only [Units.val_one, one_pow] at h4
        linear_combination -h4
      rw [← hf]
      exact (mul_eq_zero.1 h5).resolve_left (co_pow hγi hm)
  ext σ
  exact mul_inv_eq_one.1 (hF.2.2.1 _ fun m hm => key m hm σ)

end AbsoluteGrothendieck.GenusZeroProLGluing
