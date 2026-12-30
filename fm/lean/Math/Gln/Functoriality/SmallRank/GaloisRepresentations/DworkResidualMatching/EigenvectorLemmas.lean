import Mathlib
open scoped Matrix
noncomputable section
namespace DworkFamily.C.TwistEigenLinearAlgebra
variable {K : Type} [Field K] {n : ℕ} {Γ : Type} [Group Γ]

lemma eigen [IsAlgClosed K] (hn : 0 < n) (ρ₁ ρ₂ : Γ → GL (Fin n) K) (I : Subgroup Γ) (φ : Γ)
    (hc₁ : ∀ g ∈ I, ∃ g' ∈ I, ρ₁ g * ρ₁ φ = ρ₁ φ * ρ₁ g' ∧ ρ₂ g * ρ₂ φ = ρ₂ φ * ρ₂ g')
    (X : GL (Fin n) K) (hX : ∀ h ∈ I, ρ₂ h = X * ρ₁ h * X⁻¹) :
    ∃ (f : Matrix (Fin n) (Fin n) K) (c : Kˣ), f ≠ 0 ∧
      (∀ g ∈ I, f * (ρ₁ g).val = (ρ₂ g).val * f) ∧ (ρ₂ φ).val * f = (c : K) • (f * (ρ₁ φ).val) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let V : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {f | ∀ g ∈ I, f * (ρ₁ g).val = (ρ₂ g).val * f}
      add_mem' := fun {a b} ha hb g hg => by
        rw [add_mul, mul_add, ha g hg, hb g hg]
      zero_mem' := fun g _ => by simp
      smul_mem' := fun c a ha g hg => by
        rw [Matrix.smul_mul, Matrix.mul_smul, ha g hg] }
  let T : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.mulLeft K (ρ₂ φ).val) ∘ₗ (LinearMap.mulRight K (ρ₁ φ)⁻¹.val)
  have hT : ∀ f, T f = (ρ₂ φ).val * (f * (ρ₁ φ)⁻¹.val) := fun f => rfl
  have hTV : ∀ f ∈ V, T f ∈ V := by
    intro f hf g hg
    obtain ⟨g', hg', e₁, e₂⟩ := hc₁ g hg
    have e₁' : (ρ₁ φ)⁻¹ * ρ₁ g = ρ₁ g' * (ρ₁ φ)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e₁, mul_inv_cancel_right]
    have e₁v : (ρ₁ φ)⁻¹.val * (ρ₁ g).val = (ρ₁ g').val * (ρ₁ φ)⁻¹.val := congrArg Units.val e₁'
    have e₂v : (ρ₂ g).val * (ρ₂ φ).val = (ρ₂ φ).val * (ρ₂ g').val := congrArg Units.val e₂
    have hf' : f * (ρ₁ g').val = (ρ₂ g').val * f := hf g' hg'
    rw [hT]
    calc (ρ₂ φ).val * (f * (ρ₁ φ)⁻¹.val) * (ρ₁ g).val
        = (ρ₂ φ).val * (f * ((ρ₁ φ)⁻¹.val * (ρ₁ g).val)) := by simp only [mul_assoc]
      _ = (ρ₂ φ).val * ((f * (ρ₁ g').val) * (ρ₁ φ)⁻¹.val) := by rw [e₁v]; simp only [mul_assoc]
      _ = ((ρ₂ φ).val * (ρ₂ g').val) * (f * (ρ₁ φ)⁻¹.val) := by rw [hf']; simp only [mul_assoc]
      _ = (ρ₂ g).val * ((ρ₂ φ).val * (f * (ρ₁ φ)⁻¹.val)) := by rw [← e₂v]; simp only [mul_assoc]
  have hXV : X.val ∈ V := by
    intro g hg
    have : ρ₂ g * X = X * ρ₁ g := by rw [hX g hg]; group
    exact (congrArg Units.val this).symm
  have hX0 : X.val ≠ 0 := by
    intro h
    have := X.mul_inv
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have : Nontrivial V := ⟨⟨⟨X.val, hXV⟩, 0, fun h => hX0 (congrArg Subtype.val h)⟩⟩
  let TV : Module.End K V := T.restrict hTV
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue TV
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv1 : T v.val = c • v.val := congrArg Subtype.val hv.apply_eq_smul
  have hv0 : v.val ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hmul : (ρ₂ φ).val * v.val = c • (v.val * (ρ₁ φ).val) := by
    have := congrArg (· * (ρ₁ φ).val) hv1
    simp only [hT, Matrix.smul_mul] at this
    rw [← this]
    simp only [mul_assoc, Units.inv_mul, mul_one]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hmul
    apply hv0
    have := congrArg ((ρ₂ φ)⁻¹.val * ·) hmul
    simpa [← mul_assoc] using this
  exact ⟨v.val, Units.mk0 c hc0, hv0, v.2, hmul⟩

theorem core [IsAlgClosed K] (ρ₁ ρ₂ : Γ → GL (Fin n) K) (H I : Subgroup Γ) (φ : Γ) (hφ : φ ∈ H)
    (hIH : I ≤ H)
    (h₁ : ∀ a ∈ H, ∀ b ∈ H, ρ₁ (a * b) = ρ₁ a * ρ₁ b)
    (h₂ : ∀ a ∈ H, ∀ b ∈ H, ρ₂ (a * b) = ρ₂ a * ρ₂ b)
    (hnorm : ∀ g ∈ I, φ⁻¹ * g * φ ∈ I)
    (hdec : ∀ g ∈ H, ∃ (m : ℕ) (i h : Γ), i ∈ I ∧ h ∈ H ∧ ρ₁ h = 1 ∧ ρ₂ h = 1 ∧ g = φ ^ m * i * h)
    (hirr : ∀ V : Submodule K (Fin n → K), (∀ h ∈ H, ∀ v ∈ V, (ρ₁ h).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (X : GL (Fin n) K) (hX : ∀ h ∈ I, ρ₂ h = X * ρ₁ h * X⁻¹) :
    ∃ (μ : Γ → Kˣ) (Y : GL (Fin n) K), (∀ a ∈ H, ∀ b ∈ H, μ (a * b) = μ a * μ b) ∧
      (∀ g ∈ I, μ g = 1) ∧ ∀ g ∈ H, (ρ₂ g).val = Y.val * ((μ g : K) • (ρ₁ g).val) * Y⁻¹.val := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => 1, 1, fun _ _ _ _ => by simp, fun _ _ => rfl,
      fun _ _ => Matrix.ext fun i => i.elim0⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconj : ∀ (ρ : Γ → GL (Fin n) K), (∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) →
      ∀ g ∈ I, ρ g * ρ φ = ρ φ * ρ (φ⁻¹ * g * φ) := by
    intro ρ hρ g hg
    rw [← hρ _ (hIH hg) _ hφ, ← hρ _ hφ _ (hIH (hnorm g hg))]
    congr 1
    group
  obtain ⟨f, c, hf0, hfI, hfφ⟩ := eigen hn ρ₁ ρ₂ I φ
    (fun g hg => ⟨_, hnorm g hg, hconj ρ₁ h₁ g hg, hconj ρ₂ h₂ g hg⟩) X hX
  have hpowH : ∀ m : ℕ, φ ^ m ∈ H := fun m => H.pow_mem hφ m
  have hone : ∀ (ρ : Γ → GL (Fin n) K), (∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) → ρ 1 = 1 := by
    intro ρ hρ
    have := hρ 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact left_eq_mul.mp this
  have hpow : ∀ m : ℕ, (ρ₂ (φ ^ m)).val * f = ((c : K) ^ m) • (f * (ρ₁ (φ ^ m)).val) := by
    intro m
    induction m with
    | zero => simp [hone ρ₁ h₁, hone ρ₂ h₂]
    | succ m ih =>
      rw [pow_succ, h₁ _ (hpowH m) _ hφ, h₂ _ (hpowH m) _ hφ, Units.val_mul, Units.val_mul, mul_assoc,
        hfφ, Matrix.mul_smul, ← mul_assoc, ih, Matrix.smul_mul, smul_smul, pow_succ, mul_assoc,
        mul_comm (c : K)]
  have hscal : ∀ g ∈ H, ∃ a : Kˣ, (ρ₂ g).val * f = (a : K) • (f * (ρ₁ g).val) := by
    intro g hg
    obtain ⟨m, i, h, hi, hh, e₁, e₂, rfl⟩ := hdec g hg
    have hiH := hIH hi
    refine ⟨c ^ m, ?_⟩
    rw [h₁ _ (H.mul_mem (hpowH m) hiH) _ hh, h₂ _ (H.mul_mem (hpowH m) hiH) _ hh, e₁, e₂, mul_one,
      mul_one, h₁ _ (hpowH m) _ hiH, h₂ _ (hpowH m) _ hiH, Units.val_mul, Units.val_mul, mul_assoc,
      ← hfI i hi, ← mul_assoc, hpow m, Matrix.smul_mul, mul_assoc, Units.val_pow_eq_pow_val]
  have hker : LinearMap.ker f.mulVecLin = ⊥ := by
    refine (hirr (LinearMap.ker f.mulVecLin) ?_).resolve_right ?_
    · intro h hh v hv
      obtain ⟨a, ha⟩ := hscal h hh
      have hv' : f *ᵥ v = 0 := by simpa using hv
      have h1 : (a : K) • (f *ᵥ ((ρ₁ h).val *ᵥ v)) = 0 := by
        have := congrArg (· *ᵥ v) ha
        simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hv', Matrix.mulVec_zero] at this
        exact this.symm
      have h2 : f *ᵥ ((ρ₁ h).val *ᵥ v) = 0 := (smul_eq_zero.mp h1).resolve_left a.ne_zero
      simpa using h2
    · intro htop
      apply hf0
      have : f.mulVecLin = 0 := LinearMap.ker_eq_top.mp htop
      ext i j
      have h3 := congrFun (LinearMap.congr_fun this (Pi.single j 1)) i
      simpa using h3
  have hunit : IsUnit f :=
    (Matrix.mulVec_injective_iff_isUnit).mp (LinearMap.ker_eq_bot.mp hker)
  obtain ⟨Y, rfl⟩ := hunit
  have huniq : ∀ (A : GL (Fin n) K) (a b : Kˣ), (a : K) • (Y.val * A.val) = (b : K) • (Y.val * A.val) →
      a = b := by
    intro A a b h
    have h1 : (a : K) • (1 : Matrix (Fin n) (Fin n) K) = (b : K) • 1 := by
      have := congrArg (Y⁻¹.val * · * A⁻¹.val) h
      simpa [Matrix.mul_smul, Matrix.smul_mul, mul_assoc] using this
    have h2 := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
    simp at h2
    exact Units.ext h2
  let μ : Γ → Kˣ := fun g => if h : g ∈ H then (hscal g h).choose else 1
  have hμ : ∀ g (h : g ∈ H), (ρ₂ g).val * Y.val = (μ g : K) • (Y.val * (ρ₁ g).val) := by
    intro g h
    simp only [μ, dif_pos h]
    exact (hscal g h).choose_spec
  refine ⟨μ, Y, ?_, ?_, ?_⟩
  · intro a ha b hb
    refine huniq (ρ₁ (a * b)) _ _ ?_
    rw [← hμ _ (H.mul_mem ha hb), h₂ a ha b hb, h₁ a ha b hb, Units.val_mul, Units.val_mul, mul_assoc,
      hμ b hb, Matrix.mul_smul, ← mul_assoc, hμ a ha, Matrix.smul_mul, smul_smul, mul_assoc,
      Units.val_mul, mul_comm]
  · intro g hg
    refine huniq (ρ₁ g) _ _ ?_
    rw [← hμ _ (hIH hg), ← hfI g hg]
    simp
  · intro g hg
    rw [Matrix.mul_smul, ← hμ g hg]
    simp [mul_assoc]
end DworkFamily.C.TwistEigenLinearAlgebra
