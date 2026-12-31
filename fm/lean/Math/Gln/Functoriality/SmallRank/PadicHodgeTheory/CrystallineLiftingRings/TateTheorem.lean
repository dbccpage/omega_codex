import Mathlib
section

open Module

namespace PerfectRingCohomology.CrystallineLiftingDimension
theorem count {F W Z V : Type} [Field F] [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    [AddCommGroup V] [Module F V] [Module.Finite F V] (κ : W →ₗ[F] Z) (α : W →ₗ[F] W) (β : W →ₗ[F] V)
    (h : ∀ w, κ (α w) = 0) [Module.Finite F (LinearMap.ker κ)]
    [Module.Finite F (LinearMap.ker (α.prod β))] : Module.Finite F (LinearMap.range κ) ∧
    finrank F (LinearMap.range κ) ≤ finrank F (LinearMap.ker (α.prod β)) + finrank F V ∧
    ((∀ d v, κ d = 0 → ∃ w, α w = d ∧ β w = v) →
      finrank F (LinearMap.range κ) = finrank F (LinearMap.ker (α.prod β)) + finrank F V) := by
  let γ : W →ₗ[F] LinearMap.ker κ × V := (α.codRestrict _ h).prod β
  have e : LinearMap.ker γ = LinearMap.ker (α.prod β) := by
    ext w
    change ((α.codRestrict _ h w, β w) = 0) ↔ ((α w, β w) = 0)
    rw [Prod.mk_eq_zero, Prod.mk_eq_zero, Subtype.ext_iff]; rfl
  have : Module.Finite F (LinearMap.ker γ) := e ▸ inferInstance
  have : Module.Finite F W := by
    have := Module.Finite.equiv γ.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker γ)
  have h1 := κ.finrank_range_add_finrank_ker
  have h2 := γ.finrank_range_add_finrank_ker
  have h3 := (LinearMap.range γ).finrank_le
  rw [e] at h2
  rw [finrank_prod] at h3
  refine ⟨inferInstance, by omega, fun s => ?_⟩
  have : LinearMap.range γ = ⊤ := LinearMap.range_eq_top.2 fun ⟨d, v⟩ => by
    obtain ⟨w, a, b⟩ := s d v d.2
    exact ⟨w, Prod.ext (Subtype.ext a) b⟩
  rw [this, finrank_top, finrank_prod] at h2
  omega

theorem tate_theorem_mod_pow {G T C K : Type} [CommRing K] [CommRing T] [IsDomain T] [Field C] (H : G → Prop) {t : T} (t0 : t ≠ 0)
    (σ : G → T →+* T) (s : G → C →+* C) (θ : T →+* C) (e : G → T) (f : K →+* T)
    (σt : ∀ g, σ g t = e g * t) (θσ : ∀ g x, θ (σ g x) = s g (θ x)) (θt : ∀ x, θ x = 0 ↔ t ∣ x)
    (e0 : ∀ g, θ (e g) ≠ 0) (σS : ∀ g, H g → ∀ x, σ g (f x) = f x)
    (T1 : ∀ x, (∀ g, H g → s g x = x) → ∃ κ, θ (f κ) = x)
    (T2 : ∀ x (i : ℤ), i ≠ 0 → (∀ g, H g → s g x = θ (e g) ^ i * x) → x = 0) (a b : ℕ) (u : T)
    (h : ∀ g, H g → t ^ b ∣ σ g u - e g ^ a * u) : ∃ κ, t ^ b ∣ u - t ^ a * f κ := by
  have key : ∀ m ≤ b, ∃ κ, t ^ m ∣ u - t ^ a * f κ := fun m => by
    induction m with
    | zero => exact fun _ => ⟨0, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨κ, w, hw⟩ := ih (by omega)
      have e' : ∀ g, H g → θ (e g) ^ m * s g (θ w) = θ (e g) ^ a * θ w := fun g hg => by
        obtain ⟨v, hv⟩ := (pow_dvd_pow _ hm).trans (h g hg)
        rw [sub_eq_iff_eq_add.1 hw] at hv
        simp only [map_add, map_mul, map_pow, σt, σS g hg, mul_pow] at hv
        have : e g ^ m * σ g w - e g ^ a * w = t * v :=
          mul_left_cancel₀ (pow_ne_zero m t0) (by linear_combination hv)
        have := (θt _).2 ⟨v, this⟩
        simp only [map_sub, map_mul, map_pow, θσ] at this
        exact sub_eq_zero.1 this
      by_cases c : m = a
      · subst c
        obtain ⟨κ', k3⟩ := T1 (θ w) fun g hg => mul_left_cancel₀ (pow_ne_zero _ (e0 g)) (e' g hg)
        obtain ⟨v, hv⟩ := (θt (w - f κ')).1 (by rw [map_sub, k3, sub_self])
        exact ⟨κ + κ', v, by rw [map_add]; linear_combination hw + t ^ m * hv⟩
      · obtain ⟨v, hv⟩ := (θt _).1 (T2 (θ w) ((a : ℤ) - m) (by omega) fun g hg => by
          rw [zpow_sub₀ (e0 g), zpow_natCast, zpow_natCast, div_mul_eq_mul_div, ← e' g hg,
            mul_div_cancel_left₀ _ (pow_ne_zero _ (e0 g))])
        exact ⟨κ, v, by rw [hw, hv]; ring⟩
  exact key b le_rfl
theorem ex_l0 {F T : Type} [Field F] [CommRing T] [IsDomain T] [Algebra F T] {t : T} (t0 : t ≠ 0)
    (t1 : ¬ IsUnit t) (c : ℕ) : ∃ l : T →ₗ[F] F, l (t ^ c) = 1 ∧ ∀ b, t ^ (c + 1) ∣ b → l b = 0 := by
  obtain ⟨g, h1, h2⟩ := LinearMap.exists_extend_of_notMem
    (0 : (Ideal.span {t ^ (c + 1)}).restrictScalars F →ₗ[F] F) (v := t ^ c) (fun h => by
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.1 h
      rw [pow_succ, mul_assoc] at hv
      exact t1 (.of_mul_eq_one _ (mul_left_cancel₀ (pow_ne_zero c t0) ((mul_one _).trans hv)).symm)) 1
  exact ⟨g, h2, fun b hb => LinearMap.congr_fun h1 ⟨b, Ideal.mem_span_singleton.2 hb⟩⟩

end PerfectRingCohomology.CrystallineLiftingDimension
end
section

open Module

namespace PerfectRingCohomology.CrystallineLiftingDimension
variable {F A B T G ι V : Type} [Field F] [Ring A] [Ring B] [Ring T] [Algebra F A] [Algebra F B]
  [Algebra F T] [Group G] [AddCommGroup V] [Module F V]
  (H : Subgroup G) (a : A →ₐ[F] B) (σ : G → B →ₐ[F] B) (r : G → Aˣ) (P : B)
def WW : Submodule F ((H → A) × B) where
  carrier := {w | ∀ g : H, w.2 - a (r g) * σ g w.2 = a (w.1 g) * P}
  add_mem' := fun {x y} hx hy g => by
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add, mul_add, add_mul, ← hx g, ← hy g]
    abel
  zero_mem' := fun g => by simp
  smul_mem' := fun c x hx g => by
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, map_smul, smul_mul_assoc, ← hx g,
      mul_smul_comm, smul_sub]
def TrivializableCocycles : Submodule F (H → A) := (WW H a σ r P).map (LinearMap.fst _ _ _)
theorem mem_trivializableCocycles {c : H → A} :
    c ∈ TrivializableCocycles H a σ r P ↔ ∃ Y, ∀ g : H, Y - a (r g) * σ g Y = a (c g) * P :=
  ⟨fun ⟨w, h, e⟩ => ⟨w.2, e ▸ h⟩, fun ⟨Y, h⟩ => ⟨(c, Y), h, rfl⟩⟩
def DD : Submodule F B where
  carrier := {Y | ∀ g ∈ H, a (r g) * σ g Y = Y}
  add_mem' := fun {x y} hx hy g hg => by rw [map_add, mul_add, hx g hg, hy g hg]
  zero_mem' := fun g => by simp
  smul_mem' := fun c x hx g hg => by rw [map_smul, mul_smul_comm, hx g hg]

theorem finrank_trivializableCocycles_le [Module.Finite F A] [Module.Finite F V] [Module.Finite F (DD H a σ r)]
    (φ : B →ₐ[F] B) (c : G → B →ₐ[F] T) (A0 : Bˣ) (γ : ι → G) (β : B →ₗ[F] V)
    (σa : ∀ g x, σ g (a x) = a x) (φa : ∀ x, φ (a x) = a x) (σφ : ∀ g x, σ g (φ x) = φ (σ g x))
    (cσ : ∀ s g x, c s (σ g x) = c (s * g) x) (hP : P ∈ DD H a σ r) (φP : φ P = P * A0)
    (σA : ∀ g ∈ H, σ g A0 = A0) (inj : ∀ x, a x * P = 0 → x = 0)
    (cov : ∀ s, ∃ i, ∃ g ∈ H, s = γ i * g)
    (ker : ∀ Z, φ Z = Z * A0 → (∀ s, ∃ X, c s Z = X * c s P) → ∃ x, Z = a x * P)
    (β1 : ∀ w ∈ WW H a σ r P, β w.2 = 0 → ∀ i, ∃ X, c (γ i) w.2 = X * c (γ i) P)
    (β2 : ∀ Y, (∀ i, ∃ X, c (γ i) Y = X * c (γ i) P) → β Y = 0) :
    Module.Finite F (TrivializableCocycles H a σ r P) ∧ finrank F (TrivializableCocycles H a σ r P) ≤ finrank F A + finrank F V ∧
    ((∀ d v, ∃ (Y : B) (y : G → T), φ Y = (Y + d) * A0 ∧ (∀ s, ∃ X, c s Y = c s P * y s + X * c s P) ∧
      (∀ s, ∀ g ∈ H, y (s * g) = y s) ∧ β Y = v) →
      finrank F (TrivializableCocycles H a σ r P) = finrank F A + finrank F V) := by
  have σA' : ∀ g ∈ H, σ g (A0⁻¹ : Bˣ) = (A0⁻¹ : Bˣ) := fun g hg =>
    (Units.eq_inv_of_mul_eq_one_left (by rw [← σA g hg, ← map_mul]; simp))
  have ri : ∀ g, a ((r g)⁻¹ : Aˣ) * a (r g) = 1 := fun g => by rw [← map_mul]; simp
  have gP : ∀ g ∈ H, σ g P = a ((r g)⁻¹ : Aˣ) * P := fun g hg => by
    conv_rhs => rw [← hP g hg, ← mul_assoc, ri, one_mul]
  let α₀ : B →ₗ[F] B := (LinearMap.mulRight F (A0⁻¹ : Bˣ).val) ∘ₗ φ.toLinearMap - LinearMap.id
  have α0 : ∀ Y, α₀ Y = φ Y * (A0⁻¹ : Bˣ) - Y := fun _ => rfl
  let κ : WW H a σ r P →ₗ[F] (H → A) := LinearMap.fst _ _ _ ∘ₗ (WW H a σ r P).subtype
  let α : WW H a σ r P →ₗ[F] WW H a σ r P :=
    (LinearMap.prod 0 (α₀ ∘ₗ LinearMap.snd _ _ _ ∘ₗ (WW H a σ r P).subtype)).codRestrict _ fun w g => by
      have h1 := congrArg (fun x => φ x * (A0⁻¹ : Bˣ).val) (w.2 g)
      have h2 := w.2 g
      simp only [map_sub, map_mul, φa, φP, ← mul_assoc, Units.mul_inv_cancel_right, sub_mul] at h1
      change α₀ w.1.2 - a (r g) * σ g (α₀ w.1.2) = a 0 * P
      rw [α0, map_sub, map_mul, σφ, σA' g g.2, map_zero, zero_mul, mul_sub, ← mul_assoc,
        ← sub_eq_zero.2 (h1.trans h2.symm)]
      abel
  let β' : WW H a σ r P →ₗ[F] V := β ∘ₗ LinearMap.snd _ _ _ ∘ₗ (WW H a σ r P).subtype
  have ext : ∀ w : WW H a σ r P, w.1.2 = 0 → w = 0 := fun w h => Subtype.ext (Prod.ext
    (funext fun g => inj _ (by rw [← w.2 g, h]; simp)) h)
  have : Module.Finite F (LinearMap.ker κ) := by
    refine .of_injective ((LinearMap.snd _ _ _ ∘ₗ (WW H a σ r P).subtype ∘ₗ
      (LinearMap.ker κ).subtype).codRestrict (DD H a σ r) fun w g hg => ?_)
      ((injective_iff_map_eq_zero _).2 fun w h => Subtype.ext (ext w.1 (congrArg Subtype.val h)))
    have h := w.1.2 ⟨g, hg⟩
    rw [show w.1.1.1 = 0 from w.2, Pi.zero_apply, map_zero, zero_mul, sub_eq_zero] at h
    exact h.symm
  let ψ : A →ₗ[F] WW H a σ r P := (LinearMap.prod (LinearMap.pi fun g : H => LinearMap.id -
      LinearMap.mulRight F ((r g)⁻¹ : Aˣ).val ∘ₗ LinearMap.mulLeft F (r g).val)
      (LinearMap.mulRight F P ∘ₗ a.toLinearMap)).codRestrict _ fun x g => by
    change a x * P - a (r g) * σ g (a x * P) = a (x - (r g).val * x * ((r g)⁻¹ : Aˣ)) * P
    simp only [map_mul, map_sub, σa, gP g g.2, sub_mul, mul_assoc]
  have ψi : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun x h =>
    inj x (congrArg (fun w => w.1.2) h)
  have e : LinearMap.ker (α.prod β') = LinearMap.range ψ := by
    ext w
    change ((α w, β' w) = 0) ↔ _
    rw [Prod.mk_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : φ w.1.2 * (A0⁻¹ : Bˣ) - w.1.2 = 0 := congrArg (fun w => w.1.2) h1
      obtain ⟨x, hx⟩ := ker w.1.2 (by rwa [sub_eq_zero, Units.mul_inv_eq_iff_eq_mul] at h3) fun s => by
        obtain ⟨i, g, hg, rfl⟩ := cov s
        obtain ⟨X, hX⟩ := β1 w.1 w.2 h2 i
        have h4 : σ g w.1.2 = a ((r g)⁻¹ : Aˣ) * (w.1.2 - a (w.1.1 ⟨g, hg⟩) * P) := by
          rw [← w.2 ⟨g, hg⟩, sub_sub_cancel, ← mul_assoc, ri, one_mul]
        refine ⟨c (γ i) (a ((r g)⁻¹ : Aˣ)) * (X - c (γ i) (a (w.1.1 ⟨g, hg⟩))) * c (γ i) (a (r g)), ?_⟩
        rw [← cσ, ← cσ, h4, mul_assoc, ← map_mul (c _) (a _) (σ g P), hP g hg]
        simp only [map_mul, map_sub, hX, sub_mul, mul_assoc]
      exact ⟨x, sub_eq_zero.1 (ext (ψ x - w) (sub_eq_zero.2 hx.symm))⟩
    · rintro ⟨x, rfl⟩
      refine ⟨ext _ ?_, β2 _ fun i => ⟨_, map_mul _ _ _⟩⟩
      change φ (a x * P) * (A0⁻¹ : Bˣ) - a x * P = 0
      rw [map_mul, φa, φP, ← mul_assoc, Units.mul_inv_cancel_right, sub_self]
  have : Module.Finite F (LinearMap.ker (α.prod β')) := e ▸ inferInstance
  have e' : LinearMap.range κ = TrivializableCocycles H a σ r P := by rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  have := count κ α β' fun _ => rfl
  rw [e', e, LinearMap.finrank_range_of_inj ψi] at this
  refine ⟨this.1, this.2.1, fun S => this.2.2 fun d v hd => ?_⟩
  obtain ⟨Y, y, h1, h2, h3, h4⟩ := S d.1.2 v
  have hd' : ∀ g : H, a (r g) * σ g d.1.2 = d.1.2 := fun g => by
    have h := d.2 g
    rw [show d.1.1 = 0 from hd, Pi.zero_apply, map_zero, zero_mul, sub_eq_zero] at h
    exact h.symm
  have : ∀ g : H, ∃ x, Y - a (r g) * σ g Y = a x * P := fun g => ker _ (by
    rw [map_sub, map_mul, φa, ← σφ, h1, map_mul, σA g g.2, map_add, ← mul_assoc, mul_add, hd',
      ← sub_mul, add_sub_add_right_eq_sub]) fun s => by
    obtain ⟨X, hX⟩ := h2 s
    obtain ⟨X', hX'⟩ := h2 (s * g)
    refine ⟨X - c s (a (r g)) * X' * c s (a ((r g)⁻¹ : Aˣ)), ?_⟩
    rw [map_sub, map_mul, cσ, hX, hX', h3 s g g.2, ← cσ, mul_add, ← mul_assoc, ← map_mul, hP g g.2,
      gP g g.2, map_mul]
    simp only [sub_mul, mul_assoc]
    abel
  choose x hx using this
  refine ⟨⟨(x, Y), hx⟩, Subtype.ext (Prod.ext hd.symm ?_), h4⟩
  change φ Y * (A0⁻¹ : Bˣ) - Y = d.1.2
  rw [h1, Units.mul_inv_cancel_right, add_sub_cancel_left]
end PerfectRingCohomology.CrystallineLiftingDimension
end
