import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.DiscreteLogarithmPrimePower
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.ResidualTrivialityInertia
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.TrivialAction
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.exists_solution_eq_one_add_of_mem [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g : 𝔾 p}
    (hg : g ∈ M₂) (hΓ : g ∈ D.Γ) : ∃ f ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule, x g = 1 + f := by
  have hp2 : p ≠ 2 := D.B.odd
  have ha : 0 < D.a := D.a_pos
  obtain ⟨N, hN0, hAR⟩ := artinRees_mem_maximalIdeal_smul 𝒜
  obtain ⟨T₁, hT₁⟩ := H.exists_solution_sub_mem_maximalIdeal_pow N
  obtain ⟨T, hTT₁, hTN⟩ : ∃ T, T₁ ≤ T ∧ N ≤ T := ⟨max T₁ N, le_max_left _ _, le_max_right _ _⟩
  set S : Submodule R (Mat n R) := IsLocalRing.maximalIdeal R ^ N • (⊤ : Submodule R (Mat n R)) with hS
  have hSm : ∀ {a : Mat n R}, a ∈ S → a ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Mat n R)) :=
    fun h => Submodule.smul_mono_left (Ideal.pow_le_self hN0.ne') h
  have hSl : ∀ (a : Mat n R) {b : Mat n R}, b ∈ S → a * b ∈ S := fun a _ h => smul_top_mul_right a h
  have hSr : ∀ {a : Mat n R} (b : Mat n R), a ∈ S → a * b ∈ S := fun b h => smul_top_mul_left b h
  have mL : ∀ (c : Mat n R) {a b : Mat n R}, a - b ∈ S → c * a - c * b ∈ S := fun c a b h => by
    rw [← mul_sub]; exact hSl c h
  have mR : ∀ (c : Mat n R) {a b : Mat n R}, a - b ∈ S → a * c - b * c ∈ S := fun c a b h => by
    rw [← sub_mul]; exact hSr c h
  have tr : ∀ {a b d : Mat n R}, a - b ∈ S → b - d ∈ S → a - d ∈ S := fun h1 h2 => by
    have := add_mem h1 h2; rwa [sub_add_sub_cancel] at this
  have hQ : ∀ a ∈ 𝒜, ∀ m ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule, a - m ∈ S →
      a ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
    intro a ha m hm h
    have h1 : a - m ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := hAR _ (sub_mem ha (mem_A_of_smul hm)) h
    have := add_mem h1 hm; rwa [sub_add_cancel] at this
  have hu : IsUnit (1 + (p : ℤ_[p]) ^ D.a) :=
    isUnit_one_add_of_mem_maximalIdeal (Ideal.pow_mem_of_mem _ (PComplete.mem_maximalIdeal p ℤ_[p]) _ ha)
  obtain ⟨g₀, hg₀L, hg₀e⟩ := D.eps_onto hu.unit
  have hg₀K : g₀ ∈ D.K.K := D.mem_K g₀ hg₀L (by rw [hg₀e, IsUnit.unit_spec, add_sub_cancel_left])
  have hg₀k : g₀ ∈ D.k := mem_baseSubgroup_of_mem_levelZero D hg₀L
  have hy1 : x g₀ - 1 ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Mat n R)) :=
    residually_one_iff_sub_one_mem.1 (H.hx.res g₀ hg₀k)
  have hyT : x g₀ ^ (p ^ T) - 1 ∈ S :=
    Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (matrix_pow_prime_pow_sub_one_mem H.p_mem hy1 T)
  have hymod : ∀ {i j : ℕ}, i ≡ j [MOD p ^ T] → x g₀ ^ i - x g₀ ^ j ∈ S := fun h => matrix_pow_sub_pow_mem_of_modEq hyT h
  set Zc : ZMod (p ^ (D.a + T)) := ((1 + p ^ D.a : ℕ) : ZMod (p ^ (D.a + T))) with hZc
  obtain ⟨r, hr⟩ : ∃ r : 𝔾 p → ZMod (p ^ (D.a + T)),
      ∀ g, r g = ((cyclotomicModPow p (D.a + T) g : (ZMod (p ^ (D.a + T)))ˣ) : ZMod (p ^ (D.a + T))) := ⟨_, fun _ => rfl⟩
  have hr_mul : ∀ g h, r (g * h) = r g * r h := fun g h => by rw [hr, hr, hr, map_mul, Units.val_mul]
  have hr_pow : ∀ g (m : ℕ), r (g ^ m) = r g ^ m := fun g m => by
    rw [hr, hr, map_pow, Units.val_pow_eq_pow_val]
  have ker_constantCoeff_eq_span_range_X : ∀ g, g ∈ (cyclotomicModPow p (D.a + T)).ker ↔ r g = 1 := fun g => by
    rw [MonoidHom.mem_ker, Units.ext_iff, hr, Units.val_one]
  have hr_eps : ∀ g, eps p g = 1 → r g = 1 := fun g h => by
    rw [hr, cyclotomicModPow_val, h, Units.val_one, map_one]
  have hr0 : r g₀ = Zc := by
    rw [hr, cyclotomicModPow_val, hg₀e, IsUnit.unit_spec, hZc]
    simp [map_add, map_pow, map_natCast]
  have hZT : Zc ^ (p ^ T) = 1 := one_add_prime_pow_pow_eq_one hp2 ha T
  have huniq : ∀ {u : ZMod (p ^ (D.a + T))} {i j : ℕ}, u * Zc ^ i = 1 → u * Zc ^ j = 1 → i ≡ j [MOD p ^ T] := by
    have key : ∀ {u : ZMod (p ^ (D.a + T))} {i j : ℕ}, i ≤ j → u * Zc ^ i = 1 → u * Zc ^ j = 1 →
        i ≡ j [MOD p ^ T] := by
      intro u i j hij hi hj
      have h1 : Zc ^ (j - i) = 1 := by
        have e : u * Zc ^ j = (u * Zc ^ i) * Zc ^ (j - i) := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]
        rw [hi, one_mul, hj] at e
        exact e.symm
      exact (Nat.modEq_iff_dvd' hij).2 (prime_pow_dvd_of_one_add_pow_eq_one hp2 ha h1)
    intro u i j hi hj
    rcases le_total i j with hij | hij
    · exact key hij hi hj
    · exact (key hij hj hi).symm
  have hdl : ∀ g ∈ D.L, ∃ k : ℕ, r g * Zc ^ k = 1 := by
    intro g hgL
    obtain ⟨cc, hcc⟩ := D.K_mu g hgL.2
    obtain ⟨m, hm⟩ := exists_discreteLogarithm_one_add_prime_pow hp2 ha T (PadicInt.toZModPow (D.a + T) cc)
    refine ⟨(p ^ T - 1) * m, ?_⟩
    have e1 : r g = Zc ^ m := by
      rw [hm, hr, cyclotomicModPow_val, ← sub_add_cancel ((eps p g : ℤ_[p]ˣ) : ℤ_[p]) 1, hcc]
      simp [map_add, map_mul, map_pow, map_natCast, add_comm]
    have hT0 : p ^ T ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    rw [e1, pow_mul, ← mul_pow, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hT0), hZT, one_pow]
  choose! k hk using hdl
  have hk0 : ∀ g ∈ D.L, eps p g = 1 → k g ≡ 0 [MOD p ^ T] := fun g hgL he =>
    huniq (hk g hgL) (by rw [hr_eps g he, pow_zero, mul_one])
  have hWt : ∀ g ∈ D.L, ∃ z, z ∈ 𝒜 ∧ x g * x g₀ ^ k g - z ∈ S := by
    intro g hgL
    have hgk : g ∈ D.k := mem_baseSubgroup_of_mem_levelZero D hgL.1
    have hL0 : g * g₀ ^ k g ∈ D.L₀ := mul_mem hgL.1 (pow_mem hg₀L _)
    have hker : g * g₀ ^ k g ∈ (cyclotomicModPow p (D.a + T)).ker := by
      rw [ker_constantCoeff_eq_span_range_X, hr_mul, hr_pow, hr0]; exact hk g hgL
    obtain ⟨z, hz, hzS⟩ := hT₁ T hTT₁ _ hL0 hker
    obtain ⟨e1, he1, h1⟩ := H.hx.mul g hgk (g₀ ^ k g) (pow_mem hg₀k _)
    obtain ⟨f, hf, h2⟩ := H.exists_solution_pow_eq_one_add_mul hg₀k (k g)
    have hdg := H.det_x hgk
    have hf' : x g * f * (x g)⁻¹ ∈ 𝔟 • 𝒜.toSubmodule := conj_mem_smul (H.nrm_x hgk) hf
    obtain ⟨E, hE⟩ : ∃ E : Mat n R, E = (1 + e1) * (1 + x g * f * (x g)⁻¹) := ⟨_, rfl⟩
    have hE1 : E - 1 ∈ 𝔟 • 𝒜.toSubmodule := by rw [hE]; exact one_add_mul_one_add_sub_one_mem_smul he1 hf'
    have hEA : E ∈ 𝒜 := by
      have := add_mem (mem_A_of_smul hE1) (one_mem 𝒜); rwa [sub_add_cancel] at this
    have hEd : IsUnit E.det := by
      have := res1_one_add H.b_le hE1
      rw [add_sub_cancel] at this
      exact det_unit this
    have hEq : x (g * g₀ ^ k g) = E * (x g * x g₀ ^ k g) := by
      have e3 : (1 + x g * f * (x g)⁻¹) * (x g * x g₀ ^ k g) = x g * ((1 + f) * x g₀ ^ k g) := by
        calc (1 + x g * f * (x g)⁻¹) * (x g * x g₀ ^ k g)
            = x g * x g₀ ^ k g + x g * f * ((x g)⁻¹ * x g) * x g₀ ^ k g := by noncomm_ring
          _ = x g * ((1 + f) * x g₀ ^ k g) := by rw [Matrix.nonsing_inv_mul _ hdg, mul_one]; noncomm_ring
      rw [h1, h2, hE, mul_assoc (1 + e1), e3]
    refine ⟨E⁻¹ * z, 𝒜.mul_mem (matInv_mem 𝒜 hEA hEd) hz, ?_⟩
    have e4 : x g * x g₀ ^ k g = E⁻¹ * x (g * g₀ ^ k g) := by
      rw [hEq, Matrix.nonsing_inv_mul_cancel_left _ _ hEd]
    rw [e4, ← mul_sub]
    exact hSl _ hzS
  choose! Zf hZf hZfS using hWt
  have hZ1 : ∀ g ∈ D.L, Zf g - 1 ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Mat n R)) := by
    intro g hgL
    have hgk : g ∈ D.k := mem_baseSubgroup_of_mem_levelZero D hgL.1
    have h1 : x g * x g₀ ^ k g - 1 ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Mat n R)) := by
      have e : x g * x g₀ ^ k g - 1 = (x g - 1) * x g₀ ^ k g + (x g₀ ^ k g - 1) := by noncomm_ring
      rw [e]
      exact add_mem (smul_top_mul_left _ (residually_one_iff_sub_one_mem.1 (H.hx.res g hgk))) (matrix_pow_sub_one_mem_smul_top hy1 _)
    have e : Zf g - 1 = (x g * x g₀ ^ k g - 1) - (x g * x g₀ ^ k g - Zf g) := by abel
    rw [e]
    exact sub_mem h1 (hSm (hZfS g hgL))
  have hZd : ∀ g ∈ D.L, IsUnit (Zf g).det := fun g hgL => det_unit (residually_one_iff_sub_one_mem.2 (hZ1 g hgL))
  obtain ⟨Y, hY⟩ : ∃ Y : 𝔾 p → Mat n R, ∀ g, Y g = ((x g)⁻¹ * Zf g)⁻¹ := ⟨_, fun _ => rfl⟩
  have hYi : ∀ g ∈ D.L, (Y g)⁻¹ = (x g)⁻¹ * Zf g := by
    intro g hgL
    rw [hY]
    refine Matrix.nonsing_inv_nonsing_inv _ ?_
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact (isUnit_ringInverse.2 (H.det_x (mem_baseSubgroup_of_mem_levelZero D hgL.1))).mul (hZd g hgL)
  have hKA : ∀ g ∈ D.L, ∀ b : Mat n R, x g * b * (Y g)⁻¹ - x g * b * x g₀ ^ k g ∈ S := by
    intro g hgL b
    have hdg := H.det_x (mem_baseSubgroup_of_mem_levelZero D hgL.1)
    have e1 : x g * b * (x g)⁻¹ * (x g * x g₀ ^ k g) = x g * b * x g₀ ^ k g := by
      calc x g * b * (x g)⁻¹ * (x g * x g₀ ^ k g) = x g * b * ((x g)⁻¹ * x g) * x g₀ ^ k g := by noncomm_ring
        _ = x g * b * x g₀ ^ k g := by rw [Matrix.nonsing_inv_mul _ hdg, mul_one]
    have e2 : x g * b * (Y g)⁻¹ - x g * b * x g₀ ^ k g =
        x g * b * (x g)⁻¹ * (Zf g - x g * x g₀ ^ k g) := by
      rw [hYi g hgL, mul_sub, e1]; noncomm_ring
    rw [e2]
    exact hSl _ (by rw [← neg_sub]; exact neg_mem (hZfS g hgL))
  have hρA : ∀ g ∈ D.L, ∀ a ∈ 𝒜, x g * a * (Y g)⁻¹ ∈ 𝒜 := by
    intro g hgL a ha
    rw [hYi g hgL, ← mul_assoc]
    exact 𝒜.mul_mem ((H.nrm_x (mem_baseSubgroup_of_mem_levelZero D hgL.1)).2 a ha) (hZf g hgL)
  have hmul : ∀ g ∈ D.L, ∀ h ∈ D.L, ∀ a ∈ 𝒜,
      x (g * h) * a * (Y (g * h))⁻¹ - x g * (x h * a * (Y h)⁻¹) * (Y g)⁻¹ ∈
        IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
    intro g hgL h hhL a ha
    have hghL : g * h ∈ D.L := mul_mem hgL hhL
    have hB := hρA g hgL _ (hρA h hhL a ha)
    obtain ⟨e1, he1, h1⟩ := H.hx.mul g (mem_baseSubgroup_of_mem_levelZero D hgL.1) h (mem_baseSubgroup_of_mem_levelZero D hhL.1)
    have hkk : k (g * h) ≡ k h + k g [MOD p ^ T] := huniq (hk _ hghL) (by
      rw [hr_mul, pow_add Zc]
      calc r g * r h * (Zc ^ k h * Zc ^ k g) = (r g * Zc ^ k g) * (r h * Zc ^ k h) := by ring
        _ = 1 := by rw [hk g hgL, hk h hhL, one_mul])
    have s1 := hKA _ hghL a
    have s2 : x (g * h) * a * x g₀ ^ k (g * h) - x (g * h) * a * x g₀ ^ (k h + k g) ∈ S := mL _ (hymod hkk)
    have s3 : x (g * h) * a * x g₀ ^ (k h + k g) =
        (1 + e1) * (x g * (x h * a * x g₀ ^ k h) * x g₀ ^ k g) := by
      rw [h1, pow_add]; noncomm_ring
    have s4 : x g * (x h * a * x g₀ ^ k h) * x g₀ ^ k g - x g * (x h * a * (Y h)⁻¹) * x g₀ ^ k g ∈ S := by
      refine mR _ (mL _ ?_)
      rw [← neg_sub]; exact neg_mem (hKA h hhL a)
    have s5 : x g * (x h * a * (Y h)⁻¹) * x g₀ ^ k g - x g * (x h * a * (Y h)⁻¹) * (Y g)⁻¹ ∈ S := by
      rw [← neg_sub]; exact neg_mem (hKA g hgL _)
    have s45 := mL (1 + e1) (tr s4 s5)
    rw [← s3] at s45
    have hS1 := tr (tr s1 s2) s45
    refine hQ _ (sub_mem (hρA _ hghL a ha) hB) (e1 * (x g * (x h * a * (Y h)⁻¹) * (Y g)⁻¹))
      (mul_mem_smul_left (H.mem_maximalIdeal_smul_of_mem_smul he1) hB) ?_
    have e : x (g * h) * a * (Y (g * h))⁻¹ - x g * (x h * a * (Y h)⁻¹) * (Y g)⁻¹ -
        e1 * (x g * (x h * a * (Y h)⁻¹) * (Y g)⁻¹) =
        x (g * h) * a * (Y (g * h))⁻¹ - (1 + e1) * (x g * (x h * a * (Y h)⁻¹) * (Y g)⁻¹) := by noncomm_ring
    rw [e]; exact hS1
  obtain ⟨U₁, hU₁⟩ := H.x_unif N
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hU₁
  have hlc : ∃ U : OpenSubgroup (𝔾 p), ∀ g ∈ D.L, ∀ u ∈ U, u ∈ D.L → ∀ a ∈ 𝒜,
      x (g * u) * a * (Y (g * u))⁻¹ - x g * a * (Y g)⁻¹ ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
    refine ⟨U₁.toOpenSubgroup ⊓ cyclotomicModPowKer p (D.a + T), fun g hgL u hu huL a ha => ?_⟩
    have hguL : g * u ∈ D.L := mul_mem hgL huL
    have hu1 : r u = 1 := (ker_constantCoeff_eq_span_range_X u).1 hu.2
    have hkk : k (g * u) ≡ k g [MOD p ^ T] :=
      huniq (hk _ hguL) (by rw [hr_mul, hu1, mul_one]; exact hk g hgL)
    have s1 := hKA _ hguL a
    have s2 : x (g * u) * a * x g₀ ^ k (g * u) - x (g * u) * a * x g₀ ^ k g ∈ S := mL _ (hymod hkk)
    have s3 : x (g * u) * a * x g₀ ^ k g - x g * a * x g₀ ^ k g ∈ S :=
      mR _ (mR _ (hU₁ ⟨g, mem_baseSubgroup_of_mem_levelZero D hgL.1⟩ ⟨u, mem_baseSubgroup_of_mem_levelZero D huL.1⟩ hu.1))
    have s4 : x g * a * x g₀ ^ k g - x g * a * (Y g)⁻¹ ∈ S := by
      rw [← neg_sub]; exact neg_mem (hKA g hgL a)
    refine hQ _ (sub_mem (hρA _ hguL a ha) (hρA g hgL a ha)) 0 (zero_mem _) ?_
    rw [sub_zero]; exact tr (tr s1 s2) (tr s3 s4)
  have hpow : ∀ g ∈ D.L, ∃ t : ℕ, ∀ a ∈ 𝒜,
      x (g ^ p ^ t) * a * (Y (g ^ p ^ t))⁻¹ - a ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
    intro g hgL
    refine ⟨T, fun a ha => ?_⟩
    have hgk : g ∈ D.k := mem_baseSubgroup_of_mem_levelZero D hgL.1
    have hgpL : g ^ p ^ T ∈ D.L := pow_mem hgL _
    have hrp : r (g ^ p ^ T) = 1 := by
      have h2 : (r g * Zc ^ k g) ^ p ^ T = 1 := by rw [hk g hgL, one_pow]
      rw [mul_pow, ← pow_mul, mul_comm (k g), pow_mul, hZT, one_pow, mul_one] at h2
      rw [hr_pow]; exact h2
    have hkk : k (g ^ p ^ T) ≡ 0 [MOD p ^ T] := huniq (hk _ hgpL) (by rw [hrp, pow_zero, mul_one])
    obtain ⟨f, hf, hxf⟩ := H.exists_solution_pow_eq_one_add_mul hgk (p ^ T)
    have hxT : x g ^ p ^ T - 1 ∈ S :=
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))
        (matrix_pow_prime_pow_sub_one_mem H.p_mem (residually_one_iff_sub_one_mem.1 (H.hx.res g hgk)) T)
    have s1 := hKA _ hgpL a
    have s2 : x (g ^ p ^ T) * a * x g₀ ^ k (g ^ p ^ T) - x (g ^ p ^ T) * a * x g₀ ^ 0 ∈ S := mL _ (hymod hkk)
    rw [pow_zero, mul_one] at s2
    have s3 : x (g ^ p ^ T) * a - (1 + f) * 1 * a ∈ S := by
      rw [hxf]; exact mR _ (mL _ hxT)
    refine hQ _ (sub_mem (hρA _ hgpL a ha) ha) (f * a) (mul_mem_smul_left (H.mem_maximalIdeal_smul_of_mem_smul hf) ha) ?_
    have e : x (g ^ p ^ T) * a * (Y (g ^ p ^ T))⁻¹ - a - f * a =
        x (g ^ p ^ T) * a * (Y (g ^ p ^ T))⁻¹ - (1 + f) * 1 * a := by noncomm_ring
    rw [e]; exact tr (tr s1 s2) s3
  have hunr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ D.L → ∀ a ∈ 𝒜,
      x g * a * (Y g)⁻¹ - a ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
    intro w hw g hgI hgL a ha
    have hgk : g ∈ D.k := mem_baseSubgroup_of_mem_levelZero D hgL.1
    have hkk := hk0 g hgL (Cheb.eps_I hw hgI)
    have hx1 : x g - 1 ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
      by_cases hwZ : w ∈ Z
      · exact H.solution_sub_one_mem_of_mem_inertia hAR hwZ hw hgI hgk
      · obtain ⟨f, hf, hxf⟩ := H.hx.unr w hwZ g hgI hgk
        rw [hxf, mul_one, add_sub_cancel_left]; exact H.mem_maximalIdeal_smul_of_mem_smul hf
    have s1 := hKA g hgL a
    have s2 : x g * a * x g₀ ^ k g - x g * a * x g₀ ^ 0 ∈ S := mL _ (hymod hkk)
    rw [pow_zero, mul_one] at s2
    refine hQ _ (sub_mem (hρA g hgL a ha) ha) ((x g - 1) * a) (mul_mem_smul_left hx1 ha) ?_
    have e : x g * a * (Y g)⁻¹ - a - (x g - 1) * a = x g * a * (Y g)⁻¹ - x g * a := by noncomm_ring
    rw [e]; exact tr s1 s2
  have main := H.act_triv x Y hρA hmul hlc hpow hunr
  have hgM₁ : g ∈ M₁ := H.hQ.le₂ hg
  have hgL : g ∈ D.L := H.hQ.le₁ hgM₁
  have hgk : g ∈ D.k := mem_baseSubgroup_of_mem_levelZero D hgL.1
  have h1 := main g hgM₁ 1 (one_mem 𝒜)
  have e1 : x g * 1 * (Y g)⁻¹ = Zf g := by
    rw [hYi g hgL, mul_one, ← mul_assoc, Matrix.mul_nonsing_inv _ (H.det_x hgk), one_mul]
  rw [e1] at h1
  have hkk := hk0 g hgL (mem_epsKer.1 hΓ.2)
  have s1 : x g * x g₀ ^ k g - x g * x g₀ ^ 0 ∈ S := mL _ (hymod hkk)
  rw [pow_zero, mul_one] at s1
  have s2 : x g - Zf g ∈ S := tr (by rw [← neg_sub]; exact neg_mem s1) (hZfS g hgL)
  have h3 : x g - Zf g ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule :=
    hAR _ (sub_mem (H.hx.memΓ g hΓ) (hZf g hgL)) s2
  refine ⟨x g - 1, ?_, by abel⟩
  have e2 : x g - 1 = (x g - Zf g) + (Zf g - 1) := by abel
  rw [e2]; exact add_mem h3 h1

end ArtinAllFieldsProofs.OrderLiftingStep
