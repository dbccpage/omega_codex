import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.CocycleZeros
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime]

theorem kills_Γ_le_k (D : Setting p) : D.Γ ≤ D.k.toSubgroup := fun _ hg => ⟨D.galois.le hg.1, D.L₀_le_E hg.1⟩

theorem kills_L_le_k (D : Setting p) : (D.L : Subgroup (𝔾 p)) ≤ D.k.toSubgroup :=
  fun _ hg => ⟨D.galois.le hg.1, D.L₀_le_E hg.1⟩

theorem kills_pmul_one {a : ℕ} {u : ℤ_[p]} (hu : u = 1) (z : ZMod (p ^ a)) : pmul u z = z := by
  subst hu; exact pmul_one (IsTorsionKilledByPow.zmod a) z

theorem kills_pmul_mod {a : ℕ} {u : ℤ_[p]} (hu : (p : ℤ_[p]) ∣ u - 1) (z : ZMod (p ^ a))
    (hz : (p : ZMod (p ^ a)) * z = 0) : pmul u z = z := by
  obtain ⟨t, ht⟩ := hu
  rw [pmul_zmod, show u = 1 + p * t by rw [← ht]; ring, map_add, map_mul, map_one, map_natCast, add_mul, one_mul,
    mul_assoc, mul_comm (PadicInt.toZModPow a t), ← mul_assoc, hz, zero_mul, add_zero]

variable {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.kills_psmul (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) :
    (p : R) • m = 0 := by
  induction m using Submodule.Quotient.induction_on with
  | H a =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    show (p : R) • (a : Mat n R) ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule
    rw [Submodule.mul_smul]
    exact Submodule.smul_mem_smul H.p_mem a.2

theorem Hyp.kills_tors (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {a : ℕ}
    (Y : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a)) (m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) :
    (p : ZMod (p ^ a)) * Y m = 0 := by
  rw [← nsmul_eq_mul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul R, H.kills_psmul, map_zero]

theorem Hyp.kills_dual_fix (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {a : ℕ}
    {ρ' : Representation ℤ D.k.toSubgroup (Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a))}
    (hB : IsDual H.rep ρ' AddMonoidHom.eval) (g : D.k.toSubgroup) (hg : ∀ m, H.rep g m = m)
    (hu : ∀ z : ZMod (p ^ a), (p : ZMod (p ^ a)) * z = 0 → pmul ((eps p (g : 𝔾 p) : ℤ_[p]ˣ) : ℤ_[p]) z = z)
    (Y : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a)) : ρ' g Y = Y := by
  ext m
  have h1 := hB.equiv g m Y
  change (ρ' g Y) (H.rep g m) = pmul _ (Y m) at h1
  rw [hg m, hu _ (H.kills_tors Y m)] at h1
  exact h1

variable [Finite (IsLocalRing.ResidueField R)] {ι₀ : Type} {w₀ : ι₀ → Place p} {τ φ : ι₀ → D.k.toSubgroup} {a : ℕ}
  {ρ' : Representation ℤ D.k.toSubgroup (Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a))}
  {y : D.k.toSubgroup → (Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a))}

theorem Hyp.kills_rep (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (hR : DeepRepresentatives D Z v w₀ τ φ)
    (hB : IsDual H.rep ρ' AddMonoidHom.eval) (hy : y ∈ Z1S ρ' Z)
    (o : ∀ i, ∀ h ∈ H.L w₀ τ φ i, pair (W v w₀ i) AddMonoidHom.eval h y = 0) (i : ι₀) :
    y (τ i) = 0 ∧ ∀ m ∈ PolyImageInKernel 𝒜 𝔟 (IsLocalRing.maximalIdeal R) (x (φ i)), H.rep (φ i) m = m → y (φ i) m = 0 :=
  of_orth_place (K := D.k) H.isFin (hR.deep i) ((hR.split i).trans (kills_Γ_le_k D))
    (H.trivialOn_moving (hR.reps.mem (Sum.inr (Sum.inr i))) (hR.deep i).moving) rfl rfl hB (kills_anti hy.1 _) _
    fun h hh hτ => o (Sum.inr (Sum.inr i)) h (by
      show h ∈ localConditionSubmodule H.rep (PolyImageInKernel 𝒜 𝔟 _ (x ((φ i : D.k.toSubgroup) : 𝔾 p))) (w₀ i) (τ i)
      rw [localConditionSubmodule, if_neg (hR.deep i).moving.not_mem_pPlaces]
      exact ⟨hh, hτ⟩)

theorem Hyp.kills_I_rep (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (hR : DeepRepresentatives D Z v w₀ τ φ)
    (hB : IsDual H.rep ρ' AddMonoidHom.eval) (hy : y ∈ Z1S ρ' Z)
    (o : ∀ i, ∀ h ∈ H.L w₀ τ φ i, pair (W v w₀ i) AddMonoidHom.eval h y = 0) (i : ι₀)
    (g : D.k.toSubgroup) (hg : (g : 𝔾 p) ∈ (w₀ i).I) : y g = 0 := by
  obtain ⟨N, hc, hN⟩ := Aux.AuxiliaryPrimeExistence₃.exists_zeros (K := D.k) (kills_anti hy.1 (w₀ i).D)
  have hτN : ((τ i : D.k.toSubgroup) : 𝔾 p) ∈ N :=
    (hN (τ i) ((w₀ i).I_le_D (hR.deep i).isTau.1.1)).2 (H.kills_rep hR hB hy o i).1
  exact (hN g ((w₀ i).I_le_D hg)).1 ((hR.deep i).isTau.I_le (hR.deep i).moving hc hτN ⟨hg, g.2⟩)

theorem Hyp.kills_I (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (hR : DeepRepresentatives D Z v w₀ τ φ)
    (hB : IsDual H.rep ρ' AddMonoidHom.eval) (hy : y ∈ Z1S ρ' Z)
    (o : ∀ i, ∀ h ∈ H.L w₀ τ φ i, pair (W v w₀ i) AddMonoidHom.eval h y = 0) {w : Place p} (hw : w ∈ Z)
    (hwp : w ∉ pPlaces p) (g : D.k.toSubgroup) (hg : (g : 𝔾 p) ∈ w.I) : y g = 0 := by
  obtain ⟨j, γ, hγ, rfl⟩ := hR.reps.surj w hw
  rcases j with j | j | i
  · exact absurd (Place.smul_mem_pPlaces.2 (H.hv.mem j)) hwp
  · exact absurd (Place.smul_mem_pPlaces.2 (Place.smul_mem_pPlaces.2 (H.hv.mem j))) hwp
  · let γ' : D.k.toSubgroup := ⟨γ, hγ⟩
    have hg0 : ((γ'⁻¹ * g * γ' : D.k.toSubgroup) : 𝔾 p) ∈ (w₀ i).I := Place.mem_I_smul.1 hg
    have e : g = γ' * (γ'⁻¹ * g * γ') * γ'⁻¹ := by group
    rw [e]
    refine kills_conj hy.1 γ' _ (H.kills_I_rep hR hB hy o i _ hg0) ?_
    refine H.kills_dual_fix hB _
      (fun m => H.trivialOn_moving (hR.reps.mem (Sum.inr (Sum.inr i))) (hR.deep i).moving _ hg0 m)
      (fun z _ => kills_pmul_one ?_ z) (y γ'⁻¹)
    have := (hR.deep i).deep.2 ⟨(w₀ i).I_le_D hg0, (γ'⁻¹ * g * γ').2⟩
    rw [mem_epsKer.1 this, Units.val_one]

theorem Hyp.kills_M₂ (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (hR : DeepRepresentatives D Z v w₀ τ φ)
    (hB : IsDual H.rep ρ' AddMonoidHom.eval) (hy : y ∈ Z1S ρ' Z)
    (o : ∀ i, ∀ h ∈ H.L w₀ τ φ i, pair (W v w₀ i) AddMonoidHom.eval h y = 0)
    (g : D.k.toSubgroup) (hg : (g : 𝔾 p) ∈ M₂) : y g = 0 := by
  ext m
  rw [AddMonoidHom.zero_apply]
  cases a with
  | zero =>
    have h1 : (1 : ZMod (p ^ 0)) = 0 := by
      have := ZMod.natCast_self (p ^ 0)
      rwa [Nat.cast_pow, pow_zero (p : ZMod (p ^ 0))] at this
    rw [← mul_one (y g m), h1, mul_zero]
  | succ a =>
    have hM : M₁ ≤ D.k.toSubgroup := H.hQ.le₁.trans (kills_L_le_k D)
    have fix (g : D.k.toSubgroup) (hg : (g : 𝔾 p) ∈ M₁) (Y) : ρ' g Y = Y :=
      H.kills_dual_fix hB g (fun m => by rw [H.rep_M₁ g hg]; rfl)
        (fun z hz => kills_pmul_mod (H.hQ.mu _ hg) z hz) Y
    refine kills_chars H.hQ hM (fun g => y g m) (fun g h hg hh => ?_) (fun g => H.kills_tors (y g) m)
      ((Aux.AuxiliaryPrimeExistence₃.locConst hy.1.1).comp fun Y => Y m) (fun w hw g hgI hgM => ?_) g hg
    · simp only [oneCocycle_map_mul hy.1, fix g hg, AddMonoidHom.add_apply]
    · by_cases hwZ : w ∈ Z
      · simp only [H.kills_I hR hB hy o hwZ hw g hgI, AddMonoidHom.zero_apply]
      · simp only [hy.2 w hwZ g hgI, AddMonoidHom.zero_apply]

end ArtinAllFieldsProofs.OrderLiftingStep
