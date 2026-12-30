import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.RankThreeLemmas

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def cyclotomicUnitsKerModPow (m : ℕ) : Subgroup (padicInertiaSubgroup p) :=
  ((Units.map (PadicInt.toZModPow (p := p) m).toMonoidHom).comp (inertiaCyclotomicChar p)).ker

theorem mem_cyclotomicUnitsKerModPow_iff (m : ℕ) (σ : padicInertiaSubgroup p) :
    σ ∈ cyclotomicUnitsKerModPow p m ↔ ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  rw [cyclotomicUnitsKerModPow, MonoidHom.mem_ker, Units.ext_iff, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  rfl

theorem cyclotomicUnitsKerModPow_open (m : ℕ) : IsOpen (cyclotomicUnitsKerModPow p m : Set (padicInertiaSubgroup p)) := by
  have h : (cyclotomicUnitsKerModPow p m : Set (padicInertiaSubgroup p)) =
      (fun σ => inertiaCyclotomicCharVal p σ) ⁻¹' Metric.closedBall (1 : ℤ_[p]) ((p : ℝ) ^ (-(m : ℤ))) := by
    ext σ
    rw [SetLike.mem_coe, mem_cyclotomicUnitsKerModPow_iff, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
  rw [h]
  exact (IsUltrametricDist.isOpen_closedBall _
    (zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).preimage
    (inertiaCyclotomicChar_cont (p := p))

theorem cyclotomicUnitsKerModPow_fix (n : ℕ) (σ : padicInertiaSubgroup p) (hσ : σ ∈ cyclotomicUnitsKerModPow p (n + 1)) (ζ : ℂ_[p])
    (hζ : ζ ^ (p ^ n) = 1) : σ • ζ = ζ := by
  have hζ' : ζ ^ (p ^ (n + 1)) = 1 := by rw [pow_succ, pow_mul, hζ, one_pow]
  have h1 : PadicInt.toZModPow (n + 1) (inertiaCyclotomicChar p σ : ℤ_[p]) = 1 := by
    have := hσ
    rw [cyclotomicUnitsKerModPow, MonoidHom.mem_ker, Units.ext_iff] at this
    exact this
  have : Fact (1 < p ^ (n + 1)) :=
    ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt⟩
  rw [inertiaCyclotomicChar_cyc (n + 1) ζ hζ' σ, h1, ZMod.val_one, pow_one]

theorem lineFactor_multiplicative : lineFactorMultiplicative p := by
  intro H0 F _ _ _ _ _ _ x y ρ _ ψ hψ φ H c hline
  obtain ⟨-, hnB, -, ⟨G0, hG0o, hG0⟩, hHo, hHH0, hkeep, hrel⟩ := hline
  obtain ⟨n, hn⟩ := hψ.2
  set K := cyclotomicUnitsKerModPow p (n + 1) with hK
  set G' : Subgroup (padicInertiaSubgroup p) := H ⊓ G0 ⊓ K with hG'
  have hmem : ∀ σ ∈ G', σ ∈ H ∧ σ ∈ G0 ∧ σ ∈ K := by
    intro σ hσ
    simp only [hG', Subgroup.mem_inf] at hσ
    exact ⟨hσ.1.1, hσ.1.2, hσ.2⟩
  have hLB : ∀ k l : ℂ_[p], (∀ v, k * φ v = l * ((ψ v : ℂ_[p]) - 1)) → k = 0 := by
    intro k l h
    by_contra hk
    apply hnB
    refine Submodule.mem_span_singleton.mpr ⟨k⁻¹ * l, ?_⟩
    funext v
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, ← h v, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  have hR : ∀ σ (hσ : σ ∈ G'), ∃ l : ℂ_[p], ∀ v : (⊤ : Subgroup F),
      φ (toTopSubgroup (ρ ⟨σ, hHH0 (hmem σ hσ).1⟩ (v : F))) = c σ * φ v + l * ((ψ v : ℂ_[p]) - 1) := by
    intro σ hσ
    obtain ⟨hσH, hσ0, -⟩ := hmem σ hσ
    obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.mp (hrel ⟨σ, hHH0 hσH⟩ hσH)
    refine ⟨l, fun v => ?_⟩
    have h := congrFun hl v
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [hG0 σ hσ0 v] at h
    linear_combination -h
  have hψfix : ∀ σ (hσ : σ ∈ G') (v : (⊤ : Subgroup F)),
      ((ψ (toTopSubgroup (ρ ⟨σ, hHH0 (hmem σ hσ).1⟩ (v : F))) : ℂ_[p]ˣ) : ℂ_[p]) = ψ v := by
    intro σ hσ v
    obtain ⟨hσH, -, hσK⟩ := hmem σ hσ
    rw [hkeep.2 ⟨σ, hHH0 hσH⟩ hσH v (Subgroup.mem_top _)]
    exact cyclotomicUnitsKerModPow_fix p n σ hσK _ (by rw [← Units.val_pow_eq_pow_val, hn, Units.val_one])
  have hmul : ∀ σ ∈ G', ∀ τ ∈ G', c (σ * τ) = c σ * c τ := by
    intro σ hσ τ hτ
    obtain ⟨lσ, hlσ⟩ := hR σ hσ
    obtain ⟨lτ, hlτ⟩ := hR τ hτ
    obtain ⟨l, hl⟩ := hR (σ * τ) (G'.mul_mem hσ hτ)
    have hk := hLB (c (σ * τ) - c σ * c τ) (c σ * lτ + lσ - l) (fun v => by
      have e1 := hl v
      have e2 := hlσ (toTopSubgroup (ρ ⟨τ, hHH0 (hmem τ hτ).1⟩ (v : F)))
      have e3 := hlτ v
      have e4 := hψfix τ hτ v
      have hρ : ρ ⟨σ * τ, hHH0 (hmem _ (G'.mul_mem hσ hτ)).1⟩ (v : F) =
          ρ ⟨σ, hHH0 (hmem σ hσ).1⟩ (ρ ⟨τ, hHH0 (hmem τ hτ).1⟩ (v : F)) := by
        rw [← MulAut.mul_apply, ← map_mul]
        rfl
      rw [hρ] at e1
      rw [e3, e4] at e2
      linear_combination e2 - e1)
    exact sub_eq_zero.mp hk
  have hone : c 1 = 1 := by
    obtain ⟨l, hl⟩ := hR 1 G'.one_mem
    have hk := hLB (1 - c 1) l (fun v => by
      have e := hl v
      have hρ : ρ ⟨1, hHH0 (hmem 1 G'.one_mem).1⟩ (v : F) = (v : F) := by
        rw [show (⟨1, hHH0 (hmem 1 G'.one_mem).1⟩ : H0) = 1 from rfl, map_one, MulAut.one_apply]
      rw [hρ] at e
      linear_combination e)
    exact (sub_eq_zero.mp hk).symm
  refine ⟨G', ?_, fun σ hσ => (hmem σ hσ).1, ?_, hmul⟩
  · simp only [hG', Subgroup.coe_inf]
    exact (hHo.inter hG0o).inter (cyclotomicUnitsKerModPow_open p (n + 1))
  · intro σ hσ h0
    have h1 := hmul σ hσ σ⁻¹ (G'.inv_mem hσ)
    rw [mul_inv_cancel, hone, h0, zero_mul] at h1
    exact one_ne_zero h1

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
