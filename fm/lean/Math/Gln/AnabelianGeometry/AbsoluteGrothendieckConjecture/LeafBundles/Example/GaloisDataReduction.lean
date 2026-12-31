import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.GaloisData

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem ιq_fix_of (isom : ∀ (σ : G) (x : Cp), ‖σ • x‖ = ‖x‖) (ιq : ℚ_[p] →+* Cp)
    (hn : ∀ a, ‖ιq a‖ = ‖a‖) (σ : G) (a : ℚ_[p]) : σ • ιq a = ιq a := by
  have hc : Continuous fun y : Cp => σ • y :=
    (AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom G Cp σ)
      fun y => isom σ y).continuous
  have hq : Continuous ιq := (AddMonoidHomClass.isometry_of_norm ιq hn).continuous
  refine congrFun ((Padic.denseRange_ratCast p).equalizer (hc.comp hq) hq ?_) a
  funext q
  show σ • ιq (q : ℚ_[p]) = ιq (q : ℚ_[p])
  rw [map_ratCast]
  exact map_ratCast (MulSemiringAction.toRingHom G Cp σ) q

theorem chi_triv_of (chi : G →* ℤ_[p]ˣ)
    (chi_cyc : ∀ (n : ℕ) (ζ : Cp), ζ ^ (p ^ n) = 1 → ∀ σ : G,
      σ • ζ = ζ ^ ((PadicInt.toZModPow n (chi σ : ℤ_[p])).val))
    (σ : G) (hσ : ∀ x : Cp, σ • x = x) : chi σ = 1 := by
  apply Units.ext
  rw [Units.val_one]
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have hp0 : p ^ n ≠ 0 := pow_ne_zero n (Fact.out : p.Prime).ne_zero
  have : NeZero ((p ^ n : ℕ) : Cp) := ⟨by exact_mod_cast hp0⟩
  have : NeZero (p ^ n) := ⟨hp0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Cp (p ^ n)
  have h1 := chi_cyc n ζ hζ.pow_eq_one σ
  rw [hσ] at h1
  set v := (PadicInt.toZModPow n (chi σ : ℤ_[p])).val with hv
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp0
  have hdvd : p ^ n ∣ v - 1 ∨ p ^ n ∣ 1 := by
    rcases Nat.eq_zero_or_pos v with h0 | hpos
    · right
      rw [h0, pow_zero] at h1
      exact (hζ.pow_eq_one_iff_dvd 1).mp (by rw [pow_one]; exact h1)
    · left
      apply (hζ.pow_eq_one_iff_dvd (v - 1)).mp
      have e : ζ ^ v = ζ ^ (v - 1) * ζ := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      rw [e] at h1
      have := mul_right_cancel₀ hζ0 (h1.symm.trans (one_mul ζ).symm)
      exact this
  rw [map_one, ← ZMod.natCast_zmod_val (PadicInt.toZModPow n (chi σ : ℤ_[p])), ← hv]
  rcases hdvd with h | h
  · rcases Nat.eq_zero_or_pos v with h0 | hpos
    · rw [h0, Nat.zero_sub] at h
      have : p ^ n ∣ 1 := by
        rw [h0] at h1
        rw [pow_zero] at h1
        exact (hζ.pow_eq_one_iff_dvd 1).mp (by rw [pow_one]; exact h1)
      have h1' : p ^ n = 1 := Nat.eq_one_of_dvd_one this
      have : Subsingleton (ZMod (p ^ n)) := by rw [h1']; infer_instance
      exact Subsingleton.elim _ _
    · have := (ZMod.natCast_eq_zero_iff (v - 1) (p ^ n)).mpr h
      rw [Nat.cast_sub hpos, Nat.cast_one, sub_eq_zero] at this
      exact this
  · have h1' : p ^ n = 1 := Nat.eq_one_of_dvd_one h
    have : Subsingleton (ZMod (p ^ n)) := by rw [h1']; infer_instance
    exact Subsingleton.elim _ _

structure minimalGaloisData (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] where
  norm_p : ‖(p : Cp)‖ = (p : ℝ)⁻¹
  isom : ∀ (σ : G) (x : Cp), ‖σ • x‖ = ‖x‖
  G_compact : CompactSpace G
  orbit_cont : ∀ x : Cp, Continuous fun σ : G => σ • x
  ιq : ℚ_[p] →+* Cp
  ιq_norm : ∀ a : ℚ_[p], ‖ιq a‖ = ‖a‖
  chi : G →* ℤ_[p]ˣ
  chi_cont : Continuous fun σ : G => ((chi σ : ℤ_[p]ˣ) : ℤ_[p])
  chi_cyc : ∀ (n : ℕ) (ζ : Cp), ζ ^ (p ^ n) = 1 → ∀ σ : G,
    σ • ζ = ζ ^ ((PadicInt.toZModPow n (chi σ : ℤ_[p])).val)
  K' : Subfield Cp
  K'_closed : IsClosed (K' : Set Cp)
  K'_fix : ∀ σ : G, ∀ x ∈ K', σ • x = x
  K'_discrete : ∃ π ∈ K', 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ x ∈ K', x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n
  K'_res : ∀ P : Polynomial K', P.Monic → 0 < P.natDegree → (∀ i, ‖(P.coeff i : Cp)‖ ≤ 1) →
    ∃ x ∈ K', ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P‖ < 1
  KPrimeExtensionsTotallyRamified : ∀ E : IntermediateField K' Cp, FiniteDimensional K' E →
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧ (∃ π ∈ K', ‖π‖ = ‖vp‖ ^ Module.finrank K' E) ∧
      (∀ x ∈ K', x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank K' E : ℤ) * k)) ∧
      (∀ z ∈ E, ∃ a : Fin (Module.finrank K' E) → Cp, (∀ i, a i ∈ K') ∧
        z = ∑ i, a i * vp ^ (i : ℕ))
  K'_dense : ∀ x : Cp, ∀ ε : ℝ, 0 < ε → ∃ y : Cp, IsAlgebraic K' y ∧ ‖x - y‖ < ε
  galK : ∀ (L : IntermediateField K' Cp), FiniteDimensional K' L → IsGalois K' L →
    ∀ e : L ≃ₐ[K'] L, ∃ σ : G, ∀ y : L, σ • (y : Cp) = (e y : Cp)

def minimalGaloisData.toPkg (P : minimalGaloisData p Cp G) : discreteValuedGaloisData p Cp G where
  norm_p := P.norm_p
  isom := P.isom
  G_compact := P.G_compact
  orbit_cont := P.orbit_cont
  ιq := P.ιq
  ιq_norm := P.ιq_norm
  ιq_fix := ιq_fix_of P.isom P.ιq P.ιq_norm
  chi := P.chi
  chi_cont := P.chi_cont
  chi_cyc := P.chi_cyc
  chi_triv := chi_triv_of P.chi P.chi_cyc
  K' := P.K'
  K'_closed := P.K'_closed
  K'_fix := P.K'_fix
  K'_discrete := P.K'_discrete
  K'_res := P.K'_res
  KPrimeExtensionsTotallyRamified := P.KPrimeExtensionsTotallyRamified
  K'_dense := P.K'_dense
  galK := P.galK

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
