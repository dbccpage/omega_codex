import Gln.AbelianVarieties.MumfordTate.ThetaModels.ThetaSectionProperties
import Gln.AbelianVarieties.MumfordTate.ThetaModels.TateRationalUniform
import Gln.AbelianVarieties.MumfordTate.ThetaModels.KleinThetaSystem
import Gln.AbelianVarieties.MumfordTate.ThetaModels.KleinTateTensors

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

theorem exists_pt (hg : 0 < g) {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) {Rel}
    (h : ThetaGaloisLaw (per (cx k)) Rel) : ∃ P : Pt g, P.k = k ∧ ∀ (γ : ℂ ≃ₐ[P.K] ℂ) (N : ℕ), N ≠ 0 →
      ∃ U, Rel γ.toRingEquiv (4 * N) U ∧ U.map (Int.cast : ℤ → ZMod N) = P.X.r N γ := by
  obtain ⟨F₀, c, hF, c0, lw⟩ := h
  have hs : Sieg (per (cx k)) := InU.sieg ⟨k, hk, Sim.refl _⟩
  obtain ⟨F, nf, Θ, -, e1, e2, e3, -⟩ := Bridge.klein_of_conj hs c0 F₀
    (Rel := fun σ N U => ∃ χ, Conj σ (4 * N) (c • thetaConstantWithChar (per (cx k))) (c • thetaConstantWithChar (per (cx k))) U χ ∧
      (∀ i j, (32 : ℤ) ∣ (U - 1) i j) ∧ Rel σ (4 * N) U) fun σ hσ N hN => by
      obtain ⟨U, χ, a⟩ := lw σ hσ (4 * N) (by omega)
      exact ⟨U, χ, a.1, a.2.1, χ, a⟩
  obtain ⟨δ, H, d0, sz⟩ := Θ.size
  obtain ⟨K, nk, Θ₁, -, hJ⟩ := Θ.exists_jets
  obtain ⟨X, ⟨T⟩, hrel⟩ := Θ₁.exists_thetaSystem_of_klein (by omega) hJ
  refine ⟨{
    k := k, sp := hk, K := K, fin := inferInstance, X := X, cont := T.openKer, c := δ * c
    c_ne := mul_ne_zero (Nat.cast_ne_zero.2 d0) c0
    law := fun γ N hN => ?_
    H := H
    size := fun N m hN => ?_ }, rfl, fun γ N hN => ?_⟩
  · obtain ⟨U, ⟨χ, a1, a2, -⟩, a3⟩ := hrel γ N hN
    have b := a1.of_dvd (by omega) (Dvd.intro_left 4 rfl)
    refine ⟨U, χ, ⟨fun m => ?_, b.2⟩, a2, a3, ?_⟩
    · have := b.1 m
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [mul_assoc, map_mul, map_natCast, this, mul_assoc]
    · have : NeZero N := ⟨hN⟩
      have N0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
      rw [← character_eq_of_apply_rootOfUnity X hN γ (m := (χ : ZMod N).val), ZMod.natCast_zmod_val]
      have pw : ∀ t : ℝ, ee (t / N) = ee (t / (2 * N ^ 2)) ^ (2 * N) := fun t => by
        rw [ee, ee, ← exp_nat_mul]
        congr 1
        push_cast
        field_simp
      have h1 : γ (ee (1 / N)) = ee (χ / N) := by
        rw [pw, pw χ, map_pow]
        exact congrArg (· ^ (2 * N)) b.2.1
      have h2 : (((χ : ZMod N).val : ℕ) : ℤ) = χ - N * (χ / N) := by
        rw [ZMod.val_intCast, Int.emod_def]
      have h3 : (((χ : ZMod N).val : ℕ) : ℂ) = χ - N * ((χ / N : ℤ) : ℂ) := by exact_mod_cast h2
      rw [h1, ee, ee, ← exp_nat_mul, h3, exp_eq_exp_iff_exists_int]
      refine ⟨χ / N, ?_⟩
      generalize χ / N = t
      push_cast
      field_simp
      ring
  · have := sz N hN m 0
    simp only [bsysT, bsysF, dotProduct_zero, sub_zero, add_zero, e1, e2, e3] at this
    rw [Bridge.rq_eq, Bridge.y_eq hs, ← Bridge.translate_characteristic_add_lattice_theta hs 0 0 one_ne_zero] at this
    have z : rr (4 * 1) (((1 : ℕ) : ℤ) • (Bridge.iv (0 : Bridge.ThetaIndexType g) + (32 : ℤ) • 0)) = 0 := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [rr, Bridge.iv, -Fin.natAdd_eq_addNat]
    rw [z] at this
    convert this using 1
    simp only [tr, RealAlternatingForm, ee, zero_dotProduct, zero_div, ofReal_zero, mul_zero, exp_zero, one_mul,
      add_zero, div_inv_eq_mul]
    rw [mul_assoc, mul_comm c]
    rfl
  · obtain ⟨U, ⟨χ, -, -, a⟩, a3⟩ := hrel γ N hN
    exact ⟨U, a, a3⟩

theorem Pt.isTate (core : CoreStatement) (hg : 0 < g) (P : Pt g) (j : ℕ) :
    ∃ W : Submodule ℚ (Ten ℚ (Fin (2 * j)) (g + g)), IsTate P.X j W := by
  obtain ⟨F, nf, Θ, h, -⟩ := P.klein
  exact Θ.isTate core (by omega) h j

end MumfordTateTateForms
