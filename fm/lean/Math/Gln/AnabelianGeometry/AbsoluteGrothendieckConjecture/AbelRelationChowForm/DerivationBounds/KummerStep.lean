import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.RootExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.KummerHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.FiniteDegree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_logDerivation_le_kummer_step (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hDU : DerivationAgreementNormBound p) (N k : ℕ) {g h : ℕ} (G : GaussField₂ p g)
    (W W'' : Subgroup G.De) (P : G.De → Fin h → ℤ_[p]) (hW : G.HoldsOnOpenGaussSubgroup (· ∈ W)) (hN : W.index ≤ N)
    (hP : G.IsContinuousHomOnOpenSubgroup P) (hPa : ∀ σ ∈ W, ∀ τ ∈ W, P (σ * τ) = P σ + P τ)
    (hW'' : ∀ τ, τ ∈ W'' ↔ τ ∈ W ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ P τ i) (L1 : Subfield G.CC) (x1 : G.CC)
    (F1 : Polynomial G.CC) (hL1 : GaussFieldAbelConverse.GenOver G.FF L1 x1 F1)
    (hfix : ∀ σ : G.De, (∀ a ∈ L1, σ.1 a = a) ↔ σ ∈ W'') (D : Fin g → G.CC → G.CC)
    (hD : isLogDerivations (G.ext hL1) D) :
    ∀ l, ∀ z ∈ L1, ‖D l z‖ ≤ (p : ℝ) ^ ((k : ℝ) + 9 * N + 2) * ‖z‖ := by
  intro l z hz
  have hpp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨-, L0, x0, F0, hL0, hdeg, hW0⟩ := hC.fld.1 _ G W hW
  have hle0 : G.FF ≤ L0 := fun a ha => hL0.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)
  have hle1 : G.FF ≤ L1 := fun a ha => hL1.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)
  have hmem : ∀ c, (∀ σ ∈ W'', σ.1 c = c) → c ∈ L1 := fun c hc =>
    GaussFieldAbelConverse.Ch.mem_of_forall_isometricAutFixing_fixed (G.ext hL1) c fun τ =>
      hc ⟨τ.1, τ.2.1, fun a ha => τ.2.2 a (hle1 ha)⟩ ((hfix _).1 τ.2.2)
  have h01 : L0 ≤ L1 := fun a ha => hmem a fun σ hσ => (hW0 σ).2 ((hW'' σ).1 hσ).1 a ha
  obtain ⟨D0, hD0⟩ := ((hC.hy _ h G).2.2 L0 x0 F0 hL0).1
  have hDD : ∀ a ∈ L0, D0 l a = D l a := fun a ha =>
    (hDU _ G L0 L1 _ _ _ _ hL0 hL1 D0 D hD0 hD).1 l a ha (h01 ha)
  have hε : isCompatibleRootsOfUnity p fun n => G.io (eps p n) := ⟨by simp only [hC.ex.1.1, map_one],
    fun h => hC.ex.1.2.1 (G.io.injective (h.trans (map_one _).symm)), fun n => by rw [← map_pow, hC.ex.1.2.2]⟩
  choose f rf κf hf using fun i : Fin h => hG.kum p G.CC (G.ext hL0) _ _ hε
    (x2_hom G W P hP hPa L0 hle0 (fun σ => (hW0 _).1 σ.2.2) i)
  have hr0 : ∀ i, rf i k k ≠ 0 := fun i h0 => (hf i k).2.1 (by
    rw [← x2_roots_pow (hf i k).2.2.1 k, h0, zero_pow (pow_ne_zero _ hpp.ne_zero)])
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  have hact : ∀ σ : G.De, σ ∈ W → ∀ i, σ.1 (rf i k k) = rf i k k ↔ (p : ℤ_[p]) ^ k ∣ P σ i := by
    intro σ hσ i
    let s : isometricAutFixing L0 := ⟨σ.1, σ.2.1, (hW0 σ).2 hσ⟩
    have h1 : σ.1 (rf i k k) = G.io (eps p k) ^ (PadicInt.toZModPow k (κf i k s)).val * rf i k k :=
      (hf i k).2.2.2.1 s k
    have h2 : PadicInt.toZModPow k (P σ i) = PadicInt.toZModPow k (κf i k s) := (hf i k).2.2.2.2 s
    rw [h1, ← h2, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      mul_eq_right₀ (hr0 i), (isCompatibleRootsOfUnity_isPrimitiveRoot hε k).pow_eq_one_iff_dvd, ← ZMod.val_eq_zero]
    exact ⟨fun hd => Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _), fun h0 => h0 ▸ dvd_zero _⟩
  have key := x2_root_ext G.norm_p L0 L1 h01 (isClosed_FF (G.ext hL0)) (G.ext hL0).dense (D l)
    (hD l).1 (hD l).2.1 (hD l).2.2.1 (fun a ha => hDD a ha ▸ (hD0 l).1 a ha) ((p : ℝ) ^ (9 * (N : ℝ)))
    (Real.rpow_pos_of_pos hp0 _) (fun a ha => ?_) k (Set.range fun i => rf i k k) ?_ ?_ z hz
  · refine key.trans (le_of_eq ?_)
    rw [Real.rpow_add hp0, Real.rpow_add hp0, Real.rpow_natCast, Real.rpow_two]; ring
  · rw [← hDD a ha]
    refine (x2_L0 hG G L0 x0 F0 hL0 D0 hD0 l a ha).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hp1.le ?_) (norm_nonneg _))
    have : (F0.natDegree : ℝ) ≤ N := by exact_mod_cast hdeg ▸ hN
    linarith
  · rintro _ ⟨i, rfl⟩
    refine ⟨hmem _ fun σ hσ => (hact σ ((hW'' σ).1 hσ).1 i).2 (((hW'' σ).1 hσ).2 i), hr0 i, ?_⟩
    show rf i k k ^ p ^ k ∈ L0
    rw [x2_roots_pow (hf i k).2.2.1 k]; exact (hf i k).1
  · intro σ h1 h2 h3
    let s : G.De := ⟨σ, h1, fun a ha => h2 a (hle0 ha)⟩
    have hs : s ∈ W := (hW0 s).1 h2
    exact (hfix s).2 ((hW'' s).2 ⟨hs, fun i => (hact s hs i).1 (h3 _ ⟨i, rfl⟩)⟩)

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
