import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.LinearCombinations

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse Filter Topology

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem et_kummer_twist {K : Subfield CC} {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) (a : ℤ_[p])
    {r : ℕ → CC} {κ : isometricAutFixing K → ℤ_[p]}
    (h : isKummerMap K (fun n => ε n ^ (PadicInt.toZModPow n a).val) r κ) :
    isKummerMap K ε r (fun σ => a * κ σ) := by
  intro σ n
  have e : σ.1 (r n) =
      (ε n ^ (PadicInt.toZModPow n a).val) ^ (PadicInt.toZModPow n (κ σ)).val * r n := h σ n
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨hp.ne'⟩
  rw [e, ← pow_mul, map_mul, ZMod.val_mul, pow_mod_eq_of_pow_eq_one (isCompatibleRootsOfUnity_pow_eq_one hε n)]

theorem et_kummer_untwist {K : Subfield CC} {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) (a : ℤ_[p]ˣ)
    {r : ℕ → CC} {κ : isometricAutFixing K → ℤ_[p]} (h : isKummerMap K ε r κ) :
    isKummerMap K (fun n => ε n ^ (PadicInt.toZModPow n (a : ℤ_[p])).val) r
      (fun σ => ((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * κ σ) := by
  intro σ n
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨hp.ne'⟩
  show σ.1 (r n) = (ε n ^ (PadicInt.toZModPow n (a : ℤ_[p])).val) ^
    (PadicInt.toZModPow n (((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * κ σ)).val * r n
  rw [h σ n, ← pow_mul, ← pow_mod_eq_of_pow_eq_one (isCompatibleRootsOfUnity_pow_eq_one hε n) (_ * _), ← ZMod.val_mul,
    ← map_mul, ← mul_assoc, Units.mul_inv, one_mul]

theorem et_approx_twist {S : gaussFieldSetting p CC} {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) (a : ℤ_[p])
    {P : isometricAutFixing S.FF → ℤ_[p]} {f : ℕ → CC}
    (h : Approx S (fun n => ε n ^ (PadicInt.toZModPow n a).val) P f) :
    Approx S ε (fun σ => a * P σ) f := by
  obtain ⟨rf, κf, hf⟩ := h
  refine ⟨rf, fun k σ => a * κf k σ, fun k => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf k
  refine ⟨h1, h2, h3, et_kummer_twist hε a h4, fun σ => ?_⟩
  dsimp only
  rw [map_mul, map_mul, h5 σ]

theorem et_approx_untwist {S : gaussFieldSetting p CC} {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε)
    (a : ℤ_[p]ˣ) {P : isometricAutFixing S.FF → ℤ_[p]} {f : ℕ → CC}
    (h : Approx S ε (fun σ => (a : ℤ_[p]) * P σ) f) :
    Approx S (fun n => ε n ^ (PadicInt.toZModPow n (a : ℤ_[p])).val) P f := by
  obtain ⟨rf, κf, hf⟩ := h
  refine ⟨rf, fun k σ => ((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * κf k σ, fun k => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf k
  refine ⟨h1, h2, h3, et_kummer_untwist hε a h4, fun σ => ?_⟩
  have e := h5 σ
  dsimp only at e ⊢
  rw [map_mul, ← e, ← map_mul, ← mul_assoc, Units.inv_mul, one_mul]

theorem et_eta_twist (apply_eq_root_pow_mul : KummerStatement) {S : gaussFieldSetting p CC} {ε : ℕ → CC}
    {r : Fin S.g → ℕ → CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} {D : Fin S.g → CC → CC}
    (hK : isKummerData S ε r κ) (hD : isLogDerivations S D) (a : ℤ_[p]ˣ) {P : isometricAutFixing S.FF → ℤ_[p]}
    (hP : Hom S.FF P) (j : Fin S.g) :
    eta S (fun n => ε n ^ (PadicInt.toZModPow n (a : ℤ_[p])).val) D P j =
      S.zp a * eta S ε D P j := by
  obtain ⟨β, x', hβ, he⟩ := et_beta hK hP
  have he' : ∀ σ : isometricAutFixing S.FF, S.zp ((a : ℤ_[p]) * P σ) =
      ∑ j, (S.zp a * β j + S.zp 0 * β j) * S.zp (κ j σ) +
        (σ.1 (S.zp a * x' + S.zp 0 * x') - (S.zp a * x' + S.zp 0 * x')) := by
    intro σ
    rw [← kummer_decomposition_linear_combination he he (a : ℤ_[p]) 0 σ, zero_mul, add_zero]
  have hβ' : ∀ j, S.zp a * β j + S.zp 0 * β j ∈ S.FF := fun j =>
    S.FF.add_mem (S.FF.mul_mem (zp_mem_FF S _) (hβ j)) (S.FF.mul_mem (zp_mem_FF S _) (hβ j))
  obtain ⟨f, hf⟩ := apply_eq_root_pow_mul p CC S ε _ hK.1 (et_hom_smul hP (a : ℤ_[p]))
  have hex : ∃ la, IsEta S (fun n => ε n ^ (PadicInt.toZModPow n (a : ℤ_[p])).val) D P la :=
    ⟨_, f, et_approx_untwist hK.1 a hf, et_tendsto_beta hK hD hβ' he' hf⟩
  obtain ⟨f', hf', hl⟩ := Classical.epsilon_spec hex
  have h1 := tendsto_nhds_unique (hl j)
    (et_tendsto_beta hK hD hβ' he' (et_approx_twist hK.1 (a : ℤ_[p]) hf') j)
  have h2 := et_eta_eq apply_eq_root_pow_mul hK hD hP hβ he
  rw [h2]
  rw [map_zero, zero_mul, add_zero] at h1
  exact h1

end AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

end
