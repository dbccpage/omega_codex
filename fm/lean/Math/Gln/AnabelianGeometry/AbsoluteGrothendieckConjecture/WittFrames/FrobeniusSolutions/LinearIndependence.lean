import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntegralWittVectors.FrameChange

namespace AbsoluteGrothendieck.WittFrames.FrobeniusSolutions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {κ : Type} [Field κ] [CharP κ p]

theorem ppow_ne_zero (ν : ℕ) : ((p : WittVector p κ) ^ ν) ≠ 0 := by
  intro h
  have := IntegralWittVectors.ppow_mul_coeff_at (K := κ) ν (1 : WittVector p κ)
  rw [h, zero_mul, WittVector.zero_coeff, WittVector.one_coeff_zero, one_pow] at this
  exact zero_ne_one this

theorem mat_smul_cancel {h : ℕ} {c : WittVector p κ} {X : Matrix (Fin h) (Fin h) (WittVector p κ)}
    (hc : c ≠ 0) (hX : c • X = 0) : X = 0 := by
  refine Matrix.ext fun a b => ?_
  have := congrFun (congrFun hX a) b
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
  rw [Matrix.zero_apply]
  exact (mul_eq_zero.1 this).resolve_left hc

theorem mat_mul_cancel {h : ℕ} {Ψ X : Matrix (Fin h) (Fin h) (WittVector p κ)} (hΨ : Ψ.det ≠ 0)
    (hX : X * Ψ = 0) : X = 0 := by
  refine mat_smul_cancel hΨ ?_
  calc Ψ.det • X = X * (Ψ * Ψ.adjugate) := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hX, Matrix.zero_mul]

theorem map_frob_sum {ι : Type} [Fintype ι] {h : ℕ} (c : ι → WittVector p κ)
    (u : ι → Matrix (Fin h) (Fin h) (WittVector p κ)) :
    (∑ i, c i • u i).map WittVector.frobenius = ∑ i, WittVector.frobenius (c i) • (u i).map WittVector.frobenius := by
  ext a b
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]

variable (κ p) in
def FrobeniusFixedSubfield₄ : Subfield κ := (_root_.frobenius κ p).eqLocusField (RingHom.id κ)

theorem mem_frobeniusFixed_iff {x : κ} : x ∈ FrobeniusFixedSubfield₄ p κ ↔ x ^ p = x := by
  rw [FrobeniusFixedSubfield₄, RingHom.mem_eqLocusField, frobenius_def, RingHom.id_apply]

variable [PerfectRing κ p]

theorem linearIndependent_of_residues {h : ℕ} {Ψ : Matrix (Fin h) (Fin h) (WittVector p κ)} (hΨ : Ψ.det ≠ 0)
    {ι : Type} [Fintype ι] (u : ι → Matrix (Fin h) (Fin h) (WittVector p κ))
    (hu : ∀ i : ι, Ψ * (u i).map WittVector.frobenius = u i * Ψ)
    (hli : LinearIndependent (FrobeniusFixedSubfield₄ p κ)
      (fun i : ι => (u i).map (WittVector.constantCoeff : WittVector p κ →+* κ))) :
    LinearIndependent (WittVector p κ) u := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [Fintype.linearIndependent_iff]
  have hσ : ∀ c : ι → WittVector p κ, ∑ i, c i • u i = 0 →
      ∑ i, WittVector.frobenius (c i) • u i = 0 := by
    intro c hc
    refine mat_mul_cancel hΨ ?_
    have e1 : (∑ i, WittVector.frobenius (c i) • u i) * Ψ
        = Ψ * ∑ i, WittVector.frobenius (c i) • (u i).map WittVector.frobenius := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, hu i]
    rw [e1, ← map_frob_sum, hc]
    ext a b
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply, map_zero, mul_zero,
      Finset.sum_const_zero]
  have hsm : ∀ (w : WittVector p κ) (c : ι → WittVector p κ), ∑ i, c i • u i = 0 →
      ∑ i, (w * c i) • u i = 0 := by
    intro w c hc
    simp only [mul_smul]
    rw [← Finset.smul_sum, hc, smul_zero]
  have hsb : ∀ c d : ι → WittVector p κ, ∑ i, c i • u i = 0 → ∑ i, d i • u i = 0 →
      ∑ i, (c i - d i) • u i = 0 := by
    intro c d hc hd
    simp only [sub_smul]
    rw [Finset.sum_sub_distrib, hc, hd, sub_zero]
  have hdv : ∀ (ν : ℕ) (z : ι → WittVector p κ),
      ∑ i, ((p : WittVector p κ) ^ ν * z i) • u i = 0 → ∑ i, z i • u i = 0 := by
    intro ν z hc
    refine mat_smul_cancel (ppow_ne_zero ν) ?_
    simp only [mul_smul] at hc
    rw [Finset.smul_sum]; exact hc
  let sz : (ι → WittVector p κ) → ℕ := fun c => (Finset.univ.filter fun i => c i ≠ 0).card
  intro g hg
  by_contra hne
  push Not at hne
  have hex : ∃ k : ℕ, ∃ c : ι → WittVector p κ, ∑ i, c i • u i = 0 ∧ c ≠ 0 ∧ sz c = k := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨_, g, hg, fun h0 => hi (congrFun h0 i), rfl⟩
  obtain ⟨c, hcV, hc0, hck⟩ := Nat.find_spec hex
  have hmin : ∀ d : ι → WittVector p κ, ∑ i, d i • u i = 0 → sz d < Nat.find hex → d = 0 :=
    fun d hd hlt => by_contra fun hd0 => Nat.find_min hex hlt ⟨d, hd, hd0, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i, c i ≠ 0 := by
    by_contra H; push Not at H; exact hc0 (funext H)
  have hexm : ∃ m : ℕ, ∃ i, (c i).coeff m ≠ 0 := by
    by_contra H; push Not at H
    exact hi1 (WittVector.ext fun n => by rw [H n i1, WittVector.zero_coeff])
  obtain ⟨i0, hi0⟩ := Nat.find_spec hexm
  have hlow : ∀ i, ∀ n, n < Nat.find hexm → (c i).coeff n = 0 := fun i n hn => by
    by_contra H; exact Nat.find_min hexm hn ⟨i, H⟩
  choose z hz using fun i => IntegralWittVectors.exists_ppow_mul (Nat.find hexm) (c i) (hlow i)
  have hzV : ∑ i, z i • u i = 0 := hdv (Nat.find hexm) z (by simpa only [← hz] using hcV)
  have hz0 : (z i0).coeff 0 ≠ 0 := by
    intro H; apply hi0
    rw [hz i0, IntegralWittVectors.ppow_mul_coeff_at, H, zero_pow (pow_ne_zero _ hp)]
  obtain ⟨w, hw⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero (z i0) hz0).exists_left_inv
  let c₂ : ι → WittVector p κ := fun i => w * z i
  have hc₂V : ∑ i, c₂ i • u i = 0 := hsm w z hzV
  have hc₂1 : c₂ i0 = 1 := hw
  have hsupp : ∀ i, c i = 0 → c₂ i = 0 := fun i hi => by
    have : (p : WittVector p κ) ^ Nat.find hexm * z i = 0 := by rw [← hz i]; exact hi
    rw [show c₂ i = w * z i from rfl, (mul_eq_zero.1 this).resolve_left (ppow_ne_zero _), mul_zero]
  let d : ι → WittVector p κ := fun i => WittVector.frobenius (c₂ i) - c₂ i
  have hdV : ∑ i, d i • u i = 0 := hsb _ _ (hσ c₂ hc₂V) hc₂V
  have hd0 : d = 0 := by
    refine hmin d hdV ?_
    rw [← hck]
    have hi0c : i0 ∈ Finset.univ.filter fun i => c i ≠ 0 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun H => ?_⟩
      have := hsupp i0 H
      rw [hc₂1] at this; exact one_ne_zero this
    refine lt_of_le_of_lt (Finset.card_le_card fun i hi => ?_) (Finset.card_erase_lt_of_mem hi0c)
    have hdi := (Finset.mem_filter.1 hi).2
    refine Finset.mem_erase.2 ⟨fun hii => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun H => ?_⟩⟩
    · subst hii
      apply hdi
      show WittVector.frobenius (c₂ i) - c₂ i = 0
      rw [hc₂1, map_one, sub_self]
    · apply hdi
      show WittVector.frobenius (c₂ i) - c₂ i = 0
      rw [hsupp i H, map_zero, sub_self]
  have hfix : ∀ i, ((c₂ i).coeff 0) ^ p = (c₂ i).coeff 0 := fun i => by
    have := congrArg (fun x : WittVector p κ => x.coeff 0) (sub_eq_zero.1 (congrFun hd0 i))
    simpa only [WittVector.coeff_frobenius_charP] using this
  let g' : ι → FrobeniusFixedSubfield₄ p κ := fun i => ⟨(c₂ i).coeff 0, mem_frobeniusFixed_iff.2 (hfix i)⟩
  have hrel : ∑ i, g' i • (u i).map (WittVector.constantCoeff : WittVector p κ →+* κ) = 0 := by
    ext a b
    have := congrArg (fun M : Matrix (Fin h) (Fin h) (WittVector p κ) =>
      WittVector.constantCoeff (M a b)) hc₂V
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, Matrix.zero_apply,
      map_zero] at this
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  have := Fintype.linearIndependent_iff.1 hli g' hrel i0
  have h1 : ((g' i0 : FrobeniusFixedSubfield₄ p κ) : κ) = 1 := by
    show (c₂ i0).coeff 0 = 1
    rw [hc₂1, WittVector.one_coeff_zero]
  rw [this] at h1
  exact zero_ne_one h1

end
end
end AbsoluteGrothendieck.WittFrames.FrobeniusSolutions
