import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.RadicalFields

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem tower_facts {p : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld} (h : Tower p T T' Fs F0 m t)
    (hfd : FiniteDimensional ℚ F0) (hT : TotReal F0) :
    ∀ i ≤ m, F0 ≤ t i ∧ FiniteDimensional ℚ (t i) ∧ TotReal (t i) := by
  intro i
  induction i with
  | zero => intro _; rw [h.1]; exact ⟨le_rfl, hfd, hT⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, -, -⟩ := ih (by omega)
    have hs := (h.2 i (by omega)).1
    exact ⟨h1.trans hs.1, hs.2.1, hs.2.2.2.1⟩

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem F_facts (d9 : I9 d8) : FiniteDimensional ℚ d9.F ∧ TotReal d9.F ∧ d2.kp ≤ d9.F ∧ d1.Q' ≤ d9.F := by
  have h2 := d7.st2.1
  have h3 := d7.st3.1
  have : FiniteDimensional ℚ d7.s2 := h2.2.1
  have : FiniteDimensional ℚ d7.s3 := h3.2.1
  have : FiniteDimensional ℚ d1.Q' := d1.fdQ
  have hfd : FiniteDimensional ℚ (d7.frakKPlus ⊔ d1.Q' : Fld) := by unfold I7.frakKPlus; infer_instance
  have hT : TotReal (d7.frakKPlus ⊔ d1.Q' : Fld) := TotReal_sup (TotReal_sup h2.2.2.2.1 h3.2.2.2.1) d1.real
  obtain ⟨hle, hfd', hT'⟩ := tower_facts d9.tower hfd hT d9.m le_rfl
  have hF : d9.F = d9.t d9.m := rfl
  rw [hF]
  refine ⟨hfd', hT', ?_, (le_sup_right : d1.Q' ≤ d7.frakKPlus ⊔ d1.Q').trans hle⟩
  exact h2.1.trans ((le_sup_left : d7.s2 ≤ d7.frakKPlus).trans ((le_sup_left : d7.frakKPlus ≤ d7.frakKPlus ⊔ d1.Q').trans hle))

theorem fd_cyc (e : ℕ) (he : 0 < e) : FiniteDimensional ℚ (cyc e) := by
  have hS : {z : Qb | z ^ e = 1} = ↑(Polynomial.nthRootsFinset e (1 : Qb)) := by
    ext z; simp [Polynomial.mem_nthRootsFinset he]
  have : Finite {z : Qb | z ^ e = 1} := by rw [hS]; exact Finset.finite_toSet _
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

def SqrtCompositumField (d9 : I9 d8) : Fld := d9.K ⊔ sqrtF (d2.l1 : ℚ)

theorem W_le (d9 : I9 d8) : d9.F ≤ SqrtCompositumField d9 := by
  unfold SqrtCompositumField I9.K Kf
  exact le_sup_of_le_left (le_sup_of_le_left (le_sup_right : d9.F ≤ d1.L ⊔ d2.k ⊔ d9.F))

theorem W_fd (d9 : I9 d8) : FiniteDimensional ℚ (SqrtCompositumField d9) := by
  have := (F_facts d9).1
  have : FiniteDimensional ℚ d1.L := d1.fdL
  have : FiniteDimensional ℚ (cyc p) := fd_cyc p (Fact.out : p.Prime).pos
  unfold SqrtCompositumField I9.K Kf; infer_instance

theorem Stab_k (F : Fld) : Stab F d2.k := by
  unfold I2.k I2.E
  exact Stab_sup (Stab_sup (stable_sqrtField₂ F _) (stable_sqrtField₂ F _)) (stable_sqrtField₂ F _)

theorem W_stab (d9 : I9 d8) : Stab d9.F (SqrtCompositumField d9) := by
  have hQ := (F_facts d9).2.2.2
  have hL : Stab d9.F d1.L := fun g hg x hx => d1.gal g (Gal_anti hQ hg) x hx
  have hF : Stab d9.F d9.F := fun g hg x hx => by rw [mem_Gal.mp hg x hx]; exact hx
  unfold SqrtCompositumField I9.K Kf
  exact Stab_sup (Stab_sup (Stab_sup (Stab_sup hL (Stab_k _)) hF) (Stab_cyc _ p)) (stable_sqrtField₂ _ _)

theorem pow_two_k (g : AbsGaloisRat) : g ^ 2 ∈ Gal d2.k := by
  unfold I2.k I2.E
  exact inf_le_Gal_sup _ _ ⟨inf_le_Gal_sup _ _ ⟨pow_two_mem_gal_sqrtField _ g, pow_two_mem_gal_sqrtField _ g⟩, pow_two_mem_gal_sqrtField _ g⟩

theorem W_exp (d9 : I9 d8) : ∃ n : ℕ, Nat.Coprime p n ∧ ∀ g ∈ Gal d9.F, g ^ n ∈ Gal (SqrtCompositumField d9) := by
  have hQ := (F_facts d9).2.2.2
  have : FiniteDimensional ℚ d1.L := d1.fdL
  set dL := Module.finrank d1.Q' (IntermediateField.extendScalars d1.le) with hdL
  have hpL := pow_fin_mem d1.le d1.gal
  rw [← hdL] at hpL
  have hdvd : dL ∣ Module.finrank ℚ d1.L := Dvd.intro_left _ (finrank_tower d1.le)
  have hp := (Fact.out : p.Prime)
  have hodd : Nat.Coprime p 2 := by
    rw [Nat.coprime_two_right]
    rw [d3.hb]; exact odd_two_mul_add_one _
  have hp1 : Nat.Coprime p (p - 1) := by
    have := Nat.coprime_of_lt_prime (n := p - 1) (by have := d3.ge7; omega) (by have := d3.ge7; omega) hp
    exact this
  refine ⟨dL * 2 * (p - 1), Nat.Coprime.mul_right (Nat.Coprime.mul_right (d3.cop.coprime_dvd_right hdvd) hodd) hp1, ?_⟩
  intro g hg
  have gL : g ^ (dL * 2 * (p - 1)) ∈ Gal d1.L := by
    rw [mul_assoc, pow_mul]; exact pow_mem (hpL g (Gal_anti hQ hg)) _
  have g2 : ∀ X : Fld, (∀ h : AbsGaloisRat, h ^ 2 ∈ Gal X) → g ^ (dL * 2 * (p - 1)) ∈ Gal X := by
    intro X hX
    rw [show dL * 2 * (p - 1) = 2 * (dL * (p - 1)) by ring, pow_mul]; exact pow_mem (hX g) _
  have gC : g ^ (dL * 2 * (p - 1)) ∈ Gal (cyc p) := by
    rw [show dL * 2 * (p - 1) = (p - 1) * (dL * 2) by ring, pow_mul]; exact pow_mem (pow_cyc p g) _
  unfold SqrtCompositumField I9.K Kf
  exact inf_le_Gal_sup _ _ ⟨inf_le_Gal_sup _ _ ⟨inf_le_Gal_sup _ _ ⟨inf_le_Gal_sup _ _ ⟨gL, g2 _ pow_two_k⟩,
    pow_mem hg _⟩, gC⟩, g2 _ (pow_two_mem_gal_sqrtField _)⟩

theorem omega_W (d9 : I9 d8) {k : AbsGaloisRat} (hk : k ∈ Gal (SqrtCompositumField d9)) : d2.ω k = 1 := by
  have : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ SqrtCompositumField d9 :=
    (le_sup_right : sqrtF (d2.l1 : ℚ) ≤ SqrtCompositumField d9) (IntermediateField.subset_adjoin ℚ _ rfl)
  unfold I2.ω quad
  rw [if_pos (mem_Gal.mp hk _ this)]

theorem gal_sqrtCompositumField_le (d9 : I9 d8) : Gal (SqrtCompositumField d9) ≤ Gal d2.kp := Gal_anti ((F_facts d9).2.2.1.trans (W_le d9))

theorem c_add (d9 : I9 d8) : ∀ a ∈ Gal (SqrtCompositumField d9), ∀ b ∈ Gal (SqrtCompositumField d9), d6.c (a * b) = d6.c a + d6.c b := by
  intro a ha b hb
  rw [d6.cocyc a (gal_sqrtCompositumField_le d9 ha) b (gal_sqrtCompositumField_le d9 hb), omega_W d9 ha]
  simp

theorem c_ker (d9 : I9 d8) : ∀ k ∈ Gal (SqrtCompositumField d9), d6.c k = 0 → k ∈ Gal (d9.K ⊔ d6.Mt) := by
  intro k hk h0
  refine inf_le_Gal_sup _ _ ⟨Gal_anti le_sup_left hk, ?_⟩
  exact (d6.hMt k).mpr ⟨gal_sqrtCompositumField_le d9 hk, h0, omega_W d9 hk⟩

theorem c_inv (d9 : I9 d8) {c0 : AbsGaloisRat} (hc0 : c0 ∈ Gal d9.F) (hω : d2.ω c0 = -1) :
    ∀ k ∈ Gal (SqrtCompositumField d9), d6.c (c0 * k * c0⁻¹) = -d6.c k := by
  intro k hk
  have hkp : Gal d9.F ≤ Gal d2.kp := Gal_anti (F_facts d9).2.2.1
  have hc : c0 ∈ Gal d2.kp := hkp hc0
  have hci : c0⁻¹ ∈ Gal d2.kp := inv_mem hc
  have hk' := gal_sqrtCompositumField_le d9 hk
  have h1 : d6.c 1 = 0 := by
    have := d6.cocyc 1 (one_mem _) 1 (one_mem _)
    have hω1 : d2.ω 1 = 1 := by unfold I2.ω quad; simp
    rw [hω1, mul_one] at this
    simpa using this
  have hcc : d6.c c0⁻¹ = d6.c c0 := by
    have := d6.cocyc c0 hc c0⁻¹ hci
    rw [mul_inv_cancel, h1, hω] at this
    push_cast at this
    linear_combination this
  rw [mul_assoc, d6.cocyc c0 hc _ (mul_mem hk' hci), d6.cocyc k hk' c0⁻¹ hci, hω, omega_W d9 hk, hcc]
  push_cast
  ring

end ArtinGaloisProofs.b1_omega
